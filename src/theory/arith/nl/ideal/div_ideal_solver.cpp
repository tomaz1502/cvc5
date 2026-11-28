/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * Ideal membership reasoning for integer division and modulus.
 */

#include "theory/arith/nl/ideal/div_ideal_solver.h"

#include <algorithm>
#include <fstream>
#include <functional>
#include <sstream>

#include "expr/skolem_manager.h"
#include "options/arith_options.h"
#include "printer/printer.h"
#include "smt/print_benchmark.h"
#include "theory/arith/inference_manager.h"
#include "theory/arith/nl/nl_model.h"
#include "theory/rewriter.h"
#include "theory/theory_state.h"
#include "theory/valuation.h"
#include "util/rational.h"

#ifdef CVC5_USE_COCOA
#include <CoCoA/BigInt.H>
#include <CoCoA/BigRat.H>
#include <CoCoA/RingQQ.H>
#include <CoCoA/SparsePolyIter.H>
#include <CoCoA/SparsePolyOps-RingElem.H>
#include <CoCoA/SparsePolyRing.H>
#include <CoCoA/error.H>
#include <CoCoA/symbol.H>

#include "theory/arith/nl/ideal/cofactor_basis.h"
#endif /* CVC5_USE_COCOA */

using namespace cvc5::internal::kind;

namespace cvc5::internal {
namespace theory {
namespace arith {
namespace nl {

namespace {

/** The most equalities we give to a Groebner basis computation */
const size_t s_maxEqualities = 25;
/** The time limit for a Groebner basis computation, in seconds */
const double s_basisTimeLimit = 2.0;

/** The variable that stands for the integer division t = (div s n) */
Node getQuotientVar(TNode t)
{
  Assert(t.getKind() == Kind::INTS_DIVISION_TOTAL);
  return SkolemManager::mkPurifySkolem(t);
}

/** The variable that stands for the quotient of t = (mod s n) */
Node getQuotientVarOfMod(NodeManager* nm, TNode t)
{
  Assert(t.getKind() == Kind::INTS_MODULUS_TOTAL);
  return getQuotientVar(nm->mkNode(Kind::INTS_DIVISION_TOTAL, t[0], t[1]));
}

#ifdef CVC5_USE_COCOA

/**
 * Converts between terms and polynomials of Q[x_0,...,x_k], where x_i stands
 * for the i-th of the given leaves. A term that is not a leaf and not built
 * from an operator that we interpret is encoded as the term that the function
 * expand gives for it.
 */
class PolyEncoder
{
 public:
  PolyEncoder(NodeManager* nm,
              const std::vector<Node>& leaves,
              std::function<Node(const Node&)> expand)
      : d_nm(nm),
        d_leaves(leaves),
        d_expand(expand),
        d_ring(mkRing(leaves.size()))
  {
    for (size_t i = 0, n = leaves.size(); i < n; ++i)
    {
      d_index[leaves[i]] = i;
    }
  }
  const CoCoA::ring& getRing() const { return d_ring; }
  /** The polynomial for a term all of whose leaves were given */
  CoCoA::RingElem encode(TNode n)
  {
    auto itc = d_cache.find(n);
    if (itc != d_cache.end())
    {
      return itc->second;
    }
    const CoCoA::SparsePolyRing ring = d_ring;
    CoCoA::RingElem res = CoCoA::zero(d_ring);
    switch (n.getKind())
    {
      case Kind::CONST_INTEGER:
        res = CoCoA::RingElem(
            d_ring,
            CoCoA::BigIntFromString(
                n.getConst<Rational>().getNumerator().toString()));
        break;
      case Kind::ADD:
        for (const Node& nc : n)
        {
          res += encode(nc);
        }
        break;
      case Kind::SUB: res = encode(n[0]) - encode(n[1]); break;
      case Kind::NEG: res = -encode(n[0]); break;
      case Kind::MULT:
      case Kind::NONLINEAR_MULT:
        res = CoCoA::one(d_ring);
        for (const Node& nc : n)
        {
          res *= encode(nc);
        }
        break;
      case Kind::INTS_MODULUS_TOTAL:
        res = encode(n[0])
              - encode(n[1]) * encodeLeaf(getQuotientVarOfMod(d_nm, n));
        break;
      case Kind::INTS_DIVISION_TOTAL: res = encodeLeaf(getQuotientVar(n)); break;
      default:
      {
        // either a variable that we expand, or a leaf
        Node e = d_expand(n);
        res = e.isNull() ? encodeLeaf(n) : encode(e);
        break;
      }
    }
    d_cache.emplace(n, res);
    return res;
  }
  /**
   * The term for a polynomial, or the null node if it has a coefficient that is
   * not an integer.
   */
  Node decode(const CoCoA::RingElem& p) const
  {
    std::vector<Node> sum;
    for (CoCoA::SparsePolyIter it = CoCoA::BeginIter(p); !CoCoA::IsEnded(it);
         ++it)
    {
      CoCoA::BigRat c;
      if (!CoCoA::IsRational(c, CoCoA::coeff(it)) || !CoCoA::IsOneDen(c))
      {
        return Node::null();
      }
      std::ostringstream cs;
      cs << CoCoA::num(c);
      std::vector<Node> factors;
      factors.push_back(d_nm->mkConstInt(Rational(Integer(cs.str(), 10))));
      std::vector<long> exps = CoCoA::exponents(CoCoA::PP(it));
      for (size_t i = 0, n = exps.size(); i < n; ++i)
      {
        for (long j = 0; j < exps[i]; ++j)
        {
          factors.push_back(d_leaves[i]);
        }
      }
      sum.push_back(factors.size() == 1 ? factors[0]
                                         : d_nm->mkNode(Kind::MULT, factors));
    }
    if (sum.empty())
    {
      return d_nm->mkConstInt(Rational(0));
    }
    return sum.size() == 1 ? sum[0] : d_nm->mkNode(Kind::ADD, sum);
  }

 private:
  static CoCoA::ring mkRing(size_t numLeaves)
  {
    std::vector<CoCoA::symbol> syms;
    for (size_t i = 0; i < numLeaves; ++i)
    {
      syms.push_back(CoCoA::symbol("x", static_cast<long>(i)));
    }
    return CoCoA::NewPolyRing(CoCoA::RingQQ(), syms);
  }
  CoCoA::RingElem encodeLeaf(const Node& n) const
  {
    auto it = d_index.find(n);
    Assert(it != d_index.end()) << "Unknown leaf " << n;
    return CoCoA::indet(d_ring, static_cast<long>(it->second));
  }
  NodeManager* d_nm;
  std::vector<Node> d_leaves;
  std::unordered_map<Node, size_t> d_index;
  /** Gives the term to encode in place of a variable, or null */
  std::function<Node(const Node&)> d_expand;
  CoCoA::ring d_ring;
  std::unordered_map<Node, CoCoA::RingElem> d_cache;
};

/** Are all coefficients of p integers? */
bool hasIntegerCoefficients(const CoCoA::RingElem& p)
{
  for (CoCoA::SparsePolyIter it = CoCoA::BeginIter(p); !CoCoA::IsEnded(it);
       ++it)
  {
    CoCoA::BigRat c;
    if (!CoCoA::IsRational(c, CoCoA::coeff(it)) || !CoCoA::IsOneDen(c))
    {
      return false;
    }
  }
  return true;
}

std::string toString(const CoCoA::RingElem& p)
{
  std::ostringstream o;
  o << p;
  return o.str();
}

#endif /* CVC5_USE_COCOA */

/** Add to dest the elements of src that it does not contain. */
void addNew(std::vector<Node>& dest, const std::vector<Node>& src)
{
  for (const Node& n : src)
  {
    if (std::find(dest.begin(), dest.end(), n) == dest.end())
    {
      dest.push_back(n);
    }
  }
}

}  // namespace

DivIdealSolver::DivIdealSolver(Env& env,
                               TheoryState& state,
                               InferenceManager& im,
                               NlModel& model)
    : EnvObj(env),
      d_astate(state),
      d_im(im),
      d_model(model),
      d_stats(statisticsRegistry()),
      d_derivedSent(false)
{
  d_true = nodeManager()->mkConst(true);
  d_zero = nodeManager()->mkConstInt(Rational(0));
#ifndef CVC5_USE_COCOA
  if (options().arith.nlDivIdeal)
  {
    warning() << "--nl-div-ideal has no effect, since this build does not "
                 "include CoCoA. Configure with --cocoa --gpl."
              << std::endl;
  }
#endif
}

DivIdealSolver::~DivIdealSolver() {}

DivIdealSolver::Statistics::Statistics(StatisticsRegistry& sr)
    : d_bases(sr.registerInt("theory::arith::nl::divIdeal::bases")),
      d_noBasis(sr.registerInt("theory::arith::nl::divIdeal::noBasis")),
      d_reductions(sr.registerInt("theory::arith::nl::divIdeal::reductions")),
      d_rational(sr.registerInt("theory::arith::nl::divIdeal::rational")),
      d_inferences(sr.registerInt("theory::arith::nl::divIdeal::inferences"))
{
}

DivIdealSolver::DivTerm& DivIdealSolver::getDivTerm(const Node& k)
{
  auto it = d_divTerms.find(k);
  if (it == d_divTerms.end())
  {
    DivTerm dt;
    if (k.getKind() == Kind::SKOLEM
        && nodeManager()->getSkolemManager()->getId(k) == SkolemId::PURIFY)
    {
      Node u = SkolemManager::getUnpurifiedForm(k);
      // divisions by constants are linear
      if (u.getKind() == Kind::INTS_DIVISION_TOTAL && !u[1].isConst()
          && u[0].getType().isInteger())
      {
        dt.d_quot = k;
        dt.d_num = u[0];
        dt.d_den = u[1];
      }
    }
    it = d_divTerms.emplace(k, dt).first;
  }
  return it->second;
}

const DivIdealSolver::AliasTerm& DivIdealSolver::getAliasTerm(const Node& k)
{
  auto it = d_aliasTerms.find(k);
  if (it == d_aliasTerms.end())
  {
    NodeManager* nm = nodeManager();
    AliasTerm at;
    if (k.getKind() == Kind::SKOLEM && k.getType().isInteger()
        && nm->getSkolemManager()->getId(k) == SkolemId::PURIFY)
    {
      // Is k a variable for (ite (= n 0) u t), where t is (div_total s n) or
      // (mod_total s n)? We compare the condition with n = 0 after rewriting,
      // hence k is the same as t whenever the condition is false, whatever u
      // is.
      Node u = SkolemManager::getUnpurifiedForm(k);
      if (u.getKind() == Kind::ITE)
      {
        Node t = u[2];
        Kind tk = t.getKind();
        if ((tk == Kind::INTS_DIVISION_TOTAL || tk == Kind::INTS_MODULUS_TOTAL)
            && !t[1].isConst() && t[0].getType().isInteger())
        {
          Node cond = rewrite(u[0]);
          if (cond == rewrite(nm->mkNode(Kind::EQUAL, t[1], d_zero)))
          {
            at.d_cond = cond;
            at.d_else = t;
            at.d_isMod = tk == Kind::INTS_MODULUS_TOTAL;
            at.d_quot = at.d_isMod ? getQuotientVarOfMod(nm, t)
                                   : getQuotientVar(t);
            // the two literals of the definition of k, where t is written in
            // terms of the quotient variable
            Node tq = at.d_isMod
                          ? nm->mkNode(Kind::SUB,
                                       t[0],
                                       nm->mkNode(Kind::MULT, t[1], at.d_quot))
                          : at.d_quot;
            for (const Node& def : {u[1], tq})
            {
              Node lit = rewrite(k.eqNode(def));
              if (lit.getKind() == Kind::EQUAL)
              {
                d_aliasDefs[lit] = k;
              }
            }
          }
        }
      }
    }
    it = d_aliasTerms.emplace(k, at).first;
  }
  return it->second;
}

Node DivIdealSolver::getExpansion(const Node& k, const Node& denZero)
{
  if (k.getKind() != Kind::SKOLEM)
  {
    return Node::null();
  }
  const AliasTerm& at = getAliasTerm(k);
  // Note that d_cond is null if k is not an alias. Otherwise, k is d_else
  // whenever d_cond is false, which the caller ensures for denZero.
  return at.d_cond == denZero ? at.d_else : Node::null();
}

void DivIdealSolver::collectDivTerms(TNode n,
                                     std::unordered_set<Node>& visited,
                                     std::vector<Node>& quots)
{
  std::vector<Node> visit{n};
  while (!visit.empty())
  {
    Node cur = visit.back();
    visit.pop_back();
    if (!visited.insert(cur).second)
    {
      continue;
    }
    if (cur.getKind() == Kind::SKOLEM)
    {
      if (!getDivTerm(cur).d_quot.isNull())
      {
        quots.push_back(cur);
        continue;
      }
      // A variable for a division or a modulus that includes the case of a
      // zero divisor also tells us about the division, and for a modulus we
      // remember that this variable is its remainder.
      const AliasTerm& at = getAliasTerm(cur);
      if (!at.d_quot.isNull())
      {
        DivTerm& dt = getDivTerm(at.d_quot);
        if (!dt.d_quot.isNull())
        {
          if (at.d_isMod && dt.d_rem.isNull())
          {
            dt.d_rem = cur;
          }
          if (visited.insert(at.d_quot).second)
          {
            quots.push_back(at.d_quot);
          }
        }
      }
      continue;
    }
    for (const Node& nc : cur)
    {
      visit.push_back(nc);
    }
  }
}

bool DivIdealSolver::collectLeaves(TNode n,
                                   const Node& denZero,
                                   std::vector<Node>& leaves)
{
  std::unordered_map<Node, std::pair<bool, std::vector<Node>>>& cache =
      d_leaves[denZero];
  auto it = cache.find(n);
  if (it == cache.end())
  {
    std::pair<bool, std::vector<Node>> res(true, {});
    switch (n.getKind())
    {
      case Kind::CONST_INTEGER: break;
      case Kind::ADD:
      case Kind::SUB:
      case Kind::NEG:
      case Kind::MULT:
      case Kind::NONLINEAR_MULT:
      case Kind::INTS_MODULUS_TOTAL:
        for (const Node& nc : n)
        {
          res.first = collectLeaves(nc, denZero, res.second) && res.first;
        }
        if (n.getKind() == Kind::INTS_MODULUS_TOTAL)
        {
          addNew(res.second, {getQuotientVarOfMod(nodeManager(), n)});
        }
        break;
      case Kind::INTS_DIVISION_TOTAL:
        res.second.push_back(getQuotientVar(n));
        break;
      default:
      {
        Node e = getExpansion(n, denZero);
        if (!e.isNull())
        {
          // a variable that we expand, see PolyEncoder::encode
          res.first = collectLeaves(e, denZero, res.second);
        }
        else
        {
          // an integer term that we treat as a variable
          res.first = n.getType().isInteger();
          res.second.push_back(n);
        }
        break;
      }
    }
    // (the recursive calls above do not invalidate cache, since references to
    // the values of an unordered_map are stable)
    it = cache.emplace(n, res).first;
  }
  addNew(leaves, it->second.second);
  return it->second.first;
}

bool DivIdealSolver::isAsserted(const Node& lit)
{
  bool pol = lit.getKind() != Kind::NOT;
  TNode atom = pol ? lit : lit[0];
  Valuation& val = d_astate.getValuation();
  bool value;
  return val.isSatLiteral(atom) && val.hasSatValue(atom, value) && value == pol;
}

Node DivIdealSolver::toInputForm(const Node& n)
{
  NodeManager* nm = nodeManager();
  SkolemManager* sm = nm->getSkolemManager();
  // the variables are replaced by the terms that they stand for
  Node on = SkolemManager::getOriginalForm(n);
  // convert the operators, children first
  std::vector<Node> visit{on};
  while (!visit.empty())
  {
    Node cur = visit.back();
    if (d_inputForm.find(cur) != d_inputForm.end())
    {
      visit.pop_back();
      continue;
    }
    bool childrenDone = true;
    for (const Node& c : cur)
    {
      if (d_inputForm.find(c) == d_inputForm.end())
      {
        visit.push_back(c);
        childrenDone = false;
      }
    }
    if (!childrenDone)
    {
      continue;
    }
    visit.pop_back();
    Node ret = cur;
    if (cur.getNumChildren() > 0)
    {
      std::vector<Node> children;
      if (cur.getMetaKind() == metakind::PARAMETERIZED)
      {
        children.push_back(cur.getOperator());
      }
      for (const Node& c : cur)
      {
        children.push_back(d_inputForm[c]);
      }
      Kind k = cur.getKind();
      // the total operators agree with div and mod for a non-zero divisor
      k = k == Kind::INTS_DIVISION_TOTAL
              ? Kind::INTS_DIVISION
              : (k == Kind::INTS_MODULUS_TOTAL ? Kind::INTS_MODULUS : k);
      ret = nm->mkNode(k, children);
      // (ite (= n 0) (@mod_by_zero s) (mod s n)) is how (mod s n) is defined,
      // and the same holds for div
      if (k == Kind::ITE && ret[1].getKind() == Kind::APPLY_UF
          && ret[1].getNumChildren() == 1)
      {
        Kind ek = ret[2].getKind();
        SkolemId id = sm->getId(ret[1].getOperator());
        if (((ek == Kind::INTS_MODULUS && id == SkolemId::MOD_BY_ZERO)
             || (ek == Kind::INTS_DIVISION && id == SkolemId::INT_DIV_BY_ZERO))
            && ret[1][0] == ret[2][0]
            && rewrite(ret[0])
                   == rewrite(nm->mkNode(Kind::EQUAL, ret[2][1], d_zero)))
        {
          ret = ret[2];
        }
      }
    }
    d_inputForm[cur] = ret;
  }
  return d_inputForm[on];
}

void DivIdealSolver::dumpLemma(const Node& lem)
{
  const std::string& prefix = options().arith.nlDivIdealDump;
  if (prefix.empty() || !d_lemmasDumped.insert(lem).second)
  {
    return;
  }
  // The file is a script with one check-sat per lemma, each of which must
  // give unsat. We append and close right away, so that nothing is lost if
  // the solver is interrupted.
  bool first = d_lemmasDumped.size() == 1;
  std::ofstream out(prefix + ".lemmas.smt2",
                    first ? std::ios::trunc : std::ios::app);
  if (first)
  {
    out << "(set-logic ALL)" << std::endl;
  }
  out << "(push 1)" << std::endl;
  // this declares the symbols of the lemma and asserts its negation
  smt::PrintBenchmark pb(nodeManager(), Printer::getPrinter(out));
  pb.printAssertions(out, {toInputForm(lem).notNode()});
  out << "(check-sat)" << std::endl << "(pop 1)" << std::endl;
}

void DivIdealSolver::check(const std::vector<Node>& assertions)
{
  Trace("tomaz") << "assertions received:\n";
  for (const auto& a: assertions)
  {
    Trace("tomaz") << a << "\n";
  }
  Trace("tomaz") << "------------------------------------\n\n\n\n";
  d_derived.clear();
  d_derivedSent = false;
#ifdef CVC5_USE_COCOA
  NodeManager* nm = nodeManager();
  // the divisions that occur in the assertions, by their divisor
  std::unordered_set<Node> visited;
  std::vector<Node> quots;
  for (const Node& a : assertions)
  {
    collectDivTerms(a, visited, quots);
  }
  if (quots.empty())
  {
    return;
  }
  Trace("tomaz") << "div terms =\n";
  for (auto q: quots) {
    auto d = d_divTerms[q];
    Trace("tomaz") << "quot = " << d.d_quot << "\n";
    Trace("tomaz") << "num = " << d.d_num << "\n";
    Trace("tomaz") << "den = " << d.d_den << "\n";
  }
  Trace("tomaz") << "------------------\n";
  std::sort(quots.begin(), quots.end());
  std::map<Node, std::vector<DivTerm>> groups;
  for (const Node& q : quots)
  {
    const DivTerm& dt = d_divTerms[q];
    groups[dt.d_den].push_back(dt);
  }
  // the asserted equalities between integer terms
  std::vector<Node> eqs;
  for (const Node& a : assertions)
  {
    if (a.getKind() == Kind::EQUAL && a[0].getType().isInteger())
    {
      eqs.push_back(a);
    }
  }
  Trace("nl-div-ideal") << "DivIdealSolver::check: " << quots.size()
                        << " divisions, " << groups.size() << " divisors, "
                        << eqs.size() << " equalities" << std::endl;
  for (const std::pair<const Node, std::vector<DivTerm>>& g : groups)
  {
    const Node& den = g.first;
    // The sign of the divisor in the model decides which of the premises
    // den > 0 and den < 0 we use.
    Node denv = d_model.computeAbstractModelValue(den);
    if (!denv.isConst() || denv.getConst<Rational>().sgn() == 0)
    {
      continue;
    }
    bool isPos = denv.getConst<Rational>().sgn() > 0;
    Node sign =
        rewrite(nm->mkNode(isPos ? Kind::GT : Kind::LT, den, d_zero));
    if (sign.isConst() && !sign.getConst<bool>())
    {
      continue;
    }
    // Since den is not zero under this premise, the variables that stand for
    // (ite (= den 0) u t) are the same as t. We recognize them by their
    // condition.
    Node denZero = rewrite(nm->mkNode(Kind::EQUAL, den, d_zero));
    // The terms we work with, as polynomials. We take the equalities that are
    // connected to the divisions via the variables they contain.
    std::vector<Node> leaves;
    std::vector<DivTerm> polyDivs;
    if (!collectLeaves(den, denZero, leaves))
    {
      continue;
    }
    for (const DivTerm& dt : g.second)
    {
      std::vector<Node> dleaves;
      if (collectLeaves(dt.d_num, denZero, dleaves))
      {
        polyDivs.push_back(dt);
        addNew(leaves, dleaves);
      }
    }
    if (polyDivs.empty())
    {
      continue;
    }
    std::vector<Node> relevantEqs;
    std::unordered_set<Node> vars(leaves.begin(), leaves.end());
    bool changed = true;
    while (changed && relevantEqs.size() < s_maxEqualities)
    {
      changed = false;
      for (const Node& eq : eqs)
      {
        if (std::find(relevantEqs.begin(), relevantEqs.end(), eq) != relevantEqs.end())
        {
          continue;
        }
        // The definition of a variable that we expand is of no use: one of
        // its literals becomes 0 = 0, and the other one is for den = 0.
        auto itd = d_aliasDefs.find(eq);
        if (itd != d_aliasDefs.end()
            && !getExpansion(itd->second, denZero).isNull())
        {
          continue;
        }
        std::vector<Node> eleaves;
        if (!collectLeaves(eq[0], denZero, eleaves)
            || !collectLeaves(eq[1], denZero, eleaves))
        {
          continue;
        }
        if (std::none_of(eleaves.begin(), eleaves.end(), [&vars](const Node& l) {
              return vars.find(l) != vars.end();
            }))
        {
          continue;
        }
        relevantEqs.push_back(eq);
        vars.insert(eleaves.begin(), eleaves.end());
        changed = true;
        if (relevantEqs.size() >= s_maxEqualities)
        {
          break;
        }
      }
    }
    std::sort(relevantEqs.begin(), relevantEqs.end());
    // compute the inferences, unless we did so already
    std::vector<Node> keyc;
    keyc.push_back(den);
    for (const DivTerm& dt : polyDivs)
    {
      keyc.push_back(dt.d_quot);
    }
    keyc.insert(keyc.end(), relevantEqs.begin(), relevantEqs.end());
    Node key = nm->mkNode(Kind::SEXPR, keyc);
    auto itc = d_cache.find(key);
    if (itc == d_cache.end())
    {
      itc = d_cache
                .emplace(key,
                         computeInferences(den, denZero, polyDivs, relevantEqs))
                .first;
    }
    // send those that the model violates
    for (const Inference& inf : itc->second)
    {
      std::vector<Node> premises = inf.d_eqs;
      bool allAsserted = true;
      if (!sign.isConst())
      {
        premises.push_back(sign);
        allAsserted = isAsserted(sign);
      }
      if (!inf.d_rangeTerm.isNull())
      {
        // 0 <= t < |den| must hold in the model
        Node absDen = isPos ? den : nm->mkNode(Kind::NEG, den);
        Node lower = rewrite(nm->mkNode(Kind::GEQ, inf.d_rangeTerm, d_zero));
        Node upper = rewrite(nm->mkNode(Kind::LT, inf.d_rangeTerm, absDen));
        bool inRange = true;
        for (const Node& r : {lower, upper})
        {
          if (d_model.computeAbstractModelValue(r) != d_true)
          {
            inRange = false;
          }
          else if (!r.isConst())
          {
            premises.push_back(r);
            allAsserted = allAsserted && isAsserted(r);
          }
        }
        if (!inRange)
        {
          continue;
        }
      }
      Node lem = premises.empty()
                     ? inf.d_conclusion
                     : nm->mkNode(
                           Kind::IMPLIES, nm->mkAnd(premises), inf.d_conclusion);
      if (d_model.computeAbstractModelValue(inf.d_conclusion) != d_true)
      {
        Trace("nl-div-ideal") << "...lemma: " << lem << std::endl;
        d_im.addPendingLemma(lem, InferenceId::ARITH_NL_DIV_IDEAL);
        dumpLemma(lem);
      }
      else if (allAsserted)
      {
        Trace("nl-div-ideal")
            << "...derived fact: " << inf.d_conclusion << std::endl;
        d_derived.emplace_back(inf.d_conclusion, lem);
        // the fact is used without the lemma being sent, unless a solver that
        // uses it sends a lemma
        dumpLemma(lem);
      }
    }
  }
#endif /* CVC5_USE_COCOA */
}

std::vector<DivIdealSolver::Inference> DivIdealSolver::computeInferences(
    const Node& den,
    const Node& denZero,
    const std::vector<DivTerm>& divs,
    const std::vector<Node>& eqs)
{
  std::vector<Inference> infs;
#ifdef CVC5_USE_COCOA
  NodeManager* nm = nodeManager();
  Trace("nl-div-ideal") << "DivIdealSolver: divisor " << den << " with "
                        << divs.size() << " divisions and " << eqs.size()
                        << " equalities" << std::endl;
  std::vector<Node> leaves;
  collectLeaves(den, denZero, leaves);
  for (const DivTerm& dt : divs)
  {
    collectLeaves(dt.d_num, denZero, leaves);
  }
  for (const Node& eq : eqs)
  {
    collectLeaves(eq[0], denZero, leaves);
    collectLeaves(eq[1], denZero, leaves);
  }
  try
  {
    // the encoder expands the same variables as collectLeaves
    PolyEncoder enc(nm, leaves, [this, &denZero](const Node& k) {
      return getExpansion(k, denZero);
    });
    // The generators of the ideal: the divisor comes first, followed by the
    // polynomials that are zero. We remember the equality each one is from.
    std::vector<CoCoA::RingElem> gens;
    std::vector<Node> genEqs;
    gens.push_back(enc.encode(den));
    genEqs.push_back(Node::null());
    if (CoCoA::IsZero(gens[0]) || CoCoA::IsConstant(gens[0]))
    {
      return infs;
    }
    for (const Node& eq : eqs)
    {
      CoCoA::RingElem p = enc.encode(eq[0]) - enc.encode(eq[1]);
      if (!CoCoA::IsZero(p))
      {
        gens.push_back(p);
        genEqs.push_back(eq);
      }
    }
    CofactorBasis basis(enc.getRing(), gens);
    ++d_stats.d_bases;
    if (!basis.compute(s_basisTimeLimit) || basis.isTrivial())
    {
      Trace("nl-div-ideal") << "...no basis" << std::endl;
      ++d_stats.d_noBasis;
      return infs;
    }
    // The reductions that we cannot use since a coefficient is not an integer,
    // for --nl-div-ideal-dump: what was rejected, and the polynomials.
    std::vector<std::string> rejected;
    bool dump = !options().arith.nlDivIdealDump.empty();
    auto reject = [&](const char* kind, const std::string& polys) {
      ++d_stats.d_rational;
      if (dump)
      {
        rejected.push_back(std::string(kind) + " " + polys);
      }
    };
    // reduce the numerators: nums[i] = nfs[i] + sum_j cofs[i][j] * gens[j]
    size_t ndivs = divs.size();
    std::vector<CoCoA::RingElem> nums;
    std::vector<CoCoA::RingElem> nfs(ndivs, CoCoA::zero(enc.getRing()));
    std::vector<std::vector<CoCoA::RingElem>> cofs(ndivs);
    std::vector<Node> rems;
    // the first division with a given normal form
    std::map<std::string, size_t> reps;
    for (size_t i = 0; i < ndivs; ++i)
    {
      const DivTerm& dt = divs[i];
      nums.push_back(enc.encode(dt.d_num));
      // The remainder is num - den * quot. If there is a variable for
      // (mod num den), then it is the same as the remainder since den is not
      // zero, and we state the conclusion with it.
      rems.push_back(dt.d_rem.isNull()
                         ? nm->mkNode(Kind::SUB,
                                      dt.d_num,
                                      nm->mkNode(Kind::MULT, den, dt.d_quot))
                         : dt.d_rem);
      if (!basis.reduce(nums[i], nfs[i], cofs[i]))
      {
        Assert(false) << "Failed to reduce " << dt.d_num;
        continue;
      }
      ++d_stats.d_reductions;
      Trace("nl-div-ideal") << "  " << dt.d_num << " is congruent to "
                            << enc.decode(nfs[i]) << std::endl;
      if (TraceIsOn("nl-div-ideal"))
      {
        // the certificate: numerator = normal form + sum_j cofactor_j * gen_j
        for (size_t j = 0, ngens = gens.size(); j < ngens; ++j)
        {
          if (CoCoA::IsZero(cofs[i][j]))
          {
            continue;
          }
          Node c = enc.decode(cofs[i][j]);
          Trace("nl-div-ideal") << "    cofactor ";
          if (c.isNull())
          {
            Trace("nl-div-ideal") << toString(cofs[i][j]);
          }
          else
          {
            Trace("nl-div-ideal") << c;
          }
          Trace("nl-div-ideal") << " of ";
          if (j == 0)
          {
            Trace("nl-div-ideal") << "the divisor " << den;
          }
          else
          {
            Trace("nl-div-ideal") << genEqs[j];
          }
          Trace("nl-div-ideal") << std::endl;
        }
      }
      size_t rep = reps.emplace(toString(nfs[i]), i).first->second;
      Inference inf;
      if (rep != i)
      {
        // The numerators differ by k * den, up to polynomials that are zero.
        // If k is integral, the remainders are the same.
        if (!hasIntegerCoefficients(cofs[i][0] - cofs[rep][0]))
        {
          reject("pair", dump ? toString(nums[i]) + " ; " + toString(nums[rep])
                              : "");
          continue;
        }
        for (size_t j = 1, ngens = gens.size(); j < ngens; ++j)
        {
          if (cofs[i][j] != cofs[rep][j])
          {
            inf.d_eqs.push_back(genEqs[j]);
          }
        }
        inf.d_conclusion = rewrite(rems[i].eqNode(rems[rep]));
      }
      else
      {
        // The numerator differs from its normal form t by k * den, up to
        // polynomials that are zero. If k is integral and t is in the range of
        // the remainder, then t is the remainder.
        if (nfs[i] == nums[i])
        {
          continue;
        }
        Node t = enc.decode(nfs[i]);
        if (t.isNull())
        {
          reject("normalform", dump ? toString(nums[i]) : "");
          continue;
        }
        if (!hasIntegerCoefficients(cofs[i][0]))
        {
          reject("cofactor",
                 dump ? toString(nums[i]) + " ; " + toString(nfs[i]) : "");
          continue;
        }
        t = rewrite(t);
        for (size_t j = 1, ngens = gens.size(); j < ngens; ++j)
        {
          if (!CoCoA::IsZero(cofs[i][j]))
          {
            inf.d_eqs.push_back(genEqs[j]);
          }
        }
        if (t != d_zero)
        {
          inf.d_rangeTerm = t;
        }
        inf.d_conclusion = rewrite(rems[i].eqNode(t));
      }
      if (inf.d_conclusion == d_true)
      {
        continue;
      }
      Trace("nl-div-ideal") << "  infer " << inf.d_conclusion << " from "
                            << inf.d_eqs << ", range term " << inf.d_rangeTerm
                            << std::endl;
      ++d_stats.d_inferences;
      infs.push_back(inf);
    }
    if (!rejected.empty())
    {
      // One record: the number of variables x[0], ..., the generators of the
      // ideal (the divisor comes first), and the rejected reductions:
      //   cofactor p ; t   p - t is in the ideal, but the cofactor of the
      //                    divisor that we got has a non-integer coefficient
      //   normalform p     the normal form of p has a non-integer coefficient
      //   pair p ; p'      p and p' have the same normal form, but the
      //                    difference of the cofactors of the divisor has a
      //                    non-integer coefficient
      // We append and close right away, so that nothing is lost if the solver
      // is interrupted.
      std::ofstream out(options().arith.nlDivIdealDump + ".rejected.txt",
                        std::ios::app);
      out << "problem " << leaves.size() << std::endl;
      for (const CoCoA::RingElem& g : gens)
      {
        out << "gen " << g << std::endl;
      }
      for (const std::string& r : rejected)
      {
        out << r << std::endl;
      }
      out << "end" << std::endl;
    }
  }
  catch (const CoCoA::ErrorInfo& e)
  {
    Trace("nl-div-ideal") << "...CoCoA says: " << CoCoA::message(e)
                          << std::endl;
    infs.clear();
  }
#endif /* CVC5_USE_COCOA */
  return infs;
}

void DivIdealSolver::getDerivedFacts(std::vector<Node>& assertions) const
{
  std::unordered_set<Node> has(assertions.begin(), assertions.end());
  for (const std::pair<Node, Node>& d : d_derived)
  {
    if (has.insert(d.first).second)
    {
      assertions.push_back(d.first);
    }
  }
}

void DivIdealSolver::sendDerivedLemmas()
{
  if (d_derivedSent)
  {
    return;
  }
  d_derivedSent = true;
  for (const std::pair<Node, Node>& d : d_derived)
  {
    d_im.addPendingLemma(d.second, InferenceId::ARITH_NL_DIV_IDEAL);
  }
}

}  // namespace nl
}  // namespace arith
}  // namespace theory
}  // namespace cvc5::internal
