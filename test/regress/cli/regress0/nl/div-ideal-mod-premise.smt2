; REQUIRES: cocoa
; COMMAND-LINE: --nl-div-ideal
; EXPECT: unsat
; Cancellation law for congruences, where the congruences are stated with mod.
; The variables that stand for the four applications of mod are expanded to
; s - n*q, since n is not zero.
(set-logic QF_NIA)
(declare-const a Int)
(declare-const n Int)
(declare-const x Int)
(declare-const y Int)
(declare-const u Int)
(declare-const v Int)
(assert (> n 0))
(assert (= (mod (* a x) n) (mod (* a y) n)))
(assert (= (+ (* a u) (* n v)) 1))
(assert (not (= (mod x n) (mod y n))))
(check-sat)
