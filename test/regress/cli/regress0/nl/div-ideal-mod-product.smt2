; REQUIRES: cocoa
; COMMAND-LINE: --nl-div-ideal
; EXPECT: unsat
; The remainder of a product is the remainder of the product of the remainders.
(set-logic QF_NIA)
(declare-const a Int)
(declare-const b Int)
(declare-const n Int)
(assert (> n 0))
(assert (not (= (mod (* (mod a n) (mod b n)) n) (mod (* a b) n))))
(check-sat)
