; REQUIRES: cocoa
; COMMAND-LINE: --nl-div-ideal
; EXPECT: sat
; Satisfiable with k = 0, and thus m = 0, where (mod a m) is arbitrary. When
; working on the divisor n, the variable for (mod a m) must not be expanded to
; a - m*q, since nothing says that m is not zero.
(set-logic QF_NIA)
(declare-const a Int)
(declare-const n Int)
(declare-const m Int)
(declare-const k Int)
(declare-const z Int)
(assert (> n 1))
(assert (= m (* n k)))
(assert (= (mod a m) z))
(assert (not (= (mod (- a z) n) 0)))
(check-sat)
