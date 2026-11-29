; EXPECT: sat
; The pow2 solver refines with the value of (int.pow2 k) at the model value of
; k, which is above 300 here. This requires that int.pow2 is evaluated for
; such arguments.
(set-logic ALL)
(declare-const k Int)
(assert (> k 300))
(assert (> (int.pow2 k) (* k k k)))
(check-sat)
