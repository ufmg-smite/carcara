(set-logic QF_LIA)
(declare-const x Int)
(assert (not (= (let ((x (+ x 1))) x) 6)))
