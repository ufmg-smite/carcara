(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (not (= (let ((x y) (y x)) (- x y)) 0)))
