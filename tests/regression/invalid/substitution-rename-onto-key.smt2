(set-logic LIA)
(declare-fun y () Int)
(assert (forall ((x Int) (y_renamed Int)) (exists ((y Int)) (and (= x x) (not (= y 0))))))
(check-sat)
