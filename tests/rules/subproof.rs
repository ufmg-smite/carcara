#[test]
fn subproof() {
    test_cases! {
        definitions = "
            (declare-fun p () Bool)
            (declare-fun q () Bool)
            (declare-fun r () Bool)
            (declare-fun s () Bool)
        ",
        "Simple working examples" {
            "(anchor :step t1)
            (assume t1.h1 p)
            (step t1.t2 (cl q) :rule hole)
            (step t1 (cl (not p) q) :rule subproof :discharge (t1.h1))": true,

            "(anchor :step t1)
            (assume t1.h1 p)
            (assume t1.h2 q)
            (step t1.t3 (cl) :rule hole)
            (step t1.t4 (cl (= r s)) :rule hole)
            (step t1 (cl (not p) (not q) (= r s))
                :rule subproof :discharge (t1.h1 t1.h2))": true,
        }
        "Missing assumption" {
            "(anchor :step t1)
            (assume t1.h1 p)
            (step t1.t2 (cl (= r s)) :rule hole)
            (step t1 (cl (not p) (not q) (= r s)) :rule subproof :discharge (t1.h1))": false,
        }
        "Assumption terms don't match" {
            "(anchor :step t1)
            (assume t1.h1 p)
            (assume t1.h2 q)
            (step t1.t3 (cl (= r s)) :rule hole)
            (step t1 (cl (not q) (not p) (= r s))
                :rule subproof :discharge (t1.h1 t1.h2))": false,

            "(anchor :step t1)
            (assume t1.h1 (or p q))
            (assume t1.h2 (= p q))
            (step t1.t3 (cl (= r s)) :rule hole)
            (step t1 (cl (not (and p q)) (not (= q p)) (= r s))
                :rule subproof :discharge (t1.h1 t1.h2))": false,
        }
        "Conclusion terms don't match" {
            "(anchor :step t1)
            (assume t1.h1 p)
            (assume t1.h2 q)
            (step t1.t3 (cl (= r s)) :rule hole)
            (step t1 (cl (not p) (not q) (not (= r s)))
                :rule subproof :discharge (t1.h1 t1.h2))": false,
        }
        "Empty clause" {
            "(anchor :step t1)
            (assume t1.h1 p)
            (step t1.t2 (cl) :rule hole)
            (step t1 (cl (not p) false) :rule subproof :discharge (t1.h1))": true,
        }
    }
}

#[test]
fn bind() {
    test_cases! {
        definitions = "
            (declare-fun p () Bool)
            (declare-fun q () Bool)
            (declare-fun r () Bool)
            (declare-fun s () Bool)
            (declare-fun y () Real)
        ",
        "Simple working examples" {
            "(anchor :step t1 :args ((y Real) (:= (x Real) y)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (forall ((x Real)) p) (forall ((y Real)) q))) :rule bind)": true,

            "(anchor :step t1 :args ((y1 Real) (y2 Real) (:= (x1 Real) y1) (:= (x2 Real) y2)))
            (step t1.t1 (cl (= (= x1 x2) (= y1 y2))) :rule hole)
            (step t1 (cl (= (forall ((x1 Real) (x2 Real)) (= x1 x2))
                (forall ((y1 Real) (y2 Real)) (= y1 y2)))) :rule bind)": true,
        }
        "Examples with binding arguments" {
            "(anchor :step t1 :args ((y Real) (z Real) (:= (x Real) y)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (forall ((x Real) (z Real)) p)
                (forall ((y Real) (z Real)) q))) :rule bind)": true,
        }
        "Out-of-place variable argument in anchor" {
            "(anchor :step t1 :args ((y1 Real) (:= (x1 Real) y1) (y2 Real) (:= (x2 Real) y2)))
            (step t1.t1 (cl (= (= x1 x2) (= y1 y2))) :rule hole)
            (step t1 (cl (= (forall ((x1 Real) (x2 Real)) (= x1 x2))
                (forall ((y1 Real) (y2 Real)) (= y1 y2)))) :rule bind)": false,
        }
        "Binding `lambda` and `choice` terms" {
            "(anchor :step t1 :args ((y Real) (:= (x Real) y)))
            (step t1.t1 (cl (= x y)) :rule hole)
            (step t1 (cl (= (lambda ((x Real)) x) (lambda ((y Real)) y))) :rule bind)": true,

            "(anchor :step t1 :args ((y Int) (:= (x Int) y)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (choice ((x Int)) p) (choice ((y Int)) q))) :rule bind)": true,
        }
        "y_i appears in phi as a free variable" {
            "(anchor :step t1 :args ((y Real) (:= (x Real) y)))
            (step t1.t1 (cl (= (= y x) (= y y))) :rule hole)
            (step t1 (cl (= (forall ((x Real)) (= y x))
                (forall ((y Real)) (= y y)))) :rule bind)": false,

            "(anchor :step t1 :args ((y Real) (z Real) (:= (x Real) y)))
            (step t1.t1 (cl (= (= y x) (= y y))) :rule hole)
            (step t1 (cl (= (forall ((z Real) (x Real)) (= y z))
                (forall ((z Real) (y Real)) (= y z)))) :rule bind)": false,
        }
        "Terms in conclusion clause don't match terms in previous command" {
            "(anchor :step t1 :args ((y Real) (:= (x Real) y)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1.t2 (cl (= r s)) :rule hole) ; This step shouldn't be here!
            (step t1 (cl (= (forall ((x Real)) p) (forall ((y Real)) q))) :rule bind)": false,

            "(anchor :step t1 :args ((y Real) (:= (x Real) y)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (forall ((x Real)) q) (forall ((y Real)) p))) :rule bind)": false,
        }
        "Context substitutions don't match quantifier bindings" {
            "(anchor :step t1 :args ((y Real) (:= (x Real) y)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (forall ((y Real)) p) (forall ((x Real)) q))) :rule bind)": false,

            "(anchor :step t1 :args ((y1 Real) (y2 Real) (:= (x1 Real) y1) (:= (x2 Real) y2)))
            (step t1.t1 (cl (= (= x1 x2) (= y1 y2))) :rule hole)
            (step t1 (cl (= (forall ((x2 Real)) (= x1 x2))
                (forall ((y1 Real) (y2 Real)) (= y1 y2)))) :rule bind)": false,

            // Right-hand binding is not in the context
            "(anchor :step t1 :args ((y Real) (:= (x Real) y)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (forall ((x Real)) p) (forall ((w Real)) q))) :rule bind)": false,
        }
        "Context may fix left-hand bindings, and assign a binding to itself" {
            "(anchor :step t1 :args ((x Real) (y Real) (z Real) (:= (x Real) y) (:= (z Real) z)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (forall ((x Real) (z Real)) p) (forall ((y Real) (z Real)) q)))
                :rule bind)": true,
        }
        "Context must map each binding to the corresponding one" {
            "(anchor :step t1 :args ((x Real) (:= (x Real) 0.0)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (forall ((x Real)) p) (forall ((x Real)) q))) :rule bind)": false,

            // Assignments are composed in order, so this maps both `x1` and `x2` to `x2`
            "(anchor :step t1 :args ((x2 Real) (x1 Real) (:= (x1 Real) x2) (:= (x2 Real) x1)))
            (step t1.t1 (cl (= (= x1 x2) (= x2 x2))) :rule hole)
            (step t1 (cl (= (forall ((x1 Real) (x2 Real)) (= x1 x2))
                (forall ((x2 Real) (x1 Real)) (= x2 x2)))) :rule bind)": false,
        }
        "Right-hand bindings must be fixed" {
            "(anchor :step t1 :args ((:= (y Real) y)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (forall ((y Real)) p) (forall ((y Real)) q))) :rule bind)": false,
        }
        "Right-hand side can't mention assigned variables" {
            "(anchor :step t1 :args ((y Real) (:= (x Real) y)))
            (step t1.t1 (cl (= (= x x) (= x y))) :rule hole)
            (step t1 (cl (= (forall ((x Real)) (= x x)) (forall ((y Real)) (= x y)))) :rule bind)": false,

            // Assigned variables can appear if they are bound by the right-hand quantifier
            "(anchor :step t1 :args ((y Real) (z Real) (:= (x Real) y) (:= (y Real) z)))
            (step t1.t1 (cl (= (= x y) (= y z))) :rule hole)
            (step t1 (cl (= (forall ((x Real) (y Real)) (= x y)) (forall ((y Real) (z Real)) (= y z))))
                :rule bind)": true,
        }
        "Right-hand bindings can't capture variables introduced by the outer context" {
            "(anchor :step t1 :args ((:= (z Real) y)))
            (anchor :step t1.t1 :args ((w Real) (:= (x Real) w)))
            (step t1.t1.t1 (cl (= (= x z) (= w y))) :rule hole)
            (step t1.t1 (cl (= (forall ((x Real)) (= x z)) (forall ((w Real)) (= w y)))) :rule bind)
            (step t1 (cl (= (let ((z y)) (forall ((x Real)) (= x z))) (forall ((w Real)) (= w y))))
                :rule let)": true,

            "(anchor :step t1 :args ((:= (z Real) y)))
            (anchor :step t1.t1 :args ((y Real) (:= (x Real) y)))
            (step t1.t1.t1 (cl (= (= x z) (= y y))) :rule hole)
            (step t1.t1 (cl (= (forall ((x Real)) (= x z)) (forall ((y Real)) (= y y)))) :rule bind)
            (step t1 (cl (= (let ((z y)) (forall ((x Real)) (= x z))) (forall ((y Real)) (= y y))))
                :rule let)": false,

            "(anchor :step t1 :args ((:= (z Real) y)))
            (anchor :step t1.t1 :args ((y Real)))
            (step t1.t1.t1 (cl (= (= y z) (= y y))) :rule hole)
            (step t1.t1 (cl (= (forall ((y Real)) (= y z)) (forall ((y Real)) (= y y)))) :rule bind)
            (step t1 (cl (= (let ((z y)) (forall ((y Real)) (= y z))) (forall ((y Real)) (= y y))))
                :rule let)": false,
        }
    }
}

#[test]
fn r#let() {
    test_cases! {
        definitions = "
            (declare-fun p () Bool)
            (declare-fun q () Bool)
            (declare-fun i () Int)
            (declare-fun j () Int)
            (declare-fun k () Int)
            (declare-fun x () Int)
            (declare-fun y () Int)
            (declare-fun z () Int)
        ",
        "Simple working examples" {
            "(step t1 (cl (= i x)) :rule hole)
            (anchor :step t2 :args ((x Int) (:= (a Int) x)))
            (step t2.t1 (cl (= p q)) :rule hole)
            (step t2 (cl (= (let ((a i)) p) q)) :rule let :premises (t1))": true,

            "(step t1 (cl (= i x)) :rule hole)
            (step t2 (cl (= k z)) :rule hole)
            (anchor :step t3 :args ((x Int) (y Int) (z Int) (:= (a Int) x) (:= (b Int) y) (:= (c Int) z)))
            (step t3.t1 (cl (= p q)) :rule hole)
            (step t3 (cl (= (let ((a i) (b y) (c k)) p) q)) :rule let :premises (t1 t2))": true,
        }
        "Premise equalities may be flipped" {
            "(step t1 (cl (= x i)) :rule hole)
            (anchor :step t2 :args ((x Int) (:= (a Int) x)))
            (step t2.t1 (cl (= p q)) :rule hole)
            (step t2 (cl (= (let ((a i)) p) q)) :rule let :premises (t1))": true,
        }
        "Wrong number of premises" {
            "(step t1 (cl (= i x)) :rule hole)
            (anchor :step t2 :args ((x Int) (y Int) (z Int) (:= (a Int) x) (:= (b Int) y) (:= (c Int) z)))
            (step t2.t1 (cl (= p q)) :rule hole)
            (step t2 (cl (= (let ((a i) (b y) (c k)) p) q)) :rule let :premises (t1))": false,

            "(step t1 (cl (= i x)) :rule hole)
            (step t2 (cl (= y y)) :rule hole)
            (step t3 (cl (= k z)) :rule hole)
            (anchor :step t4 :args ((x Int) (y Int) (z Int) (:= (a Int) x) (:= (b Int) y) (:= (c Int) z)))
            (step t4.t1 (cl (= p q)) :rule hole)
            (step t4 (cl (= (let ((a i) (b y) (c k)) p) q)) :rule let :premises (t1 t2))": false,
        }
        "Number of bindings is `let` term doesn't match number of substitutions in context" {
            "(step t1 (cl (= i x)) :rule hole)
            (step t2 (cl (= j y)) :rule hole)
            (anchor :step t3 :args ((x Int) (y Int) (z Int) (:= (a Int) x) (:= (b Int) y) (:= (c Int) z)))
            (step t3.t1 (cl (= p q)) :rule hole)
            (step t3 (cl (= (let ((a i) (b j)) p) q)) :rule let :premises (t1 t2))": false,
        }
        "u and u' don't match equality in previous command" {
            "(step t1 (cl (= i x)) :rule hole)
            (anchor :step t2 :args ((x Int) (:= (a Int) x)))
            (step t2.t1 (cl (= p (= i j))) :rule hole)
            (step t2 (cl (= (let ((a i)) p) q)) :rule let :premises (t1))": false,
        }
        "u' can't mention assigned variables" {
            "(anchor :step t1 :args ((:= (x Int) 5)))
            (step t1.t1 (cl (= (+ x 1) 6)) :rule hole)
            (step t1 (cl (= (let ((x 5)) (+ x 1)) 6)) :rule let)": true,

            "(anchor :step t1 :args ((:= (x Int) 5)))
            (step t1.t1 (cl (= x x)) :rule hole)
            (step t1 (cl (= (let ((x 5)) x) x)) :rule let)": false,
        }
        "Values can't mention variables assigned earlier in the anchor" {
            "(anchor :step t1 :args ((:= (x Int) y) (:= (y Int) 0)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (let ((x y) (y 0)) p) q)) :rule let)": true,

            "(anchor :step t1 :args ((:= (x Int) x) (:= (y Int) x)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (let ((x x) (y x)) p) q)) :rule let)": true,

            "(anchor :step t1 :args ((:= (x Int) y) (:= (y Int) x)))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (let ((x y) (y x)) p) q)) :rule let)": false,

            "(anchor :step t1 :args ((:= (x Int) 5) (:= (x Int) (+ x 1))))
            (step t1.t1 (cl (= p q)) :rule hole)
            (step t1 (cl (= (let ((x (+ x 1))) p) q)) :rule let)": false,
        }
        "Values justified by a premise must be unchanged by the outer context" {
            "(anchor :step t1 :args ((:= (x Int) y)))
            (step t1.t1 (cl (= i y)) :rule hole)
            (anchor :step t1.t2 :args ((:= (a Int) y)))
            (step t1.t2.t1 (cl (= p q)) :rule hole)
            (step t1.t2 (cl (= (let ((a i)) p) q)) :rule let :premises (t1.t1))
            (step t1 (cl (= (let ((x y)) (let ((a i)) p)) q)) :rule let)": true,

            "(anchor :step t1 :args ((:= (x Int) y)))
            (step t1.t1 (cl (= i x)) :rule hole)
            (anchor :step t1.t2 :args ((:= (a Int) x)))
            (step t1.t2.t1 (cl (= p q)) :rule hole)
            (step t1.t2 (cl (= (let ((a i)) p) q)) :rule let :premises (t1.t1))
            (step t1 (cl (= (let ((x y)) (let ((a i)) p)) q)) :rule let)": false,
        }
        "The outer context may rename bound variables in values justified by a premise" {
            "(anchor :step t1 :args ((:= (z Int) x)))
            (step t1.t1 (cl (=
                (exists ((x Int)) (= x i))
                (exists ((x Int)) (and (= x i) true))
            )) :rule hole)
            (anchor :step t1.t2 :args ((:= (a Bool) (exists ((x Int)) (and (= x i) true)))))
            (step t1.t2.t1 (cl (= a p)) :rule hole)
            (step t1.t2 (cl (= (let ((a (exists ((x Int)) (= x i)))) a) p))
                :rule let :premises (t1.t1))
            (step t1 (cl (= (let ((z x)) (let ((a (exists ((x Int)) (= x i)))) a)) p))
                :rule let)": true,
        }
    }
}

#[test]
fn bind_let() {
    test_cases! {
        definitions = "
            (declare-fun x () Int)
            (declare-fun y () Int)
        ",
        "Simple working examples" {
            "(anchor :step t1 :args ((a Int)))
            (step t1.t1 (cl (= x y)) :rule hole)
            (step t1 (cl (= (let ((a 0)) x) (let ((a 0)) y))) :rule bind_let)": true,

            "(anchor :step t1 :args ((a Int) (:= (a Int) a)))
            (step t1.t1 (cl (= x y)) :rule hole)
            (step t1 (cl (= (let ((a 0)) x) (let ((a 0)) y))) :rule bind_let)": true,
        }
        "Premise is of the wrong form" {
            "(anchor :step t1 :args ((a Int)))
            (step t1.t1 (cl (< (+ x y) 0)) :rule hole)
            (step t1 (cl (= (let ((a 0)) x) (let ((a 0)) y))) :rule bind_let)": false,
        }
        "Premise doesn't justify inner terms' equality" {
            "(anchor :step t1 :args ((a Int)))
            (step t1.t1 (cl (= x y)) :rule hole)
            (step t1 (cl (= (let ((a 0)) a) (let ((a 0)) 0))) :rule bind_let)": false,

            "(anchor :step t1 :args ((a Int)))
            (step t1.t1 (cl (= x y)) :rule hole)
            (step t1 (cl (= (let ((a 0)) y) (let ((a 0)) x))) :rule bind_let)": false,
        }
        "Bindings can't be renamed" {
            "(anchor :step t1 :args ((a Int) (b Int)))
            (step t1.t1 (cl (= x y)) :rule hole)
            (step t1 (cl (= (let ((a 0)) x) (let ((b 0)) y))) :rule bind_let)": false,
        }
        "Polyequality in variable values" {
            "(step t1 (cl (= (= 0 1) (= 1 0))) :rule hole)
            (anchor :step t2 :args ((a Bool)))
            (step t2.t1 (cl (= x y)) :rule hole)
            (step t2 (cl (= (let ((a (= 0 1))) x) (let ((a (= 1 0))) y)))
                :rule bind_let :premises (t1))": true,
        }
        "Bindings must be fixed in the anchor" {
            "(anchor :step t1)
            (step t1.t1 (cl (= x y)) :rule hole)
            (step t1 (cl (= (let ((a 0)) x) (let ((a 0)) y))) :rule bind_let)": false,

            "(anchor :step t1 :args ((:= (x Int) x)))
            (step t1.t1 (cl (= y y)) :rule hole)
            (step t1 (cl (= (let ((x 0)) y) (let ((x 0)) y))) :rule bind_let)": false,
        }
        "Anchor can't fix or assign other variables" {
            "(anchor :step t1 :args ((a Int) (x Int)))
            (step t1.t1 (cl (= x y)) :rule hole)
            (step t1 (cl (= (let ((a 0)) x) (let ((a 0)) y))) :rule bind_let)": false,

            "(anchor :step t1 :args ((a Int) (:= (x Int) y)))
            (step t1.t1 (cl (= x y)) :rule hole)
            (step t1 (cl (= (let ((a 0)) x) (let ((a 0)) y))) :rule bind_let)": false,

            "(anchor :step t1 :args ((a Int) (:= (a Int) 0)))
            (step t1.t1 (cl (= x y)) :rule hole)
            (step t1 (cl (= (let ((a 0)) x) (let ((a 0)) y))) :rule bind_let)": false,
        }
        "Fixed variables can't capture variables from the outer context" {
            "(anchor :step t1 :args ((:= (z Int) y)))
            (anchor :step t1.t1 :args ((a Int)))
            (step t1.t1.t1 (cl (= z y)) :rule hole)
            (step t1.t1 (cl (= (let ((a 0)) z) (let ((a 0)) y))) :rule bind_let)
            (step t1 (cl (= (let ((z y)) (let ((a 0)) z)) (let ((a 0)) y))) :rule let)": true,

            "(anchor :step t1 :args ((:= (z Int) y)))
            (anchor :step t1.t1 :args ((y Int)))
            (step t1.t1.t1 (cl (= z y)) :rule hole)
            (step t1.t1 (cl (= (let ((y 0)) z) (let ((y 0)) y))) :rule bind_let)
            (step t1 (cl (= (let ((z y)) (let ((y 0)) z)) (let ((y 0)) y))) :rule let)": false,
        }
    }
}

#[test]
fn onepoint() {
    test_cases! {
        definitions = "
            (declare-const p Bool)
            (declare-const t Int)
            (declare-const u Int)
            (declare-const v Int)
            (declare-fun P (Int) Bool)
            (declare-fun Q (Int) Bool)
        ",
        "Simple working examples" {
            "(anchor :step t1 :args ((:= (x Int) t)))
            (step t1.t1 (cl (= (=> (= x t) p) (=> (= t t) p))) :rule hole)
            (step t1 (cl (= (forall ((x Int)) (=> (= x t) p)) (=> (= t t) p)))
                :rule onepoint)": true,

            "(anchor :step t1 :args ((:= (x Int) t)))
            (step t1.t1 (cl (= (or (not (= x t)) p) (or (not (= t t)) p))) :rule hole)
            (step t1 (cl (= (forall ((x Int)) (or (not (= x t)) p)) (or (not (= t t)) p)))
                :rule onepoint)": true,

            "(anchor :step t1 :args ((:= (x Int) t)))
            (step t1.t1 (cl (= (and (= x t) p) (and (= t t) p))) :rule hole)
            (step t1 (cl (= (exists ((x Int)) (and (= x t) p)) (and (= t t) p)))
                :rule onepoint)": true,
        }
        "Multiple quantifier bindings" {
            "(anchor :step t1 :args ((x Int) (y Int) (:= (z Int) t)))
            (step t1.t1 (cl (= (=> (= z t) (= (+ x y) (+ z t)))
                               (=> (= t t) (= (+ x y) (+ t t))))) :rule hole)
            (step t1 (cl (=
                (forall ((x Int) (y Int) (z Int)) (=> (= z t) (= (+ x y) (+ z t))))
                (forall ((x Int) (y Int))         (=> (= t t) (= (+ x y) (+ t t))))
            )) :rule onepoint)": true,

            "(anchor :step t1 :args ((x Int) (y Int) (:= (z Int) t)))
            (step t1.t1 (cl (= (and (= z t) (= (+ x y) (+ z t)))
                               (and (= t t) (= (+ x y) (+ t t))))) :rule hole)
            (step t1 (cl (=
                (exists ((x Int) (y Int) (z Int)) (and (= z t) (= (+ x y) (+ z t))))
                (exists ((x Int) (y Int))         (and (= t t) (= (+ x y) (+ t t))))
            )) :rule onepoint)": true,
        }
        "Multiple quantifier bindings eliminated" {
            "(anchor :step t1 :args ((:= (x Int) t) (:= (y Int) u) (:= (z Int) v)))
            (step t1.t1 (cl (= (=> (= x t) (=> (= y u) (=> (= z v) p)))
                               (=> (= t t) (=> (= u u) (=> (= v v) p))))) :rule hole)
            (step t1 (cl (=
                (forall ((x Int) (y Int) (z Int)) (=> (= x t) (=> (= y u) (=> (= z v) p))))
                (=> (= t t) (=> (= u u) (=> (= v v) p)))
            )) :rule onepoint)": true,

            "(anchor :step t1 :args ((:= (x Int) t) (:= (y Int) u) (:= (z Int) v)))
            (step t1.t1 (cl (= (or (not (= x t)) (or (not (= y u)) (or (not (= z v)) p)))
                               (or (not (= t t)) (or (not (= u u)) (or (not (= v v)) p)))
            )) :rule hole)
            (step t1 (cl (=
                (forall ((x Int) (y Int) (z Int))
                    (or (not (= x t)) (or (not (= y u)) (or (not (= z v)) p))))
                (or (not (= t t)) (or (not (= u u)) (or (not (= v v)) p)))
            )) :rule onepoint)": true,

            "(anchor :step t1 :args ((:= (x Int) t) (:= (y Int) u) (:= (z Int) v)))
            (step t1.t1 (cl (= (=> (and (= x t) (and (= y u) (= z v))) p)
                               (=> (and (= t t) (and (= u u) (= v v))) p))) :rule hole)
            (step t1 (cl (=
                (forall ((x Int) (y Int) (z Int)) (=> (and (= x t) (and (= y u) (= z v))) p))
                (=> (and (= t t) (and (= u u) (= v v))) p)
            )) :rule onepoint)": true,

            "(anchor :step t1 :args ((:= (x Int) t) (:= (y Int) u) (:= (z Int) v)))
            (step t1.t1 (cl (= (and (= x t) (and (= y u) (and (= z v) p)))
                               (and (= t t) (and (= u u) (and (= v v) p))))) :rule hole)
            (step t1 (cl (=
                (exists ((x Int) (y Int) (z Int)) (and (= x t) (and (= y u) (and (= z v) p))))
                (and (= t t) (and (= u u) (and (= v v) p)))
            )) :rule onepoint)": true,
        }
        "Multiple occurrences with different polarity" {
            // This test reproduces a bug that existed where the cache didn't take into account
            // the polarity of a seen term.
            "(anchor :step t3 :args ((:= (?x Int) 0)))
            (step t3.t8 (cl (=
                (=> (not (= 0 ?x)) (=> (= 2 2) (=> (= 0 ?x) (= 1 2))))
                (=> (not (= 0 0)) (=> (= 2 2) (=> (= 0 0) (= 1 2))))
            )) :rule hole)
            (step t3 (cl (=
                (forall ((?x Int)) (=> (not (= 0 ?x)) (=> (= 2 2) (=> (= 0 ?x) (= 1 2)))))
                (=> (not (= 0 0)) (=> (= 2 2) (=> (= 0 0) (= 1 2))))
            )) :rule onepoint)": true,
        }
        "Variable shadowing" {
            "(anchor :step t1 :args ((:= (x Int) t)))
            (step t1.t1 (cl (= (or (not (= x t)) (forall ((x Int)) (Q x)))
                               (or (not (= t t)) (forall ((x Int)) (Q x))))) :rule hole)
            (step t1 (cl (=
                (forall ((x Int)) (or (not (= x t)) (forall ((x Int)) (Q x))))
                (or (not (= t t)) (forall ((x Int)) (Q x)))
            )) :rule onepoint)": true,

            // The only equality `(= x t)` is on the inner `x`, so it is not a point for the outer
            // `x`
            "(anchor :step t1 :args ((:= (x Int) t)))
            (step t1.t1 (cl (=
                (or (P x) (forall ((x Int)) (or (not (= x t)) (Q x))))
                (or (P t) (forall ((x Int)) (or (not (= x t)) (Q x))))
            )) :rule hole)
            (step t1 (cl (=
                (forall ((x Int)) (or (P x) (forall ((x Int)) (or (not (= x t)) (Q x)))))
                (or (P t) (forall ((x Int)) (or (not (= x t)) (Q x))))
            )) :rule onepoint)": false,

            // Regression: cache invalidation issue
            "(anchor :step t1 :args ((:= (x Int) t)))
            (step t1.t1 (cl (=
                (or (forall ((x Int)) (or (not (= x t)) (Q x))) (not (= x t)) (P x))
                (or (forall ((x Int)) (or (not (= x t)) (Q x))) (not (= t t)) (P t))
            )) :rule hole)
            (step t1 (cl (=
                (forall ((x Int)) (or (forall ((x Int)) (or (not (= x t)) (Q x))) (not (= x t)) (P x)))
                (or (forall ((x Int)) (or (not (= x t)) (Q x))) (not (= t t)) (P t))
            )) :rule onepoint)": true,

            // The `u` in `(= x u)` is bound by the inner quantifier, so it is not a point for `x`
            // with the free constant `u`
            "(anchor :step t1 :args ((:= (x Int) u)))
            (step t1.t1 (cl (=
                (or (P x) (forall ((u Int)) (or (not (= x u)) (Q u))))
                (or (P u) (forall ((z Int)) (or (not (= u z)) (Q z))))
            )) :rule hole)
            (step t1 (cl (=
                (forall ((x Int)) (or (P x) (forall ((u Int)) (or (not (= x u)) (Q u)))))
                (or (P u) (forall ((z Int)) (or (not (= u z)) (Q z))))
            )) :rule onepoint)": false,
        }
        "Right-hand side can't mention eliminated variables" {
            "(anchor :step t1 :args ((:= (x Int) t)))
            (step t1.t1 (cl (= (=> (= x t) (P x)) (=> (= t t) (P x)))) :rule hole)
            (step t1 (cl (= (forall ((x Int)) (=> (= x t) (P x))) (=> (= t t) (P x))))
                :rule onepoint)": false,
        }
        "Points that depend on eliminated variables" {
            "(anchor :step t1 :args ((:= (x Int) t) (:= (y Int) (+ t 1))))
            (step t1.t1 (cl (= (=> (= x t) (=> (= y (+ x 1)) (P y)))
                               (=> (= t t) (=> (= (+ t 1) (+ t 1)) (P (+ t 1)))))) :rule hole)
            (step t1 (cl (=
                (forall ((x Int) (y Int)) (=> (= x t) (=> (= y (+ x 1)) (P y))))
                (=> (= t t) (=> (= (+ t 1) (+ t 1)) (P (+ t 1))))
            )) :rule onepoint)": true,

            "(anchor :step t1 :args ((:= (x Int) t)))
            (step t1.t1 (cl (= (=> (= x x) (P x)) (=> (= t t) (P t)))) :rule hole)
            (step t1 (cl (= (forall ((x Int)) (=> (= x x) (P x))) (=> (= t t) (P t))))
                :rule onepoint)": false,

            "(anchor :step t1 :args ((:= (x Int) t) (:= (y Int) t)))
            (step t1.t1 (cl (= (=> (and (= x y) (= y x)) (P x))
                               (=> (and (= t t) (= t t)) (P t)))) :rule hole)
            (step t1 (cl (=
                (forall ((x Int) (y Int)) (=> (and (= x y) (= y x)) (P x)))
                (=> (and (= t t) (= t t)) (P t))
            )) :rule onepoint)": false,
        }
        "Fixed variables can't capture variables from the outer context" {
            "(anchor :step t1 :args ((:= (w Int) u)))
            (anchor :step t1.t1 :args ((y Int) (:= (x Int) t)))
            (step t1.t1.t1 (cl (= (=> (= x t) (= y w)) (=> (= t t) (= y u)))) :rule hole)
            (step t1.t1 (cl (=
                (forall ((x Int) (y Int)) (=> (= x t) (= y w)))
                (forall ((y Int)) (=> (= t t) (= y u)))
            )) :rule onepoint)
            (step t1 (cl (=
                (let ((w u)) (forall ((x Int) (y Int)) (=> (= x t) (= y w))))
                (forall ((y Int)) (=> (= t t) (= y u)))
            )) :rule let)": true,

            "(anchor :step t1 :args ((:= (w Int) v)))
            (anchor :step t1.t1 :args ((v Int) (:= (x Int) t)))
            (step t1.t1.t1 (cl (= (=> (= x t) (= v w)) (=> (= t t) (= v v)))) :rule hole)
            (step t1.t1 (cl (=
                (forall ((x Int) (v Int)) (=> (= x t) (= v w)))
                (forall ((v Int)) (=> (= t t) (= v v)))
            )) :rule onepoint)
            (step t1 (cl (=
                (let ((w v)) (forall ((x Int) (v Int)) (=> (= x t) (= v w))))
                (forall ((v Int)) (=> (= t t) (= v v)))
            )) :rule let)": false,
        }
    }
}

#[test]
fn sko_ex() {
    test_cases! {
        definitions = "
            (declare-fun p (Int) Bool)
            (declare-fun q (Int) Bool)
            (declare-const a Int)
            (declare-const b Int)
        ",
        "Simple working examples" {
            "(anchor :step t1 :args ((:= (x Int) (choice ((x Int)) (p x)))))
            (step t1.t1 (cl (= (p x) (p (choice ((x Int)) (p x))))) :rule hole)
            (step t1 (cl (= (exists ((x Int)) (p x)) (p (choice ((x Int)) (p x)))))
                :rule sko_ex)": true,

            "(anchor :step t1 :args (
                (:= (x Int) (choice ((x Int)) (exists ((y Int)) (= x y))))
                (:= (y Int) (choice ((y Int)) (= (choice ((x Int)) (exists ((y Int)) (= x y))) y)))
            ))
            (step t1.t1 (cl (=
                (= x y)
                (= (choice ((x Int)) (exists ((y Int)) (= x y)))
                   (choice ((y Int)) (= (choice ((x Int)) (exists ((y Int)) (= x y))) y)))
            )) :rule hole)
            (step t1 (cl (=
                (exists ((x Int) (y Int)) (= x y))
                (= (choice ((x Int)) (exists ((y Int)) (= x y)))
                   (choice ((y Int)) (= (choice ((x Int)) (exists ((y Int)) (= x y))) y)))
            )) :rule sko_ex)": true,
        }
        "Right-hand side can't mention skolemized variables" {
            "(anchor :step t1 :args ((:= (x Int) (choice ((x Int)) (p x)))))
            (step t1.t1 (cl (= (p x) (p x))) :rule hole)
            (step t1 (cl (= (exists ((x Int)) (p x)) (p x))) :rule sko_ex)": false,
        }
        "Extra anchor arguments" {
            "(anchor :step t1 :args ((:= (x Int) (choice ((x Int)) (p x))) (:= (z Int) 5)))
            (step t1.t1 (cl (= (p x) (p (choice ((x Int)) (p x))))) :rule hole)
            (step t1 (cl (= (exists ((x Int)) (p x)) (p (choice ((x Int)) (p x)))))
                :rule sko_ex)": false,

            "(anchor :step t1 :args ((z Int) (:= (x Int) (choice ((x Int)) (p x)))))
            (step t1.t1 (cl (= (p x) (p (choice ((x Int)) (p x))))) :rule hole)
            (step t1 (cl (= (exists ((x Int)) (p x)) (p (choice ((x Int)) (p x)))))
                :rule sko_ex)": false,
        }
        "The outer context can't act on the quantified variables" {
            "(anchor :step t1 :args ((:= (x Int) 0)))
            (anchor :step t1.t1 :args ((:= (x Int) (choice ((x Int)) (p x)))))
            (step t1.t1.t1 (cl (= (p x) (p (choice ((x Int)) (p x))))) :rule hole)
            (step t1.t1 (cl (= (exists ((x Int)) (p x)) (p (choice ((x Int)) (p x)))))
                :rule sko_ex)
            (step t1 (cl (=
                (let ((x 0)) (exists ((x Int)) (p x)))
                (p (choice ((x Int)) (p x)))
            )) :rule let)": true,

            "(anchor :step t1 :args ((:= (x Int) 0)))
            (anchor :step t1.t1 :args ((:= (x Int) (choice ((x Int)) (p 0)))))
            (step t1.t1.t1 (cl (= (p x) (p (choice ((x Int)) (p 0))))) :rule hole)
            (step t1.t1 (cl (= (exists ((x Int)) (p x)) (p (choice ((x Int)) (p 0)))))
                :rule sko_ex)
            (step t1 (cl (=
                (let ((x 0)) (exists ((x Int)) (p x)))
                (p (choice ((x Int)) (p 0)))
            )) :rule let)": false,
        }
        "The outer context may rename the quantified variables" {
            "(anchor :step t1 :args ((:= (z Int) a)))
            (anchor :step t1.t1 :args ((:= (a Int) (choice ((a Int)) (p a)))))
            (step t1.t1.t1 (cl (= (p a) (p (choice ((a Int)) (p a))))) :rule hole)
            (step t1.t1 (cl (= (exists ((a Int)) (p a)) (p (choice ((a Int)) (p a)))))
                :rule sko_ex)
            (step t1 (cl (=
                (let ((z a)) (exists ((a Int)) (p a)))
                (p (choice ((a Int)) (p a)))
            )) :rule let)": true,
        }
        "Skolem terms must be unchanged by the outer context" {
            "(anchor :step t1 :args ((:= (z Int) b)))
            (anchor :step t1.t1 :args ((:= (x Int) (choice ((x Int)) (p (+ x b))))))
            (step t1.t1.t1 (cl (= (p (+ x z)) (q 0))) :rule hole)
            (step t1.t1 (cl (= (exists ((x Int)) (p (+ x z))) (q 0))) :rule sko_ex)
            (step t1 (cl (= (let ((z b)) (exists ((x Int)) (p (+ x z)))) (q 0))) :rule let)": true,

            "(anchor :step t1 :args ((:= (z Int) b) (:= (b Int) 0)))
            (anchor :step t1.t1 :args ((:= (x Int) (choice ((x Int)) (p (+ x b))))))
            (step t1.t1.t1 (cl (= (p (+ x z)) (q 0))) :rule hole)
            (step t1.t1 (cl (= (exists ((x Int)) (p (+ x z))) (q 0))) :rule sko_ex)
            (step t1 (cl (=
                (let ((z b) (b 0)) (exists ((x Int)) (p (+ x z))))
                (q 0)
            )) :rule let)": false,
        }
    }
}

#[test]
fn sko_forall() {
    test_cases! {
        definitions = "
            (declare-fun p (Int) Bool)
            (declare-fun q (Int) Bool)
        ",
        "Simple working examples" {
            "(anchor :step t1 :args ((:= (x Int) (choice ((x Int)) (not (p x))))))
            (step t1.t1 (cl (= (p x) (p (choice ((x Int)) (not (p x)))))) :rule hole)
            (step t1 (cl (= (forall ((x Int)) (p x)) (p (choice ((x Int)) (not (p x))))))
                :rule sko_forall)": true,

            "(anchor :step t1 :args (
                (:= (x Int) (choice ((x Int)) (not (forall ((y Int)) (= x y)))))
                (:= (y Int)
                    (choice ((y Int))
                        (not (= (choice ((x Int)) (not (forall ((y Int)) (= x y)))) y))))
            ))
            (step t1.t1 (cl (=
                (= x y)
                (= (choice ((x Int)) (not (forall ((y Int)) (= x y))))
                    (choice ((y Int))
                        (not (= (choice ((x Int)) (not (forall ((y Int)) (= x y)))) y))))
            )) :rule hole)
            (step t1 (cl (=
                (forall ((x Int) (y Int)) (= x y))
                (= (choice ((x Int)) (not (forall ((y Int)) (= x y))))
                    (choice ((y Int))
                        (not (= (choice ((x Int)) (not (forall ((y Int)) (= x y)))) y))))
            )) :rule sko_forall)": true,
        }
    }
}
