#[test]
fn eq_mp() {
    test_cases! {
        definitions = "
            (declare-fun p () Bool)
            (declare-fun q () Bool)
            (declare-fun r () Bool)
            (declare-fun a () Int)
            (declare-fun b () Int)
        ",
        "Simple working examples" {
            "(assume h1 p)
            (assume h2 (= p q))
            (step t3 (cl q) :rule eq_mp :premises (h1 h2))": true,

            "(assume h1 (not p))
            (assume h2 (= (not p) (or q r)))
            (step t3 (cl (or q r)) :rule eq_mp :premises (h1 h2))": true,

            "(assume h1 (< a b))
            (assume h2 (= (< a b) (not (>= a b))))
            (step t3 (cl (not (>= a b))) :rule eq_mp :premises (h1 h2))": true,

            "(assume h1 p)
            (assume h2 (= p p))
            (step t3 (cl p) :rule eq_mp :premises (h1 h2))": true,
        }
        "Premises in the wrong order" {
            "(assume h1 p)
            (assume h2 (= p q))
            (step t3 (cl q) :rule eq_mp :premises (h2 h1))": false,
        }
        "Equivalence is flipped" {
            "(assume h1 p)
            (assume h2 (= q p))
            (step t3 (cl q) :rule eq_mp :premises (h1 h2))": false,
        }
        "Failing examples" {
            "(assume h1 p)
            (assume h2 (= p q))
            (step t3 (cl r) :rule eq_mp :premises (h1 h2))": false,

            "(assume h1 p)
            (assume h2 (= p q))
            (step t3 (cl q r) :rule eq_mp :premises (h1 h2))": false,

            "(assume h1 p)
            (assume h2 (=> p q))
            (step t3 (cl q) :rule eq_mp :premises (h1 h2))": false,

            "(assume h1 (= p q))
            (step t3 (cl q) :rule eq_mp :premises (h1))": false,

            "(step t1 (cl p r) :rule hole)
            (assume h2 (= p q))
            (step t3 (cl q) :rule eq_mp :premises (t1 h2))": false,
        }
    }
}

#[test]
fn la_mult_sign() {
    test_cases! {
        definitions = "
            (declare-fun a () Real)
            (declare-fun b () Real)
            (declare-fun c () Real)
            (declare-fun d () Real)
        ",
        "Simple working examples" {
            "(step t1 (cl (=> (> a 0.0) (> a 0.0))) :rule la_mult_sign)": true,

            "(step t1 (cl (=>
                (and (> a 0.0) (< b 0.0) (> c 0.0))
                (< (* a b c) 0.0))
            ) :rule la_mult_sign)": true,
        }
        "Even powers" {
            "(step t1 (cl (=> (not (= a 0.0)) (> (* a a) 0.0))) :rule la_mult_sign)": true,
        }
        "Not using some variables" {
            "(step t1 (cl (=>
                (and (> a 0.0) (< b 0.0) (> c 0.0) (> d 0.0))
                (< (* a b b b) 0.0))
            ) :rule la_mult_sign)": true,
        }
        "Wrong relation" {
            "(step t1 (cl (=>
                (and (> a 0.0) (< b 0.0) (> c 0.0))
                (> (* a b c) 0.0))
            ) :rule la_mult_sign)": false,
        }
        "Could not calculate sign" {
            // this is technically sound, but still an error
            "(step t1 (cl (=>
                (and (> a 0.0) (not (= b 0.0)) (> c 0.0))
                (not (= (* a b c) 0.0)))
            ) :rule la_mult_sign)": false,
        }
        "Missing comparison for a monomial variable" {
            // Regression test: this used to hit a `todo!()` and panic instead of returning a
            // checker error
            "(step t1 (cl (=> (> a 0.0) (> (* a b) 0.0))) :rule la_mult_sign)": false,
            "(step t1 (cl (=> (> a 0.0) (> (* a b b) 0.0))) :rule la_mult_sign)": false,
        }
    }
}

#[test]
fn la_mult_abs_comparison() {
    test_cases! {
        definitions = "
            (declare-fun a () Int)
            (declare-fun b () Int)
            (declare-fun c () Int)
            (declare-fun d () Int)
        ",
        "Simple working examples" {
            "(step t1 (cl (= (abs a) (abs b))) :rule hole)
            (step t2 (cl (= (abs c) (abs d))) :rule hole)
            (step t3 (cl (= (abs (* a c)) (abs (* b d))))
                :rule la_mult_abs_comparison :premises (t1 t2))": true,

            "(step t1 (cl (> (abs a) (abs 1))) :rule hole)
            (step t2 (cl (> (abs b) (abs 1))) :rule hole)
            (step t3 (cl (and (= (abs c) (abs 1)) (not (= c 0)))) :rule hole)
            (step t4 (cl (and (= (abs d) (abs 1)) (not (= d 0)))) :rule hole)
            (step t5 (cl (> (abs (* a b c d)) (abs (* 1 1 1 1))))
                :rule la_mult_abs_comparison :premises (t1 t2 t3 t4))": true,
        }
        "Premise has the wrong form" {
            "(step t1 (cl (> (abs a) (abs b))) :rule hole)
            (step t2 (cl (= (abs c) (abs d))) :rule hole)
            (step t3 (cl (= (abs (* a c)) (abs (* b d))))
                :rule la_mult_abs_comparison :premises (t1 t2))": false,

            "(step t1 (cl (and (= (abs a) (abs 1)) (not (= a 0)))) :rule hole)
            (step t2 (cl (> (abs b) (abs 1))) :rule hole)
            (step t3 (cl (> (abs (* a b)) (abs (* 1 1))))
                :rule la_mult_abs_comparison :premises (t1 t2))": false,
        }
    }
}

#[test]
fn mod_simplify() {
    test_cases! {
        definitions = "",
        "Simple working examples" {
            "(step t1 (cl (= (mod 2 2) 0)) :rule mod_simplify)": true,
            "(step t1 (cl (= (mod 42 8) 2)) :rule mod_simplify)": true,
        }
        "Negative numbers" {
            "(step t1 (cl (= (mod (- 8) 3) 1)) :rule mod_simplify)": true,
            "(step t1 (cl (= (mod 8 (- 3)) 2)) :rule mod_simplify)": true,
            "(step t1 (cl (= (mod (- 8) (- 3)) 1)) :rule mod_simplify)": true,

            "(step t1 (cl (= (mod (- 8) 3) (- 2))) :rule mod_simplify)": false,
            "(step t1 (cl (= (mod 8 (- 3)) (- 1))) :rule mod_simplify)": false,
            "(step t1 (cl (= (mod (- 8) (- 3)) (- 2))) :rule mod_simplify)": false,
        }
        "Modulo by zero" {
            "(step t1 (cl (= (mod 3 0) 1)) :rule mod_simplify)": false,
        }
    }
}

#[test]
fn evaluate() {
    test_cases! {
        definitions = "
            (declare-const x Int)
            (declare-fun f (Int Int) Int)
            (declare-datatype Color ((red) (green)))
            (declare-const c Color)
        ",
        "Booleans" {
            "(step t1 (cl (=
                (=> (and true true) (or true false) (ite false false true))
                true
            )) :rule evaluate)": true,

            "(step t1 (cl (= (or (= 0 0 1) (distinct 1 2 3 1)) false)) :rule evaluate)": true,
        }
        "Arithmetic" {
            "(step t1 (cl (= (+ 1 2 (* 3 (- 1))) 0)) :rule evaluate)": true,
            // `mod` uses Euclidean division, so `(mod (- 7) (- 3))` is 2, not -1
            "(step t1 (cl (= (+ (div 3 (abs 2)) (mod (- 7) (- 3))) 3)) :rule evaluate)": true,
            "(step t1 (cl (= (+ (div 3 (abs 2)) (mod (- 7) (- 3))) 0)) :rule evaluate)": false,
            "(step t1 (cl (= (/ 1.0 (to_real 7)) 1/7)) :rule evaluate)": true,
        }
        "Bitvectors" {
            "(step t1 (cl (=
                (bvnot (bvudiv #b100 (@bbterm false true false)))
                #b101
            )) :rule evaluate)": true,

            "(step t1 (cl (=
                (bvashr ((_ rotate_left 3) #b0101100) #b0000001)
                #b1110001
            )) :rule evaluate)": true,

            // Regression
            "(step t1 (cl (= ((_ extract 0 0) (_ bv1 1)) #b1)) :rule evaluate)": true,
            "(step t1 (cl (= (bvslt #b1111 #b0001) true)) :rule evaluate)": true,
            "(step t1 (cl (= (bvslt #b1111 #b0001) false)) :rule evaluate)": false,
        }
        "Strings" {
            "(step t1 (cl (= (str.< \"a\" \"b\") true)) :rule evaluate)": true,
            "(step t1 (cl (= (str.< \"a\" \"b\") false)) :rule evaluate)": false,
        }
        "Partial evaluation" {
            "(step t1 (cl (= (+ x (+ 1 1)) (+ x 2))) :rule evaluate)": true,
            "(step t1 (cl (= (f x (+ 1 1)) (f x 2))) :rule evaluate)": false,
        }
        "Terms that are currently not evaluated" {
            "(step t1 (cl (= (let ((y (+ 1 1))) y) (let ((y (+ 1 1))) y))) :rule evaluate)": true,

            "(step t1 (cl (=
                (match c ((red true) (green false)))
                (match c ((red true) (green false)))
            )) :rule evaluate)": true,

            "(step t1 (cl (= (forall ((z Int)) true) (forall ((z Int)) true)))
                :rule evaluate)": true,
            "(step t1 (cl (= (choice ((z Int)) (= z 0)) (choice ((z Int)) (= z 0))))
                :rule evaluate)": true,

            "(step t1 (cl (= (f x (+ 1 1)) (f x (+ 1 1)))) :rule evaluate)": true,

            "(step t1 (cl (= ((as const (Array Int Int)) 0) ((as const (Array Int Int)) 0)))
                :rule evaluate)": true,
        }
        "Invalid examples" {
            "(step t1 (cl (= 2 (+ 1 1))) :rule evaluate)": false,
            "(step t1 (cl (= (forall ((x Int)) true) true)) :rule evaluate)": false,
        }
    }
}

#[test]
fn beta_equiv() {
    test_cases! {
        definitions = "(declare-fun y () Int)",
        "Simple working examples" {
            "(step t1 (cl (= ((lambda ((a Int) (b Int) (c Int)) (+ a b c)) 1 2 3) (+ 1 2 3)))
                :rule beta_equiv)": true,

            "(step t1 (cl (=
                ((lambda ((a Int) (b Int) (c Int)) (+ a b c)) 1)
                (lambda ((b Int) (c Int)) (+ 1 b c))
            )) :rule beta_equiv)": true,
        }
        "Not an application" {
            "(step t1 (cl (=
                (lambda ((a Int) (b Int) (c Int)) (+ a b c))
                (lambda ((a Int) (b Int) (c Int)) (+ a b c))
            )) :rule beta_equiv)": false,
        }
        "Alpha equivalence" {
            "(step t1 (cl (=
                ((lambda ((a Int) (b Int) (c Int)) (+ a b c)) 1)
                (lambda ((c Int) (b Int)) (+ 1 c b))
            )) :rule beta_equiv)": true,
        }
        "Wrong body" {
            "(step t1 (cl (=
                ((lambda ((a Int) (b Int) (c Int)) (+ a b c)) 1)
                (lambda ((b Int) (c Int)) (+ 1 c b))
            )) :rule beta_equiv)": false,
        }
        "Equalities are not reordered" {
            "(step t1 (cl (= ((lambda ((a Int)) (= a 1)) 2) (= 2 1))) :rule beta_equiv)": true,
            "(step t1 (cl (= ((lambda ((a Int)) (= a 1)) 2) (= 1 2))) :rule beta_equiv)": false,
        }
        "Argument captured by a remaining binding" {
            "(step t1 (cl (=
                ((lambda ((x Int) (y Int)) (+ x y)) y)
                (lambda ((y Int)) (+ y y))
            )) :rule beta_equiv)": false,

            "(step t1 (cl (=
                ((lambda ((x Int) (y Int)) (+ x y)) y)
                (lambda ((w Int)) (+ y w))
            )) :rule beta_equiv)": true,
        }
    }
}

#[test]
fn div_intro() {
    test_cases! {
        definitions = "
            (declare-const a Int)
        ",
        "Simple working examples" {
            "(step t1 (cl (and (<= (* 5 (div a 5)) a) (< a (* 5 (+ (div a 5) 1)))))
                :rule div_intro)": true,

            "(step t1 (cl (and
                (<= (* (- 5) (div a (- 5))) a)
                (< a (* (- 5) (+ (div a (- 5)) (- 1))))
            )) :rule div_intro)": true,
        }
        "Division by 0!" {
            "(step t1 (cl (and (<= (* 0 (div a 0)) a) (< a (* 0 (+ (div a 0) 1)))))
                :rule div_intro)": false,
        }
        "Different values of b" {
            "(step t1 (cl (and (<= (* 5 (div a 3)) a) (< a (* 5 (+ (div a 5) 1)))))
                :rule div_intro)": false,
        }
        "Wrong coefficient" {
            "(step t1 (cl (and (<= (* 5 (div a 5)) a) (< a (* 5 (+ (div a 5) 2)))))
                :rule div_intro)": false,

            "(step t1 (cl (and (<= (* 5 (div a 5)) a) (< a (* 5 (+ (div a 5) (- 1))))))
                :rule div_intro)": false,

            "(step t1 (cl (and
                (<= (* (- 5) (div a (- 5))) a)
                (< a (* (- 5) (+ (div a (- 5)) 1)))
            )) :rule div_intro)": false,
        }
    }
}

#[test]
fn log2_intro() {
    test_cases! {
        definitions = "
            (declare-const x Int)
            (declare-const y Int)
        ",
        "Simple working examples" {
            "(step t1 (cl (and
                (=> (< 0 x)
                    (and (<= (int.pow2 (int.log2 x)) x) (< x (int.pow2 (+ (int.log2 x) 1)))))
                (=> (not (< 0 x)) (= (int.log2 x) 0))
            )) :rule log2_intro)": true,
        }
        "Different values of x" {
            "(step t1 (cl (and
                (=> (< 0 x)
                    (and (<= (int.pow2 (int.log2 x)) y) (< x (int.pow2 (+ (int.log2 x) 1)))))
                (=> (not (< 0 x)) (= (int.log2 x) 0))
            )) :rule log2_intro)": false,
        }
    }
}

#[test]
fn to_int_intro() {
    test_cases! {
        definitions = "
            (declare-const x Real)
            (declare-const y Real)
        ",
        "Simple working examples" {
            "(step t1 (cl
                (and (<= 0 (- x (to_real (to_int x)))) (< (- x (to_real (to_int x))) 1))
            ) :rule to_int_intro)": true,
        }
        "Different values of x" {
            "(step t1 (cl
                (and (<= 0 (- x (to_real (to_int x)))) (< (- y (to_real (to_int x))) 1))
            ) :rule to_int_intro)": false,
        }
    }
}
