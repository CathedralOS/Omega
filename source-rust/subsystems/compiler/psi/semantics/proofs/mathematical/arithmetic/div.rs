// Integer division, remainder, Euclidean wrap, and floor-division operations
// (`IntegerDivOps`) plus shared sign-discrimination and trichotomy helpers.
//
// `nat_rem` and `nat_div` are defined as structural rollover counters on the
// dividend `a` (increment `r`, reset to `0` and bump `q` whenever `S r == d`),
// avoiding subtraction or well-founded recursion in the kernel.
//
// `int_quot` and `int_rem` truncate toward zero so the remainder carries the
// dividend's sign and `int_quot a b * b + int_rem a b = a`. `int_wrap_range`
// and `int_floor_div` adjust negative remainders to Euclidean / floor semantics.
//
// Submodules:
//   - `laws.rs`: quotient/remainder identity, sign, bound, and multiple-of-divisor laws.
//   - `wrap_floor_laws.rs`: modular wrap-range and floor-division tight bound laws.

use super::*;

pub(super) fn emit_div_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    cmp: IntegerCompareOps,
) -> Option<IntegerDivOps> {
    // 1. nat_rem : Nat -> Nat -> Nat
    //    nat_rem 0 b = 0
    //    nat_rem (S a) b = CaseTwo (nat_eq_bool (S (nat_rem a b)) b) [0 => S (nat_rem a b), 1 => 0]
    let nat_rem = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let nn = b.arrow(n, n);
            b.arrow(n, nn)
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", n, |b| {
                b.lam("d", n, |b| {
                    let a = b.var("a");
                    let motive = b.lam("_", n, |_| n);
                    let z = b.c0(c.nat_zero);
                    let s = b.lam("_k", n, |b| {
                        b.lam("ih", n, |b| {
                            let d = b.var("d");
                            let ih = b.var("ih");
                            let sih = b.app1(c.nat_succ, ih);
                            let eq = b.app2(cmp.nat_eq_bool, sih, d);
                            let cm = b.lam("_", two, |_| n);
                            b.case_two(cm, sih, b.c0(c.nat_zero), eq)
                        })
                    });
                    b.apps(nrec, &[motive, z, s, a])
                })
            })
        },
    )?;

    // 2. nat_div : Nat -> Nat -> Nat
    //    nat_div 0 b = 0
    //    nat_div (S a) b = CaseTwo (nat_eq_bool (S (nat_rem a b)) b) [0 => nat_div a b, 1 => S (nat_div a b)]
    let nat_div = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let nn = b.arrow(n, n);
            b.arrow(n, nn)
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", n, |b| {
                b.lam("d", n, |b| {
                    let a = b.var("a");
                    let motive = b.lam("_", n, |_| n);
                    let z = b.c0(c.nat_zero);
                    let s = b.lam("k", n, |b| {
                        b.lam("ih", n, |b| {
                            let k = b.var("k");
                            let d = b.var("d");
                            let ih = b.var("ih");
                            let rk = b.app2(nat_rem, k, d);
                            let srk = b.app1(c.nat_succ, rk);
                            let eq = b.app2(cmp.nat_eq_bool, srk, d);
                            let cm = b.lam("_", two, |_| n);
                            b.case_two(cm, ih, b.app1(c.nat_succ, ih), eq)
                        })
                    });
                    b.apps(nrec, &[motive, z, s, a])
                })
            })
        },
    )?;

    // 3. int_abs_nat : Int -> Nat
    //    int_abs_nat (NonNeg k) = k
    //    int_abs_nat (NegSucc k) = S k
    let int_abs_nat = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            b.arrow(i, n)
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let motive = b.lam("_", i, |_| n);
            let nonneg = b.lam("k", n, |b| b.var("k"));
            let negsucc = b.lam("k", n, |b| b.app1(c.nat_succ, b.var("k")));
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[motive, nonneg, negsucc, x])
            })
        },
    )?;

    // 4. int_quot : Int -> Int -> Int (truncating toward zero)
    //    int_quot (NonNeg a) (NonNeg b) = NonNeg (nat_div a b)
    //    int_quot (NonNeg a) (NegSucc b) = int_neg (NonNeg (nat_div a (S b)))
    //    int_quot (NegSucc a) (NonNeg b) = int_neg (NonNeg (nat_div (S a) b))
    //    int_quot (NegSucc a) (NegSucc b) = NonNeg (nat_div (S a) (S b))
    let int_quot = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let ii = b.arrow(i, i);
            b.arrow(i, ii)
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("d", i, |b| {
                    let a = b.var("a");
                    let motive_a = b.lam("_", i, |_| i);
                    let a_nonneg = b.lam("na", n, |b| {
                        let d = b.var("d");
                        let motive_d = b.lam("_", i, |_| i);
                        let d_nonneg = b.lam("nd", n, |b| {
                            let q = b.app2(nat_div, b.var("na"), b.var("nd"));
                            b.app1(c.int_nonneg, q)
                        });
                        let d_negsucc = b.lam("nd", n, |b| {
                            let snd = b.app1(c.nat_succ, b.var("nd"));
                            let q = b.app2(nat_div, b.var("na"), snd);
                            let nq = b.app1(c.int_nonneg, q);
                            b.app1(c.int_neg, nq)
                        });
                        b.apps(irec, &[motive_d, d_nonneg, d_negsucc, d])
                    });
                    let a_negsucc = b.lam("na", n, |b| {
                        let d = b.var("d");
                        let motive_d = b.lam("_", i, |_| i);
                        let d_nonneg = b.lam("nd", n, |b| {
                            let sna = b.app1(c.nat_succ, b.var("na"));
                            let q = b.app2(nat_div, sna, b.var("nd"));
                            let nq = b.app1(c.int_nonneg, q);
                            b.app1(c.int_neg, nq)
                        });
                        let d_negsucc = b.lam("nd", n, |b| {
                            let sna = b.app1(c.nat_succ, b.var("na"));
                            let snd = b.app1(c.nat_succ, b.var("nd"));
                            let q = b.app2(nat_div, sna, snd);
                            b.app1(c.int_nonneg, q)
                        });
                        b.apps(irec, &[motive_d, d_nonneg, d_negsucc, d])
                    });
                    b.apps(irec, &[motive_a, a_nonneg, a_negsucc, a])
                })
            })
        },
    )?;

    // 5. int_rem : Int -> Int -> Int (truncating toward zero, sign follows dividend)
    //    int_rem (NonNeg a) b = NonNeg (nat_rem a (int_abs_nat b))
    //    int_rem (NegSucc a) b = int_neg (NonNeg (nat_rem (S a) (int_abs_nat b)))
    let int_rem = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let ii = b.arrow(i, i);
            b.arrow(i, ii)
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("d", i, |b| {
                    let a = b.var("a");
                    let motive = b.lam("_", i, |_| i);
                    let a_nonneg = b.lam("na", n, |b| {
                        let ad = b.app1(int_abs_nat, b.var("d"));
                        let r = b.app2(nat_rem, b.var("na"), ad);
                        b.app1(c.int_nonneg, r)
                    });
                    let a_negsucc = b.lam("na", n, |b| {
                        let sna = b.app1(c.nat_succ, b.var("na"));
                        let ad = b.app1(int_abs_nat, b.var("d"));
                        let r = b.app2(nat_rem, sna, ad);
                        let nr = b.app1(c.int_nonneg, r);
                        b.app1(c.int_neg, nr)
                    });
                    b.apps(irec, &[motive, a_nonneg, a_negsucc, a])
                })
            })
        },
    )?;

    // 6. int_euc_mod_adjust : Int -> Int -> Int
    //    int_euc_mod_adjust (NonNeg k) mv = NonNeg k
    //    int_euc_mod_adjust (NegSucc k) mv = int_add (NegSucc k) mv
    let int_euc_mod_adjust = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.arrow(i, b.arrow(i, i))
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("r", i, |b| {
                b.lam("mv", i, |b| {
                    let r = b.var("r");
                    let motive = b.lam("_", i, |_| i);
                    let nonneg = b.lam("k", n, |b| b.app1(c.int_nonneg, b.var("k")));
                    let negsucc = b.lam("k", n, |b| {
                        let nk = b.app1(c.int_negsucc, b.var("k"));
                        b.app2(c.int_add, nk, b.var("mv"))
                    });
                    b.apps(irec, &[motive, nonneg, negsucc, r])
                })
            })
        },
    )?;

    // 7. int_wrap_range : Int -> Int -> Int -> Int
    //    int_wrap_range lo mv x = int_add lo (int_euc_mod_adjust (int_rem (int_sub x lo) mv) mv)
    let int_wrap_range = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.arrow(i, b.arrow(i, b.arrow(i, i)))
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("lo", i, |b| {
                b.lam("mv", i, |b| {
                    b.lam("x", i, |b| {
                        let lo = b.var("lo");
                        let mv = b.var("mv");
                        let x = b.var("x");
                        let xm = b.app2(c.int_sub, x, lo);
                        let rem = b.app2(int_rem, xm, mv);
                        b.app2(c.int_add, lo, b.app2(int_euc_mod_adjust, rem, mv))
                    })
                })
            })
        },
    )?;

    // 8. int_floor_div : Int -> Int -> Int
    //    int_floor_div x d = case_two (int_is_nonneg (int_rem x d)) (int_sub (int_quot x d) int_one) (int_quot x d)
    let int_floor_div = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.arrow(i, b.arrow(i, i))
        },
        |b| {
            let i = b.c0(c.int);
            let two = b.two();
            b.lam("x", i, |b| {
                b.lam("d", i, |b| {
                    let x = b.var("x");
                    let d = b.var("d");
                    let q = b.app2(int_quot, x, d);
                    let r = b.app2(int_rem, x, d);
                    let one = b.c0(c.int_one);
                    let qm1 = b.app2(c.int_sub, q, one);
                    let scrut = b.app1(cmp.int_is_nonneg, r);
                    let motive = b.lam("_", two, |_| i);
                    b.case_two(motive, qm1, q, scrut)
                })
            })
        },
    )?;

    Some(IntegerDivOps {
        nat_rem,
        nat_div,
        int_abs_nat,
        int_quot,
        int_rem,
        int_euc_mod_adjust,
        int_wrap_range,
        int_floor_div,
    })
}

/// Build `Empty` from `eq : Id Int (NonNeg a) (NegSucc b)`.
fn nonneg_ne_negsucc(
    b: &Builder<'_>,
    c: IntegerCore,
    a: TermHandle,
    neg_b: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let i = b.c0(c.int);
    let n = b.c0(c.nat);
    let irec1 = b.c_level(c.int_rec, 1);
    let empty = b.empty();
    let box_empty = b.boxed(empty);
    let is_nonneg_prop = b.lam("z", i, |b| {
        let z = b.var("z");
        let m = b.lam("_", i, |b| b.type_n(0));
        let ok = b.lam("_", n, |b| b.two());
        let bad = b.lam("_", n, |_| box_empty);
        b.apps(irec1, &[m, ok, bad, z])
    });
    let na = b.app1(c.int_nonneg, a);
    let nb = b.app1(c.int_negsucc, neg_b);
    let boxed_absurd = b.transport(i, is_nonneg_prop, na, nb, eq, b.two_zero());
    let box_motive = b.lam("_bx", box_empty, |_| empty);
    let box_body = b.lam("_e", empty, |b| b.var("_e"));
    b.box_elim(box_motive, box_body, boxed_absurd)
}

/// Build `Empty` from `h : int_le int_zero (NegSucc k)`.
fn zero_le_negsucc_absurd(
    b: &Builder<'_>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    k: TermHandle,
    h: TermHandle,
) -> TermHandle {
    let i = b.c0(c.int);
    let z = b.c0(c.int_zero);
    let w = b.fst(h);
    let eq = b.snd(h);
    let nw = b.app1(c.int_nonneg, w);
    let add_zw = b.app2(c.int_add, z, nw);
    let nk = b.app1(c.int_negsucc, k);
    let e1 = b.sym(i, add_zw, nw, b.app1(o.int_add_zero_left, nw));
    let nw_eq_nk = b.trans(i, nw, add_zw, nk, e1, eq);
    nonneg_ne_negsucc(b, c, w, k, nw_eq_nk)
}

/// Build `int_le int_zero (NonNeg k)`.
fn zero_le_nonneg(
    b: &Builder<'_>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    k: TermHandle,
) -> TermHandle {
    let z = b.c0(c.int_zero);
    let nk = b.app1(c.int_nonneg, k);
    let eq = b.app1(o.int_add_zero_left, nk);
    b.ascribe(b.app2(c.int_le, z, nk), b.pair(k, eq))
}

/// Build `int_le (int_neg (NonNeg k)) int_zero`.
fn neg_nonneg_le_zero(
    b: &Builder<'_>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    k: TermHandle,
) -> TermHandle {
    let z = b.c0(c.int_zero);
    let nk = b.app1(c.int_nonneg, k);
    let neg_nk = b.app1(c.int_neg, nk);
    let eq = b.app1(o.int_add_neg_left, nk);
    b.ascribe(b.app2(c.int_le, neg_nk, z), b.pair(k, eq))
}

/// Build `int_le (int_neg y) (int_neg x)` from `h : int_le x y`.
fn int_neg_le_antitone(
    b: &Builder<'_>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    x: TermHandle,
    y: TermHandle,
    h: TermHandle,
) -> TermHandle {
    let z = b.c0(c.int_zero);
    let sub_y = b.app2(c.int_sub, z, y);
    let sub_x = b.app2(c.int_sub, z, x);
    let ny = b.app1(c.int_neg, y);
    let nx = b.app1(c.int_neg, x);
    let raw = b.apps(b.c0(o.int_sub_le_antitone), &[z, x, y, h]);
    let s1 = b.apps(
        b.c0(o.int_le_subst_left),
        &[sub_y, ny, sub_x, b.app1(o.int_add_zero_left, ny), raw],
    );
    b.apps(
        b.c0(o.int_le_subst_right),
        &[ny, sub_x, nx, b.app1(o.int_add_zero_left, nx), s1],
    )
}

/// Build `Id Int (int_mul (int_neg x) y) (int_neg (int_mul x y))`.
fn int_mul_neg_left(
    b: &Builder<'_>,
    c: IntegerCore,
    m: IntegerMulLaws,
    x: TermHandle,
    y: TermHandle,
) -> TermHandle {
    let i = b.c0(c.int);
    let nx = b.app1(c.int_neg, x);
    let lhs = b.app2(c.int_mul, nx, y);
    let s1 = b.app2(c.int_mul, y, nx);
    let s2 = b.app1(c.int_neg, b.app2(c.int_mul, y, x));
    let rhs = b.app1(c.int_neg, b.app2(c.int_mul, x, y));
    let e1 = b.app2(m.int_mul_comm, nx, y);
    let e2 = b.app2(m.int_mul_neg_right, y, x);
    let e3 = b.cong(
        i,
        i,
        b.c0(c.int_neg),
        b.app2(c.int_mul, y, x),
        b.app2(c.int_mul, x, y),
        b.app2(m.int_mul_comm, y, x),
    );
    b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
}

/// Build `Id Int (int_add (int_mul (NonNeg (nat_div na nb)) (NonNeg nb)) (NonNeg (nat_rem na nb))) (NonNeg na)`.
fn nonneg_div_rem_int(
    b: &Builder<'_>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    d: IntegerDivOps,
    nat_div_rem_spec: u32,
    na: TermHandle,
    nb: TermHandle,
) -> TermHandle {
    let i = b.c0(c.int);
    let n = b.c0(c.nat);
    let q = b.app2(d.nat_div, na, nb);
    let r = b.app2(d.nat_rem, na, nb);
    let nq = b.app1(c.int_nonneg, q);
    let nnb = b.app1(c.int_nonneg, nb);
    let nr = b.app1(c.int_nonneg, r);
    let mul_i = b.app2(c.int_mul, nq, nnb);
    let mul_n = b.app2(c.nat_mul, q, nb);
    let nmul = b.app1(c.int_nonneg, mul_n);
    let lhs = b.app2(c.int_add, mul_i, nr);
    let s1 = b.app2(c.int_add, nmul, nr);
    let s2 = b.app1(c.int_nonneg, b.app2(c.nat_add, mul_n, r));
    let rhs = b.app1(c.int_nonneg, na);
    let add_nr = b.lam("_x", i, |b| {
        b.app2(c.int_add, b.var("_x"), b.shift(nr, 0, 1))
    });
    let e1 = b.cong(
        i,
        i,
        add_nr,
        mul_i,
        nmul,
        b.app2(m.int_mul_nonneg_nat, q, nb),
    );
    let e2 = b.app2(o.int_add_nonneg_add, mul_n, r);
    let e3 = b.cong(
        n,
        i,
        b.c0(c.int_nonneg),
        b.app2(c.nat_add, mul_n, r),
        na,
        b.app2(nat_div_rem_spec, na, nb),
    );
    b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
}

/// Build `int_le x y` from `not_lt : int_lt y x -> Empty`, by casing on `int_sub y x`.
pub(super) fn int_le_or_lt_elim(
    b: &Builder<'_>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    x: TermHandle,
    y: TermHandle,
    target: TermHandle,
    on_le: impl FnOnce(&Builder<'_>, TermHandle) -> TermHandle,
    on_lt: impl FnOnce(&Builder<'_>, TermHandle) -> TermHandle,
) -> TermHandle {
    let i = b.c0(c.int);
    let n = b.c0(c.nat);
    let irec = b.c_level(c.int_rec, 0);
    let diff = b.app2(c.int_sub, y, x);
    let motive = b.lam("_d", i, |b| {
        let d = b.var("_d");
        let eq_ty = b.id(i, b.shift(diff, 0, 1), d);
        b.arrow(eq_ty, b.shift(target, 0, 1))
    });
    let nonneg_case = b.lam("_k", n, |b| {
        let k = b.var("_k");
        let nk = b.app1(c.int_nonneg, k);
        let diff1 = b.shift(diff, 0, 1);
        let eq_ty = b.id(i, diff1, nk);
        b.lam("_heq", eq_ty, |b| {
            let k = b.var("_k");
            let heq = b.var("_heq");
            let x2 = b.shift(x, 0, 2);
            let y2 = b.shift(y, 0, 2);
            let diff2 = b.shift(diff, 0, 2);
            let nk = b.app1(c.int_nonneg, k);
            // int_add x (NonNeg k) = int_add x (y - x) = int_add (y - x) x = y
            let lhs = b.app2(c.int_add, x2, nk);
            let s1 = b.app2(c.int_add, x2, diff2);
            let s2 = b.app2(c.int_add, diff2, x2);
            let add_x = b.lam("_z", i, |b| {
                b.app2(c.int_add, b.shift(x2, 0, 1), b.var("_z"))
            });
            let e1 = b.cong(i, i, add_x, nk, diff2, b.sym(i, diff2, nk, heq));
            let e2 = b.app2(o.int_add_comm, x2, diff2);
            let e3 = b.app2(o.int_add_cancel_sub, y2, x2);
            let eq = b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (y2, e3)]);
            let h_le = b.ascribe(b.app2(c.int_le, x2, y2), b.pair(k, eq));
            on_le(b, h_le)
        })
    });
    let negsucc_case = b.lam("_k", n, |b| {
        let k = b.var("_k");
        let nk = b.app1(c.int_negsucc, k);
        let diff1 = b.shift(diff, 0, 1);
        let eq_ty = b.id(i, diff1, nk);
        b.lam("_heq", eq_ty, |b| {
            let k = b.var("_k");
            let heq = b.var("_heq");
            let x2 = b.shift(x, 0, 2);
            let y2 = b.shift(y, 0, 2);
            let diff2 = b.shift(diff, 0, 2);
            let one = b.c0(c.int_one);
            let sk = b.app1(c.nat_succ, k);
            let nsk = b.app1(c.int_nonneg, sk);
            let nk = b.app1(c.int_negsucc, k);
            let y1 = b.app2(c.int_add, y2, one);
            let lhs = b.app2(c.int_add, y1, b.app1(c.int_nonneg, k));
            // (y + 1) + NonNeg k = y + (1 + NonNeg k) = y + NonNeg (Succ k)
            let s1 = b.app2(
                c.int_add,
                y2,
                b.app2(c.int_add, one, b.app1(c.int_nonneg, k)),
            );
            let s2 = b.app2(c.int_add, y2, nsk);
            // nsk = int_neg (NegSucc k) = int_neg (y - x) = int_neg (y + (-x)) = (-y) + (--x) = (-y) + x
            let neg_diff = b.app1(c.int_neg, diff2);
            let s3 = b.app2(c.int_add, y2, neg_diff);
            let neg_y = b.app1(c.int_neg, y2);
            let neg_x = b.app1(c.int_neg, x2);
            let neg_neg_x = b.app1(c.int_neg, neg_x);
            let s4 = b.app2(c.int_add, y2, b.app2(c.int_add, neg_y, neg_neg_x));
            let s5 = b.app2(c.int_add, y2, b.app2(c.int_add, neg_y, x2));
            let s6 = b.app2(c.int_add, b.app2(c.int_add, y2, neg_y), x2);
            let s7 = b.app2(c.int_add, b.c0(c.int_zero), x2);
            let add_y = b.lam("_z", i, |b| {
                b.app2(c.int_add, b.shift(y2, 0, 1), b.var("_z"))
            });
            let add_ny = b.lam("_z", i, |b| {
                b.app2(c.int_add, b.shift(neg_y, 0, 1), b.var("_z"))
            });
            let add_x_r = b.lam("_z", i, |b| {
                b.app2(c.int_add, b.var("_z"), b.shift(x2, 0, 1))
            });
            let e1 = b.apps(b.c0(o.int_add_assoc), &[y2, one, b.app1(c.int_nonneg, k)]);
            let one_plus_k = b.app2(
                o.int_add_nonneg_add,
                b.app1(c.nat_succ, b.c0(c.nat_zero)),
                k,
            );
            let e2 = b.cong(
                i,
                i,
                add_y,
                b.app2(c.int_add, one, b.app1(c.int_nonneg, k)),
                nsk,
                one_plus_k,
            );
            // int_neg (NegSucc k) is definitionally NonNeg (Succ k)
            let nsk_eq_neg_diff =
                b.cong(i, i, b.c0(c.int_neg), nk, diff2, b.sym(i, diff2, nk, heq));
            let e3 = b.cong(i, i, add_y, nsk, neg_diff, nsk_eq_neg_diff);
            let e4 = b.cong(
                i,
                i,
                add_y,
                neg_diff,
                b.app2(c.int_add, neg_y, neg_neg_x),
                b.app2(o.int_neg_add, y2, neg_x),
            );
            let e5 = b.cong(
                i,
                i,
                add_y,
                b.app2(c.int_add, neg_y, neg_neg_x),
                b.app2(c.int_add, neg_y, x2),
                b.cong(i, i, add_ny, neg_neg_x, x2, b.app1(o.int_neg_neg, x2)),
            );
            let e6 = b.sym(i, s6, s5, b.apps(b.c0(o.int_add_assoc), &[y2, neg_y, x2]));
            let e7 = b.cong(
                i,
                i,
                add_x_r,
                b.app2(c.int_add, y2, neg_y),
                b.c0(c.int_zero),
                b.app1(o.int_add_neg_right, y2),
            );
            let e8 = b.app1(o.int_add_zero_left, x2);
            let eq = b.trans_chain(
                i,
                lhs,
                &[
                    (s1, e1),
                    (s2, e2),
                    (s3, e3),
                    (s4, e4),
                    (s5, e5),
                    (s6, e6),
                    (s7, e7),
                    (x2, e8),
                ],
            );
            let h_lt = b.ascribe(b.app2(c.int_lt, y2, x2), b.pair(k, eq));
            on_lt(b, h_lt)
        })
    });
    let fn_term = b.apps(irec, &[motive, nonneg_case, negsucc_case, diff]);
    b.apps(fn_term, &[b.refl(i, diff)])
}

mod laws;
mod wrap_floor_laws;

pub(super) use laws::emit_div_laws;
pub(super) use wrap_floor_laws::{emit_floor_div_laws, emit_wrap_laws};
