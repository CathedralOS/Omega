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
fn int_le_or_lt_elim(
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

pub(super) fn emit_div_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    cmp: IntegerCompareOps,
    d: IntegerDivOps,
) -> Option<IntegerDivLaws> {
    // 1. nat_add_zero_right : Π(a : Nat). Id Nat (nat_add a 0) a
    let nat_add_zero_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                let a = b.var("a");
                b.id(n, b.app2(c.nat_add, a, b.c0(c.nat_zero)), a)
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("a", n, |b| {
                let a = b.var("a");
                b.id(n, b.app2(c.nat_add, a, b.c0(c.nat_zero)), a)
            });
            let z = b.refl(n, b.c0(c.nat_zero));
            let s = b.lam("k", n, |b| {
                let k = b.var("k");
                let ih_ty = b.id(n, b.app2(c.nat_add, k, b.c0(c.nat_zero)), k);
                b.lam("ih", ih_ty, |b| {
                    let k = b.var("k");
                    let ih = b.var("ih");
                    b.cong(
                        n,
                        n,
                        b.c0(c.nat_succ),
                        b.app2(c.nat_add, k, b.c0(c.nat_zero)),
                        k,
                        ih,
                    )
                })
            });
            b.lam("a", n, |b| b.apps(nrec, &[motive, z, s, b.var("a")]))
        },
    )?;

    // 2. nat_add_succ_right : Π(a b : Nat). Id Nat (nat_add a (S b)) (S (nat_add a b))
    let nat_add_succ_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.id(
                        n,
                        b.app2(c.nat_add, a, b.app1(c.nat_succ, bb)),
                        b.app1(c.nat_succ, b.app2(c.nat_add, a, bb)),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let bb1 = b.shift(bb, 0, 1);
                        b.id(
                            n,
                            b.app2(c.nat_add, k, b.app1(c.nat_succ, bb1)),
                            b.app1(c.nat_succ, b.app2(c.nat_add, k, bb1)),
                        )
                    });
                    let z = b.refl(n, b.app1(c.nat_succ, bb));
                    let s = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let bb1 = b.shift(bb, 0, 1);
                        let ih_ty = b.id(
                            n,
                            b.app2(c.nat_add, k, b.app1(c.nat_succ, bb1)),
                            b.app1(c.nat_succ, b.app2(c.nat_add, k, bb1)),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let k = b.var("k");
                            let ih = b.var("ih");
                            let bb2 = b.shift(bb, 0, 2);
                            b.cong(
                                n,
                                n,
                                b.c0(c.nat_succ),
                                b.app2(c.nat_add, k, b.app1(c.nat_succ, bb2)),
                                b.app1(c.nat_succ, b.app2(c.nat_add, k, bb2)),
                                ih,
                            )
                        })
                    });
                    b.apps(nrec, &[motive, z, s, a])
                })
            })
        },
    )?;

    // 3. nat_add_comm : Π(a b : Nat). Id Nat (nat_add a b) (nat_add b a)
    let nat_add_comm = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.id(n, b.app2(c.nat_add, a, bb), b.app2(c.nat_add, bb, a))
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let bb1 = b.shift(bb, 0, 1);
                        b.id(n, b.app2(c.nat_add, k, bb1), b.app2(c.nat_add, bb1, k))
                    });
                    let z = b.sym(
                        n,
                        b.app2(c.nat_add, bb, b.c0(c.nat_zero)),
                        bb,
                        b.app1(nat_add_zero_right, bb),
                    );
                    let s = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let bb1 = b.shift(bb, 0, 1);
                        let ih_ty = b.id(n, b.app2(c.nat_add, k, bb1), b.app2(c.nat_add, bb1, k));
                        b.lam("ih", ih_ty, |b| {
                            let k = b.var("k");
                            let ih = b.var("ih");
                            let bb2 = b.shift(bb, 0, 2);
                            let e1 = b.cong(
                                n,
                                n,
                                b.c0(c.nat_succ),
                                b.app2(c.nat_add, k, bb2),
                                b.app2(c.nat_add, bb2, k),
                                ih,
                            );
                            let e2 = b.sym(
                                n,
                                b.app2(c.nat_add, bb2, b.app1(c.nat_succ, k)),
                                b.app1(c.nat_succ, b.app2(c.nat_add, bb2, k)),
                                b.app2(nat_add_succ_right, bb2, k),
                            );
                            b.trans(
                                n,
                                b.app1(c.nat_succ, b.app2(c.nat_add, k, bb2)),
                                b.app1(c.nat_succ, b.app2(c.nat_add, bb2, k)),
                                b.app2(c.nat_add, bb2, b.app1(c.nat_succ, k)),
                                e1,
                                e2,
                            )
                        })
                    });
                    b.apps(nrec, &[motive, z, s, a])
                })
            })
        },
    )?;

    // 4. nat_div_rem_spec : Π(a b : Nat). Id Nat (nat_add (nat_mul (nat_div a b) b) (nat_rem a b)) a
    let nat_div_rem_spec = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let q = b.app2(d.nat_div, a, bb);
                    let r = b.app2(d.nat_rem, a, bb);
                    b.id(n, b.app2(c.nat_add, b.app2(c.nat_mul, q, bb), r), a)
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let bb1 = b.shift(bb, 0, 1);
                        let q = b.app2(d.nat_div, k, bb1);
                        let r = b.app2(d.nat_rem, k, bb1);
                        b.id(n, b.app2(c.nat_add, b.app2(c.nat_mul, q, bb1), r), k)
                    });
                    let z = b.refl(n, b.c0(c.nat_zero));
                    let s = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let bb1 = b.shift(bb, 0, 1);
                        let q = b.app2(d.nat_div, k, bb1);
                        let r = b.app2(d.nat_rem, k, bb1);
                        let ih_ty = b.id(n, b.app2(c.nat_add, b.app2(c.nat_mul, q, bb1), r), k);
                        b.lam("ih", ih_ty, |b| {
                            let k = b.var("k");
                            let bb2 = b.shift(bb, 0, 2);
                            let q = b.app2(d.nat_div, k, bb2);
                            let r = b.app2(d.nat_rem, k, bb2);
                            let sr = b.app1(c.nat_succ, r);
                            let sq = b.app1(c.nat_succ, q);
                            let eq_bool = b.app2(cmp.nat_eq_bool, sr, bb2);
                            let cm_n = b.lam("_", two, |_| n);
                            let case_motive = b.lam("t", two, |b| {
                                let t = b.var("t");
                                let eq_b = b.shift(eq_bool, 0, 1);
                                let q1 = b.shift(q, 0, 1);
                                let sq1 = b.shift(sq, 0, 1);
                                let sr1 = b.shift(sr, 0, 1);
                                let bb3 = b.shift(bb2, 0, 1);
                                let k1 = b.shift(k, 0, 1);
                                let cm1 = b.shift(cm_n, 0, 1);
                                let q_res = b.case_two(cm1, q1, sq1, t);
                                let r_res = b.case_two(cm1, sr1, b.c0(c.nat_zero), t);
                                let goal = b.id(
                                    n,
                                    b.app2(c.nat_add, b.app2(c.nat_mul, q_res, bb3), r_res),
                                    b.app1(c.nat_succ, k1),
                                );
                                b.arrow(b.id(two, eq_b, t), goal)
                            });
                            let zero_branch = b.lam("_h", b.id(two, eq_bool, b.two_zero()), |b| {
                                let k = b.var("k");
                                let ih = b.var("ih");
                                let bb3 = b.shift(bb2, 0, 1);
                                let q = b.app2(d.nat_div, k, bb3);
                                let r = b.app2(d.nat_rem, k, bb3);
                                let qb = b.app2(c.nat_mul, q, bb3);
                                let e1 = b.app2(nat_add_succ_right, qb, r);
                                let e2 =
                                    b.cong(n, n, b.c0(c.nat_succ), b.app2(c.nat_add, qb, r), k, ih);
                                b.trans(
                                    n,
                                    b.app2(c.nat_add, qb, b.app1(c.nat_succ, r)),
                                    b.app1(c.nat_succ, b.app2(c.nat_add, qb, r)),
                                    b.app1(c.nat_succ, k),
                                    e1,
                                    e2,
                                )
                            });
                            let one_branch = b.lam("h", b.id(two, eq_bool, b.two_one()), |b| {
                                let k = b.var("k");
                                let ih = b.var("ih");
                                let h = b.var("h");
                                let bb3 = b.shift(bb2, 0, 1);
                                let q = b.app2(d.nat_div, k, bb3);
                                let r = b.app2(d.nat_rem, k, bb3);
                                let sr = b.app1(c.nat_succ, r);
                                let qb = b.app2(c.nat_mul, q, bb3);
                                let b_plus_qb = b.app2(c.nat_add, bb3, qb);
                                let lhs = b.app2(c.nat_add, b_plus_qb, b.c0(c.nat_zero));
                                let s2 = b.app2(c.nat_add, qb, bb3);
                                let s3 = b.app2(c.nat_add, qb, sr);
                                let s4 = b.app1(c.nat_succ, b.app2(c.nat_add, qb, r));
                                let rhs = b.app1(c.nat_succ, k);
                                let e1 = b.app1(nat_add_zero_right, b_plus_qb);
                                let e2 = b.app2(nat_add_comm, bb3, qb);
                                let sr_eq_b =
                                    b.apps(b.c0(cmp.nat_eq_bool_true_to_eq), &[sr, bb3, h]);
                                let b_eq_sr = b.sym(n, sr, bb3, sr_eq_b);
                                let add_qb = b.lam("_z", n, |b| {
                                    b.app2(c.nat_add, b.shift(qb, 0, 1), b.var("_z"))
                                });
                                let e3 = b.cong(n, n, add_qb, bb3, sr, b_eq_sr);
                                let e4 = b.app2(nat_add_succ_right, qb, r);
                                let e5 =
                                    b.cong(n, n, b.c0(c.nat_succ), b.app2(c.nat_add, qb, r), k, ih);
                                b.trans_chain(
                                    n,
                                    lhs,
                                    &[(b_plus_qb, e1), (s2, e2), (s3, e3), (s4, e4), (rhs, e5)],
                                )
                            });
                            let branched =
                                b.case_two(case_motive, zero_branch, one_branch, eq_bool);
                            b.apps(branched, &[b.refl(two, eq_bool)])
                        })
                    });
                    b.apps(nrec, &[motive, z, s, a])
                })
            })
        },
    )?;

    // 5. int_quot_rem_eq : Π(a b : Int). Id Int (int_add (int_mul (int_quot a b) b) (int_rem a b)) a
    let int_quot_rem_eq = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.id(
                        i,
                        b.app2(
                            c.int_add,
                            b.app2(c.int_mul, b.app2(d.int_quot, a, bb), bb),
                            b.app2(d.int_rem, a, bb),
                        ),
                        a,
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive_a = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let bb1 = b.shift(bb, 0, 1);
                        b.id(
                            i,
                            b.app2(
                                c.int_add,
                                b.app2(c.int_mul, b.app2(d.int_quot, x, bb1), bb1),
                                b.app2(d.int_rem, x, bb1),
                            ),
                            x,
                        )
                    });
                    let a_nonneg = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let motive_b = b.lam("y", i, |b| {
                            let y = b.var("y");
                            let na1 = b.shift(na, 0, 1);
                            let nna = b.app1(c.int_nonneg, na1);
                            b.id(
                                i,
                                b.app2(
                                    c.int_add,
                                    b.app2(c.int_mul, b.app2(d.int_quot, nna, y), y),
                                    b.app2(d.int_rem, nna, y),
                                ),
                                nna,
                            )
                        });
                        let b_nonneg = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            nonneg_div_rem_int(b, c, o, m, d, nat_div_rem_spec, na1, nb)
                        });
                        let b_negsucc = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let snb = b.app1(c.nat_succ, nb);
                            let q = b.app2(d.nat_div, na1, snb);
                            let r = b.app2(d.nat_rem, na1, snb);
                            let nq = b.app1(c.int_nonneg, q);
                            let nr = b.app1(c.int_nonneg, r);
                            let nsnb = b.app1(c.int_nonneg, snb);
                            let neg_q = b.app1(c.int_neg, nq);
                            let neg_nsnb = b.app1(c.int_neg, nsnb); // = NegSucc nb
                            // mul (-nq) (-nsnb) = - (mul (-nq) nsnb) = - (- (mul nq nsnb)) = mul nq nsnb
                            let m0 = b.app2(c.int_mul, neg_q, neg_nsnb);
                            let m1 = b.app1(c.int_neg, b.app2(c.int_mul, neg_q, nsnb));
                            let m2 =
                                b.app1(c.int_neg, b.app1(c.int_neg, b.app2(c.int_mul, nq, nsnb)));
                            let m3 = b.app2(c.int_mul, nq, nsnb);
                            let em1 = b.app2(m.int_mul_neg_right, neg_q, nsnb);
                            let em2 = b.cong(
                                i,
                                i,
                                b.c0(c.int_neg),
                                b.app2(c.int_mul, neg_q, nsnb),
                                b.app1(c.int_neg, m3),
                                int_mul_neg_left(b, c, m, nq, nsnb),
                            );
                            let em3 = b.app1(o.int_neg_neg, m3);
                            let mul_eq = b.trans_chain(i, m0, &[(m1, em1), (m2, em2), (m3, em3)]);
                            let add_nr = b.lam("_z", i, |b| {
                                b.app2(c.int_add, b.var("_z"), b.shift(nr, 0, 1))
                            });
                            let e1 = b.cong(i, i, add_nr, m0, m3, mul_eq);
                            let e2 = nonneg_div_rem_int(b, c, o, m, d, nat_div_rem_spec, na1, snb);
                            b.trans(
                                i,
                                b.app2(c.int_add, m0, nr),
                                b.app2(c.int_add, m3, nr),
                                b.app1(c.int_nonneg, na1),
                                e1,
                                e2,
                            )
                        });
                        b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb1])
                    });
                    let a_negsucc = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let motive_b = b.lam("y", i, |b| {
                            let y = b.var("y");
                            let na1 = b.shift(na, 0, 1);
                            let nna = b.app1(c.int_negsucc, na1);
                            b.id(
                                i,
                                b.app2(
                                    c.int_add,
                                    b.app2(c.int_mul, b.app2(d.int_quot, nna, y), y),
                                    b.app2(d.int_rem, nna, y),
                                ),
                                nna,
                            )
                        });
                        let b_nonneg = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let sna = b.app1(c.nat_succ, na1);
                            let q = b.app2(d.nat_div, sna, nb);
                            let r = b.app2(d.nat_rem, sna, nb);
                            let nq = b.app1(c.int_nonneg, q);
                            let nnb = b.app1(c.int_nonneg, nb);
                            let nr = b.app1(c.int_nonneg, r);
                            let mul_pos = b.app2(c.int_mul, nq, nnb);
                            let neg_q = b.app1(c.int_neg, nq);
                            let neg_r = b.app1(c.int_neg, nr);
                            let lhs = b.app2(c.int_add, b.app2(c.int_mul, neg_q, nnb), neg_r);
                            let s1 = b.app2(c.int_add, b.app1(c.int_neg, mul_pos), neg_r);
                            let s2 = b.app1(c.int_neg, b.app2(c.int_add, mul_pos, nr));
                            let rhs = b.app1(c.int_neg, b.app1(c.int_nonneg, sna)); // = NegSucc na1
                            let add_neg_r = b.lam("_z", i, |b| {
                                b.app2(c.int_add, b.var("_z"), b.shift(neg_r, 0, 1))
                            });
                            let e1 = b.cong(
                                i,
                                i,
                                add_neg_r,
                                b.app2(c.int_mul, neg_q, nnb),
                                b.app1(c.int_neg, mul_pos),
                                int_mul_neg_left(b, c, m, nq, nnb),
                            );
                            let e2 = b.sym(i, s2, s1, b.app2(o.int_neg_add, mul_pos, nr));
                            let e3 = b.cong(
                                i,
                                i,
                                b.c0(c.int_neg),
                                b.app2(c.int_add, mul_pos, nr),
                                b.app1(c.int_nonneg, sna),
                                nonneg_div_rem_int(b, c, o, m, d, nat_div_rem_spec, sna, nb),
                            );
                            b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
                        });
                        let b_negsucc = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let sna = b.app1(c.nat_succ, na1);
                            let snb = b.app1(c.nat_succ, nb);
                            let q = b.app2(d.nat_div, sna, snb);
                            let r = b.app2(d.nat_rem, sna, snb);
                            let nq = b.app1(c.int_nonneg, q);
                            let nsnb = b.app1(c.int_nonneg, snb);
                            let nr = b.app1(c.int_nonneg, r);
                            let mul_pos = b.app2(c.int_mul, nq, nsnb);
                            let neg_nsnb = b.app1(c.int_neg, nsnb); // = NegSucc nb
                            let neg_r = b.app1(c.int_neg, nr);
                            let lhs = b.app2(c.int_add, b.app2(c.int_mul, nq, neg_nsnb), neg_r);
                            let s1 = b.app2(c.int_add, b.app1(c.int_neg, mul_pos), neg_r);
                            let s2 = b.app1(c.int_neg, b.app2(c.int_add, mul_pos, nr));
                            let rhs = b.app1(c.int_neg, b.app1(c.int_nonneg, sna));
                            let add_neg_r = b.lam("_z", i, |b| {
                                b.app2(c.int_add, b.var("_z"), b.shift(neg_r, 0, 1))
                            });
                            let e1 = b.cong(
                                i,
                                i,
                                add_neg_r,
                                b.app2(c.int_mul, nq, neg_nsnb),
                                b.app1(c.int_neg, mul_pos),
                                b.app2(m.int_mul_neg_right, nq, nsnb),
                            );
                            let e2 = b.sym(i, s2, s1, b.app2(o.int_neg_add, mul_pos, nr));
                            let e3 = b.cong(
                                i,
                                i,
                                b.c0(c.int_neg),
                                b.app2(c.int_add, mul_pos, nr),
                                b.app1(c.int_nonneg, sna),
                                nonneg_div_rem_int(b, c, o, m, d, nat_div_rem_spec, sna, snb),
                            );
                            b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
                        });
                        b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb1])
                    });
                    b.apps(irec, &[motive_a, a_nonneg, a_negsucc, a])
                })
            })
        },
    )?;

    // 6. int_rem_nonneg : Π(a b : Int). int_le int_zero a -> int_le int_zero (int_rem a b)
    let int_rem_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let z = b.c0(c.int_zero);
                    b.arrow(
                        b.app2(c.int_le, z, a),
                        b.app2(c.int_le, z, b.app2(d.int_rem, a, bb)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let bb1 = b.shift(bb, 0, 1);
                        let z = b.c0(c.int_zero);
                        b.arrow(
                            b.app2(c.int_le, z, x),
                            b.app2(c.int_le, z, b.app2(d.int_rem, x, bb1)),
                        )
                    });
                    let nonneg = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let z = b.c0(c.int_zero);
                        let h_ty = b.app2(c.int_le, z, b.app1(c.int_nonneg, na));
                        b.lam("_h", h_ty, |b| {
                            let na = b.var("na");
                            let bb2 = b.shift(bb, 0, 2);
                            let r = b.app2(d.nat_rem, na, b.app1(d.int_abs_nat, bb2));
                            zero_le_nonneg(b, c, o, r)
                        })
                    });
                    let negsucc = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let z = b.c0(c.int_zero);
                        let h_ty = b.app2(c.int_le, z, b.app1(c.int_negsucc, na));
                        b.lam("h", h_ty, |b| {
                            let na = b.var("na");
                            let h = b.var("h");
                            let bb2 = b.shift(bb, 0, 2);
                            let z = b.c0(c.int_zero);
                            let absurd = zero_le_negsucc_absurd(b, c, o, na, h);
                            let target = b.app2(
                                c.int_le,
                                z,
                                b.app2(d.int_rem, b.app1(c.int_negsucc, na), bb2),
                            );
                            b.empty_elim(target, absurd)
                        })
                    });
                    b.apps(irec, &[motive, nonneg, negsucc, a])
                })
            })
        },
    )?;

    // 7. int_rem_nonpos : Π(a b : Int). int_le a int_zero -> int_le (int_rem a b) int_zero
    let int_rem_nonpos = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let z = b.c0(c.int_zero);
                    b.arrow(
                        b.app2(c.int_le, a, z),
                        b.app2(c.int_le, b.app2(d.int_rem, a, bb), z),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let bb1 = b.shift(bb, 0, 1);
                        let z = b.c0(c.int_zero);
                        b.arrow(
                            b.app2(c.int_le, x, z),
                            b.app2(c.int_le, b.app2(d.int_rem, x, bb1), z),
                        )
                    });
                    let nonneg = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let z = b.c0(c.int_zero);
                        let h_ty = b.app2(c.int_le, b.app1(c.int_nonneg, na), z);
                        b.lam("h", h_ty, |b| {
                            let na = b.var("na");
                            let h = b.var("h");
                            let bb2 = b.shift(bb, 0, 2);
                            let z = b.c0(c.int_zero);
                            let nna = b.app1(c.int_nonneg, na);
                            let ge_z = zero_le_nonneg(b, c, o, na);
                            let eq_z = b.apps(b.c0(o.int_le_antisym), &[nna, z, h, ge_z]);
                            let pred = b.lam("_x", i, |b| {
                                let x = b.var("_x");
                                let bb3 = b.shift(bb2, 0, 1);
                                b.app2(c.int_le, b.app2(d.int_rem, x, bb3), b.c0(c.int_zero))
                            });
                            b.transport(
                                i,
                                pred,
                                z,
                                nna,
                                b.sym(i, nna, z, eq_z),
                                b.app1(o.int_le_refl, z),
                            )
                        })
                    });
                    let negsucc = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let z = b.c0(c.int_zero);
                        let h_ty = b.app2(c.int_le, b.app1(c.int_negsucc, na), z);
                        b.lam("_h", h_ty, |b| {
                            let na = b.var("na");
                            let bb2 = b.shift(bb, 0, 2);
                            let sna = b.app1(c.nat_succ, na);
                            let r = b.app2(d.nat_rem, sna, b.app1(d.int_abs_nat, bb2));
                            neg_nonneg_le_zero(b, c, o, r)
                        })
                    });
                    b.apps(irec, &[motive, nonneg, negsucc, a])
                })
            })
        },
    )?;

    // 8. nat_rem_le_dividend : Π(a b : Nat). int_le (NonNeg (nat_rem a b)) (NonNeg a)
    let nat_rem_le_dividend = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, b.app2(d.nat_rem, a, bb)),
                        b.app1(c.int_nonneg, a),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            b.lam("a", n, |b| {
                b.lam("b", n, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let q = b.app2(d.nat_div, a, bb);
                    let r = b.app2(d.nat_rem, a, bb);
                    let qb = b.app2(c.nat_mul, q, bb);
                    let nr = b.app1(c.int_nonneg, r);
                    let nqb = b.app1(c.int_nonneg, qb);
                    let na = b.app1(c.int_nonneg, a);
                    let e1 = b.app2(o.int_add_comm, nr, nqb);
                    let e2 = b.app2(o.int_add_nonneg_add, qb, r);
                    let e3 = b.cong(
                        n,
                        i,
                        b.c0(c.int_nonneg),
                        b.app2(c.nat_add, qb, r),
                        a,
                        b.app2(nat_div_rem_spec, a, bb),
                    );
                    let eq = b.trans_chain(
                        i,
                        b.app2(c.int_add, nr, nqb),
                        &[
                            (b.app2(c.int_add, nqb, nr), e1),
                            (b.app1(c.int_nonneg, b.app2(c.nat_add, qb, r)), e2),
                            (na, e3),
                        ],
                    );
                    b.ascribe(b.app2(c.int_le, nr, na), b.pair(qb, eq))
                })
            })
        },
    )?;

    // 9. int_rem_le_upper : Π(a b u : Int). int_le a u -> int_le int_zero u -> int_le (int_rem a b) u
    let int_rem_le_upper = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("u", i, |b| {
                        let a = b.var("a");
                        let bb = b.var("b");
                        let u = b.var("u");
                        let z = b.c0(c.int_zero);
                        b.arrow(
                            b.app2(c.int_le, a, u),
                            b.arrow(
                                b.app2(c.int_le, z, u),
                                b.app2(c.int_le, b.app2(d.int_rem, a, bb), u),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("u", i, |b| {
                        let a = b.var("a");
                        let bb = b.var("b");
                        let u = b.var("u");
                        let motive = b.lam("x", i, |b| {
                            let x = b.var("x");
                            let bb1 = b.shift(bb, 0, 1);
                            let u1 = b.shift(u, 0, 1);
                            let z = b.c0(c.int_zero);
                            b.arrow(
                                b.app2(c.int_le, x, u1),
                                b.arrow(
                                    b.app2(c.int_le, z, u1),
                                    b.app2(c.int_le, b.app2(d.int_rem, x, bb1), u1),
                                ),
                            )
                        });
                        let nonneg = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let u1 = b.shift(u, 0, 1);
                            let z = b.c0(c.int_zero);
                            b.lam(
                                "h_au",
                                b.app2(c.int_le, b.app1(c.int_nonneg, na), u1),
                                |b| {
                                    let u2 = b.shift(u, 0, 2);
                                    b.lam("_h_0u", b.app2(c.int_le, z, u2), |b| {
                                        let na = b.var("na");
                                        let h_au = b.var("h_au");
                                        let bb3 = b.shift(bb, 0, 3);
                                        let u3 = b.shift(u, 0, 3);
                                        let ad = b.app1(d.int_abs_nat, bb3);
                                        let rem = b.app1(c.int_nonneg, b.app2(d.nat_rem, na, ad));
                                        let nna = b.app1(c.int_nonneg, na);
                                        b.apps(
                                            b.c0(o.int_le_trans),
                                            &[
                                                rem,
                                                nna,
                                                u3,
                                                b.app2(nat_rem_le_dividend, na, ad),
                                                h_au,
                                            ],
                                        )
                                    })
                                },
                            )
                        });
                        let negsucc = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let u1 = b.shift(u, 0, 1);
                            let z = b.c0(c.int_zero);
                            b.lam(
                                "_h_au",
                                b.app2(c.int_le, b.app1(c.int_negsucc, na), u1),
                                |b| {
                                    let u2 = b.shift(u, 0, 2);
                                    b.lam("h_0u", b.app2(c.int_le, z, u2), |b| {
                                        let na = b.var("na");
                                        let h_0u = b.var("h_0u");
                                        let bb3 = b.shift(bb, 0, 3);
                                        let u3 = b.shift(u, 0, 3);
                                        let z = b.c0(c.int_zero);
                                        let sna = b.app1(c.nat_succ, na);
                                        let r = b.app2(d.nat_rem, sna, b.app1(d.int_abs_nat, bb3));
                                        let rem = b.app1(c.int_neg, b.app1(c.int_nonneg, r));
                                        let rem_le_0 = neg_nonneg_le_zero(b, c, o, r);
                                        b.apps(b.c0(o.int_le_trans), &[rem, z, u3, rem_le_0, h_0u])
                                    })
                                },
                            )
                        });
                        b.apps(irec, &[motive, nonneg, negsucc, a])
                    })
                })
            })
        },
    )?;

    // 10. int_rem_ge_lower : Π(a b l : Int). int_le l a -> int_le l int_zero -> int_le l (int_rem a b)
    let int_rem_ge_lower = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("l", i, |b| {
                        let a = b.var("a");
                        let bb = b.var("b");
                        let l = b.var("l");
                        let z = b.c0(c.int_zero);
                        b.arrow(
                            b.app2(c.int_le, l, a),
                            b.arrow(
                                b.app2(c.int_le, l, z),
                                b.app2(c.int_le, l, b.app2(d.int_rem, a, bb)),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("l", i, |b| {
                        let a = b.var("a");
                        let bb = b.var("b");
                        let l = b.var("l");
                        let motive = b.lam("x", i, |b| {
                            let x = b.var("x");
                            let bb1 = b.shift(bb, 0, 1);
                            let l1 = b.shift(l, 0, 1);
                            let z = b.c0(c.int_zero);
                            b.arrow(
                                b.app2(c.int_le, l1, x),
                                b.arrow(
                                    b.app2(c.int_le, l1, z),
                                    b.app2(c.int_le, l1, b.app2(d.int_rem, x, bb1)),
                                ),
                            )
                        });
                        let nonneg = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let l1 = b.shift(l, 0, 1);
                            let z = b.c0(c.int_zero);
                            b.lam(
                                "_h_la",
                                b.app2(c.int_le, l1, b.app1(c.int_nonneg, na)),
                                |b| {
                                    let l2 = b.shift(l, 0, 2);
                                    b.lam("h_l0", b.app2(c.int_le, l2, z), |b| {
                                        let na = b.var("na");
                                        let h_l0 = b.var("h_l0");
                                        let bb3 = b.shift(bb, 0, 3);
                                        let l3 = b.shift(l, 0, 3);
                                        let z = b.c0(c.int_zero);
                                        let r = b.app2(d.nat_rem, na, b.app1(d.int_abs_nat, bb3));
                                        let rem = b.app1(c.int_nonneg, r);
                                        let z_le_rem = zero_le_nonneg(b, c, o, r);
                                        b.apps(b.c0(o.int_le_trans), &[l3, z, rem, h_l0, z_le_rem])
                                    })
                                },
                            )
                        });
                        let negsucc = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let l1 = b.shift(l, 0, 1);
                            let z = b.c0(c.int_zero);
                            b.lam(
                                "h_la",
                                b.app2(c.int_le, l1, b.app1(c.int_negsucc, na)),
                                |b| {
                                    let l2 = b.shift(l, 0, 2);
                                    b.lam("_h_l0", b.app2(c.int_le, l2, z), |b| {
                                        let na = b.var("na");
                                        let h_la = b.var("h_la");
                                        let bb3 = b.shift(bb, 0, 3);
                                        let l3 = b.shift(l, 0, 3);
                                        let sna = b.app1(c.nat_succ, na);
                                        let ad = b.app1(d.int_abs_nat, bb3);
                                        let r = b.app2(d.nat_rem, sna, ad);
                                        let nr = b.app1(c.int_nonneg, r);
                                        let nsna = b.app1(c.int_nonneg, sna);
                                        let r_le_sna = b.app2(nat_rem_le_dividend, sna, ad);
                                        // int_neg nsna is definitionally NegSucc na
                                        let neg_le =
                                            int_neg_le_antitone(b, c, o, nr, nsna, r_le_sna);
                                        let rem = b.app1(c.int_neg, nr);
                                        b.apps(
                                            b.c0(o.int_le_trans),
                                            &[l3, b.app1(c.int_negsucc, na), rem, h_la, neg_le],
                                        )
                                    })
                                },
                            )
                        });
                        b.apps(irec, &[motive, nonneg, negsucc, a])
                    })
                })
            })
        },
    )?;

    // 11. nat_div_le_dividend : Π(a d : Nat). int_le (NonNeg (nat_div a (S d))) (NonNeg a)
    let nat_div_le_dividend = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("dd", n, |b| {
                    let a = b.var("a");
                    let dd = b.var("dd");
                    b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, b.app2(d.nat_div, a, b.app1(c.nat_succ, dd))),
                        b.app1(c.int_nonneg, a),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            b.lam("a", n, |b| {
                b.lam("dd", n, |b| {
                    let a = b.var("a");
                    let dd = b.var("dd");
                    let sdd = b.app1(c.nat_succ, dd);
                    let q = b.app2(d.nat_div, a, sdd);
                    let r = b.app2(d.nat_rem, a, sdd);
                    let qd = b.app2(c.nat_mul, q, dd);
                    let w = b.app2(c.nat_add, qd, r);
                    let nq = b.app1(c.int_nonneg, q);
                    let ndd = b.app1(c.int_nonneg, dd);
                    let nsdd = b.app1(c.int_nonneg, sdd);
                    let nqd = b.app1(c.int_nonneg, qd);
                    let nr = b.app1(c.int_nonneg, r);
                    let nw = b.app1(c.int_nonneg, w);
                    let na = b.app1(c.int_nonneg, a);
                    // nq + NonNeg (qd + r) = nq + (nqd + nr) = (nq + nqd) + nr = (nqd + nq) + nr
                    // = (int_mul nq ndd + nq) + nr = int_mul nq nsdd + nr = na
                    let lhs = b.app2(c.int_add, nq, nw);
                    let s1 = b.app2(c.int_add, nq, b.app2(c.int_add, nqd, nr));
                    let s2 = b.app2(c.int_add, b.app2(c.int_add, nq, nqd), nr);
                    let s3 = b.app2(c.int_add, b.app2(c.int_add, nqd, nq), nr);
                    let mul_q_dd = b.app2(c.int_mul, nq, ndd);
                    let s4 = b.app2(c.int_add, b.app2(c.int_add, mul_q_dd, nq), nr);
                    let s5 = b.app2(c.int_add, b.app2(c.int_mul, nq, nsdd), nr);
                    let add_nq = b.lam("_z", i, |b| {
                        b.app2(c.int_add, b.shift(nq, 0, 1), b.var("_z"))
                    });
                    let add_nr_r = b.lam("_z", i, |b| {
                        b.app2(c.int_add, b.var("_z"), b.shift(nr, 0, 1))
                    });
                    let add_nq_r = b.lam("_z", i, |b| {
                        b.app2(c.int_add, b.var("_z"), b.shift(nq, 0, 1))
                    });
                    let e1 = b.cong(
                        i,
                        i,
                        add_nq,
                        nw,
                        b.app2(c.int_add, nqd, nr),
                        b.sym(
                            i,
                            b.app2(c.int_add, nqd, nr),
                            nw,
                            b.app2(o.int_add_nonneg_add, qd, r),
                        ),
                    );
                    let e2 = b.sym(i, s2, s1, b.apps(b.c0(o.int_add_assoc), &[nq, nqd, nr]));
                    let e3 = b.cong(
                        i,
                        i,
                        add_nr_r,
                        b.app2(c.int_add, nq, nqd),
                        b.app2(c.int_add, nqd, nq),
                        b.app2(o.int_add_comm, nq, nqd),
                    );
                    let e4 = b.cong(
                        i,
                        i,
                        add_nr_r,
                        b.app2(c.int_add, nqd, nq),
                        b.app2(c.int_add, mul_q_dd, nq),
                        b.cong(
                            i,
                            i,
                            add_nq_r,
                            nqd,
                            mul_q_dd,
                            b.sym(i, mul_q_dd, nqd, b.app2(m.int_mul_nonneg_nat, q, dd)),
                        ),
                    );
                    // int_succ (NonNeg dd) is definitionally NonNeg (Succ dd)
                    let e5 = b.cong(
                        i,
                        i,
                        add_nr_r,
                        b.app2(c.int_add, mul_q_dd, nq),
                        b.app2(c.int_mul, nq, nsdd),
                        b.sym(
                            i,
                            b.app2(c.int_mul, nq, nsdd),
                            b.app2(c.int_add, mul_q_dd, nq),
                            b.app2(m.int_mul_succ_right, nq, ndd),
                        ),
                    );
                    let e6 = nonneg_div_rem_int(b, c, o, m, d, nat_div_rem_spec, a, sdd);
                    let eq = b.trans_chain(
                        i,
                        lhs,
                        &[(s1, e1), (s2, e2), (s3, e3), (s4, e4), (s5, e5), (na, e6)],
                    );
                    b.ascribe(b.app2(c.int_le, nq, na), b.pair(w, eq))
                })
            })
        },
    )?;

    // 12. int_quot_le_dividend : Π(a b : Int). int_le int_zero a -> int_lt int_zero b -> int_le (int_quot a b) a
    let int_quot_le_dividend = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let z = b.c0(c.int_zero);
                    b.arrow(
                        b.app2(c.int_le, z, a),
                        b.arrow(
                            b.app2(c.int_lt, z, bb),
                            b.app2(c.int_le, b.app2(d.int_quot, a, bb), a),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive_a = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let bb1 = b.shift(bb, 0, 1);
                        let z = b.c0(c.int_zero);
                        b.arrow(
                            b.app2(c.int_le, z, x),
                            b.arrow(
                                b.app2(c.int_lt, z, bb1),
                                b.app2(c.int_le, b.app2(d.int_quot, x, bb1), x),
                            ),
                        )
                    });
                    let a_nonneg = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let z = b.c0(c.int_zero);
                        b.lam("_ha", b.app2(c.int_le, z, b.app1(c.int_nonneg, na)), |b| {
                            let na = b.var("na");
                            let bb2 = b.shift(bb1, 0, 1);
                            let motive_b = b.lam("y", i, |b| {
                                let y = b.var("y");
                                let na1 = b.shift(na, 0, 1);
                                let z = b.c0(c.int_zero);
                                let nna = b.app1(c.int_nonneg, na1);
                                b.arrow(
                                    b.app2(c.int_lt, z, y),
                                    b.app2(c.int_le, b.app2(d.int_quot, nna, y), nna),
                                )
                            });
                            let b_nonneg = b.lam("nb", n, |b| {
                                let na1 = b.shift(na, 0, 1);
                                let nb = b.var("nb");
                                let motive_nb = b.lam("k", n, |b| {
                                    let k = b.var("k");
                                    let na2 = b.shift(na1, 0, 1);
                                    let z = b.c0(c.int_zero);
                                    let nna = b.app1(c.int_nonneg, na2);
                                    let nk = b.app1(c.int_nonneg, k);
                                    b.arrow(
                                        b.app2(c.int_lt, z, nk),
                                        b.app2(
                                            c.int_le,
                                            b.app1(c.int_nonneg, b.app2(d.nat_div, na2, k)),
                                            nna,
                                        ),
                                    )
                                });
                                let nb_z = b.lam(
                                    "hb",
                                    b.app2(c.int_lt, b.c0(c.int_zero), b.c0(c.int_zero)),
                                    |b| {
                                        let na2 = b.shift(na1, 0, 1);
                                        let hb = b.var("hb");
                                        let absurd = b.app2(o.int_lt_irrefl, b.c0(c.int_zero), hb);
                                        let target = b.app2(
                                            c.int_le,
                                            b.app1(
                                                c.int_nonneg,
                                                b.app2(d.nat_div, na2, b.c0(c.nat_zero)),
                                            ),
                                            b.app1(c.int_nonneg, na2),
                                        );
                                        b.empty_elim(target, absurd)
                                    },
                                );
                                let nb_s = b.lam("dd", n, |b| {
                                    let dd = b.var("dd");
                                    let na2 = b.shift(na1, 0, 1);
                                    let ih_ty = b.arrow(
                                        b.app2(
                                            c.int_lt,
                                            b.c0(c.int_zero),
                                            b.app1(c.int_nonneg, dd),
                                        ),
                                        b.app2(
                                            c.int_le,
                                            b.app1(c.int_nonneg, b.app2(d.nat_div, na2, dd)),
                                            b.app1(c.int_nonneg, na2),
                                        ),
                                    );
                                    b.lam("_ih", ih_ty, |b| {
                                        let dd = b.var("dd");
                                        let hb_ty = b.app2(
                                            c.int_lt,
                                            b.c0(c.int_zero),
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, dd)),
                                        );
                                        b.lam("_hb", hb_ty, |b| {
                                            let dd = b.var("dd");
                                            let na4 = b.shift(na1, 0, 3);
                                            b.app2(nat_div_le_dividend, na4, dd)
                                        })
                                    })
                                });
                                b.apps(nrec, &[motive_nb, nb_z, nb_s, nb])
                            });
                            let b_negsucc = b.lam("nb", n, |b| {
                                let na1 = b.shift(na, 0, 1);
                                let nb = b.var("nb");
                                let z = b.c0(c.int_zero);
                                let h_ty = b.app2(c.int_lt, z, b.app1(c.int_negsucc, nb));
                                b.lam("hb", h_ty, |b| {
                                    let nb = b.var("nb");
                                    let hb = b.var("hb");
                                    let na2 = b.shift(na1, 0, 1);
                                    let z = b.c0(c.int_zero);
                                    let nnb = b.app1(c.int_negsucc, nb);
                                    let le_z = b.apps(b.c0(o.int_lt_to_le), &[z, nnb, hb]);
                                    let absurd = zero_le_negsucc_absurd(b, c, o, nb, le_z);
                                    let nna = b.app1(c.int_nonneg, na2);
                                    let target =
                                        b.app2(c.int_le, b.app2(d.int_quot, nna, nnb), nna);
                                    b.empty_elim(target, absurd)
                                })
                            });
                            b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb2])
                        })
                    });
                    let a_negsucc = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let z = b.c0(c.int_zero);
                        b.lam("ha", b.app2(c.int_le, z, b.app1(c.int_negsucc, na)), |b| {
                            let bb2 = b.shift(bb1, 0, 1);
                            b.lam("_hb", b.app2(c.int_lt, z, bb2), |b| {
                                let na = b.var("na");
                                let ha = b.var("ha");
                                let bb3 = b.shift(bb1, 0, 2);
                                let absurd = zero_le_negsucc_absurd(b, c, o, na, ha);
                                let nna = b.app1(c.int_negsucc, na);
                                let target = b.app2(c.int_le, b.app2(d.int_quot, nna, bb3), nna);
                                b.empty_elim(target, absurd)
                            })
                        })
                    });
                    b.apps(irec, &[motive_a, a_nonneg, a_negsucc, a])
                })
            })
        },
    )?;

    // 13. int_quot_lt_dividend : Π(a b : Int). int_lt int_zero a -> int_lt int_one b -> int_lt (int_quot a b) a
    let int_quot_lt_dividend = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_lt, b.c0(c.int_zero), a),
                        b.arrow(
                            b.app2(c.int_lt, b.c0(c.int_one), bb),
                            b.app2(c.int_lt, b.app2(d.int_quot, a, bb), a),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive_a = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let bb1 = b.shift(bb, 0, 1);
                        b.arrow(
                            b.app2(c.int_lt, b.c0(c.int_zero), x),
                            b.arrow(
                                b.app2(c.int_lt, b.c0(c.int_one), bb1),
                                b.app2(c.int_lt, b.app2(d.int_quot, x, bb1), x),
                            ),
                        )
                    });
                    let a_nonneg = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let motive_na = b.lam("k", n, |b| {
                            let k = b.var("k");
                            let bb2 = b.shift(bb1, 0, 1);
                            let nk = b.app1(c.int_nonneg, k);
                            b.arrow(
                                b.app2(c.int_lt, b.c0(c.int_zero), nk),
                                b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_one), bb2),
                                    b.app2(c.int_lt, b.app2(d.int_quot, nk, bb2), nk),
                                ),
                            )
                        });
                        let na_z = b.lam("ha", b.app2(c.int_lt, b.c0(c.int_zero), b.c0(c.int_zero)), |b| {
                            let bb2 = b.shift(bb1, 0, 1);
                            b.lam("_hb", b.app2(c.int_lt, b.c0(c.int_one), bb2), |b| {
                                let ha = b.var("ha");
                                let bb3 = b.shift(bb1, 0, 2);
                                let z = b.c0(c.int_zero);
                                let absurd = b.app2(o.int_lt_irrefl, z, ha);
                                b.empty_elim(b.app2(c.int_lt, b.app2(d.int_quot, z, bb3), z), absurd)
                            })
                        });
                        let na_s = b.lam("a0", n, |b| {
                            let a0 = b.var("a0");
                            let bb2 = b.shift(bb1, 0, 1);
                            let ih_ty = b.arrow(
                                b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, a0)),
                                b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_one), bb2),
                                    b.app2(
                                        c.int_lt,
                                        b.app2(d.int_quot, b.app1(c.int_nonneg, a0), bb2),
                                        b.app1(c.int_nonneg, a0),
                                    ),
                                ),
                            );
                            b.lam("_ih", ih_ty, |b| {
                                let a0 = b.var("a0");
                                let bb3 = b.shift(bb1, 0, 2);
                                let sa0 = b.app1(c.nat_succ, a0);
                                let nsa0 = b.app1(c.int_nonneg, sa0);
                                b.lam("_ha", b.app2(c.int_lt, b.c0(c.int_zero), nsa0), |b| {
                                    let a0 = b.var("a0");
                                    let bb4 = b.shift(bb3, 0, 1);
                                    let motive_b = b.lam("y", i, |b| {
                                        let y = b.var("y");
                                        let a01 = b.shift(a0, 0, 1);
                                        let nsa0 = b.app1(c.int_nonneg, b.app1(c.nat_succ, a01));
                                        b.arrow(
                                            b.app2(c.int_lt, b.c0(c.int_one), y),
                                            b.app2(c.int_lt, b.app2(d.int_quot, nsa0, y), nsa0),
                                        )
                                    });
                                    let b_nonneg = b.lam("nb", n, |b| {
                                        let a01 = b.shift(a0, 0, 1);
                                        let nb = b.var("nb");
                                        let motive_nb = b.lam("m", n, |b| {
                                            let m = b.var("m");
                                            let a02 = b.shift(a01, 0, 1);
                                            let sa0 = b.app1(c.nat_succ, a02);
                                            let nsa0 = b.app1(c.int_nonneg, sa0);
                                            b.arrow(
                                                b.app2(c.int_lt, b.c0(c.int_one), b.app1(c.int_nonneg, m)),
                                                b.app2(
                                                    c.int_lt,
                                                    b.app1(c.int_nonneg, b.app2(d.nat_div, sa0, m)),
                                                    nsa0,
                                                ),
                                            )
                                        });
                                        let nb_0 = b.lam(
                                            "hb",
                                            b.app2(c.int_lt, b.c0(c.int_one), b.c0(c.int_zero)),
                                            |b| {
                                                let hb = b.var("hb");
                                                let a02 = b.shift(a01, 0, 1);
                                                let z = b.c0(c.int_zero);
                                                let one = b.c0(c.int_one);
                                                // 0 <= 1 and 1 < 0 -> 0 < 0
                                                let le_01 = zero_le_nonneg(
                                                    b,
                                                    c,
                                                    o,
                                                    b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                );
                                                let lt_00 = b.apps(b.c0(o.int_le_lt_trans), &[z, one, z, le_01, hb]);
                                                let absurd = b.app2(o.int_lt_irrefl, z, lt_00);
                                                let sa0 = b.app1(c.nat_succ, a02);
                                                let target = b.app2(
                                                    c.int_lt,
                                                    b.app1(c.int_nonneg, b.app2(d.nat_div, sa0, b.c0(c.nat_zero))),
                                                    b.app1(c.int_nonneg, sa0),
                                                );
                                                b.empty_elim(target, absurd)
                                            },
                                        );
                                        let nb_s = b.lam("m1", n, |b| {
                                            let m1 = b.var("m1");
                                            let a02 = b.shift(a01, 0, 1);
                                            let sa0 = b.app1(c.nat_succ, a02);
                                            let nsa0 = b.app1(c.int_nonneg, sa0);
                                            let ih1_ty = b.arrow(
                                                b.app2(c.int_lt, b.c0(c.int_one), b.app1(c.int_nonneg, m1)),
                                                b.app2(
                                                    c.int_lt,
                                                    b.app1(c.int_nonneg, b.app2(d.nat_div, sa0, m1)),
                                                    nsa0,
                                                ),
                                            );
                                            b.lam("_ih1", ih1_ty, |b| {
                                                let m1 = b.var("m1");
                                                let a03 = b.shift(a01, 0, 2);
                                                let motive_m1 = b.lam("dd", n, |b| {
                                                    let dd = b.var("dd");
                                                    let a04 = b.shift(a03, 0, 1);
                                                    let sa0 = b.app1(c.nat_succ, a04);
                                                    let nsa0 = b.app1(c.int_nonneg, sa0);
                                                    let sdd = b.app1(c.nat_succ, dd);
                                                    b.arrow(
                                                        b.app2(c.int_lt, b.c0(c.int_one), b.app1(c.int_nonneg, sdd)),
                                                        b.app2(
                                                            c.int_lt,
                                                            b.app1(c.int_nonneg, b.app2(d.nat_div, sa0, sdd)),
                                                            nsa0,
                                                        ),
                                                    )
                                                });
                                                let m1_0 = b.lam(
                                                    "hb",
                                                    b.app2(c.int_lt, b.c0(c.int_one), b.c0(c.int_one)),
                                                    |b| {
                                                        let hb = b.var("hb");
                                                        let a04 = b.shift(a03, 0, 1);
                                                        let absurd = b.app2(o.int_lt_irrefl, b.c0(c.int_one), hb);
                                                        let sa0 = b.app1(c.nat_succ, a04);
                                                        let target = b.app2(
                                                            c.int_lt,
                                                            b.app1(
                                                                c.int_nonneg,
                                                                b.app2(d.nat_div, sa0, b.app1(c.nat_succ, b.c0(c.nat_zero))),
                                                            ),
                                                            b.app1(c.int_nonneg, sa0),
                                                        );
                                                        b.empty_elim(target, absurd)
                                                    },
                                                );
                                                let m1_s = b.lam("d2", n, |b| {
                                                    let d2 = b.var("d2");
                                                    let a04 = b.shift(a03, 0, 1);
                                                    let sa0 = b.app1(c.nat_succ, a04);
                                                    let nsa0 = b.app1(c.int_nonneg, sa0);
                                                    let sd2 = b.app1(c.nat_succ, d2);
                                                    let ih2_ty = b.arrow(
                                                        b.app2(c.int_lt, b.c0(c.int_one), b.app1(c.int_nonneg, sd2)),
                                                        b.app2(
                                                            c.int_lt,
                                                            b.app1(c.int_nonneg, b.app2(d.nat_div, sa0, sd2)),
                                                            nsa0,
                                                        ),
                                                    );
                                                    b.lam("_ih2", ih2_ty, |b| {
                                                        let d2 = b.var("d2");
                                                        let ssd2 = b.app1(c.nat_succ, b.app1(c.nat_succ, d2));
                                                        let hb_ty = b.app2(
                                                            c.int_lt,
                                                            b.c0(c.int_one),
                                                            b.app1(c.int_nonneg, ssd2),
                                                        );
                                                        b.lam("_hb", hb_ty, |b| {
                                                            // Main case: a = Succ a0, b = Succ (Succ d2).
                                                            // Let q = nat_div (Succ a0) (Succ (Succ d2)), r = nat_rem ...
                                                            // Case split on q:
                                                            // - q = 0: 0 < Succ a0 via witness a0!
                                                            // - q = Succ q0: q*(2 + d2) + r = (q + 1) + (q0 + q*d2 + r) = Succ a0!
                                                            let d2 = b.var("d2");
                                                            let a06 = b.shift(a03, 0, 3);
                                                            let sa0 = b.app1(c.nat_succ, a06);
                                                            let nsa0 = b.app1(c.int_nonneg, sa0);
                                                            let sd2 = b.app1(c.nat_succ, d2);
                                                            let ssd2 = b.app1(c.nat_succ, sd2);
                                                            let q_val = b.app2(d.nat_div, sa0, ssd2);
                                                            let r_val = b.app2(d.nat_rem, sa0, ssd2);
                                                            let eq_base = nonneg_div_rem_int(
                                                                b,
                                                                c,
                                                                o,
                                                                m,
                                                                d,
                                                                nat_div_rem_spec,
                                                                sa0,
                                                                ssd2,
                                                            );
                                                            let q_motive = b.lam("qv", n, |b| {
                                                                let qv = b.var("qv");
                                                                let nsa0_1 = b.shift(nsa0, 0, 1);
                                                                let ssd2_1 = b.shift(ssd2, 0, 1);
                                                                let r_1 = b.shift(r_val, 0, 1);
                                                                let eq_ty = b.id(
                                                                    i,
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.app2(
                                                                            c.int_mul,
                                                                            b.app1(c.int_nonneg, qv),
                                                                            b.app1(c.int_nonneg, ssd2_1),
                                                                        ),
                                                                        b.app1(c.int_nonneg, r_1),
                                                                    ),
                                                                    nsa0_1,
                                                                );
                                                                b.arrow(
                                                                    eq_ty,
                                                                    b.app2(c.int_lt, b.app1(c.int_nonneg, qv), nsa0_1),
                                                                )
                                                            });
                                    let q_z = b.lam(
                                        "_eq",
                                                                b.id(
                                                                    i,
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.app2(
                                                                            c.int_mul,
                                                                            b.c0(c.int_zero),
                                                                            b.app1(c.int_nonneg, ssd2),
                                                                        ),
                                                                        b.app1(c.int_nonneg, r_val),
                                                                    ),
                                                                    nsa0,
                                                                ),
                                                                |b| {
                                                                    let a07 = b.shift(a06, 0, 1);
                                                                    let z = b.c0(c.int_zero);
                                                                    let one = b.c0(c.int_one);
                                                                    let na0 = b.app1(c.int_nonneg, a07);
                                                                    let nsa0 = b.app1(c.int_nonneg, b.app1(c.nat_succ, a07));
                                                                    let lhs = b.app2(c.int_add, b.app2(c.int_add, z, one), na0);
                                                                    let s1 = b.app2(c.int_add, one, na0);
                                                                    let add_na0_r = b.lam("_x", i, |b| {
                                                                        b.app2(c.int_add, b.var("_x"), b.shift(na0, 0, 1))
                                                                    });
                                                                    let e1 = b.cong(
                                                                        i,
                                                                        i,
                                                                        add_na0_r,
                                                                        b.app2(c.int_add, z, one),
                                                                        one,
                                                                        b.app1(o.int_add_zero_left, one),
                                                                    );
                                                                    let e2 = b.app2(
                                                                        o.int_add_nonneg_add,
                                                                        b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                                        a07,
                                                                    );
                                                                    let eq = b.trans(i, lhs, s1, nsa0, e1, e2);
                                                                    b.ascribe(b.app2(c.int_lt, z, nsa0), b.pair(a07, eq))
                                                                },
                                                            );
                                                            let q_s = b.lam("q0", n, |b| {
                                                                let q0 = b.var("q0");
                                                                let nsa0_1 = b.shift(nsa0, 0, 1);
                                                                let ssd2_1 = b.shift(ssd2, 0, 1);
                                                                let r_1 = b.shift(r_val, 0, 1);
                                                                let ih_ty = b.arrow(
                                                                    b.id(
                                                                        i,
                                                                        b.app2(
                                                                            c.int_add,
                                                                            b.app2(
                                                                                c.int_mul,
                                                                                b.app1(c.int_nonneg, q0),
                                                                                b.app1(c.int_nonneg, ssd2_1),
                                                                            ),
                                                                            b.app1(c.int_nonneg, r_1),
                                                                        ),
                                                                        nsa0_1,
                                                                    ),
                                                                    b.app2(c.int_lt, b.app1(c.int_nonneg, q0), nsa0_1),
                                                                );
                                                                b.lam("_ihq", ih_ty, |b| {
                                                                    let q0 = b.var("q0");
                                                                    let sq0 = b.app1(c.nat_succ, q0);
                                                                    let nsq0 = b.app1(c.int_nonneg, sq0);
                                                                    let nsa0_2 = b.shift(nsa0, 0, 2);
                                                                    let ssd2_2 = b.shift(ssd2, 0, 2);
                                                                    let r_2 = b.shift(r_val, 0, 2);
                                                                    let heq_ty = b.id(
                                                                        i,
                                                                        b.app2(
                                                                            c.int_add,
                                                                            b.app2(
                                                                                c.int_mul,
                                                                                nsq0,
                                                                                b.app1(c.int_nonneg, ssd2_2),
                                                                            ),
                                                                            b.app1(c.int_nonneg, r_2),
                                                                        ),
                                                                        nsa0_2,
                                                                    );
                                                                    b.lam("heq", heq_ty, |b| {
                                                                        // Goal: int_lt (NonNeg (Succ q0)) (NonNeg (Succ a0))
                                                                        // i.e. Σ w. (nsq0 + 1) + NonNeg w = nsa0
                                                                        // Choose w = q0 + (sq0 * d2 + r)
                                                                        let q0 = b.var("q0");
                                                                        let heq = b.var("heq");
                                                                        let d2_3 = b.shift(d2, 0, 3);
                                                                        let r_3 = b.shift(r_val, 0, 3);
                                                                        let nsa0_3 = b.shift(nsa0, 0, 3);
                                                                        let sq0 = b.app1(c.nat_succ, q0);
                                                                        let nq0 = b.app1(c.int_nonneg, q0);
                                                                        let nsq0 = b.app1(c.int_nonneg, sq0);
                                                                        let nd2 = b.app1(c.int_nonneg, d2_3);
                                                                        let nsd2 = b.app1(c.int_nonneg, b.app1(c.nat_succ, d2_3));
                                                                        let nssd2 = b.app1(
                                                                            c.int_nonneg,
                                                                            b.app1(c.nat_succ, b.app1(c.nat_succ, d2_3)),
                                                                        );
                                                                        let nr = b.app1(c.int_nonneg, r_3);
                                                                        let one = b.c0(c.int_one);
                                                                        let qd = b.app2(c.nat_mul, sq0, d2_3);
                                                                        let nqd = b.app1(c.int_nonneg, qd);
                                                                        let qd_r = b.app2(c.nat_add, qd, r_3);
                                                                        let nqd_r = b.app1(c.int_nonneg, qd_r);
                                                                        let w = b.app2(c.nat_add, q0, qd_r);
                                                                        let nw = b.app1(c.int_nonneg, w);
                                                                        let q_plus_1 = b.app2(c.int_add, nsq0, one);
                                                                        let lhs = b.app2(c.int_add, q_plus_1, nw);
                                                                        // Step 1: (nsq0 + 1) + NonNeg (q0 + (qd + r))
                                                                        //       = (nsq0 + 1) + (nq0 + nqd_r)
                                                                        let s1 = b.app2(c.int_add, q_plus_1, b.app2(c.int_add, nq0, nqd_r));
                                                                        // Step 2: = ((nsq0 + 1) + nq0) + nqd_r
                                                                        let s2 = b.app2(c.int_add, b.app2(c.int_add, q_plus_1, nq0), nqd_r);
                                                                        // Step 3: = (nsq0 + (1 + nq0)) + nqd_r
                                                                        let s3 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, nsq0, b.app2(c.int_add, one, nq0)),
                                                                            nqd_r,
                                                                        );
                                                                        // Step 4: = (nsq0 + nsq0) + nqd_r
                                                                        let s4 = b.app2(c.int_add, b.app2(c.int_add, nsq0, nsq0), nqd_r);
                                                                        // Step 5: = (nsq0 + nsq0) + (nqd + nr)
                                                                        let s5 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, nsq0, nsq0),
                                                                            b.app2(c.int_add, nqd, nr),
                                                                        );
                                                                        // Step 6: = ((nsq0 + nsq0) + nqd) + nr
                                                                        let s6 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, b.app2(c.int_add, nsq0, nsq0), nqd),
                                                                            nr,
                                                                        );
                                                                        // Step 7: = (nqd + (nsq0 + nsq0)) + nr
                                                                        let s7 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, nqd, b.app2(c.int_add, nsq0, nsq0)),
                                                                            nr,
                                                                        );
                                                                        // Step 8: = ((nqd + nsq0) + nsq0) + nr
                                                                        let s8 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, b.app2(c.int_add, nqd, nsq0), nsq0),
                                                                            nr,
                                                                        );
                                                                        // Step 9: = ((mul nsq0 nd2 + nsq0) + nsq0) + nr
                                                                        let mul_d2 = b.app2(c.int_mul, nsq0, nd2);
                                                                        let s9 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, b.app2(c.int_add, mul_d2, nsq0), nsq0),
                                                                            nr,
                                                                        );
                                                                        // Step 10: = (mul nsq0 nsd2 + nsq0) + nr
                                                                        let mul_sd2 = b.app2(c.int_mul, nsq0, nsd2);
                                                                        let s10 = b.app2(
                                                                            c.int_add,
                                                                            b.app2(c.int_add, mul_sd2, nsq0),
                                                                            nr,
                                                                        );
                                                                        // Step 11: = mul nsq0 nssd2 + nr
                                                                        let s11 = b.app2(c.int_add, b.app2(c.int_mul, nsq0, nssd2), nr);
                                                                        let add_qp1 = b.lam("_z", i, |b| {
                                                                            b.app2(c.int_add, b.shift(q_plus_1, 0, 1), b.var("_z"))
                                                                        });
                                                                        let add_nqdr_r = b.lam("_z", i, |b| {
                                                                            b.app2(c.int_add, b.var("_z"), b.shift(nqd_r, 0, 1))
                                                                        });
                                                                        let add_nsq0_l = b.lam("_z", i, |b| {
                                                                            b.app2(c.int_add, b.shift(nsq0, 0, 1), b.var("_z"))
                                                                        });
                                                                        let add_qq = b.lam("_z", i, |b| {
                                                                            b.app2(
                                                                                c.int_add,
                                                                                b.shift(b.app2(c.int_add, nsq0, nsq0), 0, 1),
                                                                                b.var("_z"),
                                                                            )
                                                                        });
                                                                        let add_nr_r = b.lam("_z", i, |b| {
                                                                            b.app2(c.int_add, b.var("_z"), b.shift(nr, 0, 1))
                                                                        });
                                                                        let add_nsq0_r = b.lam("_z", i, |b| {
                                                                            b.app2(c.int_add, b.var("_z"), b.shift(nsq0, 0, 1))
                                                                        });
                                                                        let e1 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_qp1,
                                                                            nw,
                                                                            b.app2(c.int_add, nq0, nqd_r),
                                                                            b.sym(
                                                                                i,
                                                                                b.app2(c.int_add, nq0, nqd_r),
                                                                                nw,
                                                                                b.app2(o.int_add_nonneg_add, q0, qd_r),
                                                                            ),
                                                                        );
                                                                        let e2 = b.sym(
                                                                            i,
                                                                            s2,
                                                                            s1,
                                                                            b.apps(b.c0(o.int_add_assoc), &[q_plus_1, nq0, nqd_r]),
                                                                        );
                                                                        let e3 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nqdr_r,
                                                                            b.app2(c.int_add, q_plus_1, nq0),
                                                                            b.app2(c.int_add, nsq0, b.app2(c.int_add, one, nq0)),
                                                                            b.apps(b.c0(o.int_add_assoc), &[nsq0, one, nq0]),
                                                                        );
                                                                        let one_plus_q0 = b.app2(
                                                                            o.int_add_nonneg_add,
                                                                            b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                                            q0,
                                                                        );
                                                                        let e4 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nqdr_r,
                                                                            b.app2(c.int_add, nsq0, b.app2(c.int_add, one, nq0)),
                                                                            b.app2(c.int_add, nsq0, nsq0),
                                                                            b.cong(
                                                                                i,
                                                                                i,
                                                                                add_nsq0_l,
                                                                                b.app2(c.int_add, one, nq0),
                                                                                nsq0,
                                                                                one_plus_q0,
                                                                            ),
                                                                        );
                                                                        let e5 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_qq,
                                                                            nqd_r,
                                                                            b.app2(c.int_add, nqd, nr),
                                                                            b.sym(
                                                                                i,
                                                                                b.app2(c.int_add, nqd, nr),
                                                                                nqd_r,
                                                                                b.app2(o.int_add_nonneg_add, qd, r_3),
                                                                            ),
                                                                        );
                                                                        let e6 = b.sym(
                                                                            i,
                                                                            s6,
                                                                            s5,
                                                                            b.apps(
                                                                                b.c0(o.int_add_assoc),
                                                                                &[b.app2(c.int_add, nsq0, nsq0), nqd, nr],
                                                                            ),
                                                                        );
                                                                        let e7 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nr_r,
                                                                            b.app2(c.int_add, b.app2(c.int_add, nsq0, nsq0), nqd),
                                                                            b.app2(c.int_add, nqd, b.app2(c.int_add, nsq0, nsq0)),
                                                                            b.app2(o.int_add_comm, b.app2(c.int_add, nsq0, nsq0), nqd),
                                                                        );
                                                                        let e8 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nr_r,
                                                                            b.app2(c.int_add, nqd, b.app2(c.int_add, nsq0, nsq0)),
                                                                            b.app2(c.int_add, b.app2(c.int_add, nqd, nsq0), nsq0),
                                                                            b.sym(
                                                                                i,
                                                                                b.app2(c.int_add, b.app2(c.int_add, nqd, nsq0), nsq0),
                                                                                b.app2(c.int_add, nqd, b.app2(c.int_add, nsq0, nsq0)),
                                                                                b.apps(b.c0(o.int_add_assoc), &[nqd, nsq0, nsq0]),
                                                                            ),
                                                                        );
                                                                        let e9 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nr_r,
                                                                            b.app2(c.int_add, b.app2(c.int_add, nqd, nsq0), nsq0),
                                                                            b.app2(c.int_add, b.app2(c.int_add, mul_d2, nsq0), nsq0),
                                                                            b.cong(
                                                                                i,
                                                                                i,
                                                                                add_nsq0_r,
                                                                                b.app2(c.int_add, nqd, nsq0),
                                                                                b.app2(c.int_add, mul_d2, nsq0),
                                                                                b.cong(
                                                                                    i,
                                                                                    i,
                                                                                    add_nsq0_r,
                                                                                    nqd,
                                                                                    mul_d2,
                                                                                    b.sym(
                                                                                        i,
                                                                                        mul_d2,
                                                                                        nqd,
                                                                                        b.app2(m.int_mul_nonneg_nat, sq0, d2_3),
                                                                                    ),
                                                                                ),
                                                                            ),
                                                                        );
                                                                        let e10 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nr_r,
                                                                            b.app2(c.int_add, b.app2(c.int_add, mul_d2, nsq0), nsq0),
                                                                            b.app2(c.int_add, mul_sd2, nsq0),
                                                                            b.cong(
                                                                                i,
                                                                                i,
                                                                                add_nsq0_r,
                                                                                b.app2(c.int_add, mul_d2, nsq0),
                                                                                mul_sd2,
                                                                                b.sym(
                                                                                    i,
                                                                                    mul_sd2,
                                                                                    b.app2(c.int_add, mul_d2, nsq0),
                                                                                    b.app2(m.int_mul_succ_right, nsq0, nd2),
                                                                                ),
                                                                            ),
                                                                        );
                                                                        let e11 = b.cong(
                                                                            i,
                                                                            i,
                                                                            add_nr_r,
                                                                            b.app2(c.int_add, mul_sd2, nsq0),
                                                                            b.app2(c.int_mul, nsq0, nssd2),
                                                                            b.sym(
                                                                                i,
                                                                                b.app2(c.int_mul, nsq0, nssd2),
                                                                                b.app2(c.int_add, mul_sd2, nsq0),
                                                                                b.app2(m.int_mul_succ_right, nsq0, nsd2),
                                                                            ),
                                                                        );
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
                                                                                (s8, e8),
                                                                                (s9, e9),
                                                                                (s10, e10),
                                                                                (s11, e11),
                                                                                (nsa0_3, heq),
                                                                            ],
                                                                        );
                                                                        b.ascribe(b.app2(c.int_lt, nsq0, nsa0_3), b.pair(w, eq))
                                                                    })
                                                                })
                                                            });
                                                            let fn_q = b.apps(nrec, &[q_motive, q_z, q_s, q_val]);
                                                            b.apps(fn_q, &[eq_base])
                                                        })
                                                    })
                                                });
                                                b.apps(nrec, &[motive_m1, m1_0, m1_s, m1])
                                            })
                                        });
                                        b.apps(nrec, &[motive_nb, nb_0, nb_s, nb])
                                    });
                                    let b_negsucc = b.lam("nb", n, |b| {
                                        let a01 = b.shift(a0, 0, 1);
                                        let nb = b.var("nb");
                                        let nnb = b.app1(c.int_negsucc, nb);
                                        b.lam("hb", b.app2(c.int_lt, b.c0(c.int_one), nnb), |b| {
                                            let nb = b.var("nb");
                                            let hb = b.var("hb");
                                            let a02 = b.shift(a01, 0, 1);
                                            let z = b.c0(c.int_zero);
                                            let one = b.c0(c.int_one);
                                            let nnb = b.app1(c.int_negsucc, nb);
                                            let le_01 = zero_le_nonneg(
                                                b,
                                                c,
                                                o,
                                                b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                            );
                                            let lt_0 = b.apps(b.c0(o.int_le_lt_trans), &[z, one, nnb, le_01, hb]);
                                            let le_0 = b.apps(b.c0(o.int_lt_to_le), &[z, nnb, lt_0]);
                                            let absurd = zero_le_negsucc_absurd(b, c, o, nb, le_0);
                                            let nsa0 = b.app1(c.int_nonneg, b.app1(c.nat_succ, a02));
                                            b.empty_elim(b.app2(c.int_lt, b.app2(d.int_quot, nsa0, nnb), nsa0), absurd)
                                        })
                                    });
                                    b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb4])
                                })
                            })
                        });
                        b.apps(nrec, &[motive_na, na_z, na_s, na])
                    });
                    let a_negsucc = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let nna = b.app1(c.int_negsucc, na);
                        b.lam("ha", b.app2(c.int_lt, b.c0(c.int_zero), nna), |b| {
                            let bb2 = b.shift(bb1, 0, 1);
                            b.lam("_hb", b.app2(c.int_lt, b.c0(c.int_one), bb2), |b| {
                                let na = b.var("na");
                                let ha = b.var("ha");
                                let bb3 = b.shift(bb1, 0, 2);
                                let z = b.c0(c.int_zero);
                                let nna = b.app1(c.int_negsucc, na);
                                let le_0 = b.apps(b.c0(o.int_lt_to_le), &[z, nna, ha]);
                                let absurd = zero_le_negsucc_absurd(b, c, o, na, le_0);
                                b.empty_elim(b.app2(c.int_lt, b.app2(d.int_quot, nna, bb3), nna), absurd)
                            })
                        })
                    });
                    b.apps(irec, &[motive_a, a_nonneg, a_negsucc, a])
                })
            })
        },
    )?;

    // 14. int_div_bound_nonneg : Π(a b : Int). int_le int_zero a -> int_le (int_mul (int_quot a b) b) a
    let int_div_bound_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_le, b.c0(c.int_zero), a),
                        b.app2(
                            c.int_le,
                            b.app2(c.int_mul, b.app2(d.int_quot, a, bb), bb),
                            a,
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let z = b.c0(c.int_zero);
                    b.lam("ha", b.app2(c.int_le, z, a), |b| {
                        let a = b.var("a");
                        let bb = b.var("b");
                        let ha = b.var("ha");
                        let z = b.c0(c.int_zero);
                        let rem = b.app2(d.int_rem, a, bb);
                        let qb = b.app2(c.int_mul, b.app2(d.int_quot, a, bb), bb);
                        let h_rem = b.apps(b.c0(int_rem_nonneg), &[a, bb, ha]);
                        let w = b.fst(h_rem);
                        let eq_z_w = b.snd(h_rem);
                        let nw = b.app1(c.int_nonneg, w);
                        let nw_eq_rem = b.trans(
                            i,
                            nw,
                            b.app2(c.int_add, z, nw),
                            rem,
                            b.sym(
                                i,
                                b.app2(c.int_add, z, nw),
                                nw,
                                b.app1(o.int_add_zero_left, nw),
                            ),
                            eq_z_w,
                        );
                        let add_qb = b.lam("_x", i, |b| {
                            b.app2(c.int_add, b.shift(qb, 0, 1), b.var("_x"))
                        });
                        let e1 = b.cong(i, i, add_qb, nw, rem, nw_eq_rem);
                        let e2 = b.app2(int_quot_rem_eq, a, bb);
                        let eq = b.trans(
                            i,
                            b.app2(c.int_add, qb, nw),
                            b.app2(c.int_add, qb, rem),
                            a,
                            e1,
                            e2,
                        );
                        b.ascribe(b.app2(c.int_le, qb, a), b.pair(w, eq))
                    })
                })
            })
        },
    )?;

    // 15. int_div_bound_nonpos : Π(a b : Int). int_le a int_zero -> int_le a (int_mul (int_quot a b) b)
    let int_div_bound_nonpos = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_le, a, b.c0(c.int_zero)),
                        b.app2(
                            c.int_le,
                            a,
                            b.app2(c.int_mul, b.app2(d.int_quot, a, bb), bb),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let z = b.c0(c.int_zero);
                    b.lam("ha", b.app2(c.int_le, a, z), |b| {
                        let a = b.var("a");
                        let bb = b.var("b");
                        let ha = b.var("ha");
                        let z = b.c0(c.int_zero);
                        let rem = b.app2(d.int_rem, a, bb);
                        let qb = b.app2(c.int_mul, b.app2(d.int_quot, a, bb), bb);
                        let h_rem = b.apps(b.c0(int_rem_nonpos), &[a, bb, ha]);
                        let w = b.fst(h_rem);
                        let eq_rem_w = b.snd(h_rem); // rem + NonNeg w = 0
                        let nw = b.app1(c.int_nonneg, w);
                        let lhs = b.app2(c.int_add, a, nw);
                        let s1 = b.app2(c.int_add, b.app2(c.int_add, qb, rem), nw);
                        let s2 = b.app2(c.int_add, qb, b.app2(c.int_add, rem, nw));
                        let s3 = b.app2(c.int_add, qb, z);
                        let add_nw_r = b.lam("_x", i, |b| {
                            b.app2(c.int_add, b.var("_x"), b.shift(nw, 0, 1))
                        });
                        let add_qb_l = b.lam("_x", i, |b| {
                            b.app2(c.int_add, b.shift(qb, 0, 1), b.var("_x"))
                        });
                        let e1 = b.cong(
                            i,
                            i,
                            add_nw_r,
                            a,
                            b.app2(c.int_add, qb, rem),
                            b.sym(
                                i,
                                b.app2(c.int_add, qb, rem),
                                a,
                                b.app2(int_quot_rem_eq, a, bb),
                            ),
                        );
                        let e2 = b.apps(b.c0(o.int_add_assoc), &[qb, rem, nw]);
                        let e3 = b.cong(i, i, add_qb_l, b.app2(c.int_add, rem, nw), z, eq_rem_w);
                        let e4 = b.app1(o.int_add_zero_right, qb);
                        let eq = b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (s3, e3), (qb, e4)]);
                        b.ascribe(b.app2(c.int_le, a, qb), b.pair(w, eq))
                    })
                })
            })
        },
    )?;

    // 16. nat_rem_lt : Π(a dd : Nat). int_lt (NonNeg (nat_rem a (S dd))) (NonNeg (S dd))
    let nat_rem_lt = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("dd", n, |b| {
                    let a = b.var("a");
                    let sdd = b.app1(c.nat_succ, b.var("dd"));
                    b.app2(
                        c.int_lt,
                        b.app1(c.int_nonneg, b.app2(d.nat_rem, a, sdd)),
                        b.app1(c.int_nonneg, sdd),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let zero_lt_succ = |b: &Builder<'_>, dd: TermHandle| -> TermHandle {
                let z = b.c0(c.int_zero);
                let one = b.c0(c.int_one);
                let ndd = b.app1(c.int_nonneg, dd);
                let nsdd = b.app1(c.int_nonneg, b.app1(c.nat_succ, dd));
                let add_ndd_r = b.lam("_x", i, |b| {
                    b.app2(c.int_add, b.var("_x"), b.shift(ndd, 0, 1))
                });
                let e1 = b.cong(
                    i,
                    i,
                    add_ndd_r,
                    b.app2(c.int_add, z, one),
                    one,
                    b.app1(o.int_add_zero_left, one),
                );
                let e2 = b.app2(
                    o.int_add_nonneg_add,
                    b.app1(c.nat_succ, b.c0(c.nat_zero)),
                    dd,
                );
                let eq = b.trans(
                    i,
                    b.app2(c.int_add, b.app2(c.int_add, z, one), ndd),
                    b.app2(c.int_add, one, ndd),
                    nsdd,
                    e1,
                    e2,
                );
                b.ascribe(b.app2(c.int_lt, z, nsdd), b.pair(dd, eq))
            };
            b.lam("a", n, |b| {
                b.lam("dd", n, |b| {
                    let a = b.var("a");
                    let dd = b.var("dd");
                    let sdd = b.app1(c.nat_succ, dd);
                    let motive = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let sdd1 = b.shift(sdd, 0, 1);
                        b.app2(
                            c.int_lt,
                            b.app1(c.int_nonneg, b.app2(d.nat_rem, k, sdd1)),
                            b.app1(c.int_nonneg, sdd1),
                        )
                    });
                    let z = zero_lt_succ(b, dd);
                    let s = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let sdd1 = b.shift(sdd, 0, 1);
                        let ih_ty = b.app2(
                            c.int_lt,
                            b.app1(c.int_nonneg, b.app2(d.nat_rem, k, sdd1)),
                            b.app1(c.int_nonneg, sdd1),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let k = b.var("k");
                            let ih = b.var("ih");
                            let dd2 = b.shift(dd, 0, 2);
                            let sdd2 = b.shift(sdd, 0, 2);
                            let r = b.app2(d.nat_rem, k, sdd2);
                            let sr = b.app1(c.nat_succ, r);
                            let eq_bool = b.app2(cmp.nat_eq_bool, sr, sdd2);
                            let cm_n = b.lam("_", two, |_| n);
                            let case_motive = b.lam("t", two, |b| {
                                let t = b.var("t");
                                let eq_b = b.shift(eq_bool, 0, 1);
                                let sr1 = b.shift(sr, 0, 1);
                                let sdd3 = b.shift(sdd2, 0, 1);
                                let cm1 = b.shift(cm_n, 0, 1);
                                let rem = b.case_two(cm1, sr1, b.c0(c.nat_zero), t);
                                b.arrow(
                                    b.id(two, eq_b, t),
                                    b.app2(
                                        c.int_lt,
                                        b.app1(c.int_nonneg, rem),
                                        b.app1(c.int_nonneg, sdd3),
                                    ),
                                )
                            });
                            let zero_branch = b.lam("h", b.id(two, eq_bool, b.two_zero()), |b| {
                                // ih gives (w, (NonNeg r + 1) + NonNeg w = NonNeg sdd).
                                // Case split on w:
                                // - w = 0: NonNeg (Succ r) = NonNeg sdd -> Succ r = sdd -> nat_eq_bool = 1 != 0!
                                // - w = Succ w': (NonNeg (Succ r) + 1) + NonNeg w' = NonNeg sdd!
                                let ih1 = b.shift(ih, 0, 1);
                                let h = b.var("h");
                                let r1 = b.shift(r, 0, 1);
                                let sr1 = b.shift(sr, 0, 1);
                                let sdd3 = b.shift(sdd2, 0, 1);
                                let w_val = b.fst(ih1);
                                let w_eq = b.snd(ih1);
                                let one = b.c0(c.int_one);
                                let w_motive = b.lam("w", n, |b| {
                                    let w = b.var("w");
                                    let r2 = b.shift(r1, 0, 1);
                                    let sr2 = b.shift(sr1, 0, 1);
                                    let sdd4 = b.shift(sdd3, 0, 1);
                                    let eq_ty = b.id(
                                        i,
                                        b.app2(
                                            c.int_add,
                                            b.app2(c.int_add, b.app1(c.int_nonneg, r2), one),
                                            b.app1(c.int_nonneg, w),
                                        ),
                                        b.app1(c.int_nonneg, sdd4),
                                    );
                                    b.arrow(
                                        eq_ty,
                                        b.app2(
                                            c.int_lt,
                                            b.app1(c.int_nonneg, sr2),
                                            b.app1(c.int_nonneg, sdd4),
                                        ),
                                    )
                                });
                                let w_z = b.lam(
                                    "ew",
                                    b.id(
                                        i,
                                        b.app2(
                                            c.int_add,
                                            b.app2(c.int_add, b.app1(c.int_nonneg, r1), one),
                                            b.c0(c.int_zero),
                                        ),
                                        b.app1(c.int_nonneg, sdd3),
                                    ),
                                    |b| {
                                        let ew = b.var("ew");
                                        let r2 = b.shift(r1, 0, 1);
                                        let sr2 = b.shift(sr1, 0, 1);
                                        let sdd4 = b.shift(sdd3, 0, 1);
                                        let h1 = b.shift(h, 0, 1);
                                        let nr = b.app1(c.int_nonneg, r2);
                                        let nsr = b.app1(c.int_nonneg, sr2);
                                        let nsdd = b.app1(c.int_nonneg, sdd4);
                                        // nsr = nr + 1 = (nr + 1) + 0 = nsdd
                                        let nr1 = b.app2(c.int_add, nr, one);
                                        // nr + 1 = NonNeg (nat_add r 1) = NonNeg (Succ r)
                                        let nr_plus_1 = b.trans(
                                            i,
                                            nr1,
                                            b.app1(
                                                c.int_nonneg,
                                                b.app2(
                                                    c.nat_add,
                                                    r2,
                                                    b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                ),
                                            ),
                                            nsr,
                                            b.app2(
                                                o.int_add_nonneg_add,
                                                r2,
                                                b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                            ),
                                            b.cong(
                                                n,
                                                i,
                                                b.c0(c.int_nonneg),
                                                b.app2(
                                                    c.nat_add,
                                                    r2,
                                                    b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                ),
                                                sr2,
                                                b.trans(
                                                    n,
                                                    b.app2(
                                                        c.nat_add,
                                                        r2,
                                                        b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                    ),
                                                    b.app1(
                                                        c.nat_succ,
                                                        b.app2(c.nat_add, r2, b.c0(c.nat_zero)),
                                                    ),
                                                    sr2,
                                                    b.app2(
                                                        nat_add_succ_right,
                                                        r2,
                                                        b.c0(c.nat_zero),
                                                    ),
                                                    b.cong(
                                                        n,
                                                        n,
                                                        b.c0(c.nat_succ),
                                                        b.app2(c.nat_add, r2, b.c0(c.nat_zero)),
                                                        r2,
                                                        b.app1(nat_add_zero_right, r2),
                                                    ),
                                                ),
                                            ),
                                        );
                                        let nsr_eq_nsdd = b.trans_chain(
                                            i,
                                            nsr,
                                            &[
                                                (nr1, b.sym(i, nr1, nsr, nr_plus_1)),
                                                (
                                                    b.app2(c.int_add, nr1, b.c0(c.int_zero)),
                                                    b.sym(
                                                        i,
                                                        b.app2(c.int_add, nr1, b.c0(c.int_zero)),
                                                        nr1,
                                                        b.app1(o.int_add_zero_right, nr1),
                                                    ),
                                                ),
                                                (nsdd, ew),
                                            ],
                                        );
                                        let sr_eq_sdd = b.cong(
                                            i,
                                            n,
                                            b.c0(d.int_abs_nat),
                                            nsr,
                                            nsdd,
                                            nsr_eq_nsdd,
                                        );
                                        // nat_eq_bool sr sdd = nat_eq_bool sr sr = TwoOne, contradicting h1 : nat_eq_bool sr sdd = TwoZero
                                        let cmp_sr = b.lam("_z", n, |b| {
                                            b.app2(cmp.nat_eq_bool, b.shift(sr2, 0, 1), b.var("_z"))
                                        });
                                        let one_eq_zero = b.trans_chain(
                                            two,
                                            b.two_one(),
                                            &[
                                                (
                                                    b.app2(cmp.nat_eq_bool, sr2, sr2),
                                                    b.sym(
                                                        two,
                                                        b.app2(cmp.nat_eq_bool, sr2, sr2),
                                                        b.two_one(),
                                                        b.app1(cmp.nat_eq_bool_refl, sr2),
                                                    ),
                                                ),
                                                (
                                                    b.app2(cmp.nat_eq_bool, sr2, sdd4),
                                                    b.cong(n, two, cmp_sr, sr2, sdd4, sr_eq_sdd),
                                                ),
                                                (b.two_zero(), h1),
                                            ],
                                        );
                                        let empty = b.empty();
                                        let box_empty = b.boxed(empty);
                                        let disc = b.lam("t", two, |b| {
                                            let t = b.var("t");
                                            let m_t = b.lam("_", two, |b| b.type_n(0));
                                            b.case_two(m_t, box_empty, b.two(), t)
                                        });
                                        let boxed_absurd = b.transport(
                                            two,
                                            disc,
                                            b.two_one(),
                                            b.two_zero(),
                                            one_eq_zero,
                                            b.two_zero(),
                                        );
                                        let box_motive = b.lam("_bx", box_empty, |_| empty);
                                        let box_body = b.lam("_e", empty, |b| b.var("_e"));
                                        let absurd = b.box_elim(box_motive, box_body, boxed_absurd);
                                        b.empty_elim(b.app2(c.int_lt, nsr, nsdd), absurd)
                                    },
                                );
                                let w_s = b.lam("w0", n, |b| {
                                    let w0 = b.var("w0");
                                    let r2 = b.shift(r1, 0, 1);
                                    let sr2 = b.shift(sr1, 0, 1);
                                    let sdd4 = b.shift(sdd3, 0, 1);
                                    let ih_w_ty = b.arrow(
                                        b.id(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app2(c.int_add, b.app1(c.int_nonneg, r2), one),
                                                b.app1(c.int_nonneg, w0),
                                            ),
                                            b.app1(c.int_nonneg, sdd4),
                                        ),
                                        b.app2(
                                            c.int_lt,
                                            b.app1(c.int_nonneg, sr2),
                                            b.app1(c.int_nonneg, sdd4),
                                        ),
                                    );
                                    b.lam("_ihw", ih_w_ty, |b| {
                                        let w0 = b.var("w0");
                                        let r3 = b.shift(r1, 0, 2);
                                        let sdd5 = b.shift(sdd3, 0, 2);
                                        let sw0 = b.app1(c.nat_succ, w0);
                                        let ew_ty = b.id(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app2(c.int_add, b.app1(c.int_nonneg, r3), one),
                                                b.app1(c.int_nonneg, sw0),
                                            ),
                                            b.app1(c.int_nonneg, sdd5),
                                        );
                                        b.lam("ew", ew_ty, |b| {
                                            let w0 = b.var("w0");
                                            let ew = b.var("ew");
                                            let r4 = b.shift(r1, 0, 3);
                                            let sr4 = b.shift(sr1, 0, 3);
                                            let sdd6 = b.shift(sdd3, 0, 3);
                                            let nr = b.app1(c.int_nonneg, r4);
                                            let nsr = b.app1(c.int_nonneg, sr4);
                                            let nw0 = b.app1(c.int_nonneg, w0);
                                            let nsw0 = b.app1(c.int_nonneg, b.app1(c.nat_succ, w0));
                                            let nsdd = b.app1(c.int_nonneg, sdd6);
                                            let nr1 = b.app2(c.int_add, nr, one);
                                            let nr_plus_1 = b.trans(
                                                i,
                                                nr1,
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app2(
                                                        c.nat_add,
                                                        r4,
                                                        b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                    ),
                                                ),
                                                nsr,
                                                b.app2(
                                                    o.int_add_nonneg_add,
                                                    r4,
                                                    b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                ),
                                                b.cong(
                                                    n,
                                                    i,
                                                    b.c0(c.int_nonneg),
                                                    b.app2(
                                                        c.nat_add,
                                                        r4,
                                                        b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                    ),
                                                    sr4,
                                                    b.trans(
                                                        n,
                                                        b.app2(
                                                            c.nat_add,
                                                            r4,
                                                            b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                        ),
                                                        b.app1(
                                                            c.nat_succ,
                                                            b.app2(c.nat_add, r4, b.c0(c.nat_zero)),
                                                        ),
                                                        sr4,
                                                        b.app2(
                                                            nat_add_succ_right,
                                                            r4,
                                                            b.c0(c.nat_zero),
                                                        ),
                                                        b.cong(
                                                            n,
                                                            n,
                                                            b.c0(c.nat_succ),
                                                            b.app2(c.nat_add, r4, b.c0(c.nat_zero)),
                                                            r4,
                                                            b.app1(nat_add_zero_right, r4),
                                                        ),
                                                    ),
                                                ),
                                            );
                                            // (nsr + 1) + nw0 = nsr + (1 + nw0) = nsr + nsw0 = nr1 + nsw0 = nsdd
                                            let lhs =
                                                b.app2(c.int_add, b.app2(c.int_add, nsr, one), nw0);
                                            let t1 =
                                                b.app2(c.int_add, nsr, b.app2(c.int_add, one, nw0));
                                            let t2 = b.app2(c.int_add, nsr, nsw0);
                                            let t3 = b.app2(c.int_add, nr1, nsw0);
                                            let add_nsr_l = b.lam("_z", i, |b| {
                                                b.app2(c.int_add, b.shift(nsr, 0, 1), b.var("_z"))
                                            });
                                            let add_nsw0_r = b.lam("_z", i, |b| {
                                                b.app2(c.int_add, b.var("_z"), b.shift(nsw0, 0, 1))
                                            });
                                            let e1 =
                                                b.apps(b.c0(o.int_add_assoc), &[nsr, one, nw0]);
                                            let e2 = b.cong(
                                                i,
                                                i,
                                                add_nsr_l,
                                                b.app2(c.int_add, one, nw0),
                                                nsw0,
                                                b.app2(
                                                    o.int_add_nonneg_add,
                                                    b.app1(c.nat_succ, b.c0(c.nat_zero)),
                                                    w0,
                                                ),
                                            );
                                            let e3 = b.cong(
                                                i,
                                                i,
                                                add_nsw0_r,
                                                nsr,
                                                nr1,
                                                b.sym(i, nr1, nsr, nr_plus_1),
                                            );
                                            let eq = b.trans_chain(
                                                i,
                                                lhs,
                                                &[(t1, e1), (t2, e2), (t3, e3), (nsdd, ew)],
                                            );
                                            b.ascribe(b.app2(c.int_lt, nsr, nsdd), b.pair(w0, eq))
                                        })
                                    })
                                });
                                let fn_w = b.apps(nrec, &[w_motive, w_z, w_s, w_val]);
                                b.apps(fn_w, &[w_eq])
                            });
                            let one_branch = b.lam("_h", b.id(two, eq_bool, b.two_one()), |b| {
                                zero_lt_succ(b, b.shift(dd2, 0, 1))
                            });
                            let branched =
                                b.case_two(case_motive, zero_branch, one_branch, eq_bool);
                            b.apps(branched, &[b.refl(two, eq_bool)])
                        })
                    });
                    b.apps(nrec, &[motive, z, s, a])
                })
            })
        },
    )?;

    // 17. int_rem_lt_pos : Π(a b : Int). int_lt int_zero b -> int_lt (int_rem a b) b
    let int_rem_lt_pos = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_lt, b.c0(c.int_zero), bb),
                        b.app2(c.int_lt, b.app2(d.int_rem, a, bb), bb),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive_a = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let bb1 = b.shift(bb, 0, 1);
                        b.arrow(
                            b.app2(c.int_lt, b.c0(c.int_zero), bb1),
                            b.app2(c.int_lt, b.app2(d.int_rem, x, bb1), bb1),
                        )
                    });
                    let a_nonneg = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let motive_b = b.lam("y", i, |b| {
                            let y = b.var("y");
                            let na1 = b.shift(na, 0, 1);
                            b.arrow(
                                b.app2(c.int_lt, b.c0(c.int_zero), y),
                                b.app2(
                                    c.int_lt,
                                    b.app2(d.int_rem, b.app1(c.int_nonneg, na1), y),
                                    y,
                                ),
                            )
                        });
                        let b_nonneg = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let motive_nb = b.lam("k", n, |b| {
                                let k = b.var("k");
                                let na2 = b.shift(na1, 0, 1);
                                b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, k)),
                                    b.app2(
                                        c.int_lt,
                                        b.app1(c.int_nonneg, b.app2(d.nat_rem, na2, k)),
                                        b.app1(c.int_nonneg, k),
                                    ),
                                )
                            });
                            let nb_z = b.lam(
                                "hb",
                                b.app2(c.int_lt, b.c0(c.int_zero), b.c0(c.int_zero)),
                                |b| {
                                    let hb = b.var("hb");
                                    let na2 = b.shift(na1, 0, 1);
                                    let absurd = b.app2(o.int_lt_irrefl, b.c0(c.int_zero), hb);
                                    b.empty_elim(
                                        b.app2(
                                            c.int_lt,
                                            b.app1(
                                                c.int_nonneg,
                                                b.app2(d.nat_rem, na2, b.c0(c.nat_zero)),
                                            ),
                                            b.c0(c.int_zero),
                                        ),
                                        absurd,
                                    )
                                },
                            );
                            let nb_s = b.lam("dd", n, |b| {
                                let dd = b.var("dd");
                                let na2 = b.shift(na1, 0, 1);
                                let ih_ty = b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, dd)),
                                    b.app2(
                                        c.int_lt,
                                        b.app1(c.int_nonneg, b.app2(d.nat_rem, na2, dd)),
                                        b.app1(c.int_nonneg, dd),
                                    ),
                                );
                                b.lam("_ih", ih_ty, |b| {
                                    let dd = b.var("dd");
                                    let sdd = b.app1(c.nat_succ, dd);
                                    b.lam(
                                        "_hb",
                                        b.app2(
                                            c.int_lt,
                                            b.c0(c.int_zero),
                                            b.app1(c.int_nonneg, sdd),
                                        ),
                                        |b| {
                                            let dd = b.var("dd");
                                            let na4 = b.shift(na1, 0, 3);
                                            b.app2(nat_rem_lt, na4, dd)
                                        },
                                    )
                                })
                            });
                            b.apps(nrec, &[motive_nb, nb_z, nb_s, nb])
                        });
                        let b_negsucc = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let nnb = b.app1(c.int_negsucc, nb);
                            b.lam("hb", b.app2(c.int_lt, b.c0(c.int_zero), nnb), |b| {
                                let nb = b.var("nb");
                                let hb = b.var("hb");
                                let na2 = b.shift(na1, 0, 1);
                                let z = b.c0(c.int_zero);
                                let nnb = b.app1(c.int_negsucc, nb);
                                let le_0 = b.apps(b.c0(o.int_lt_to_le), &[z, nnb, hb]);
                                let absurd = zero_le_negsucc_absurd(b, c, o, nb, le_0);
                                b.empty_elim(
                                    b.app2(
                                        c.int_lt,
                                        b.app2(d.int_rem, b.app1(c.int_nonneg, na2), nnb),
                                        nnb,
                                    ),
                                    absurd,
                                )
                            })
                        });
                        b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb1])
                    });
                    let a_negsucc = b.lam("na", n, |b| {
                        let bb1 = b.shift(bb, 0, 1);
                        b.lam("hb", b.app2(c.int_lt, b.c0(c.int_zero), bb1), |b| {
                            let na = b.var("na");
                            let hb = b.var("hb");
                            let bb2 = b.shift(bb, 0, 2);
                            let z = b.c0(c.int_zero);
                            let sna = b.app1(c.nat_succ, na);
                            let r = b.app2(d.nat_rem, sna, b.app1(d.int_abs_nat, bb2));
                            let rem = b.app1(c.int_neg, b.app1(c.int_nonneg, r));
                            let rem_le_0 = neg_nonneg_le_zero(b, c, o, r);
                            b.apps(b.c0(o.int_le_lt_trans), &[rem, z, bb2, rem_le_0, hb])
                        })
                    });
                    b.apps(irec, &[motive_a, a_nonneg, a_negsucc, a])
                })
            })
        },
    )?;

    // 18. int_rem_gt_neg_pos : Π(a b : Int). int_lt int_zero b -> int_lt (int_neg b) (int_rem a b)
    let int_rem_gt_neg_pos = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_lt, b.c0(c.int_zero), bb),
                        b.app2(c.int_lt, b.app1(c.int_neg, bb), b.app2(d.int_rem, a, bb)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive_a = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let bb1 = b.shift(bb, 0, 1);
                        b.arrow(
                            b.app2(c.int_lt, b.c0(c.int_zero), bb1),
                            b.app2(c.int_lt, b.app1(c.int_neg, bb1), b.app2(d.int_rem, x, bb1)),
                        )
                    });
                    let a_nonneg = b.lam("na", n, |b| {
                        let bb1 = b.shift(bb, 0, 1);
                        b.lam("hb", b.app2(c.int_lt, b.c0(c.int_zero), bb1), |b| {
                            let na = b.var("na");
                            let hb = b.var("hb");
                            let bb2 = b.shift(bb, 0, 2);
                            let z = b.c0(c.int_zero);
                            let neg_b = b.app1(c.int_neg, bb2);
                            // -b < -0 = 0 <= NonNeg (nat_rem na |b|)
                            let neg_b_lt_neg_0 = b.apps(b.c0(o.int_negate_order), &[z, bb2, hb]);
                            let r = b.app2(d.nat_rem, na, b.app1(d.int_abs_nat, bb2));
                            let rem = b.app1(c.int_nonneg, r);
                            let z_le_rem = zero_le_nonneg(b, c, o, r);
                            b.apps(
                                b.c0(o.int_lt_le_trans),
                                &[neg_b, z, rem, neg_b_lt_neg_0, z_le_rem],
                            )
                        })
                    });
                    let a_negsucc = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let bb1 = b.shift(bb, 0, 1);
                        let motive_b = b.lam("y", i, |b| {
                            let y = b.var("y");
                            let na1 = b.shift(na, 0, 1);
                            b.arrow(
                                b.app2(c.int_lt, b.c0(c.int_zero), y),
                                b.app2(
                                    c.int_lt,
                                    b.app1(c.int_neg, y),
                                    b.app2(d.int_rem, b.app1(c.int_negsucc, na1), y),
                                ),
                            )
                        });
                        let b_nonneg = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let motive_nb = b.lam("k", n, |b| {
                                let k = b.var("k");
                                let na2 = b.shift(na1, 0, 1);
                                let sna = b.app1(c.nat_succ, na2);
                                b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, k)),
                                    b.app2(
                                        c.int_lt,
                                        b.app1(c.int_neg, b.app1(c.int_nonneg, k)),
                                        b.app1(
                                            c.int_neg,
                                            b.app1(c.int_nonneg, b.app2(d.nat_rem, sna, k)),
                                        ),
                                    ),
                                )
                            });
                            let nb_z = b.lam(
                                "hb",
                                b.app2(c.int_lt, b.c0(c.int_zero), b.c0(c.int_zero)),
                                |b| {
                                    let hb = b.var("hb");
                                    let na2 = b.shift(na1, 0, 1);
                                    let absurd = b.app2(o.int_lt_irrefl, b.c0(c.int_zero), hb);
                                    let sna = b.app1(c.nat_succ, na2);
                                    b.empty_elim(
                                        b.app2(
                                            c.int_lt,
                                            b.app1(c.int_neg, b.c0(c.int_zero)),
                                            b.app1(
                                                c.int_neg,
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app2(d.nat_rem, sna, b.c0(c.nat_zero)),
                                                ),
                                            ),
                                        ),
                                        absurd,
                                    )
                                },
                            );
                            let nb_s = b.lam("dd", n, |b| {
                                let dd = b.var("dd");
                                let na2 = b.shift(na1, 0, 1);
                                let sna = b.app1(c.nat_succ, na2);
                                let ih_ty = b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, dd)),
                                    b.app2(
                                        c.int_lt,
                                        b.app1(c.int_neg, b.app1(c.int_nonneg, dd)),
                                        b.app1(
                                            c.int_neg,
                                            b.app1(c.int_nonneg, b.app2(d.nat_rem, sna, dd)),
                                        ),
                                    ),
                                );
                                b.lam("_ih", ih_ty, |b| {
                                    let dd = b.var("dd");
                                    let sdd = b.app1(c.nat_succ, dd);
                                    b.lam(
                                        "_hb",
                                        b.app2(
                                            c.int_lt,
                                            b.c0(c.int_zero),
                                            b.app1(c.int_nonneg, sdd),
                                        ),
                                        |b| {
                                            let dd = b.var("dd");
                                            let na4 = b.shift(na1, 0, 3);
                                            let sna = b.app1(c.nat_succ, na4);
                                            let sdd = b.app1(c.nat_succ, dd);
                                            let nr =
                                                b.app1(c.int_nonneg, b.app2(d.nat_rem, sna, sdd));
                                            let nsdd = b.app1(c.int_nonneg, sdd);
                                            b.apps(
                                                b.c0(o.int_negate_order),
                                                &[nr, nsdd, b.app2(nat_rem_lt, sna, dd)],
                                            )
                                        },
                                    )
                                })
                            });
                            b.apps(nrec, &[motive_nb, nb_z, nb_s, nb])
                        });
                        let b_negsucc = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            let nnb = b.app1(c.int_negsucc, nb);
                            b.lam("hb", b.app2(c.int_lt, b.c0(c.int_zero), nnb), |b| {
                                let nb = b.var("nb");
                                let hb = b.var("hb");
                                let na2 = b.shift(na1, 0, 1);
                                let z = b.c0(c.int_zero);
                                let nnb = b.app1(c.int_negsucc, nb);
                                let le_0 = b.apps(b.c0(o.int_lt_to_le), &[z, nnb, hb]);
                                let absurd = zero_le_negsucc_absurd(b, c, o, nb, le_0);
                                b.empty_elim(
                                    b.app2(
                                        c.int_lt,
                                        b.app1(c.int_neg, nnb),
                                        b.app2(d.int_rem, b.app1(c.int_negsucc, na2), nnb),
                                    ),
                                    absurd,
                                )
                            })
                        });
                        b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb1])
                    });
                    b.apps(irec, &[motive_a, a_nonneg, a_negsucc, a])
                })
            })
        },
    )?;

    // Helper for the two negative-divisor remainder bounds: int_rem a b = int_rem a (int_neg b)!
    // Proof: int_abs_nat (int_neg b) = int_abs_nat b (by int_rec on b; for NonNeg 0 both are 0,
    // for NonNeg (S k) both are S k, for NegSucc k both are S k).
    let int_rem_neg_divisor = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    b.id(
                        i,
                        b.app2(d.int_rem, a, b.app1(c.int_neg, bb)),
                        b.app2(d.int_rem, a, bb),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let bb = b.var("b");
                    let motive_b = b.lam("y", i, |b| {
                        let y = b.var("y");
                        let a1 = b.shift(a, 0, 1);
                        b.id(
                            i,
                            b.app2(d.int_rem, a1, b.app1(c.int_neg, y)),
                            b.app2(d.int_rem, a1, y),
                        )
                    });
                    let b_nonneg = b.lam("nb", n, |b| {
                        let nb = b.var("nb");
                        let a1 = b.shift(a, 0, 1);
                        let motive_nb = b.lam("k", n, |b| {
                            let k = b.var("k");
                            let a2 = b.shift(a1, 0, 1);
                            let nk = b.app1(c.int_nonneg, k);
                            b.id(
                                i,
                                b.app2(d.int_rem, a2, b.app1(c.int_neg, nk)),
                                b.app2(d.int_rem, a2, nk),
                            )
                        });
                        let nb_z = b.refl(i, b.app2(d.int_rem, a1, b.c0(c.int_zero)));
                        let nb_s = b.lam("k", n, |b| {
                            let k = b.var("k");
                            let a2 = b.shift(a1, 0, 1);
                            let nk = b.app1(c.int_nonneg, k);
                            let ih_ty = b.id(
                                i,
                                b.app2(d.int_rem, a2, b.app1(c.int_neg, nk)),
                                b.app2(d.int_rem, a2, nk),
                            );
                            b.lam("_ih", ih_ty, |b| {
                                let k = b.var("k");
                                let a3 = b.shift(a1, 0, 2);
                                // int_abs_nat (int_neg (NonNeg (S k))) = int_abs_nat (NegSucc k) = S k = int_abs_nat (NonNeg (S k))
                                let sk = b.app1(c.nat_succ, k);
                                let nsk = b.app1(c.int_nonneg, sk);
                                let motive_a = b.lam("x", i, |b| {
                                    let x = b.var("x");
                                    let nsk1 = b.shift(nsk, 0, 1);
                                    b.id(
                                        i,
                                        b.app2(d.int_rem, x, b.app1(c.int_neg, nsk1)),
                                        b.app2(d.int_rem, x, nsk1),
                                    )
                                });
                                let a_nn = b.lam("na", n, |b| {
                                    let na = b.var("na");
                                    let sk1 = b.shift(sk, 0, 1);
                                    b.refl(i, b.app1(c.int_nonneg, b.app2(d.nat_rem, na, sk1)))
                                });
                                let a_ns = b.lam("na", n, |b| {
                                    let na = b.var("na");
                                    let sk1 = b.shift(sk, 0, 1);
                                    b.refl(
                                        i,
                                        b.app1(
                                            c.int_neg,
                                            b.app1(
                                                c.int_nonneg,
                                                b.app2(d.nat_rem, b.app1(c.nat_succ, na), sk1),
                                            ),
                                        ),
                                    )
                                });
                                b.apps(irec, &[motive_a, a_nn, a_ns, a3])
                            })
                        });
                        b.apps(nrec, &[motive_nb, nb_z, nb_s, nb])
                    });
                    let b_negsucc = b.lam("nb", n, |b| {
                        let nb = b.var("nb");
                        let a1 = b.shift(a, 0, 1);
                        let snb = b.app1(c.nat_succ, nb);
                        let nnb = b.app1(c.int_negsucc, nb);
                        let motive_a = b.lam("x", i, |b| {
                            let x = b.var("x");
                            let nnb1 = b.shift(nnb, 0, 1);
                            b.id(
                                i,
                                b.app2(d.int_rem, x, b.app1(c.int_neg, nnb1)),
                                b.app2(d.int_rem, x, nnb1),
                            )
                        });
                        let a_nn = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let snb1 = b.shift(snb, 0, 1);
                            b.refl(i, b.app1(c.int_nonneg, b.app2(d.nat_rem, na, snb1)))
                        });
                        let a_ns = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let snb1 = b.shift(snb, 0, 1);
                            b.refl(
                                i,
                                b.app1(
                                    c.int_neg,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app2(d.nat_rem, b.app1(c.nat_succ, na), snb1),
                                    ),
                                ),
                            )
                        });
                        b.apps(irec, &[motive_a, a_nn, a_ns, a1])
                    });
                    b.apps(irec, &[motive_b, b_nonneg, b_negsucc, bb])
                })
            })
        },
    )?;

    let pos_from_one_le = |b: &Builder<'_>, bb: TermHandle, h_1b: TermHandle| -> TermHandle {
        let z = b.c0(c.int_zero);
        let one = b.c0(c.int_one);
        let z_plus_1 = b.app2(c.int_add, z, one);
        let eq = b.app1(o.int_add_zero_left, one);
        let le_01 = b.apps(
            b.c0(o.int_le_subst_left),
            &[
                one,
                z_plus_1,
                bb,
                b.sym(b.c0(c.int), z_plus_1, one, eq),
                h_1b,
            ],
        );
        b.apps(b.c0(o.int_add_one_le_to_lt), &[z, bb, le_01])
    };

    // Helper: from `b <= -1` derive `b < 0`.
    let neg_from_le_neg_one = |b: &Builder<'_>, bb: TermHandle, h_bm1: TermHandle| -> TermHandle {
        let z = b.c0(c.int_zero);
        let m1 = b.c0(c.int_neg_one);
        // -1 < 0: (-1 + 1) + 0 = 0
        let m1_lt_0 = b.ascribe(
            b.app2(c.int_lt, m1, z),
            b.pair(b.c0(c.nat_zero), b.refl(b.c0(c.int), z)),
        );
        b.apps(b.c0(o.int_le_lt_trans), &[bb, m1, z, h_bm1, m1_lt_0])
    };

    // Helper: `int_lt u v` -> `int_lt (y + u) (y + v)`.
    let add_lt_right = |b: &Builder<'_>,
                        y: TermHandle,
                        u: TermHandle,
                        v: TermHandle,
                        h_uv: TermHandle|
     -> TermHandle {
        let i = b.c0(c.int);
        let one = b.c0(c.int_one);
        let u1 = b.app2(c.int_add, u, one);
        let yu = b.app2(c.int_add, y, u);
        let yv = b.app2(c.int_add, y, v);
        let y_u1 = b.app2(c.int_add, y, u1);
        let yu_1 = b.app2(c.int_add, yu, one);
        let u1_le_v = b.apps(b.c0(o.int_lt_to_add_one_le), &[u, v, h_uv]);
        let le_y_u1 = b.apps(
            b.c0(o.int_add_monotone_both),
            &[y, y, u1, v, b.app1(o.int_le_refl, y), u1_le_v],
        );
        let eq_assoc = b.sym(i, yu_1, y_u1, b.apps(b.c0(o.int_add_assoc), &[y, u, one]));
        let le_yu_1 = b.apps(
            b.c0(o.int_le_subst_left),
            &[y_u1, yu_1, yv, eq_assoc, le_y_u1],
        );
        b.apps(b.c0(o.int_add_one_le_to_lt), &[yu, yv, le_yu_1])
    };

    // Helper: `int_le x y` and `int_lt u v` -> `int_lt (x + u) (y + v)`.
    let add_le_lt = |b: &Builder<'_>,
                     x: TermHandle,
                     y: TermHandle,
                     u: TermHandle,
                     v: TermHandle,
                     h_xy: TermHandle,
                     h_uv: TermHandle|
     -> TermHandle {
        let xu = b.app2(c.int_add, x, u);
        let yu = b.app2(c.int_add, y, u);
        let yv = b.app2(c.int_add, y, v);
        let le_step = b.apps(
            b.c0(o.int_add_monotone_both),
            &[x, y, u, u, h_xy, b.app1(o.int_le_refl, u)],
        );
        let lt_step = add_lt_right(b, y, u, v, h_uv);
        b.apps(b.c0(o.int_le_lt_trans), &[xu, yu, yv, le_step, lt_step])
    };

    // Helper: `int_mul (int_add u int_one) v = int_add (int_mul u v) v`.
    let mul_add_one_left = |b: &Builder<'_>, u: TermHandle, v: TermHandle| -> TermHandle {
        let i = b.c0(c.int);
        let one = b.c0(c.int_one);
        let lhs = b.app2(c.int_mul, b.app2(c.int_add, u, one), v);
        let uv = b.app2(c.int_mul, u, v);
        let one_v = b.app2(c.int_mul, one, v);
        let s1 = b.app2(c.int_add, uv, one_v);
        let rhs = b.app2(c.int_add, uv, v);
        let add_uv = b.lam("_z", i, |b| {
            b.app2(c.int_add, b.shift(uv, 0, 1), b.var("_z"))
        });
        let e1 = b.apps(b.c0(m.int_mul_distrib_add_right), &[u, one, v]);
        let e2 = b.cong(i, i, add_uv, one_v, v, b.app1(m.int_mul_one_left, v));
        b.trans(i, lhs, s1, rhs, e1, e2)
    };

    // Helper: `(x + y) + (-y) = x`.
    let add_cancel_neg_right = |b: &Builder<'_>, x: TermHandle, y: TermHandle| -> TermHandle {
        let i = b.c0(c.int);
        let ny = b.app1(c.int_neg, y);
        let lhs = b.app2(c.int_add, b.app2(c.int_add, x, y), ny);
        let s1 = b.app2(c.int_add, x, b.app2(c.int_add, y, ny));
        let s2 = b.app2(c.int_add, x, b.c0(c.int_zero));
        let add_x = b.lam("_z", i, |b| {
            b.app2(c.int_add, b.shift(x, 0, 1), b.var("_z"))
        });
        let e1 = b.apps(b.c0(o.int_add_assoc), &[x, y, ny]);
        let e2 = b.cong(
            i,
            i,
            add_x,
            b.app2(c.int_add, y, ny),
            b.c0(c.int_zero),
            b.app1(o.int_add_neg_right, y),
        );
        let e3 = b.app1(o.int_add_zero_right, x);
        b.trans_chain(i, lhs, &[(s1, e1), (s2, e2), (x, e3)])
    };

    // 19. int_quot_bound_pos_upper : Π(b a c : Int). int_le int_one b -> int_le a (int_mul c b) -> int_le (int_quot a b) c
    let int_quot_bound_pos_upper = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("c", i, |b| {
                        let bb = b.var("b");
                        let a = b.var("a");
                        let cc = b.var("c");
                        b.arrow(
                            b.app2(c.int_le, b.c0(c.int_one), bb),
                            b.arrow(
                                b.app2(c.int_le, a, b.app2(c.int_mul, cc, bb)),
                                b.app2(c.int_le, b.app2(d.int_quot, a, bb), cc),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("c", i, |b| {
                        let bb = b.var("b");
                        b.lam("hb", b.app2(c.int_le, b.c0(c.int_one), bb), |b| {
                            let bb = b.var("b");
                            let a = b.var("a");
                            let cc = b.var("c");
                            b.lam("ha", b.app2(c.int_le, a, b.app2(c.int_mul, cc, bb)), |b| {
                                let bb = b.var("b");
                                let a = b.var("a");
                                let cc = b.var("c");
                                let hb = b.var("hb");
                                let ha = b.var("ha");
                                let q = b.app2(d.int_quot, a, bb);
                                let target = b.app2(c.int_le, q, cc);
                                int_le_or_lt_elim(
                                    b,
                                    c,
                                    o,
                                    q,
                                    cc,
                                    target,
                                    |_b, h_le| h_le,
                                    |b, h_c_lt_q| {
                                        let bb2 = b.shift(bb, 0, 2);
                                        let a2 = b.shift(a, 0, 2);
                                        let cc2 = b.shift(cc, 0, 2);
                                        let hb2 = b.shift(hb, 0, 2);
                                        let ha2 = b.shift(ha, 0, 2);
                                        let q2 = b.app2(d.int_quot, a2, bb2);
                                        let r2 = b.app2(d.int_rem, a2, bb2);
                                        let cb = b.app2(c.int_mul, cc2, bb2);
                                        let qb = b.app2(c.int_mul, q2, bb2);
                                        let c1 = b.app2(c.int_add, cc2, b.c0(c.int_one));
                                        let c1b = b.app2(c.int_mul, c1, bb2);
                                        let cb_plus_b = b.app2(c.int_add, cb, bb2);
                                        let neg_b = b.app1(c.int_neg, bb2);
                                        let h_pos = pos_from_one_le(b, bb2, hb2);
                                        let c1_le_q = b.apps(
                                            b.c0(o.int_lt_to_add_one_le),
                                            &[cc2, q2, h_c_lt_q],
                                        );
                                        let c1b_le_qb = b.apps(
                                            b.c0(m.int_mul_monotone_pos),
                                            &[c1, q2, bb2, c1_le_q, hb2],
                                        );
                                        let cbb_le_qb = b.apps(
                                            b.c0(o.int_le_subst_left),
                                            &[
                                                c1b,
                                                cb_plus_b,
                                                qb,
                                                mul_add_one_left(b, cc2, bb2),
                                                c1b_le_qb,
                                            ],
                                        );
                                        let nb_lt_r =
                                            b.apps(b.c0(int_rem_gt_neg_pos), &[a2, bb2, h_pos]);
                                        let raw_lt = add_le_lt(
                                            b, cb_plus_b, qb, neg_b, r2, cbb_le_qb, nb_lt_r,
                                        );
                                        let lhs_lt = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[
                                                b.app2(c.int_add, cb_plus_b, neg_b),
                                                cb,
                                                b.app2(c.int_add, qb, r2),
                                                add_cancel_neg_right(b, cb, bb2),
                                                raw_lt,
                                            ],
                                        );
                                        let cb_lt_a = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[
                                                cb,
                                                b.app2(c.int_add, qb, r2),
                                                a2,
                                                b.app2(int_quot_rem_eq, a2, bb2),
                                                lhs_lt,
                                            ],
                                        );
                                        let a_lt_a = b.apps(
                                            b.c0(o.int_le_lt_trans),
                                            &[a2, cb, a2, ha2, cb_lt_a],
                                        );
                                        let absurd = b.app2(o.int_lt_irrefl, a2, a_lt_a);
                                        b.empty_elim(b.app2(c.int_le, q2, cc2), absurd)
                                    },
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 20. int_quot_bound_pos_lower : Π(b a c : Int). int_le int_one b -> int_le (int_mul c b) a -> int_le c (int_quot a b)
    let int_quot_bound_pos_lower = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("c", i, |b| {
                        let bb = b.var("b");
                        let a = b.var("a");
                        let cc = b.var("c");
                        b.arrow(
                            b.app2(c.int_le, b.c0(c.int_one), bb),
                            b.arrow(
                                b.app2(c.int_le, b.app2(c.int_mul, cc, bb), a),
                                b.app2(c.int_le, cc, b.app2(d.int_quot, a, bb)),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("c", i, |b| {
                        let bb = b.var("b");
                        b.lam("hb", b.app2(c.int_le, b.c0(c.int_one), bb), |b| {
                            let bb = b.var("b");
                            let a = b.var("a");
                            let cc = b.var("c");
                            b.lam("ha", b.app2(c.int_le, b.app2(c.int_mul, cc, bb), a), |b| {
                                let bb = b.var("b");
                                let a = b.var("a");
                                let cc = b.var("c");
                                let hb = b.var("hb");
                                let ha = b.var("ha");
                                let q = b.app2(d.int_quot, a, bb);
                                let target = b.app2(c.int_le, cc, q);
                                int_le_or_lt_elim(
                                    b,
                                    c,
                                    o,
                                    cc,
                                    q,
                                    target,
                                    |_b, h_le| h_le,
                                    |b, h_q_lt_c| {
                                        let bb2 = b.shift(bb, 0, 2);
                                        let a2 = b.shift(a, 0, 2);
                                        let cc2 = b.shift(cc, 0, 2);
                                        let hb2 = b.shift(hb, 0, 2);
                                        let ha2 = b.shift(ha, 0, 2);
                                        let q2 = b.app2(d.int_quot, a2, bb2);
                                        let r2 = b.app2(d.int_rem, a2, bb2);
                                        let cb = b.app2(c.int_mul, cc2, bb2);
                                        let qb = b.app2(c.int_mul, q2, bb2);
                                        let q1 = b.app2(c.int_add, q2, b.c0(c.int_one));
                                        let q1b = b.app2(c.int_mul, q1, bb2);
                                        let qb_plus_b = b.app2(c.int_add, qb, bb2);
                                        let h_pos = pos_from_one_le(b, bb2, hb2);
                                        let q1_le_c = b.apps(
                                            b.c0(o.int_lt_to_add_one_le),
                                            &[q2, cc2, h_q_lt_c],
                                        );
                                        let q1b_le_cb = b.apps(
                                            b.c0(m.int_mul_monotone_pos),
                                            &[q1, cc2, bb2, q1_le_c, hb2],
                                        );
                                        let qbb_le_cb = b.apps(
                                            b.c0(o.int_le_subst_left),
                                            &[
                                                q1b,
                                                qb_plus_b,
                                                cb,
                                                mul_add_one_left(b, q2, bb2),
                                                q1b_le_cb,
                                            ],
                                        );
                                        let r_lt_b =
                                            b.apps(b.c0(int_rem_lt_pos), &[a2, bb2, h_pos]);
                                        let qr_lt_qb = add_lt_right(b, qb, r2, bb2, r_lt_b);
                                        let a_lt_qb = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[
                                                b.app2(c.int_add, qb, r2),
                                                a2,
                                                qb_plus_b,
                                                b.app2(int_quot_rem_eq, a2, bb2),
                                                qr_lt_qb,
                                            ],
                                        );
                                        let a_lt_cb = b.apps(
                                            b.c0(o.int_lt_le_trans),
                                            &[a2, qb_plus_b, cb, a_lt_qb, qbb_le_cb],
                                        );
                                        let a_lt_a = b.apps(
                                            b.c0(o.int_lt_le_trans),
                                            &[a2, cb, a2, a_lt_cb, ha2],
                                        );
                                        let absurd = b.app2(o.int_lt_irrefl, a2, a_lt_a);
                                        b.empty_elim(b.app2(c.int_le, cc2, q2), absurd)
                                    },
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 21. int_quot_bound_neg_upper : Π(b a c : Int). int_le b int_neg_one -> int_le (int_mul c b) a -> int_le (int_quot a b) c
    let int_quot_bound_neg_upper = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("c", i, |b| {
                        let bb = b.var("b");
                        let a = b.var("a");
                        let cc = b.var("c");
                        b.arrow(
                            b.app2(c.int_le, bb, b.c0(c.int_neg_one)),
                            b.arrow(
                                b.app2(c.int_le, b.app2(c.int_mul, cc, bb), a),
                                b.app2(c.int_le, b.app2(d.int_quot, a, bb), cc),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("c", i, |b| {
                        let bb = b.var("b");
                        b.lam("hb", b.app2(c.int_le, bb, b.c0(c.int_neg_one)), |b| {
                            let bb = b.var("b");
                            let a = b.var("a");
                            let cc = b.var("c");
                            b.lam("ha", b.app2(c.int_le, b.app2(c.int_mul, cc, bb), a), |b| {
                                let bb = b.var("b");
                                let a = b.var("a");
                                let cc = b.var("c");
                                let hb = b.var("hb");
                                let ha = b.var("ha");
                                let q = b.app2(d.int_quot, a, bb);
                                let target = b.app2(c.int_le, q, cc);
                                int_le_or_lt_elim(
                                    b,
                                    c,
                                    o,
                                    q,
                                    cc,
                                    target,
                                    |_b, h_le| h_le,
                                    |b, h_c_lt_q| {
                                        let bb2 = b.shift(bb, 0, 2);
                                        let a2 = b.shift(a, 0, 2);
                                        let cc2 = b.shift(cc, 0, 2);
                                        let hb2 = b.shift(hb, 0, 2);
                                        let ha2 = b.shift(ha, 0, 2);
                                        let q2 = b.app2(d.int_quot, a2, bb2);
                                        let r2 = b.app2(d.int_rem, a2, bb2);
                                        let cb = b.app2(c.int_mul, cc2, bb2);
                                        let qb = b.app2(c.int_mul, q2, bb2);
                                        let c1 = b.app2(c.int_add, cc2, b.c0(c.int_one));
                                        let c1b = b.app2(c.int_mul, c1, bb2);
                                        let cb_plus_b = b.app2(c.int_add, cb, bb2);
                                        let neg_b = b.app1(c.int_neg, bb2);
                                        let h_neg = neg_from_le_neg_one(b, bb2, hb2);
                                        let h_neg_pos = b.apps(
                                            b.c0(o.int_negate_order),
                                            &[bb2, b.c0(c.int_zero), h_neg],
                                        );
                                        let c1_le_q = b.apps(
                                            b.c0(o.int_lt_to_add_one_le),
                                            &[cc2, q2, h_c_lt_q],
                                        );
                                        let qb_le_c1b = b.apps(
                                            b.c0(m.int_mul_antitone_neg),
                                            &[c1, q2, bb2, c1_le_q, hb2],
                                        );
                                        let qb_le_cbb = b.apps(
                                            b.c0(o.int_le_subst_right),
                                            &[
                                                qb,
                                                c1b,
                                                cb_plus_b,
                                                mul_add_one_left(b, cc2, bb2),
                                                qb_le_c1b,
                                            ],
                                        );
                                        // r = int_rem a b = int_rem a (-b) < -b
                                        let r_neg_lt =
                                            b.apps(b.c0(int_rem_lt_pos), &[a2, neg_b, h_neg_pos]);
                                        let r_lt_nb = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[
                                                b.app2(d.int_rem, a2, neg_b),
                                                r2,
                                                neg_b,
                                                b.app2(int_rem_neg_divisor, a2, bb2),
                                                r_neg_lt,
                                            ],
                                        );
                                        let raw_lt = add_le_lt(
                                            b, qb, cb_plus_b, r2, neg_b, qb_le_cbb, r_lt_nb,
                                        );
                                        let a_lt_raw = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[
                                                b.app2(c.int_add, qb, r2),
                                                a2,
                                                b.app2(c.int_add, cb_plus_b, neg_b),
                                                b.app2(int_quot_rem_eq, a2, bb2),
                                                raw_lt,
                                            ],
                                        );
                                        let a_lt_cb = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[
                                                a2,
                                                b.app2(c.int_add, cb_plus_b, neg_b),
                                                cb,
                                                add_cancel_neg_right(b, cb, bb2),
                                                a_lt_raw,
                                            ],
                                        );
                                        let a_lt_a = b.apps(
                                            b.c0(o.int_lt_le_trans),
                                            &[a2, cb, a2, a_lt_cb, ha2],
                                        );
                                        let absurd = b.app2(o.int_lt_irrefl, a2, a_lt_a);
                                        b.empty_elim(b.app2(c.int_le, q2, cc2), absurd)
                                    },
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 22. int_quot_bound_neg_lower : Π(b a c : Int). int_le b int_neg_one -> int_le a (int_mul c b) -> int_le c (int_quot a b)
    let int_quot_bound_neg_lower = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("c", i, |b| {
                        let bb = b.var("b");
                        let a = b.var("a");
                        let cc = b.var("c");
                        b.arrow(
                            b.app2(c.int_le, bb, b.c0(c.int_neg_one)),
                            b.arrow(
                                b.app2(c.int_le, a, b.app2(c.int_mul, cc, bb)),
                                b.app2(c.int_le, cc, b.app2(d.int_quot, a, bb)),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("c", i, |b| {
                        let bb = b.var("b");
                        b.lam("hb", b.app2(c.int_le, bb, b.c0(c.int_neg_one)), |b| {
                            let bb = b.var("b");
                            let a = b.var("a");
                            let cc = b.var("c");
                            b.lam("ha", b.app2(c.int_le, a, b.app2(c.int_mul, cc, bb)), |b| {
                                let bb = b.var("b");
                                let a = b.var("a");
                                let cc = b.var("c");
                                let hb = b.var("hb");
                                let ha = b.var("ha");
                                let q = b.app2(d.int_quot, a, bb);
                                let target = b.app2(c.int_le, cc, q);
                                int_le_or_lt_elim(
                                    b,
                                    c,
                                    o,
                                    cc,
                                    q,
                                    target,
                                    |_b, h_le| h_le,
                                    |b, h_q_lt_c| {
                                        let bb2 = b.shift(bb, 0, 2);
                                        let a2 = b.shift(a, 0, 2);
                                        let cc2 = b.shift(cc, 0, 2);
                                        let hb2 = b.shift(hb, 0, 2);
                                        let ha2 = b.shift(ha, 0, 2);
                                        let q2 = b.app2(d.int_quot, a2, bb2);
                                        let r2 = b.app2(d.int_rem, a2, bb2);
                                        let cb = b.app2(c.int_mul, cc2, bb2);
                                        let qb = b.app2(c.int_mul, q2, bb2);
                                        let q1 = b.app2(c.int_add, q2, b.c0(c.int_one));
                                        let q1b = b.app2(c.int_mul, q1, bb2);
                                        let qb_plus_b = b.app2(c.int_add, qb, bb2);
                                        let neg_b = b.app1(c.int_neg, bb2);
                                        let neg_neg_b = b.app1(c.int_neg, neg_b);
                                        let h_neg = neg_from_le_neg_one(b, bb2, hb2);
                                        let h_neg_pos = b.apps(
                                            b.c0(o.int_negate_order),
                                            &[bb2, b.c0(c.int_zero), h_neg],
                                        );
                                        let q1_le_c = b.apps(
                                            b.c0(o.int_lt_to_add_one_le),
                                            &[q2, cc2, h_q_lt_c],
                                        );
                                        let cb_le_q1b = b.apps(
                                            b.c0(m.int_mul_antitone_neg),
                                            &[q1, cc2, bb2, q1_le_c, hb2],
                                        );
                                        let cb_le_qbb = b.apps(
                                            b.c0(o.int_le_subst_right),
                                            &[
                                                cb,
                                                q1b,
                                                qb_plus_b,
                                                mul_add_one_left(b, q2, bb2),
                                                cb_le_q1b,
                                            ],
                                        );
                                        // b = -(-b) < int_rem a (-b) = int_rem a b = r
                                        let nnb_lt_rneg = b.apps(
                                            b.c0(int_rem_gt_neg_pos),
                                            &[a2, neg_b, h_neg_pos],
                                        );
                                        let b_lt_rneg = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[
                                                neg_neg_b,
                                                bb2,
                                                b.app2(d.int_rem, a2, neg_b),
                                                b.app1(o.int_neg_neg, bb2),
                                                nnb_lt_rneg,
                                            ],
                                        );
                                        let b_lt_r = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[
                                                bb2,
                                                b.app2(d.int_rem, a2, neg_b),
                                                r2,
                                                b.app2(int_rem_neg_divisor, a2, bb2),
                                                b_lt_rneg,
                                            ],
                                        );
                                        let qbb_lt_qr = add_lt_right(b, qb, bb2, r2, b_lt_r);
                                        let qbb_lt_a = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[
                                                qb_plus_b,
                                                b.app2(c.int_add, qb, r2),
                                                a2,
                                                b.app2(int_quot_rem_eq, a2, bb2),
                                                qbb_lt_qr,
                                            ],
                                        );
                                        let cb_lt_a = b.apps(
                                            b.c0(o.int_le_lt_trans),
                                            &[cb, qb_plus_b, a2, cb_le_qbb, qbb_lt_a],
                                        );
                                        let a_lt_a = b.apps(
                                            b.c0(o.int_le_lt_trans),
                                            &[a2, cb, a2, ha2, cb_lt_a],
                                        );
                                        let absurd = b.app2(o.int_lt_irrefl, a2, a_lt_a);
                                        b.empty_elim(b.app2(c.int_le, cc2, q2), absurd)
                                    },
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // Helper: given `q_le_k : int_le (int_quot (k * b) b) k` and `k_le_q : int_le k (int_quot (k * b) b)`,
    // derive `Id Int (int_rem (k * b) b) int_zero`.
    let rem_mul_zero_from_bounds = |b: &Builder<'_>,
                                    k: TermHandle,
                                    bb: TermHandle,
                                    q_le_k: TermHandle,
                                    k_le_q: TermHandle|
     -> TermHandle {
        let i = b.c0(c.int);
        let kb = b.app2(c.int_mul, k, bb);
        let q = b.app2(d.int_quot, kb, bb);
        let r = b.app2(d.int_rem, kb, bb);
        let qb = b.app2(c.int_mul, q, bb);
        let q_eq_k = b.apps(b.c0(o.int_le_antisym), &[q, k, q_le_k, k_le_q]);
        let mul_b = b.lam("_x", i, |b| {
            b.app2(c.int_mul, b.var("_x"), b.shift(bb, 0, 1))
        });
        let qb_eq_kb = b.cong(i, i, mul_b, q, k, q_eq_k);
        let add_r = b.lam("_x", i, |b| {
            b.app2(c.int_add, b.var("_x"), b.shift(r, 0, 1))
        });
        let kb_plus_r_eq_qb_plus_r = b.cong(i, i, add_r, kb, qb, b.sym(i, qb, kb, qb_eq_kb));
        let kb_plus_r_eq_kb = b.trans(
            i,
            b.app2(c.int_add, kb, r),
            b.app2(c.int_add, qb, r),
            kb,
            kb_plus_r_eq_qb_plus_r,
            b.app2(int_quot_rem_eq, kb, bb),
        );
        let r_plus_kb_eq_kb = b.trans(
            i,
            b.app2(c.int_add, r, kb),
            b.app2(c.int_add, kb, r),
            kb,
            b.app2(o.int_add_comm, r, kb),
            kb_plus_r_eq_kb,
        );
        let r_eq_sub = b.apps(b.c0(o.int_add_right_inv), &[r, kb, kb, r_plus_kb_eq_kb]);
        b.trans(
            i,
            r,
            b.app2(c.int_sub, kb, kb),
            b.c0(c.int_zero),
            r_eq_sub,
            b.app1(o.int_sub_self_zero, kb),
        )
    };

    // 23. int_rem_mul_zero_pos : Π(k b : Int). int_le int_one b -> Id Int (int_rem (int_mul k b) b) int_zero
    let int_rem_mul_zero_pos = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("k", i, |b| {
                b.pi("b", i, |b| {
                    let k = b.var("k");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_le, b.c0(c.int_one), bb),
                        b.id(
                            i,
                            b.app2(d.int_rem, b.app2(c.int_mul, k, bb), bb),
                            b.c0(c.int_zero),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("k", i, |b| {
                b.lam("b", i, |b| {
                    let bb = b.var("b");
                    b.lam("hb", b.app2(c.int_le, b.c0(c.int_one), bb), |b| {
                        let k = b.var("k");
                        let bb = b.var("b");
                        let hb = b.var("hb");
                        let kb = b.app2(c.int_mul, k, bb);
                        let refl_kb = b.app1(o.int_le_refl, kb);
                        let q_le_k =
                            b.apps(b.c0(int_quot_bound_pos_upper), &[bb, kb, k, hb, refl_kb]);
                        let k_le_q =
                            b.apps(b.c0(int_quot_bound_pos_lower), &[bb, kb, k, hb, refl_kb]);
                        rem_mul_zero_from_bounds(b, k, bb, q_le_k, k_le_q)
                    })
                })
            })
        },
    )?;

    // 24. int_rem_mul_zero_neg : Π(k b : Int). int_le b int_neg_one -> Id Int (int_rem (int_mul k b) b) int_zero
    let int_rem_mul_zero_neg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("k", i, |b| {
                b.pi("b", i, |b| {
                    let k = b.var("k");
                    let bb = b.var("b");
                    b.arrow(
                        b.app2(c.int_le, bb, b.c0(c.int_neg_one)),
                        b.id(
                            i,
                            b.app2(d.int_rem, b.app2(c.int_mul, k, bb), bb),
                            b.c0(c.int_zero),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("k", i, |b| {
                b.lam("b", i, |b| {
                    let bb = b.var("b");
                    b.lam("hb", b.app2(c.int_le, bb, b.c0(c.int_neg_one)), |b| {
                        let k = b.var("k");
                        let bb = b.var("b");
                        let hb = b.var("hb");
                        let kb = b.app2(c.int_mul, k, bb);
                        let refl_kb = b.app1(o.int_le_refl, kb);
                        let q_le_k =
                            b.apps(b.c0(int_quot_bound_neg_upper), &[bb, kb, k, hb, refl_kb]);
                        let k_le_q =
                            b.apps(b.c0(int_quot_bound_neg_lower), &[bb, kb, k, hb, refl_kb]);
                        rem_mul_zero_from_bounds(b, k, bb, q_le_k, k_le_q)
                    })
                })
            })
        },
    )?;

    // Helper: from `x < y` derive `x <= int_sub y int_one`.
    let lt_to_le_sub_one = |b: &Builder<'_>, x: TermHandle, y: TermHandle, h_lt: TermHandle| {
        let i = b.c0(c.int);
        let one = b.c0(c.int_one);
        let neg_one = b.app1(c.int_neg, one);
        let x1 = b.app2(c.int_add, x, one);
        let x1_le_y = b.apps(b.c0(o.int_lt_to_add_one_le), &[x, y, h_lt]);
        let added = b.apps(b.c0(o.int_add_monotone), &[x1, y, neg_one, x1_le_y]);
        let lhs0 = b.app2(c.int_add, x1, neg_one);
        let s1 = b.app2(c.int_add, x, b.app2(c.int_add, one, neg_one));
        let s2 = b.app2(c.int_add, x, b.c0(c.int_zero));
        let e1 = b.apps(b.c0(o.int_add_assoc), &[x, one, neg_one]);
        let e2 = b.cong(
            i,
            i,
            b.lam("t", i, |b| b.app2(c.int_add, b.shift(x, 0, 1), b.var("t"))),
            b.app2(c.int_add, one, neg_one),
            b.c0(c.int_zero),
            b.app1(o.int_add_neg_right, one),
        );
        let e3 = b.app1(o.int_add_zero_right, x);
        let lhs_eq = b.trans_chain(i, lhs0, &[(s1, e1), (s2, e2), (x, e3)]);
        b.apps(
            b.c0(o.int_le_subst_left),
            &[lhs0, x, b.app2(c.int_sub, y, one), lhs_eq, added],
        )
    };

    // Helper: from `z < 0` derive `z <= -1`.
    let lt_zero_to_le_neg_one = |b: &Builder<'_>, z: TermHandle, h_lt: TermHandle| {
        let i = b.c0(c.int);
        let zero = b.c0(c.int_zero);
        let one = b.c0(c.int_one);
        let m1 = b.c0(c.int_neg_one);
        let z_le_sub = lt_to_le_sub_one(b, z, zero, h_lt);
        let sub_0_1 = b.app2(c.int_sub, zero, one);
        let eq_m1 = b.app1(o.int_add_zero_left, b.app1(c.int_neg, one));
        let _ = i;
        b.apps(
            b.c0(o.int_le_subst_right),
            &[z, sub_0_1, m1, eq_m1, z_le_sub],
        )
    };

    // Helper: from `0 <= a`, `1 <= b` -> `0 <= a * b` (unused) / from `x <= y` and `z <= -1` derive `z * y <= z * x`.
    let mul_antitone_left = |b: &Builder<'_>,
                             z: TermHandle,
                             x: TermHandle,
                             y: TermHandle,
                             h_xy: TermHandle,
                             h_z: TermHandle| {
        let yz_le_xz = b.apps(b.c0(m.int_mul_antitone_neg), &[x, y, z, h_xy, h_z]);
        let s1 = b.apps(
            b.c0(o.int_le_subst_left),
            &[
                b.app2(c.int_mul, y, z),
                b.app2(c.int_mul, z, y),
                b.app2(c.int_mul, x, z),
                b.app2(m.int_mul_comm, y, z),
                yz_le_xz,
            ],
        );
        b.apps(
            b.c0(o.int_le_subst_right),
            &[
                b.app2(c.int_mul, z, y),
                b.app2(c.int_mul, x, z),
                b.app2(c.int_mul, z, x),
                b.app2(m.int_mul_comm, x, z),
                s1,
            ],
        )
    };

    // 23. int_quot_bound_pos_upper_strict : Π(b a c : Int). 0 <= c -> 1 <= b -> a < (c + 1) * b -> int_quot a b <= c
    let int_quot_bound_pos_upper_strict = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("c", i, |b| {
                        let bb = b.var("b");
                        let a = b.var("a");
                        let cc = b.var("c");
                        let c1 = b.app2(c.int_add, cc, b.c0(c.int_one));
                        b.arrow(
                            b.app2(c.int_le, b.c0(c.int_zero), cc),
                            b.arrow(
                                b.app2(c.int_le, b.c0(c.int_one), bb),
                                b.arrow(
                                    b.app2(c.int_lt, a, b.app2(c.int_mul, c1, bb)),
                                    b.app2(c.int_le, b.app2(d.int_quot, a, bb), cc),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("c", i, |b| {
                        let hc_ty = b.app2(c.int_le, b.c0(c.int_zero), b.var("c"));
                        b.lam("hc", hc_ty, |b| {
                            let hb_ty = b.app2(c.int_le, b.c0(c.int_one), b.var("b"));
                            b.lam("hb", hb_ty, |b| {
                                let ha_ty = b.app2(
                                    c.int_lt,
                                    b.var("a"),
                                    b.app2(
                                        c.int_mul,
                                        b.app2(c.int_add, b.var("c"), b.c0(c.int_one)),
                                        b.var("b"),
                                    ),
                                );
                                b.lam("ha", ha_ty, |b| {
                                    let bb = b.var("b");
                                    let a = b.var("a");
                                    let cc = b.var("c");
                                    let q = b.app2(d.int_quot, a, bb);
                                    let target = b.app2(c.int_le, q, cc);
                                    int_le_or_lt_elim(
                                        b,
                                        c,
                                        o,
                                        b.c0(c.int_zero),
                                        a,
                                        target,
                                        |b, h_0_le_a| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let q = b.app2(d.int_quot, a, bb);
                                            let target = b.app2(c.int_le, q, cc);
                                            int_le_or_lt_elim(
                                                b,
                                                c,
                                                o,
                                                q,
                                                cc,
                                                target,
                                                |_b, h_le| h_le,
                                                |b, h_c_lt_q| {
                                                    let bb = b.var("b");
                                                    let a = b.var("a");
                                                    let cc = b.var("c");
                                                    let hb = b.var("hb");
                                                    let ha = b.var("ha");
                                                    let h0a = b.shift(h_0_le_a, 0, 2);
                                                    let q = b.app2(d.int_quot, a, bb);
                                                    let c1 = b.app2(c.int_add, cc, b.c0(c.int_one));
                                                    let c1_le_q = b.apps(
                                                        b.c0(o.int_lt_to_add_one_le),
                                                        &[cc, q, h_c_lt_q],
                                                    );
                                                    let c1b = b.app2(c.int_mul, c1, bb);
                                                    let qb = b.app2(c.int_mul, q, bb);
                                                    let c1b_le_qb = b.apps(
                                                        b.c0(m.int_mul_monotone_pos),
                                                        &[c1, q, bb, c1_le_q, hb],
                                                    );
                                                    let qb_le_a = b.apps(
                                                        b.c0(int_div_bound_nonneg),
                                                        &[a, bb, h0a],
                                                    );
                                                    let c1b_le_a = b.apps(
                                                        b.c0(o.int_le_trans),
                                                        &[c1b, qb, a, c1b_le_qb, qb_le_a],
                                                    );
                                                    let c1b_lt_c1b = b.apps(
                                                        b.c0(o.int_le_lt_trans),
                                                        &[c1b, a, c1b, c1b_le_a, ha],
                                                    );
                                                    let absurd =
                                                        b.app2(o.int_lt_irrefl, c1b, c1b_lt_c1b);
                                                    b.empty_elim(b.app2(c.int_le, q, cc), absurd)
                                                },
                                            )
                                        },
                                        |b, h_a_lt_0| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let hc = b.var("hc");
                                            let hb = b.var("hb");
                                            let zero = b.c0(c.int_zero);
                                            let a_le_0 =
                                                b.apps(b.c0(o.int_lt_to_le), &[a, zero, h_a_lt_0]);
                                            let z_eq_0b = b.sym(
                                                i,
                                                b.app2(c.int_mul, zero, bb),
                                                zero,
                                                b.app1(m.int_mul_zero_left, bb),
                                            );
                                            let a_le_0b = b.apps(
                                                b.c0(o.int_le_subst_right),
                                                &[
                                                    a,
                                                    zero,
                                                    b.app2(c.int_mul, zero, bb),
                                                    z_eq_0b,
                                                    a_le_0,
                                                ],
                                            );
                                            let q = b.app2(d.int_quot, a, bb);
                                            let q_le_0 = b.apps(
                                                b.c0(int_quot_bound_pos_upper),
                                                &[bb, a, zero, hb, a_le_0b],
                                            );
                                            b.apps(b.c0(o.int_le_trans), &[q, zero, cc, q_le_0, hc])
                                        },
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 24. int_quot_bound_pos_lower_strict : Π(b a c : Int). c <= 0 -> 1 <= b -> (c - 1) * b < a -> c <= int_quot a b
    let int_quot_bound_pos_lower_strict = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("c", i, |b| {
                        let bb = b.var("b");
                        let a = b.var("a");
                        let cc = b.var("c");
                        let cm1 = b.app2(c.int_sub, cc, b.c0(c.int_one));
                        b.arrow(
                            b.app2(c.int_le, cc, b.c0(c.int_zero)),
                            b.arrow(
                                b.app2(c.int_le, b.c0(c.int_one), bb),
                                b.arrow(
                                    b.app2(c.int_lt, b.app2(c.int_mul, cm1, bb), a),
                                    b.app2(c.int_le, cc, b.app2(d.int_quot, a, bb)),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("c", i, |b| {
                        let hc_ty = b.app2(c.int_le, b.var("c"), b.c0(c.int_zero));
                        b.lam("hc", hc_ty, |b| {
                            let hb_ty = b.app2(c.int_le, b.c0(c.int_one), b.var("b"));
                            b.lam("hb", hb_ty, |b| {
                                let ha_ty = b.app2(
                                    c.int_lt,
                                    b.app2(
                                        c.int_mul,
                                        b.app2(c.int_sub, b.var("c"), b.c0(c.int_one)),
                                        b.var("b"),
                                    ),
                                    b.var("a"),
                                );
                                b.lam("ha", ha_ty, |b| {
                                    let bb = b.var("b");
                                    let a = b.var("a");
                                    let cc = b.var("c");
                                    let q = b.app2(d.int_quot, a, bb);
                                    let target = b.app2(c.int_le, cc, q);
                                    int_le_or_lt_elim(
                                        b,
                                        c,
                                        o,
                                        a,
                                        b.c0(c.int_zero),
                                        target,
                                        |b, h_a_le_0| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let q = b.app2(d.int_quot, a, bb);
                                            let target = b.app2(c.int_le, cc, q);
                                            int_le_or_lt_elim(
                                                b,
                                                c,
                                                o,
                                                cc,
                                                q,
                                                target,
                                                |_b, h_le| h_le,
                                                |b, h_q_lt_c| {
                                                    let bb = b.var("b");
                                                    let a = b.var("a");
                                                    let cc = b.var("c");
                                                    let hb = b.var("hb");
                                                    let ha = b.var("ha");
                                                    let ha0 = b.shift(h_a_le_0, 0, 2);
                                                    let q = b.app2(d.int_quot, a, bb);
                                                    let cm1 =
                                                        b.app2(c.int_sub, cc, b.c0(c.int_one));
                                                    let q_le_cm1 =
                                                        lt_to_le_sub_one(b, q, cc, h_q_lt_c);
                                                    let cm1b = b.app2(c.int_mul, cm1, bb);
                                                    let qb = b.app2(c.int_mul, q, bb);
                                                    let qb_le_cm1b = b.apps(
                                                        b.c0(m.int_mul_monotone_pos),
                                                        &[q, cm1, bb, q_le_cm1, hb],
                                                    );
                                                    let a_le_qb = b.apps(
                                                        b.c0(int_div_bound_nonpos),
                                                        &[a, bb, ha0],
                                                    );
                                                    let a_le_cm1b = b.apps(
                                                        b.c0(o.int_le_trans),
                                                        &[a, qb, cm1b, a_le_qb, qb_le_cm1b],
                                                    );
                                                    let cm1b_lt_cm1b = b.apps(
                                                        b.c0(o.int_lt_le_trans),
                                                        &[cm1b, a, cm1b, ha, a_le_cm1b],
                                                    );
                                                    let absurd =
                                                        b.app2(o.int_lt_irrefl, cm1b, cm1b_lt_cm1b);
                                                    b.empty_elim(b.app2(c.int_le, cc, q), absurd)
                                                },
                                            )
                                        },
                                        |b, h_0_lt_a| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let hc = b.var("hc");
                                            let hb = b.var("hb");
                                            let zero = b.c0(c.int_zero);
                                            let z_le_a =
                                                b.apps(b.c0(o.int_lt_to_le), &[zero, a, h_0_lt_a]);
                                            let z_eq_0b = b.sym(
                                                i,
                                                b.app2(c.int_mul, zero, bb),
                                                zero,
                                                b.app1(m.int_mul_zero_left, bb),
                                            );
                                            let zb_le_a = b.apps(
                                                b.c0(o.int_le_subst_left),
                                                &[
                                                    zero,
                                                    b.app2(c.int_mul, zero, bb),
                                                    a,
                                                    z_eq_0b,
                                                    z_le_a,
                                                ],
                                            );
                                            let q = b.app2(d.int_quot, a, bb);
                                            let z_le_q = b.apps(
                                                b.c0(int_quot_bound_pos_lower),
                                                &[bb, a, zero, hb, zb_le_a],
                                            );
                                            b.apps(b.c0(o.int_le_trans), &[cc, zero, q, hc, z_le_q])
                                        },
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 25. int_quot_bound_neg_upper_strict : Π(b a c : Int). 0 <= c -> b <= -1 -> (c + 1) * b < a -> int_quot a b <= c
    let int_quot_bound_neg_upper_strict = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("c", i, |b| {
                        let bb = b.var("b");
                        let a = b.var("a");
                        let cc = b.var("c");
                        let c1 = b.app2(c.int_add, cc, b.c0(c.int_one));
                        b.arrow(
                            b.app2(c.int_le, b.c0(c.int_zero), cc),
                            b.arrow(
                                b.app2(c.int_le, bb, b.c0(c.int_neg_one)),
                                b.arrow(
                                    b.app2(c.int_lt, b.app2(c.int_mul, c1, bb), a),
                                    b.app2(c.int_le, b.app2(d.int_quot, a, bb), cc),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("c", i, |b| {
                        let hc_ty = b.app2(c.int_le, b.c0(c.int_zero), b.var("c"));
                        b.lam("hc", hc_ty, |b| {
                            let hb_ty = b.app2(c.int_le, b.var("b"), b.c0(c.int_neg_one));
                            b.lam("hb", hb_ty, |b| {
                                let ha_ty = b.app2(
                                    c.int_lt,
                                    b.app2(
                                        c.int_mul,
                                        b.app2(c.int_add, b.var("c"), b.c0(c.int_one)),
                                        b.var("b"),
                                    ),
                                    b.var("a"),
                                );
                                b.lam("ha", ha_ty, |b| {
                                    let bb = b.var("b");
                                    let a = b.var("a");
                                    let cc = b.var("c");
                                    let q = b.app2(d.int_quot, a, bb);
                                    let target = b.app2(c.int_le, q, cc);
                                    int_le_or_lt_elim(
                                        b,
                                        c,
                                        o,
                                        a,
                                        b.c0(c.int_zero),
                                        target,
                                        |b, h_a_le_0| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let q = b.app2(d.int_quot, a, bb);
                                            let target = b.app2(c.int_le, q, cc);
                                            int_le_or_lt_elim(
                                                b,
                                                c,
                                                o,
                                                q,
                                                cc,
                                                target,
                                                |_b, h_le| h_le,
                                                |b, h_c_lt_q| {
                                                    let bb = b.var("b");
                                                    let a = b.var("a");
                                                    let cc = b.var("c");
                                                    let hb = b.var("hb");
                                                    let ha = b.var("ha");
                                                    let ha0 = b.shift(h_a_le_0, 0, 2);
                                                    let q = b.app2(d.int_quot, a, bb);
                                                    let c1 = b.app2(c.int_add, cc, b.c0(c.int_one));
                                                    let c1_le_q = b.apps(
                                                        b.c0(o.int_lt_to_add_one_le),
                                                        &[cc, q, h_c_lt_q],
                                                    );
                                                    let c1b = b.app2(c.int_mul, c1, bb);
                                                    let qb = b.app2(c.int_mul, q, bb);
                                                    let qb_le_c1b = b.apps(
                                                        b.c0(m.int_mul_antitone_neg),
                                                        &[c1, q, bb, c1_le_q, hb],
                                                    );
                                                    let a_le_qb = b.apps(
                                                        b.c0(int_div_bound_nonpos),
                                                        &[a, bb, ha0],
                                                    );
                                                    let a_le_c1b = b.apps(
                                                        b.c0(o.int_le_trans),
                                                        &[a, qb, c1b, a_le_qb, qb_le_c1b],
                                                    );
                                                    let c1b_lt_c1b = b.apps(
                                                        b.c0(o.int_lt_le_trans),
                                                        &[c1b, a, c1b, ha, a_le_c1b],
                                                    );
                                                    let absurd =
                                                        b.app2(o.int_lt_irrefl, c1b, c1b_lt_c1b);
                                                    b.empty_elim(b.app2(c.int_le, q, cc), absurd)
                                                },
                                            )
                                        },
                                        |b, h_0_lt_a| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let hc = b.var("hc");
                                            let hb = b.var("hb");
                                            let zero = b.c0(c.int_zero);
                                            let z_le_a =
                                                b.apps(b.c0(o.int_lt_to_le), &[zero, a, h_0_lt_a]);
                                            let z_eq_0b = b.sym(
                                                i,
                                                b.app2(c.int_mul, zero, bb),
                                                zero,
                                                b.app1(m.int_mul_zero_left, bb),
                                            );
                                            let zb_le_a = b.apps(
                                                b.c0(o.int_le_subst_left),
                                                &[
                                                    zero,
                                                    b.app2(c.int_mul, zero, bb),
                                                    a,
                                                    z_eq_0b,
                                                    z_le_a,
                                                ],
                                            );
                                            let q = b.app2(d.int_quot, a, bb);
                                            let q_le_0 = b.apps(
                                                b.c0(int_quot_bound_neg_upper),
                                                &[bb, a, zero, hb, zb_le_a],
                                            );
                                            b.apps(b.c0(o.int_le_trans), &[q, zero, cc, q_le_0, hc])
                                        },
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 26. int_quot_bound_neg_lower_strict : Π(b a c : Int). c <= 0 -> b <= -1 -> a < (c - 1) * b -> c <= int_quot a b
    let int_quot_bound_neg_lower_strict = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("b", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("c", i, |b| {
                        let bb = b.var("b");
                        let a = b.var("a");
                        let cc = b.var("c");
                        let cm1 = b.app2(c.int_sub, cc, b.c0(c.int_one));
                        b.arrow(
                            b.app2(c.int_le, cc, b.c0(c.int_zero)),
                            b.arrow(
                                b.app2(c.int_le, bb, b.c0(c.int_neg_one)),
                                b.arrow(
                                    b.app2(c.int_lt, a, b.app2(c.int_mul, cm1, bb)),
                                    b.app2(c.int_le, cc, b.app2(d.int_quot, a, bb)),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("b", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("c", i, |b| {
                        let hc_ty = b.app2(c.int_le, b.var("c"), b.c0(c.int_zero));
                        b.lam("hc", hc_ty, |b| {
                            let hb_ty = b.app2(c.int_le, b.var("b"), b.c0(c.int_neg_one));
                            b.lam("hb", hb_ty, |b| {
                                let ha_ty = b.app2(
                                    c.int_lt,
                                    b.var("a"),
                                    b.app2(
                                        c.int_mul,
                                        b.app2(c.int_sub, b.var("c"), b.c0(c.int_one)),
                                        b.var("b"),
                                    ),
                                );
                                b.lam("ha", ha_ty, |b| {
                                    let bb = b.var("b");
                                    let a = b.var("a");
                                    let cc = b.var("c");
                                    let q = b.app2(d.int_quot, a, bb);
                                    let target = b.app2(c.int_le, cc, q);
                                    int_le_or_lt_elim(
                                        b,
                                        c,
                                        o,
                                        b.c0(c.int_zero),
                                        a,
                                        target,
                                        |b, h_0_le_a| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let q = b.app2(d.int_quot, a, bb);
                                            let target = b.app2(c.int_le, cc, q);
                                            int_le_or_lt_elim(
                                                b,
                                                c,
                                                o,
                                                cc,
                                                q,
                                                target,
                                                |_b, h_le| h_le,
                                                |b, h_q_lt_c| {
                                                    let bb = b.var("b");
                                                    let a = b.var("a");
                                                    let cc = b.var("c");
                                                    let hb = b.var("hb");
                                                    let ha = b.var("ha");
                                                    let h0a = b.shift(h_0_le_a, 0, 2);
                                                    let q = b.app2(d.int_quot, a, bb);
                                                    let cm1 =
                                                        b.app2(c.int_sub, cc, b.c0(c.int_one));
                                                    let q_le_cm1 =
                                                        lt_to_le_sub_one(b, q, cc, h_q_lt_c);
                                                    let cm1b = b.app2(c.int_mul, cm1, bb);
                                                    let qb = b.app2(c.int_mul, q, bb);
                                                    let cm1b_le_qb = b.apps(
                                                        b.c0(m.int_mul_antitone_neg),
                                                        &[q, cm1, bb, q_le_cm1, hb],
                                                    );
                                                    let qb_le_a = b.apps(
                                                        b.c0(int_div_bound_nonneg),
                                                        &[a, bb, h0a],
                                                    );
                                                    let cm1b_le_a = b.apps(
                                                        b.c0(o.int_le_trans),
                                                        &[cm1b, qb, a, cm1b_le_qb, qb_le_a],
                                                    );
                                                    let cm1b_lt_cm1b = b.apps(
                                                        b.c0(o.int_le_lt_trans),
                                                        &[cm1b, a, cm1b, cm1b_le_a, ha],
                                                    );
                                                    let absurd =
                                                        b.app2(o.int_lt_irrefl, cm1b, cm1b_lt_cm1b);
                                                    b.empty_elim(b.app2(c.int_le, cc, q), absurd)
                                                },
                                            )
                                        },
                                        |b, h_a_lt_0| {
                                            let bb = b.var("b");
                                            let a = b.var("a");
                                            let cc = b.var("c");
                                            let hc = b.var("hc");
                                            let hb = b.var("hb");
                                            let zero = b.c0(c.int_zero);
                                            let a_le_0 =
                                                b.apps(b.c0(o.int_lt_to_le), &[a, zero, h_a_lt_0]);
                                            let z_eq_0b = b.sym(
                                                i,
                                                b.app2(c.int_mul, zero, bb),
                                                zero,
                                                b.app1(m.int_mul_zero_left, bb),
                                            );
                                            let a_le_0b = b.apps(
                                                b.c0(o.int_le_subst_right),
                                                &[
                                                    a,
                                                    zero,
                                                    b.app2(c.int_mul, zero, bb),
                                                    z_eq_0b,
                                                    a_le_0,
                                                ],
                                            );
                                            let q = b.app2(d.int_quot, a, bb);
                                            let z_le_q = b.apps(
                                                b.c0(int_quot_bound_neg_lower),
                                                &[bb, a, zero, hb, a_le_0b],
                                            );
                                            b.apps(b.c0(o.int_le_trans), &[cc, zero, q, hc, z_le_q])
                                        },
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 27. int_mul_interval_lower :
    //     Π(a b al ah bl bh c : Int). al <= a -> a <= ah -> bl <= b -> b <= bh ->
    //       c <= al*bl -> c <= al*bh -> c <= ah*bl -> c <= ah*bh -> c <= a*b
    let int_mul_interval_lower = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("al", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bl", i, |b| {
                                b.pi("bh", i, |b| {
                                    b.pi("c", i, |b| {
                                        let a = b.var("a");
                                        let bb = b.var("b");
                                        let al = b.var("al");
                                        let ah = b.var("ah");
                                        let bl = b.var("bl");
                                        let bh = b.var("bh");
                                        let cc = b.var("c");
                                        let g = b.app2(c.int_le, cc, b.app2(c.int_mul, a, bb));
                                        b.arrow(
                                            b.app2(c.int_le, al, a),
                                            b.arrow(
                                                b.app2(c.int_le, a, ah),
                                                b.arrow(
                                                    b.app2(c.int_le, bl, bb),
                                                    b.arrow(
                                                        b.app2(c.int_le, bb, bh),
                                                        b.arrow(
                                                            b.app2(
                                                                c.int_le,
                                                                cc,
                                                                b.app2(c.int_mul, al, bl),
                                                            ),
                                                            b.arrow(
                                                                b.app2(
                                                                    c.int_le,
                                                                    cc,
                                                                    b.app2(c.int_mul, al, bh),
                                                                ),
                                                                b.arrow(
                                                                    b.app2(
                                                                        c.int_le,
                                                                        cc,
                                                                        b.app2(c.int_mul, ah, bl),
                                                                    ),
                                                                    b.arrow(
                                                                        b.app2(
                                                                            c.int_le,
                                                                            cc,
                                                                            b.app2(
                                                                                c.int_mul, ah, bh,
                                                                            ),
                                                                        ),
                                                                        g,
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        )
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("al", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bl", i, |b| {
                                b.lam("bh", i, |b| {
                                    b.lam("c", i, |b| {
                                        let h1 = b.app2(c.int_le, b.var("al"), b.var("a"));
                                        b.lam("hal", h1, |b| {
                                            let h2 = b.app2(c.int_le, b.var("a"), b.var("ah"));
                                            b.lam("hah", h2, |b| {
                                                let h3 = b.app2(c.int_le, b.var("bl"), b.var("b"));
                                                b.lam("hbl", h3, |b| {
                                                    let h4 = b.app2(c.int_le, b.var("b"), b.var("bh"));
                                                    b.lam("hbh", h4, |b| {
                                                        let h5 = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("al"), b.var("bl")));
                                                        b.lam("hll", h5, |b| {
                                                            let h6 = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("al"), b.var("bh")));
                                                            b.lam("hlh", h6, |b| {
                                                                let h7 = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("ah"), b.var("bl")));
                                                                b.lam("hhl", h7, |b| {
                                                                    let h8 = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("ah"), b.var("bh")));
                                                                    b.lam("hhh", h8, |b| {
                                                                        let bb = b.var("b");
                                                                        let target = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("a"), bb));
                                                                        int_le_or_lt_elim(
                                                                            b,
                                                                            c,
                                                                            o,
                                                                            b.c0(c.int_zero),
                                                                            bb,
                                                                            target,
                                                                            |b, h_0_le_b| {
                                                                                let al = b.var("al");
                                                                                let target = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("a"), b.var("b")));
                                                                                int_le_or_lt_elim(
                                                                                    b,
                                                                                    c,
                                                                                    o,
                                                                                    b.c0(c.int_zero),
                                                                                    al,
                                                                                    target,
                                                                                    |b, h_0_le_al| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let al = b.var("al");
                                                                                        let bl = b.var("bl");
                                                                                        let cc = b.var("c");
                                                                                        let h0b = b.shift(h_0_le_b, 0, 2);
                                                                                        let al_bl_le_al_b = b.apps(b.c0(m.int_mul_le_mono_left), &[al, bl, bb, h_0_le_al, b.var("hbl")]);
                                                                                        let al_b_le_a_b = b.apps(b.c0(m.int_mul_le_mono_right), &[al, a, bb, h0b, b.var("hal")]);
                                                                                        let c_le_alb = b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, al, bl), b.app2(c.int_mul, al, bb), b.var("hll"), al_bl_le_al_b]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, al, bb), b.app2(c.int_mul, a, bb), c_le_alb, al_b_le_a_b])
                                                                                    },
                                                                                    |b, h_al_lt_0| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let al = b.var("al");
                                                                                        let bh = b.var("bh");
                                                                                        let cc = b.var("c");
                                                                                        let h0b = b.shift(h_0_le_b, 0, 2);
                                                                                        let al_le_m1 = lt_zero_to_le_neg_one(b, al, h_al_lt_0);
                                                                                        let al_bh_le_al_b = mul_antitone_left(b, al, bb, bh, b.var("hbh"), al_le_m1);
                                                                                        let al_b_le_a_b = b.apps(b.c0(m.int_mul_le_mono_right), &[al, a, bb, h0b, b.var("hal")]);
                                                                                        let c_le_alb = b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, al, bh), b.app2(c.int_mul, al, bb), b.var("hlh"), al_bh_le_al_b]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, al, bb), b.app2(c.int_mul, a, bb), c_le_alb, al_b_le_a_b])
                                                                                    },
                                                                                )
                                                                            },
                                                                            |b, h_b_lt_0| {
                                                                                let ah = b.var("ah");
                                                                                let target = b.app2(c.int_le, b.var("c"), b.app2(c.int_mul, b.var("a"), b.var("b")));
                                                                                int_le_or_lt_elim(
                                                                                    b,
                                                                                    c,
                                                                                    o,
                                                                                    b.c0(c.int_zero),
                                                                                    ah,
                                                                                    target,
                                                                                    |b, h_0_le_ah| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let ah = b.var("ah");
                                                                                        let bl = b.var("bl");
                                                                                        let cc = b.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(b, bb, b.shift(h_b_lt_0, 0, 2));
                                                                                        let ah_bl_le_ah_b = b.apps(b.c0(m.int_mul_le_mono_left), &[ah, bl, bb, h_0_le_ah, b.var("hbl")]);
                                                                                        let ah_b_le_a_b = b.apps(b.c0(m.int_mul_antitone_neg), &[a, ah, bb, b.var("hah"), b_le_m1]);
                                                                                        let c_le_ahb = b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, ah, bl), b.app2(c.int_mul, ah, bb), b.var("hhl"), ah_bl_le_ah_b]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, ah, bb), b.app2(c.int_mul, a, bb), c_le_ahb, ah_b_le_a_b])
                                                                                    },
                                                                                    |b, h_ah_lt_0| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let ah = b.var("ah");
                                                                                        let bh = b.var("bh");
                                                                                        let cc = b.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(b, bb, b.shift(h_b_lt_0, 0, 2));
                                                                                        let ah_le_m1 = lt_zero_to_le_neg_one(b, ah, h_ah_lt_0);
                                                                                        let ah_bh_le_ah_b = mul_antitone_left(b, ah, bb, bh, b.var("hbh"), ah_le_m1);
                                                                                        let ah_b_le_a_b = b.apps(b.c0(m.int_mul_antitone_neg), &[a, ah, bb, b.var("hah"), b_le_m1]);
                                                                                        let c_le_ahb = b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, ah, bh), b.app2(c.int_mul, ah, bb), b.var("hhh"), ah_bh_le_ah_b]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[cc, b.app2(c.int_mul, ah, bb), b.app2(c.int_mul, a, bb), c_le_ahb, ah_b_le_a_b])
                                                                                    },
                                                                                )
                                                                            },
                                                                        )
                                                                    })
                                                                })
                                                            })
                                                        })
                                                    })
                                                })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 28. int_mul_interval_upper :
    //     Π(a b al ah bl bh c : Int). al <= a -> a <= ah -> bl <= b -> b <= bh ->
    //       al*bl <= c -> al*bh <= c -> ah*bl <= c -> ah*bh <= c -> a*b <= c
    let int_mul_interval_upper = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("al", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bl", i, |b| {
                                b.pi("bh", i, |b| {
                                    b.pi("c", i, |b| {
                                        let a = b.var("a");
                                        let bb = b.var("b");
                                        let al = b.var("al");
                                        let ah = b.var("ah");
                                        let bl = b.var("bl");
                                        let bh = b.var("bh");
                                        let cc = b.var("c");
                                        let g = b.app2(c.int_le, b.app2(c.int_mul, a, bb), cc);
                                        b.arrow(
                                            b.app2(c.int_le, al, a),
                                            b.arrow(
                                                b.app2(c.int_le, a, ah),
                                                b.arrow(
                                                    b.app2(c.int_le, bl, bb),
                                                    b.arrow(
                                                        b.app2(c.int_le, bb, bh),
                                                        b.arrow(
                                                            b.app2(
                                                                c.int_le,
                                                                b.app2(c.int_mul, al, bl),
                                                                cc,
                                                            ),
                                                            b.arrow(
                                                                b.app2(
                                                                    c.int_le,
                                                                    b.app2(c.int_mul, al, bh),
                                                                    cc,
                                                                ),
                                                                b.arrow(
                                                                    b.app2(
                                                                        c.int_le,
                                                                        b.app2(c.int_mul, ah, bl),
                                                                        cc,
                                                                    ),
                                                                    b.arrow(
                                                                        b.app2(
                                                                            c.int_le,
                                                                            b.app2(
                                                                                c.int_mul, ah, bh,
                                                                            ),
                                                                            cc,
                                                                        ),
                                                                        g,
                                                                    ),
                                                                ),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        )
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("al", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bl", i, |b| {
                                b.lam("bh", i, |b| {
                                    b.lam("c", i, |b| {
                                        let h1 = b.app2(c.int_le, b.var("al"), b.var("a"));
                                        b.lam("hal", h1, |b| {
                                            let h2 = b.app2(c.int_le, b.var("a"), b.var("ah"));
                                            b.lam("hah", h2, |b| {
                                                let h3 = b.app2(c.int_le, b.var("bl"), b.var("b"));
                                                b.lam("hbl", h3, |b| {
                                                    let h4 = b.app2(c.int_le, b.var("b"), b.var("bh"));
                                                    b.lam("hbh", h4, |b| {
                                                        let h5 = b.app2(c.int_le, b.app2(c.int_mul, b.var("al"), b.var("bl")), b.var("c"));
                                                        b.lam("hll", h5, |b| {
                                                            let h6 = b.app2(c.int_le, b.app2(c.int_mul, b.var("al"), b.var("bh")), b.var("c"));
                                                            b.lam("hlh", h6, |b| {
                                                                let h7 = b.app2(c.int_le, b.app2(c.int_mul, b.var("ah"), b.var("bl")), b.var("c"));
                                                                b.lam("hhl", h7, |b| {
                                                                    let h8 = b.app2(c.int_le, b.app2(c.int_mul, b.var("ah"), b.var("bh")), b.var("c"));
                                                                    b.lam("hhh", h8, |b| {
                                                                        let bb = b.var("b");
                                                                        let target = b.app2(c.int_le, b.app2(c.int_mul, b.var("a"), bb), b.var("c"));
                                                                        int_le_or_lt_elim(
                                                                            b,
                                                                            c,
                                                                            o,
                                                                            b.c0(c.int_zero),
                                                                            bb,
                                                                            target,
                                                                            |b, h_0_le_b| {
                                                                                let ah = b.var("ah");
                                                                                let target = b.app2(c.int_le, b.app2(c.int_mul, b.var("a"), b.var("b")), b.var("c"));
                                                                                int_le_or_lt_elim(
                                                                                    b,
                                                                                    c,
                                                                                    o,
                                                                                    b.c0(c.int_zero),
                                                                                    ah,
                                                                                    target,
                                                                                    |b, h_0_le_ah| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let ah = b.var("ah");
                                                                                        let bh = b.var("bh");
                                                                                        let cc = b.var("c");
                                                                                        let h0b = b.shift(h_0_le_b, 0, 2);
                                                                                        let a_b_le_ah_b = b.apps(b.c0(m.int_mul_le_mono_right), &[a, ah, bb, h0b, b.var("hah")]);
                                                                                        let ah_b_le_ah_bh = b.apps(b.c0(m.int_mul_le_mono_left), &[ah, bb, bh, h_0_le_ah, b.var("hbh")]);
                                                                                        let ab_le_ahbh = b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, ah, bb), b.app2(c.int_mul, ah, bh), a_b_le_ah_b, ah_b_le_ah_bh]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, ah, bh), cc, ab_le_ahbh, b.var("hhh")])
                                                                                    },
                                                                                    |b, h_ah_lt_0| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let ah = b.var("ah");
                                                                                        let bl = b.var("bl");
                                                                                        let cc = b.var("c");
                                                                                        let h0b = b.shift(h_0_le_b, 0, 2);
                                                                                        let ah_le_m1 = lt_zero_to_le_neg_one(b, ah, h_ah_lt_0);
                                                                                        let a_b_le_ah_b = b.apps(b.c0(m.int_mul_le_mono_right), &[a, ah, bb, h0b, b.var("hah")]);
                                                                                        let ah_b_le_ah_bl = mul_antitone_left(b, ah, bl, bb, b.var("hbl"), ah_le_m1);
                                                                                        let ab_le_ahbl = b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, ah, bb), b.app2(c.int_mul, ah, bl), a_b_le_ah_b, ah_b_le_ah_bl]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, ah, bl), cc, ab_le_ahbl, b.var("hhl")])
                                                                                    },
                                                                                )
                                                                            },
                                                                            |b, h_b_lt_0| {
                                                                                let al = b.var("al");
                                                                                let target = b.app2(c.int_le, b.app2(c.int_mul, b.var("a"), b.var("b")), b.var("c"));
                                                                                int_le_or_lt_elim(
                                                                                    b,
                                                                                    c,
                                                                                    o,
                                                                                    b.c0(c.int_zero),
                                                                                    al,
                                                                                    target,
                                                                                    |b, h_0_le_al| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let al = b.var("al");
                                                                                        let bh = b.var("bh");
                                                                                        let cc = b.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(b, bb, b.shift(h_b_lt_0, 0, 2));
                                                                                        let a_b_le_al_b = b.apps(b.c0(m.int_mul_antitone_neg), &[al, a, bb, b.var("hal"), b_le_m1]);
                                                                                        let al_b_le_al_bh = b.apps(b.c0(m.int_mul_le_mono_left), &[al, bb, bh, h_0_le_al, b.var("hbh")]);
                                                                                        let ab_le_albh = b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, al, bb), b.app2(c.int_mul, al, bh), a_b_le_al_b, al_b_le_al_bh]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, al, bh), cc, ab_le_albh, b.var("hlh")])
                                                                                    },
                                                                                    |b, h_al_lt_0| {
                                                                                        let a = b.var("a");
                                                                                        let bb = b.var("b");
                                                                                        let al = b.var("al");
                                                                                        let bl = b.var("bl");
                                                                                        let cc = b.var("c");
                                                                                        let b_le_m1 = lt_zero_to_le_neg_one(b, bb, b.shift(h_b_lt_0, 0, 2));
                                                                                        let al_le_m1 = lt_zero_to_le_neg_one(b, al, h_al_lt_0);
                                                                                        let a_b_le_al_b = b.apps(b.c0(m.int_mul_antitone_neg), &[al, a, bb, b.var("hal"), b_le_m1]);
                                                                                        let al_b_le_al_bl = mul_antitone_left(b, al, bl, bb, b.var("hbl"), al_le_m1);
                                                                                        let ab_le_albl = b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, al, bb), b.app2(c.int_mul, al, bl), a_b_le_al_b, al_b_le_al_bl]);
                                                                                        b.apps(b.c0(o.int_le_trans), &[b.app2(c.int_mul, a, bb), b.app2(c.int_mul, al, bl), cc, ab_le_albl, b.var("hll")])
                                                                                    },
                                                                                )
                                                                            },
                                                                        )
                                                                    })
                                                                })
                                                            })
                                                        })
                                                    })
                                                })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 29. int_mul_step_double :
    //     Π(a b r ah rh : Int). Id Int (int_double ah) a -> Id Int (int_double rh) r ->
    //       Id Int (int_mul ah b) rh -> Id Int (int_mul a b) r
    let int_mul_step_double = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("r", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("rh", i, |b| {
                                let h1 = b.id(i, b.app1(c.int_double, b.var("ah")), b.var("a"));
                                let h2 = b.id(i, b.app1(c.int_double, b.var("rh")), b.var("r"));
                                let h3 = b.id(
                                    i,
                                    b.app2(c.int_mul, b.var("ah"), b.var("b")),
                                    b.var("rh"),
                                );
                                let g =
                                    b.id(i, b.app2(c.int_mul, b.var("a"), b.var("b")), b.var("r"));
                                b.arrow(h1, b.arrow(h2, b.arrow(h3, g)))
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("r", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("rh", i, |b| {
                                let h1 = b.id(i, b.app1(c.int_double, b.var("ah")), b.var("a"));
                                b.lam("ea", h1, |b| {
                                    let h2 = b.id(i, b.app1(c.int_double, b.var("rh")), b.var("r"));
                                    b.lam("er", h2, |b| {
                                        let h3 = b.id(
                                            i,
                                            b.app2(c.int_mul, b.var("ah"), b.var("b")),
                                            b.var("rh"),
                                        );
                                        b.lam("eh", h3, |b| {
                                            let a = b.var("a");
                                            let bb = b.var("b");
                                            let r = b.var("r");
                                            let ah = b.var("ah");
                                            let rh = b.var("rh");
                                            let dah = b.app1(c.int_double, ah);
                                            let ahb = b.app2(c.int_mul, ah, bb);
                                            let s0 = b.app2(c.int_mul, a, bb);
                                            let s1 = b.app2(c.int_mul, dah, bb);
                                            let s2 = b.app1(c.int_double, ahb);
                                            let s3 = b.app1(c.int_double, rh);
                                            let e01 = b.cong(
                                                i,
                                                i,
                                                b.lam("t", i, |b| {
                                                    b.app2(c.int_mul, b.var("t"), b.shift(bb, 0, 1))
                                                }),
                                                a,
                                                dah,
                                                b.sym(i, dah, a, b.var("ea")),
                                            );
                                            let e12 = b.app2(m.int_double_mul, ah, bb);
                                            let e23 = b.cong(
                                                i,
                                                i,
                                                b.c0(c.int_double),
                                                ahb,
                                                rh,
                                                b.var("eh"),
                                            );
                                            b.trans_chain(
                                                i,
                                                s0,
                                                &[
                                                    (s1, e01),
                                                    (s2, e12),
                                                    (s3, e23),
                                                    (r, b.var("er")),
                                                ],
                                            )
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 30. int_mul_step_odd :
    //     Π(a b r ah rh drh : Int). Id Int (int_odd ah) a -> Id Int (int_double rh) drh ->
    //       Id Int (int_mul ah b) rh -> Id Int (int_add drh b) r -> Id Int (int_mul a b) r
    let int_mul_step_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("r", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("rh", i, |b| {
                                b.pi("drh", i, |b| {
                                    let h1 = b.id(i, b.app1(c.int_odd, b.var("ah")), b.var("a"));
                                    let h2 =
                                        b.id(i, b.app1(c.int_double, b.var("rh")), b.var("drh"));
                                    let h3 = b.id(
                                        i,
                                        b.app2(c.int_mul, b.var("ah"), b.var("b")),
                                        b.var("rh"),
                                    );
                                    let h4 = b.id(
                                        i,
                                        b.app2(c.int_add, b.var("drh"), b.var("b")),
                                        b.var("r"),
                                    );
                                    let g = b.id(
                                        i,
                                        b.app2(c.int_mul, b.var("a"), b.var("b")),
                                        b.var("r"),
                                    );
                                    b.arrow(h1, b.arrow(h2, b.arrow(h3, b.arrow(h4, g))))
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    b.lam("r", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("rh", i, |b| {
                                b.lam("drh", i, |b| {
                                    let h1 = b.id(i, b.app1(c.int_odd, b.var("ah")), b.var("a"));
                                    b.lam("ea", h1, |b| {
                                        let h2 = b.id(
                                            i,
                                            b.app1(c.int_double, b.var("rh")),
                                            b.var("drh"),
                                        );
                                        b.lam("ed", h2, |b| {
                                            let h3 = b.id(
                                                i,
                                                b.app2(c.int_mul, b.var("ah"), b.var("b")),
                                                b.var("rh"),
                                            );
                                            b.lam("eh", h3, |b| {
                                                let h4 = b.id(
                                                    i,
                                                    b.app2(c.int_add, b.var("drh"), b.var("b")),
                                                    b.var("r"),
                                                );
                                                b.lam("er", h4, |b| {
                                                    let a = b.var("a");
                                                    let bb = b.var("b");
                                                    let r = b.var("r");
                                                    let ah = b.var("ah");
                                                    let rh = b.var("rh");
                                                    let drh = b.var("drh");
                                                    let one = b.c0(c.int_one);
                                                    let oah = b.app1(c.int_odd, ah);
                                                    let dah = b.app1(c.int_double, ah);
                                                    let dah1 = b.app2(c.int_add, dah, one);
                                                    let ahb = b.app2(c.int_mul, ah, bb);
                                                    let dah_b = b.app2(c.int_mul, dah, bb);
                                                    let one_b = b.app2(c.int_mul, one, bb);
                                                    let d_ahb = b.app1(c.int_double, ahb);
                                                    let d_rh = b.app1(c.int_double, rh);
                                                    let s0 = b.app2(c.int_mul, a, bb);
                                                    let s1 = b.app2(c.int_mul, oah, bb);
                                                    let s2 = b.app2(c.int_mul, dah1, bb);
                                                    let s3 = b.app2(c.int_add, dah_b, one_b);
                                                    let s4 = b.app2(c.int_add, d_ahb, one_b);
                                                    let s5 = b.app2(c.int_add, d_ahb, bb);
                                                    let s6 = b.app2(c.int_add, d_rh, bb);
                                                    let s7 = b.app2(c.int_add, drh, bb);
                                                    let e01 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_mul,
                                                                b.var("t"),
                                                                b.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        a,
                                                        oah,
                                                        b.sym(i, oah, a, b.var("ea")),
                                                    );
                                                    let e12 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_mul,
                                                                b.var("t"),
                                                                b.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        oah,
                                                        dah1,
                                                        b.app1(o.int_odd_eq_add, ah),
                                                    );
                                                    let e23 = b.apps(
                                                        b.c0(m.int_mul_distrib_add_right),
                                                        &[dah, one, bb],
                                                    );
                                                    let e34 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(one_b, 0, 1),
                                                            )
                                                        }),
                                                        dah_b,
                                                        d_ahb,
                                                        b.app2(m.int_double_mul, ah, bb),
                                                    );
                                                    let e45 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.shift(d_ahb, 0, 1),
                                                                b.var("t"),
                                                            )
                                                        }),
                                                        one_b,
                                                        bb,
                                                        b.app1(m.int_mul_one_left, bb),
                                                    );
                                                    let e56 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        d_ahb,
                                                        d_rh,
                                                        b.cong(
                                                            i,
                                                            i,
                                                            b.c0(c.int_double),
                                                            ahb,
                                                            rh,
                                                            b.var("eh"),
                                                        ),
                                                    );
                                                    let e67 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(bb, 0, 1),
                                                            )
                                                        }),
                                                        d_rh,
                                                        drh,
                                                        b.var("ed"),
                                                    );
                                                    b.trans_chain(
                                                        i,
                                                        s0,
                                                        &[
                                                            (s1, e01),
                                                            (s2, e12),
                                                            (s3, e23),
                                                            (s4, e34),
                                                            (s5, e45),
                                                            (s6, e56),
                                                            (s7, e67),
                                                            (r, b.var("er")),
                                                        ],
                                                    )
                                                })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    Some(IntegerDivLaws {
        nat_add_zero_right,
        nat_add_succ_right,
        nat_add_comm,
        nat_div_rem_spec,
        int_quot_rem_eq,
        int_rem_nonneg,
        int_rem_nonpos,
        nat_rem_le_dividend,
        int_rem_le_upper,
        int_rem_ge_lower,
        nat_div_le_dividend,
        int_quot_le_dividend,
        int_quot_lt_dividend,
        int_div_bound_nonneg,
        int_div_bound_nonpos,
        nat_rem_lt,
        int_rem_lt_pos,
        int_rem_gt_neg_pos,
        int_rem_neg_divisor,
        int_quot_bound_pos_upper,
        int_quot_bound_pos_lower,
        int_quot_bound_neg_upper,
        int_quot_bound_neg_lower,
        int_quot_bound_pos_upper_strict,
        int_quot_bound_pos_lower_strict,
        int_quot_bound_neg_upper_strict,
        int_quot_bound_neg_lower_strict,
        int_mul_interval_lower,
        int_mul_interval_upper,
        int_mul_step_double,
        int_mul_step_odd,
        int_rem_mul_zero_pos,
        int_rem_mul_zero_neg,
    })
}

pub(super) fn emit_wrap_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    d: IntegerDivOps,
    dl: IntegerDivLaws,
) -> Option<IntegerWrapLaws> {
    // 1. int_rem_small : Π(x mv : Int). int_le int_zero x -> int_lt x mv -> Id Int (int_rem x mv) x
    let int_rem_small = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("mv", i, |b| {
                    let x = b.var("x");
                    let mv = b.var("mv");
                    let z = b.c0(c.int_zero);
                    let r = b.app2(d.int_rem, x, mv);
                    b.arrow(
                        b.app2(c.int_le, z, x),
                        b.arrow(b.app2(c.int_lt, x, mv), b.id(i, r, x)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("mv", i, |b| {
                    let x = b.var("x");
                    let z = b.c0(c.int_zero);
                    let h0_ty = b.app2(c.int_le, z, x);
                    b.lam("h0", h0_ty, |b| {
                        let h1_ty = b.app2(c.int_lt, b.var("x"), b.var("mv"));
                        b.lam("h1", h1_ty, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let h0 = b.var("h0");
                            let h1 = b.var("h1");
                            let z = b.c0(c.int_zero);
                            let one = b.c0(c.int_one);
                            let z_lt_mv = b.apps(b.c0(o.int_le_lt_trans), &[z, x, mv, h0, h1]);
                            let z1_le_mv = b.apps(b.c0(o.int_lt_to_add_one_le), &[z, mv, z_lt_mv]);
                            let z1 = b.app2(c.int_add, z, one);
                            let z1_eq_1 = b.app1(o.int_add_zero_left, one);
                            let one_le_mv = b
                                .apps(b.c0(o.int_le_subst_left), &[z1, one, mv, z1_eq_1, z1_le_mv]);
                            let zm = b.app2(c.int_mul, z, mv);
                            let zm_eq_z = b.app1(m.int_mul_zero_left, mv);
                            let z_eq_zm = b.sym(i, zm, z, zm_eq_z);
                            let zm_le_x =
                                b.apps(b.c0(o.int_le_subst_left), &[z, zm, x, z_eq_zm, h0]);
                            let q = b.app2(d.int_quot, x, mv);
                            let z_le_q = b.apps(
                                b.c0(dl.int_quot_bound_pos_lower),
                                &[mv, x, z, one_le_mv, zm_le_x],
                            );
                            let z1m = b.app2(c.int_mul, z1, mv);
                            let one_m = b.app2(c.int_mul, one, mv);
                            let z1m_eq_1m = {
                                let motive = b.lam("w", i, |b| {
                                    let w = b.var("w");
                                    let z1 = b.app2(c.int_add, b.c0(c.int_zero), b.c0(c.int_one));
                                    b.lam("_p", b.id(i, z1, w), |b| {
                                        let z1 =
                                            b.app2(c.int_add, b.c0(c.int_zero), b.c0(c.int_one));
                                        let z1m = b.app2(c.int_mul, z1, b.var("mv"));
                                        let wm = b.app2(c.int_mul, b.var("w"), b.var("mv"));
                                        b.id(i, z1m, wm)
                                    })
                                });
                                b.id_elim(motive, b.refl(i, z1m), one, z1_eq_1)
                            };
                            let one_m_eq_mv = b.app1(m.int_mul_one_left, mv);
                            let z1m_eq_mv = b.trans(i, z1m, one_m, mv, z1m_eq_1m, one_m_eq_mv);
                            let mv_eq_z1m = b.sym(i, z1m, mv, z1m_eq_mv);
                            let x_lt_z1m =
                                b.apps(b.c0(o.int_lt_subst_right), &[x, mv, z1m, mv_eq_z1m, h1]);
                            let z_le_z = b.app1(o.int_le_refl, z);
                            let q_le_z = b.apps(
                                b.c0(dl.int_quot_bound_pos_upper_strict),
                                &[mv, x, z, z_le_z, one_le_mv, x_lt_z1m],
                            );
                            let q_eq_z = b.apps(b.c0(o.int_le_antisym), &[q, z, q_le_z, z_le_q]);
                            let r = b.app2(d.int_rem, x, mv);
                            let qm = b.app2(c.int_mul, q, mv);
                            let qm_plus_r = b.app2(c.int_add, qm, r);
                            let qr_eq_x = b.app2(dl.int_quot_rem_eq, x, mv);
                            let zm_plus_r = b.app2(c.int_add, zm, r);
                            let z_plus_r = b.app2(c.int_add, z, r);
                            let qmr_eq_zmr = {
                                let motive = b.lam("w", i, |b| {
                                    let w = b.var("w");
                                    let q = b.app2(d.int_quot, b.var("x"), b.var("mv"));
                                    b.lam("_p", b.id(i, q, w), |b| {
                                        let q = b.app2(d.int_quot, b.var("x"), b.var("mv"));
                                        let r = b.app2(d.int_rem, b.var("x"), b.var("mv"));
                                        let qmr =
                                            b.app2(c.int_add, b.app2(c.int_mul, q, b.var("mv")), r);
                                        let wmr = b.app2(
                                            c.int_add,
                                            b.app2(c.int_mul, b.var("w"), b.var("mv")),
                                            r,
                                        );
                                        b.id(i, qmr, wmr)
                                    })
                                });
                                b.id_elim(motive, b.refl(i, qm_plus_r), z, q_eq_z)
                            };
                            let zmr_eq_zr = {
                                let motive = b.lam("w", i, |b| {
                                    let w = b.var("w");
                                    let zm = b.app2(c.int_mul, b.c0(c.int_zero), b.var("mv"));
                                    b.lam("_p", b.id(i, zm, w), |b| {
                                        let zm = b.app2(c.int_mul, b.c0(c.int_zero), b.var("mv"));
                                        let r = b.app2(d.int_rem, b.var("x"), b.var("mv"));
                                        let zmr = b.app2(c.int_add, zm, r);
                                        let wr = b.app2(c.int_add, b.var("w"), r);
                                        b.id(i, zmr, wr)
                                    })
                                });
                                b.id_elim(motive, b.refl(i, zm_plus_r), z, zm_eq_z)
                            };
                            let zr_eq_r = b.app1(o.int_add_zero_left, r);
                            let qmr_eq_zr =
                                b.trans(i, qm_plus_r, zm_plus_r, z_plus_r, qmr_eq_zmr, zmr_eq_zr);
                            let qmr_eq_r = b.trans(i, qm_plus_r, z_plus_r, r, qmr_eq_zr, zr_eq_r);
                            let r_eq_qmr = b.sym(i, qm_plus_r, r, qmr_eq_r);
                            b.trans(i, r, qm_plus_r, x, r_eq_qmr, qr_eq_x)
                        })
                    })
                })
            })
        },
    )?;

    // 2. int_euc_mod_adjust_of_nonneg : Π(r mv : Int). int_le int_zero r -> Id Int (int_euc_mod_adjust r mv) r
    let int_euc_mod_adjust_of_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("r", i, |b| {
                b.pi("mv", i, |b| {
                    let r = b.var("r");
                    let mv = b.var("mv");
                    let z = b.c0(c.int_zero);
                    let adj = b.app2(d.int_euc_mod_adjust, r, mv);
                    b.arrow(b.app2(c.int_le, z, r), b.id(i, adj, r))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec0 = b.c_level(c.int_rec, 0);
            let irec1 = b.c_level(c.int_rec, 1);
            b.lam("r", i, |b| {
                b.lam("mv", i, |b| {
                    let r = b.var("r");
                    let motive = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let mv = b.var("mv");
                        let z = b.c0(c.int_zero);
                        let adj = b.app2(d.int_euc_mod_adjust, x, mv);
                        b.arrow(b.app2(c.int_le, z, x), b.id(i, adj, x))
                    });
                    let nonneg = b.lam("k", n, |b| {
                        let nk = b.app1(c.int_nonneg, b.var("k"));
                        let z = b.c0(c.int_zero);
                        b.lam("_h", b.app2(c.int_le, z, nk), |b| {
                            let nk = b.app1(c.int_nonneg, b.var("k"));
                            b.refl(i, nk)
                        })
                    });
                    let negsucc = b.lam("k", n, |b| {
                        let nk = b.app1(c.int_negsucc, b.var("k"));
                        let z = b.c0(c.int_zero);
                        b.lam("h", b.app2(c.int_le, z, nk), |b| {
                            let nk = b.app1(c.int_negsucc, b.var("k"));
                            let z = b.c0(c.int_zero);
                            let h = b.var("h");
                            let nd = b.app1(c.int_nonneg, b.fst(h));
                            let z_plus_nd = b.app2(c.int_add, z, nd);
                            let z_eq = b.app1(o.int_add_zero_left, nd);
                            let nd_eq_z = b.sym(i, z_plus_nd, nd, z_eq);
                            let nd_eq_nk = b.trans(i, nd, z_plus_nd, nk, nd_eq_z, b.snd(h));
                            let empty = b.empty();
                            let box_empty = b.boxed(empty);
                            let disc_motive = b.lam("_", i, |b| b.type_n(0));
                            let disc_nonneg = b.lam("_m", n, |b| b.two());
                            let disc_negsucc = b.lam("_m", n, |_| box_empty);
                            let id_motive = b.lam("w", i, |b| {
                                let w = b.var("w");
                                let nd = b.app1(c.int_nonneg, b.fst(b.var("h")));
                                b.lam("_p", b.id(i, nd, w), |b| {
                                    b.apps(
                                        irec1,
                                        &[disc_motive, disc_nonneg, disc_negsucc, b.var("w")],
                                    )
                                })
                            });
                            let boxed_absurd = b.id_elim(id_motive, b.two_zero(), nk, nd_eq_nk);
                            let box_motive = b.lam("_bx", box_empty, |b| {
                                let nk = b.app1(c.int_negsucc, b.var("k"));
                                b.id(i, b.app2(d.int_euc_mod_adjust, nk, b.var("mv")), nk)
                            });
                            let box_body = b.lam("e", empty, |b| {
                                let nk = b.app1(c.int_negsucc, b.var("k"));
                                let target =
                                    b.id(i, b.app2(d.int_euc_mod_adjust, nk, b.var("mv")), nk);
                                b.empty_elim(target, b.var("e"))
                            });
                            b.box_elim(box_motive, box_body, boxed_absurd)
                        })
                    });
                    b.apps(irec0, &[motive, nonneg, negsucc, r])
                })
            })
        },
    )?;

    // 3. int_wrap_range_id : Π(lo mv x : Int). int_le lo x -> int_lt x (int_add lo mv) -> Id Int (int_wrap_range lo mv x) x
    let int_wrap_range_id = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("lo", i, |b| {
                b.pi("mv", i, |b| {
                    b.pi("x", i, |b| {
                        let lo = b.var("lo");
                        let mv = b.var("mv");
                        let x = b.var("x");
                        let lom = b.app2(c.int_add, lo, mv);
                        let w = b.apps(b.c0(d.int_wrap_range), &[lo, mv, x]);
                        b.arrow(
                            b.app2(c.int_le, lo, x),
                            b.arrow(b.app2(c.int_lt, x, lom), b.id(i, w, x)),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("lo", i, |b| {
                b.lam("mv", i, |b| {
                    b.lam("x", i, |b| {
                        let lo = b.var("lo");
                        let x = b.var("x");
                        b.lam("h_lo", b.app2(c.int_le, lo, x), |b| {
                            let lom = b.app2(c.int_add, b.var("lo"), b.var("mv"));
                            b.lam("h_hi", b.app2(c.int_lt, b.var("x"), lom), |b| {
                                let lo = b.var("lo");
                                let mv = b.var("mv");
                                let x = b.var("x");
                                let h_lo = b.var("h_lo");
                                let h_hi = b.var("h_hi");
                                let z = b.c0(c.int_zero);
                                let one = b.c0(c.int_one);
                                let neg_lo = b.app1(c.int_neg, lo);
                                let lo_refl = b.app1(o.int_le_refl, lo);
                                let xm = b.app2(c.int_sub, x, lo);
                                let ll = b.app2(c.int_sub, lo, lo);
                                let ll_le_xm = b.apps(
                                    b.c0(o.int_sub_monotone_antitone),
                                    &[lo, x, lo, lo, h_lo, lo_refl],
                                );
                                let ll_eq_z = b.app1(o.int_sub_self_zero, lo);
                                let z_le_xm = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[ll, z, xm, ll_eq_z, ll_le_xm],
                                );

                                // x < lo + mv  ==>  (x + 1) - lo <= (lo + mv) - lo  ==>  (x - lo) + 1 <= mv  ==>  xm < mv
                                let lom = b.app2(c.int_add, lo, mv);
                                let x1 = b.app2(c.int_add, x, one);
                                let x1_le_lom =
                                    b.apps(b.c0(o.int_lt_to_add_one_le), &[x, lom, h_hi]);
                                let lhs0 = b.app2(c.int_sub, x1, lo);
                                let rhs0 = b.app2(c.int_sub, lom, lo);
                                let step_sub = b.apps(
                                    b.c0(o.int_sub_monotone_antitone),
                                    &[x1, lom, lo, lo, x1_le_lom, lo_refl],
                                );

                                let lhs1 = b.app2(c.int_add, x, b.app2(c.int_add, one, neg_lo));
                                let lhs2 = b.app2(c.int_add, x, b.app2(c.int_add, neg_lo, one));
                                let lhs3 = b.app2(c.int_add, xm, one);
                                let l01 = b.apps(b.c0(o.int_add_assoc), &[x, one, neg_lo]);
                                let c_1_nlo = b.app2(o.int_add_comm, one, neg_lo);
                                let l12 = {
                                    let to = b.app2(c.int_add, neg_lo, one);
                                    let motive = b.lam("w", i, |b| {
                                        let w = b.var("w");
                                        let from = b.app2(
                                            c.int_add,
                                            b.c0(c.int_one),
                                            b.app1(c.int_neg, b.var("lo")),
                                        );
                                        b.lam("_p", b.id(i, from, w), |b| {
                                            let x = b.var("x");
                                            let from = b.app2(
                                                c.int_add,
                                                b.c0(c.int_one),
                                                b.app1(c.int_neg, b.var("lo")),
                                            );
                                            let s = b.app2(c.int_add, x, from);
                                            let e = b.app2(c.int_add, x, b.var("w"));
                                            b.id(i, s, e)
                                        })
                                    });
                                    b.id_elim(motive, b.refl(i, lhs1), to, c_1_nlo)
                                };
                                let l32 = b.apps(b.c0(o.int_add_assoc), &[x, neg_lo, one]);
                                let l23 = b.sym(i, lhs3, lhs2, l32);
                                let l02 = b.trans(i, lhs0, lhs1, lhs2, l01, l12);
                                let eq_lhs = b.trans(i, lhs0, lhs2, lhs3, l02, l23);

                                let mlo = b.app2(c.int_add, mv, lo);
                                let rhs1 = b.app2(c.int_sub, mlo, lo);
                                let rhs2 = b.app2(c.int_add, mv, b.app2(c.int_add, lo, neg_lo));
                                let rhs3 = b.app2(c.int_add, mv, z);
                                let c_lom = b.app2(o.int_add_comm, lo, mv);
                                let r01 = {
                                    let motive = b.lam("w", i, |b| {
                                        let w = b.var("w");
                                        let lom = b.app2(c.int_add, b.var("lo"), b.var("mv"));
                                        b.lam("_p", b.id(i, lom, w), |b| {
                                            let lo = b.var("lo");
                                            let lom = b.app2(c.int_add, lo, b.var("mv"));
                                            let s = b.app2(c.int_sub, lom, lo);
                                            let e = b.app2(c.int_sub, b.var("w"), lo);
                                            b.id(i, s, e)
                                        })
                                    });
                                    b.id_elim(motive, b.refl(i, rhs0), mlo, c_lom)
                                };
                                let r12 = b.apps(b.c0(o.int_add_assoc), &[mv, lo, neg_lo]);
                                let lo_nlo_eq0 = b.app1(o.int_add_neg_right, lo);
                                let r23 = {
                                    let motive = b.lam("w", i, |b| {
                                        let w = b.var("w");
                                        let lo = b.var("lo");
                                        let from = b.app2(c.int_add, lo, b.app1(c.int_neg, lo));
                                        b.lam("_p", b.id(i, from, w), |b| {
                                            let mv = b.var("mv");
                                            let lo = b.var("lo");
                                            let from = b.app2(c.int_add, lo, b.app1(c.int_neg, lo));
                                            let s = b.app2(c.int_add, mv, from);
                                            let e = b.app2(c.int_add, mv, b.var("w"));
                                            b.id(i, s, e)
                                        })
                                    });
                                    b.id_elim(motive, b.refl(i, rhs2), z, lo_nlo_eq0)
                                };
                                let r34 = b.app1(o.int_add_zero_right, mv);
                                let r02 = b.trans(i, rhs0, rhs1, rhs2, r01, r12);
                                let r03 = b.trans(i, rhs0, rhs2, rhs3, r02, r23);
                                let eq_rhs = b.trans(i, rhs0, rhs3, mv, r03, r34);

                                let step_l = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[lhs0, lhs3, rhs0, eq_lhs, step_sub],
                                );
                                let xm1_le_mv = b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[lhs3, rhs0, mv, eq_rhs, step_l],
                                );
                                let xm_lt_mv =
                                    b.apps(b.c0(o.int_add_one_le_to_lt), &[xm, mv, xm1_le_mv]);

                                let rem = b.app2(d.int_rem, xm, mv);
                                let rem_eq_xm =
                                    b.apps(b.c0(int_rem_small), &[xm, mv, z_le_xm, xm_lt_mv]);
                                let adj_rem = b.app2(d.int_euc_mod_adjust, rem, mv);
                                let adj_xm = b.app2(d.int_euc_mod_adjust, xm, mv);
                                let adj_congr = {
                                    let motive = b.lam("w", i, |b| {
                                        let w = b.var("w");
                                        let xm = b.app2(c.int_sub, b.var("x"), b.var("lo"));
                                        let rem = b.app2(d.int_rem, xm, b.var("mv"));
                                        b.lam("_p", b.id(i, rem, w), |b| {
                                            let mv = b.var("mv");
                                            let xm = b.app2(c.int_sub, b.var("x"), b.var("lo"));
                                            let rem = b.app2(d.int_rem, xm, mv);
                                            let s = b.app2(d.int_euc_mod_adjust, rem, mv);
                                            let e = b.app2(d.int_euc_mod_adjust, b.var("w"), mv);
                                            b.id(i, s, e)
                                        })
                                    });
                                    b.id_elim(motive, b.refl(i, adj_rem), xm, rem_eq_xm)
                                };
                                let adj_xm_eq_xm =
                                    b.apps(b.c0(int_euc_mod_adjust_of_nonneg), &[xm, mv, z_le_xm]);
                                let adj_eq_xm =
                                    b.trans(i, adj_rem, adj_xm, xm, adj_congr, adj_xm_eq_xm);
                                let w_term = b.app2(c.int_add, lo, adj_rem);
                                let lo_plus_xm = b.app2(c.int_add, lo, xm);
                                let xm_plus_lo = b.app2(c.int_add, xm, lo);
                                let w_eq_loxm = {
                                    let motive = b.lam("w", i, |b| {
                                        let w = b.var("w");
                                        let lo = b.var("lo");
                                        let mv = b.var("mv");
                                        let xm = b.app2(c.int_sub, b.var("x"), lo);
                                        let adj_rem = b.app2(
                                            d.int_euc_mod_adjust,
                                            b.app2(d.int_rem, xm, mv),
                                            mv,
                                        );
                                        b.lam("_p", b.id(i, adj_rem, w), |b| {
                                            let lo = b.var("lo");
                                            let mv = b.var("mv");
                                            let xm = b.app2(c.int_sub, b.var("x"), lo);
                                            let adj_rem = b.app2(
                                                d.int_euc_mod_adjust,
                                                b.app2(d.int_rem, xm, mv),
                                                mv,
                                            );
                                            let s = b.app2(c.int_add, lo, adj_rem);
                                            let e = b.app2(c.int_add, lo, b.var("w"));
                                            b.id(i, s, e)
                                        })
                                    });
                                    b.id_elim(motive, b.refl(i, w_term), xm, adj_eq_xm)
                                };
                                let loxm_eq_xmlo = b.app2(o.int_add_comm, lo, xm);
                                let xmlo_eq_x = b.app2(o.int_add_cancel_sub, x, lo);
                                let w_eq_xmlo = b.trans(
                                    i,
                                    w_term,
                                    lo_plus_xm,
                                    xm_plus_lo,
                                    w_eq_loxm,
                                    loxm_eq_xmlo,
                                );
                                b.trans(i, w_term, xm_plus_lo, x, w_eq_xmlo, xmlo_eq_x)
                            })
                        })
                    })
                })
            })
        },
    )?;

    Some(IntegerWrapLaws {
        int_rem_small,
        int_euc_mod_adjust_of_nonneg,
        int_wrap_range_id,
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_floor_div_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    cmp: IntegerCompareOps,
    d: IntegerDivOps,
    dl: IntegerDivLaws,
) -> Option<IntegerFloorDivLaws> {
    // Helper 1: int_floor_div_mul_le : Π(x mv : Int). int_lt int_zero mv -> int_le (int_mul (int_floor_div x mv) mv) x
    let int_floor_div_mul_le = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("mv", i, |b| {
                    let x = b.var("x");
                    let mv = b.var("mv");
                    let z = b.c0(c.int_zero);
                    let fd = b.app2(d.int_floor_div, x, mv);
                    b.arrow(
                        b.app2(c.int_lt, z, mv),
                        b.app2(c.int_le, b.app2(c.int_mul, fd, mv), x),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let irec = b.c_level(c.int_rec, 0);
            b.lam("x", i, |b| {
                b.lam("mv", i, |b| {
                    let mv = b.var("mv");
                    let z = b.c0(c.int_zero);
                    b.lam("hd", b.app2(c.int_lt, z, mv), |b| {
                        let x = b.var("x");
                        let mv = b.var("mv");
                        let r = b.app2(d.int_rem, x, mv);
                        let motive = b.lam("rv", i, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let rv = b.var("rv");
                            let q = b.app2(d.int_quot, x, mv);
                            let r = b.app2(d.int_rem, x, mv);
                            let one = b.c0(c.int_one);
                            let qm1 = b.app2(c.int_sub, q, one);
                            let ct_m = b.lam("_", two, |_| i);
                            let fd_rv = b.case_two(ct_m, qm1, q, b.app1(cmp.int_is_nonneg, rv));
                            b.arrow(
                                b.id(i, r, rv),
                                b.app2(c.int_le, b.app2(c.int_mul, fd_rv, mv), x),
                            )
                        });
                        let nonneg_branch = b.lam("k", n, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let k = b.var("k");
                            let r = b.app2(d.int_rem, x, mv);
                            let nk = b.app1(c.int_nonneg, k);
                            b.lam("hr", b.id(i, r, nk), |b| {
                                let x = b.var("x");
                                let mv = b.var("mv");
                                let k = b.var("k");
                                let hr = b.var("hr");
                                let z = b.c0(c.int_zero);
                                let q = b.app2(d.int_quot, x, mv);
                                let r = b.app2(d.int_rem, x, mv);
                                let nk = b.app1(c.int_nonneg, k);
                                let qd = b.app2(c.int_mul, q, mv);
                                // 0 <= NonNeg k => 0 <= r => q*d + 0 <= q*d + r => q*d <= x
                                let z_le_nk = b.pair(k, b.app1(o.int_add_zero_left, nk));
                                let nk_eq_r = b.sym(i, r, nk, hr);
                                let z_le_r = b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[z, nk, r, nk_eq_r, z_le_nk],
                                );
                                let qd_le_qd = b.app1(o.int_le_refl, qd);
                                let qd0_le_qdr = b.apps(
                                    b.c0(o.int_add_monotone_both),
                                    &[qd, qd, z, r, qd_le_qd, z_le_r],
                                );
                                let qd0 = b.app2(c.int_add, qd, z);
                                let qdr = b.app2(c.int_add, qd, r);
                                let qd_le_qdr = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[qd0, qd, qdr, b.app1(o.int_add_zero_right, qd), qd0_le_qdr],
                                );
                                b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[qd, qdr, x, b.app2(dl.int_quot_rem_eq, x, mv), qd_le_qdr],
                                )
                            })
                        });
                        let negsucc_branch = b.lam("k", n, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let k = b.var("k");
                            let r = b.app2(d.int_rem, x, mv);
                            let nk = b.app1(c.int_negsucc, k);
                            b.lam("_hr", b.id(i, r, nk), |b| {
                                let x = b.var("x");
                                let mv = b.var("mv");
                                let hd = b.var("hd");
                                let one = b.c0(c.int_one);
                                let neg_one = b.app1(c.int_neg, one);
                                let neg_d = b.app1(c.int_neg, mv);
                                let q = b.app2(d.int_quot, x, mv);
                                let r = b.app2(d.int_rem, x, mv);
                                let qm1 = b.app2(c.int_sub, q, one);
                                let qd = b.app2(c.int_mul, q, mv);
                                let qm1_d = b.app2(c.int_mul, qm1, mv);
                                let qdr = b.app2(c.int_add, qd, r);
                                // -d < r => -d <= r => q*d + (-d) <= q*d + r = x
                                let nd_lt_r = b.apps(b.c0(dl.int_rem_gt_neg_pos), &[x, mv, hd]);
                                let nd_le_r = b.apps(b.c0(o.int_lt_to_le), &[neg_d, r, nd_lt_r]);
                                let qd_le_qd = b.app1(o.int_le_refl, qd);
                                let qd_nd = b.app2(c.int_add, qd, neg_d);
                                let qd_nd_le_qdr = b.apps(
                                    b.c0(o.int_add_monotone_both),
                                    &[qd, qd, neg_d, r, qd_le_qd, nd_le_r],
                                );
                                let qd_nd_le_x = b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[
                                        qd_nd,
                                        qdr,
                                        x,
                                        b.app2(dl.int_quot_rem_eq, x, mv),
                                        qd_nd_le_qdr,
                                    ],
                                );
                                // (q - 1) * d = q * d + (-1) * d = q * d + (-(1 * d)) = q * d + (-d)
                                let n1_d = b.app2(c.int_mul, neg_one, mv);
                                let one_d = b.app2(c.int_mul, one, mv);
                                let neg_one_d = b.app1(c.int_neg, one_d);
                                let s1 = b.app2(c.int_add, qd, n1_d);
                                let s2 = b.app2(c.int_add, qd, neg_one_d);
                                let e01 =
                                    b.apps(b.c0(m.int_mul_distrib_add_right), &[q, neg_one, mv]);
                                let n1d_eq_n1_d = b.app2(m.int_mul_neg_left, one, mv);
                                let e12 = b.cong(
                                    i,
                                    i,
                                    b.lam("_t", i, |b| {
                                        b.app2(c.int_add, b.shift(qd, 0, 1), b.var("_t"))
                                    }),
                                    n1_d,
                                    neg_one_d,
                                    n1d_eq_n1_d,
                                );
                                let neg_1d_eq_nd = b.cong(
                                    i,
                                    i,
                                    b.c0(c.int_neg),
                                    one_d,
                                    mv,
                                    b.app1(m.int_mul_one_left, mv),
                                );
                                let e23 = b.cong(
                                    i,
                                    i,
                                    b.lam("_t", i, |b| {
                                        b.app2(c.int_add, b.shift(qd, 0, 1), b.var("_t"))
                                    }),
                                    neg_one_d,
                                    neg_d,
                                    neg_1d_eq_nd,
                                );
                                let qm1d_eq =
                                    b.trans_chain(i, qm1_d, &[(s1, e01), (s2, e12), (qd_nd, e23)]);
                                let eq_sym = b.sym(i, qm1_d, qd_nd, qm1d_eq);
                                b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[qd_nd, qm1_d, x, eq_sym, qd_nd_le_x],
                                )
                            })
                        });
                        let rec = b.apps(irec, &[motive, nonneg_branch, negsucc_branch, r]);
                        b.apps(rec, &[b.refl(i, r)])
                    })
                })
            })
        },
    )?;

    // Helper 2: int_floor_div_lt_succ_mul : Π(x mv : Int). int_lt int_zero mv -> int_lt x (int_mul (int_add (int_floor_div x mv) int_one) mv)
    let int_floor_div_lt_succ_mul = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("mv", i, |b| {
                    let x = b.var("x");
                    let mv = b.var("mv");
                    let z = b.c0(c.int_zero);
                    let one = b.c0(c.int_one);
                    let fd = b.app2(d.int_floor_div, x, mv);
                    b.arrow(
                        b.app2(c.int_lt, z, mv),
                        b.app2(
                            c.int_lt,
                            x,
                            b.app2(c.int_mul, b.app2(c.int_add, fd, one), mv),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let two = b.two();
            let irec = b.c_level(c.int_rec, 0);
            b.lam("x", i, |b| {
                b.lam("mv", i, |b| {
                    let mv = b.var("mv");
                    let z = b.c0(c.int_zero);
                    b.lam("hd", b.app2(c.int_lt, z, mv), |b| {
                        let x = b.var("x");
                        let mv = b.var("mv");
                        let r = b.app2(d.int_rem, x, mv);
                        let motive = b.lam("rv", i, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let rv = b.var("rv");
                            let q = b.app2(d.int_quot, x, mv);
                            let r = b.app2(d.int_rem, x, mv);
                            let one = b.c0(c.int_one);
                            let qm1 = b.app2(c.int_sub, q, one);
                            let ct_m = b.lam("_", two, |_| i);
                            let fd_rv = b.case_two(ct_m, qm1, q, b.app1(cmp.int_is_nonneg, rv));
                            b.arrow(
                                b.id(i, r, rv),
                                b.app2(
                                    c.int_lt,
                                    x,
                                    b.app2(c.int_mul, b.app2(c.int_add, fd_rv, one), mv),
                                ),
                            )
                        });
                        let nonneg_branch = b.lam("k", n, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let k = b.var("k");
                            let r = b.app2(d.int_rem, x, mv);
                            let nk = b.app1(c.int_nonneg, k);
                            b.lam("_hr", b.id(i, r, nk), |b| {
                                let x = b.var("x");
                                let mv = b.var("mv");
                                let hd = b.var("hd");
                                let one = b.c0(c.int_one);
                                let q = b.app2(d.int_quot, x, mv);
                                let r = b.app2(d.int_rem, x, mv);
                                let qd = b.app2(c.int_mul, q, mv);
                                let qdr = b.app2(c.int_add, qd, r);
                                let qd_d = b.app2(c.int_add, qd, mv);
                                let q1 = b.app2(c.int_add, q, one);
                                let q1_d = b.app2(c.int_mul, q1, mv);
                                // r < d => r + 1 <= d => (q*d + r) + 1 <= q*d + d => q*d + r < q*d + d
                                let r_lt_d = b.apps(b.c0(dl.int_rem_lt_pos), &[x, mv, hd]);
                                let r1_le_d =
                                    b.apps(b.c0(o.int_lt_to_add_one_le), &[r, mv, r_lt_d]);
                                let r1 = b.app2(c.int_add, r, one);
                                let qd_le_qd = b.app1(o.int_le_refl, qd);
                                let qd_r1_le = b.apps(
                                    b.c0(o.int_add_monotone_both),
                                    &[qd, qd, r1, mv, qd_le_qd, r1_le_d],
                                );
                                let qdr_1 = b.app2(c.int_add, qdr, one);
                                let qd_r1 = b.app2(c.int_add, qd, r1);
                                let assoc = b.apps(b.c0(o.int_add_assoc), &[qd, r, one]);
                                let assoc_sym = b.sym(i, qdr_1, qd_r1, assoc);
                                let qdr1_le_qdd = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[qd_r1, qdr_1, qd_d, assoc_sym, qd_r1_le],
                                );
                                let qdr_lt_qdd =
                                    b.apps(b.c0(o.int_add_one_le_to_lt), &[qdr, qd_d, qdr1_le_qdd]);
                                let x_lt_qdd = b.apps(
                                    b.c0(o.int_lt_subst_left),
                                    &[qdr, x, qd_d, b.app2(dl.int_quot_rem_eq, x, mv), qdr_lt_qdd],
                                );
                                // (q + 1) * d = q * d + 1 * d = q * d + d
                                let one_d = b.app2(c.int_mul, one, mv);
                                let s1 = b.app2(c.int_add, qd, one_d);
                                let e01 = b.apps(b.c0(m.int_mul_distrib_add_right), &[q, one, mv]);
                                let e12 = b.cong(
                                    i,
                                    i,
                                    b.lam("_t", i, |b| {
                                        b.app2(c.int_add, b.shift(qd, 0, 1), b.var("_t"))
                                    }),
                                    one_d,
                                    mv,
                                    b.app1(m.int_mul_one_left, mv),
                                );
                                let q1d_eq = b.trans(i, q1_d, s1, qd_d, e01, e12);
                                let qdd_eq_q1d = b.sym(i, q1_d, qd_d, q1d_eq);
                                b.apps(
                                    b.c0(o.int_lt_subst_right),
                                    &[x, qd_d, q1_d, qdd_eq_q1d, x_lt_qdd],
                                )
                            })
                        });
                        let negsucc_branch = b.lam("k", n, |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let k = b.var("k");
                            let r = b.app2(d.int_rem, x, mv);
                            let nk = b.app1(c.int_negsucc, k);
                            b.lam("hr", b.id(i, r, nk), |b| {
                                let x = b.var("x");
                                let mv = b.var("mv");
                                let k = b.var("k");
                                let hr = b.var("hr");
                                let z = b.c0(c.int_zero);
                                let one = b.c0(c.int_one);
                                let q = b.app2(d.int_quot, x, mv);
                                let r = b.app2(d.int_rem, x, mv);
                                let qm1 = b.app2(c.int_sub, q, one);
                                let qm1_p1 = b.app2(c.int_add, qm1, one);
                                let qd = b.app2(c.int_mul, q, mv);
                                let qdr = b.app2(c.int_add, qd, r);
                                let qd0 = b.app2(c.int_add, qd, z);
                                let nk = b.app1(c.int_negsucc, k);
                                // Prove `0 < NonNeg (Succ k)`, then negate to `NegSucc k < 0`.
                                let sk = b.app1(c.nat_succ, k);
                                let nsk = b.app1(c.int_nonneg, sk);
                                let nk_pos = b.app1(c.int_nonneg, k);
                                let z1 = b.app2(c.int_add, z, one);
                                let z1_nk = b.app2(c.int_add, z1, nk_pos);
                                let one_nk = b.app2(c.int_add, one, nk_pos);
                                let e_z1 = b.cong(
                                    i,
                                    i,
                                    b.lam("_t", i, |b| {
                                        b.app2(c.int_add, b.var("_t"), b.shift(nk_pos, 0, 1))
                                    }),
                                    z1,
                                    one,
                                    b.app1(o.int_add_zero_left, one),
                                );
                                let one_nat = b.app1(c.nat_succ, b.c0(c.nat_zero));
                                let e_1nk = b.app2(o.int_add_nonneg_add, one_nat, k);
                                let z_lt_nsk =
                                    b.pair(k, b.trans(i, z1_nk, one_nk, nsk, e_z1, e_1nk));
                                let neg_nsk_lt_neg_z =
                                    b.apps(b.c0(o.int_negate_order), &[z, nsk, z_lt_nsk]);
                                let neg_z = b.app1(c.int_neg, z);
                                let nk_lt_z = b.apps(
                                    b.c0(o.int_lt_subst_right),
                                    &[nk, neg_z, z, b.c0(o.int_negate_zero), neg_nsk_lt_neg_z],
                                );
                                let nk_eq_r = b.sym(i, r, nk, hr);
                                let r_lt_z = b
                                    .apps(b.c0(o.int_lt_subst_left), &[nk, r, z, nk_eq_r, nk_lt_z]);
                                // r < 0 => r + 1 <= 0 => (q*d + r) + 1 <= q*d + 0 => q*d + r < q*d
                                let r1_le_z = b.apps(b.c0(o.int_lt_to_add_one_le), &[r, z, r_lt_z]);
                                let r1 = b.app2(c.int_add, r, one);
                                let qd_le_qd = b.app1(o.int_le_refl, qd);
                                let qd_r1_le = b.apps(
                                    b.c0(o.int_add_monotone_both),
                                    &[qd, qd, r1, z, qd_le_qd, r1_le_z],
                                );
                                let qdr_1 = b.app2(c.int_add, qdr, one);
                                let qd_r1 = b.app2(c.int_add, qd, r1);
                                let assoc = b.apps(b.c0(o.int_add_assoc), &[qd, r, one]);
                                let assoc_sym = b.sym(i, qdr_1, qd_r1, assoc);
                                let qdr1_le_qd0 = b.apps(
                                    b.c0(o.int_le_subst_left),
                                    &[qd_r1, qdr_1, qd0, assoc_sym, qd_r1_le],
                                );
                                let qdr1_le_qd = b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[
                                        qdr_1,
                                        qd0,
                                        qd,
                                        b.app1(o.int_add_zero_right, qd),
                                        qdr1_le_qd0,
                                    ],
                                );
                                let qdr_lt_qd =
                                    b.apps(b.c0(o.int_add_one_le_to_lt), &[qdr, qd, qdr1_le_qd]);
                                let x_lt_qd = b.apps(
                                    b.c0(o.int_lt_subst_left),
                                    &[qdr, x, qd, b.app2(dl.int_quot_rem_eq, x, mv), qdr_lt_qd],
                                );
                                // ((q - 1) + 1) * d = q * d
                                let qm1p1_eq_q = b.app2(o.int_add_cancel_sub, q, one);
                                let q_eq_qm1p1 = b.sym(i, qm1_p1, q, qm1p1_eq_q);
                                let qd_eq_target = b.cong(
                                    i,
                                    i,
                                    b.lam("_t", i, |b| {
                                        b.app2(c.int_mul, b.var("_t"), b.shift(mv, 0, 1))
                                    }),
                                    q,
                                    qm1_p1,
                                    q_eq_qm1p1,
                                );
                                let target_rhs = b.app2(c.int_mul, qm1_p1, mv);
                                b.apps(
                                    b.c0(o.int_lt_subst_right),
                                    &[x, qd, target_rhs, qd_eq_target, x_lt_qd],
                                )
                            })
                        });
                        let rec = b.apps(irec, &[motive, nonneg_branch, negsucc_branch, r]);
                        b.apps(rec, &[b.refl(i, r)])
                    })
                })
            })
        },
    )?;

    // 1. int_floor_div_lower : Π(x mv k : Int). int_lt int_zero mv -> int_le (int_mul k mv) x -> int_le k (int_floor_div x mv)
    let int_floor_div_lower = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("mv", i, |b| {
                    b.pi("k", i, |b| {
                        let x = b.var("x");
                        let mv = b.var("mv");
                        let k = b.var("k");
                        let z = b.c0(c.int_zero);
                        let fd = b.app2(d.int_floor_div, x, mv);
                        b.arrow(
                            b.app2(c.int_lt, z, mv),
                            b.arrow(
                                b.app2(c.int_le, b.app2(c.int_mul, k, mv), x),
                                b.app2(c.int_le, k, fd),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("mv", i, |b| {
                    b.lam("k", i, |b| {
                        let mv = b.var("mv");
                        let z = b.c0(c.int_zero);
                        b.lam("hd", b.app2(c.int_lt, z, mv), |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let k = b.var("k");
                            b.lam("h_le", b.app2(c.int_le, b.app2(c.int_mul, k, mv), x), |b| {
                                let x = b.var("x");
                                let mv = b.var("mv");
                                let k = b.var("k");
                                let fd = b.app2(d.int_floor_div, x, mv);
                                let target = b.app2(c.int_le, k, fd);
                                int_le_or_lt_elim(
                                    b,
                                    c,
                                    o,
                                    k,
                                    fd,
                                    target,
                                    |_b, le| le,
                                    |b, fd_lt_k| {
                                        let x = b.var("x");
                                        let mv = b.var("mv");
                                        let k = b.var("k");
                                        let hd = b.var("hd");
                                        let h_le = b.var("h_le");
                                        let z = b.c0(c.int_zero);
                                        let one = b.c0(c.int_one);
                                        let fd = b.app2(d.int_floor_div, x, mv);
                                        let fd1 = b.app2(c.int_add, fd, one);
                                        let fd1_le_k =
                                            b.apps(b.c0(o.int_lt_to_add_one_le), &[fd, k, fd_lt_k]);
                                        let z_le_d = b.apps(b.c0(o.int_lt_to_le), &[z, mv, hd]);
                                        let fd1_d_le_kd = b.apps(
                                            b.c0(m.int_mul_le_mono_right),
                                            &[fd1, k, mv, z_le_d, fd1_le_k],
                                        );
                                        let fd1_d = b.app2(c.int_mul, fd1, mv);
                                        let kd = b.app2(c.int_mul, k, mv);
                                        let fd1_d_le_x = b.apps(
                                            b.c0(o.int_le_trans),
                                            &[fd1_d, kd, x, fd1_d_le_kd, h_le],
                                        );
                                        let x_lt_fd1_d =
                                            b.apps(b.c0(int_floor_div_lt_succ_mul), &[x, mv, hd]);
                                        let absurd_lt = b.apps(
                                            b.c0(o.int_lt_le_trans),
                                            &[x, fd1_d, x, x_lt_fd1_d, fd1_d_le_x],
                                        );
                                        let absurd = b.apps(b.c0(o.int_lt_irrefl), &[x, absurd_lt]);
                                        b.empty_elim(b.app2(c.int_le, k, fd), absurd)
                                    },
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 2. int_floor_div_upper : Π(x mv k : Int). int_lt int_zero mv -> int_lt x (int_mul (int_add k int_one) mv) -> int_le (int_floor_div x mv) k
    let int_floor_div_upper = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("mv", i, |b| {
                    b.pi("k", i, |b| {
                        let x = b.var("x");
                        let mv = b.var("mv");
                        let k = b.var("k");
                        let z = b.c0(c.int_zero);
                        let one = b.c0(c.int_one);
                        let fd = b.app2(d.int_floor_div, x, mv);
                        b.arrow(
                            b.app2(c.int_lt, z, mv),
                            b.arrow(
                                b.app2(
                                    c.int_lt,
                                    x,
                                    b.app2(c.int_mul, b.app2(c.int_add, k, one), mv),
                                ),
                                b.app2(c.int_le, fd, k),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("mv", i, |b| {
                    b.lam("k", i, |b| {
                        let mv = b.var("mv");
                        let z = b.c0(c.int_zero);
                        let one = b.c0(c.int_one);
                        b.lam("hd", b.app2(c.int_lt, z, mv), |b| {
                            let x = b.var("x");
                            let mv = b.var("mv");
                            let k = b.var("k");
                            b.lam(
                                "h_lt",
                                b.app2(
                                    c.int_lt,
                                    x,
                                    b.app2(c.int_mul, b.app2(c.int_add, k, one), mv),
                                ),
                                |b| {
                                    let x = b.var("x");
                                    let mv = b.var("mv");
                                    let k = b.var("k");
                                    let fd = b.app2(d.int_floor_div, x, mv);
                                    let target = b.app2(c.int_le, fd, k);
                                    int_le_or_lt_elim(
                                        b,
                                        c,
                                        o,
                                        fd,
                                        k,
                                        target,
                                        |_b, le| le,
                                        |b, k_lt_fd| {
                                            let x = b.var("x");
                                            let mv = b.var("mv");
                                            let k = b.var("k");
                                            let hd = b.var("hd");
                                            let h_lt = b.var("h_lt");
                                            let z = b.c0(c.int_zero);
                                            let one = b.c0(c.int_one);
                                            let fd = b.app2(d.int_floor_div, x, mv);
                                            let k1 = b.app2(c.int_add, k, one);
                                            let k1_le_fd = b.apps(
                                                b.c0(o.int_lt_to_add_one_le),
                                                &[k, fd, k_lt_fd],
                                            );
                                            let z_le_d = b.apps(b.c0(o.int_lt_to_le), &[z, mv, hd]);
                                            let k1_d_le_fd_d = b.apps(
                                                b.c0(m.int_mul_le_mono_right),
                                                &[k1, fd, mv, z_le_d, k1_le_fd],
                                            );
                                            let k1_d = b.app2(c.int_mul, k1, mv);
                                            let fd_d = b.app2(c.int_mul, fd, mv);
                                            let fd_d_le_x =
                                                b.apps(b.c0(int_floor_div_mul_le), &[x, mv, hd]);
                                            let k1_d_le_x = b.apps(
                                                b.c0(o.int_le_trans),
                                                &[k1_d, fd_d, x, k1_d_le_fd_d, fd_d_le_x],
                                            );
                                            let absurd_lt = b.apps(
                                                b.c0(o.int_lt_le_trans),
                                                &[x, k1_d, x, h_lt, k1_d_le_x],
                                            );
                                            let absurd =
                                                b.apps(b.c0(o.int_lt_irrefl), &[x, absurd_lt]);
                                            b.empty_elim(b.app2(c.int_le, fd, k), absurd)
                                        },
                                    )
                                },
                            )
                        })
                    })
                })
            })
        },
    )?;

    Some(IntegerFloorDivLaws {
        int_floor_div_lower,
        int_floor_div_upper,
    })
}
