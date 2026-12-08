use super::*;

#[allow(dead_code)]
pub(super) struct NatBitLemmas {
    pub(super) int_nonneg_inj: u32,
    pub(super) nat_lsb_double: u32,
    pub(super) nat_lsb_succ_double: u32,
    pub(super) nat_half_double: u32,
    pub(super) nat_half_succ_double: u32,
    pub(super) nat_lsb_bit_cons: u32,
    pub(super) nat_half_bit_cons: u32,
    pub(super) nat_reconstruct: u32,
    pub(super) nat_le_succ_mono: u32,
    pub(super) nat_le_succ_self: u32,
    pub(super) nat_le_pred_of_succ: u32,
    pub(super) nat_half_succ_le: u32,
    pub(super) nat_half_le_self: u32,
    pub(super) nat_half_le_pred: u32,
    pub(super) nat_eq_zero_of_le_zero: u32,
    pub(super) nat_bit_op_zero_zero: u32,
    pub(super) nat_bit_op_fuel_indep: u32,
    pub(super) nat_le_add_left: u32,
    pub(super) nat_le_add_right: u32,
    pub(super) nat_bit_op_unfold: u32,
    pub(super) nat_bit_op_step_cons: u32,
}

#[allow(clippy::too_many_arguments, unused_variables)]
pub(super) fn emit_nat_bit_lemmas(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    bw: IntegerBitwiseOps,
) -> Option<NatBitLemmas> {
    // 0. int_nonneg_inj : Π(a y : Nat). Id Int (NonNeg a) (NonNeg y) -> Id Nat a y
    let int_nonneg_inj = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let eq = b.id(i, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, y));
                    b.arrow(eq, b.id(n, a, y))
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let irec = b.c_level(c.int_rec, 0);
            let proj = b.lam("x", i, |b| {
                let x = b.var("x");
                let mot = b.lam("_", i, |_| n);
                let nn = b.lam("k", n, |b| b.var("k"));
                let ns = b.lam("_k", n, |b| b.c0(c.nat_zero));
                b.apps(irec, &[mot, nn, ns, x])
            });
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let na = b.app1(c.int_nonneg, a);
                    let ny = b.app1(c.int_nonneg, y);
                    b.lam("h", b.id(i, na, ny), |b| {
                        let na = b.app1(c.int_nonneg, b.var("a"));
                        let ny = b.app1(c.int_nonneg, b.var("y"));
                        let h = b.var("h");
                        b.cong(i, n, proj, na, ny, h)
                    })
                })
            })
        },
    )?;

    // 1. nat_lsb_double : Π(a : Nat). Id Two (nat_lsb (nat_double a)) 0
    let nat_lsb_double = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            b.pi("a", n, |b| {
                let a = b.var("a");
                b.id(
                    two,
                    b.app1(bw.nat_lsb, b.app1(c.nat_double, a)),
                    b.two_zero(),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("a", n, |b| {
                let a = b.var("a");
                b.id(
                    two,
                    b.app1(bw.nat_lsb, b.app1(c.nat_double, a)),
                    b.two_zero(),
                )
            });
            let z = b.refl(two, b.two_zero());
            let flip2 = b.lam("t", two, |b| {
                let t = b.var("t");
                let cm = b.lam("_", two, |_| two);
                let f1 = b.case_two(cm, b.two_one(), b.two_zero(), t);
                b.case_two(cm, b.two_one(), b.two_zero(), f1)
            });
            let s = b.lam("k", n, |b| {
                let k = b.var("k");
                let ldk = b.app1(bw.nat_lsb, b.app1(c.nat_double, k));
                b.lam("ih", b.id(two, ldk, b.two_zero()), |b| {
                    let k = b.var("k");
                    let ih = b.var("ih");
                    let ldk = b.app1(bw.nat_lsb, b.app1(c.nat_double, k));
                    b.cong(two, two, flip2, ldk, b.two_zero(), ih)
                })
            });
            b.lam("a", n, |b| {
                let a = b.var("a");
                b.apps(nrec, &[motive, z, s, a])
            })
        },
    )?;

    // 2. nat_lsb_succ_double : Π(a : Nat). Id Two (nat_lsb (S (nat_double a))) 1
    let nat_lsb_succ_double = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            b.pi("a", n, |b| {
                let a = b.var("a");
                let sd = b.app1(c.nat_succ, b.app1(c.nat_double, a));
                b.id(two, b.app1(bw.nat_lsb, sd), b.two_one())
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let flip = b.lam("t", two, |b| {
                let t = b.var("t");
                let cm = b.lam("_", two, |_| two);
                b.case_two(cm, b.two_one(), b.two_zero(), t)
            });
            b.lam("a", n, |b| {
                let a = b.var("a");
                let ldk = b.app1(bw.nat_lsb, b.app1(c.nat_double, a));
                b.cong(two, two, flip, ldk, b.two_zero(), b.app1(nat_lsb_double, a))
            })
        },
    )?;

    // 3. nat_half_double : Π(a : Nat). Id Nat (nat_half (nat_double a)) a
    let nat_half_double = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                let a = b.var("a");
                b.id(n, b.app1(bw.nat_half, b.app1(c.nat_double, a)), a)
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("a", n, |b| {
                let a = b.var("a");
                b.id(n, b.app1(bw.nat_half, b.app1(c.nat_double, a)), a)
            });
            let z = b.refl(n, b.c0(c.nat_zero));
            let s = b.lam("k", n, |b| {
                let k = b.var("k");
                let hdk = b.app1(bw.nat_half, b.app1(c.nat_double, k));
                b.lam("ih", b.id(n, hdk, k), |b| {
                    let k = b.var("k");
                    let ih = b.var("ih");
                    let dk = b.app1(c.nat_double, k);
                    let sdk = b.app1(c.nat_succ, dk);
                    let hdk = b.app1(bw.nat_half, dk);
                    let hsdk = b.app1(bw.nat_half, sdk);
                    let s_hsdk = b.app1(c.nat_succ, hsdk);
                    let s_hdk = b.app1(c.nat_succ, hdk);
                    let sk = b.app1(c.nat_succ, k);
                    // Step 1: nat_half (S (S dk)) = CaseTwo (nat_lsb sdk) [hsdk, S hsdk] = S hsdk
                    let f_outer = b.lam("t", two, |b| {
                        let t = b.var("t");
                        let hsdk1 = b.shift(hsdk, 0, 1);
                        let cm = b.lam("_", two, |_| n);
                        b.case_two(cm, hsdk1, b.app1(c.nat_succ, hsdk1), t)
                    });
                    let e1 = b.cong(
                        two,
                        n,
                        f_outer,
                        b.app1(bw.nat_lsb, sdk),
                        b.two_one(),
                        b.app1(nat_lsb_succ_double, k),
                    );
                    // Step 2: hsdk = CaseTwo (nat_lsb dk) [hdk, S hdk] = hdk
                    let f_inner = b.lam("t", two, |b| {
                        let t = b.var("t");
                        let hdk1 = b.shift(hdk, 0, 1);
                        let cm = b.lam("_", two, |_| n);
                        b.case_two(cm, hdk1, b.app1(c.nat_succ, hdk1), t)
                    });
                    let e_in = b.cong(
                        two,
                        n,
                        f_inner,
                        b.app1(bw.nat_lsb, dk),
                        b.two_zero(),
                        b.app1(nat_lsb_double, k),
                    );
                    let e2 = b.cong(n, n, b.c0(c.nat_succ), hsdk, hdk, e_in);
                    let e3 = b.cong(n, n, b.c0(c.nat_succ), hdk, k, ih);
                    let e12 = b.trans(
                        n,
                        b.app1(bw.nat_half, b.app1(c.nat_succ, sdk)),
                        s_hsdk,
                        s_hdk,
                        e1,
                        e2,
                    );
                    b.trans(
                        n,
                        b.app1(bw.nat_half, b.app1(c.nat_succ, sdk)),
                        s_hdk,
                        sk,
                        e12,
                        e3,
                    )
                })
            });
            b.lam("a", n, |b| {
                let a = b.var("a");
                b.apps(nrec, &[motive, z, s, a])
            })
        },
    )?;

    // 4. nat_half_succ_double : Π(a : Nat). Id Nat (nat_half (S (nat_double a))) a
    let nat_half_succ_double = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                let a = b.var("a");
                let sd = b.app1(c.nat_succ, b.app1(c.nat_double, a));
                b.id(n, b.app1(bw.nat_half, sd), a)
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            b.lam("a", n, |b| {
                let a = b.var("a");
                let dk = b.app1(c.nat_double, a);
                let sdk = b.app1(c.nat_succ, dk);
                let hdk = b.app1(bw.nat_half, dk);
                let f_in = b.lam("t", two, |b| {
                    let t = b.var("t");
                    let hdk1 = b.shift(hdk, 0, 1);
                    let cm = b.lam("_", two, |_| n);
                    b.case_two(cm, hdk1, b.app1(c.nat_succ, hdk1), t)
                });
                let e1 = b.cong(
                    two,
                    n,
                    f_in,
                    b.app1(bw.nat_lsb, dk),
                    b.two_zero(),
                    b.app1(nat_lsb_double, a),
                );
                let e2 = b.app1(nat_half_double, a);
                b.trans(n, b.app1(bw.nat_half, sdk), hdk, a, e1, e2)
            })
        },
    )?;

    // 5. nat_lsb_bit_cons : Π(bit : Two) (q : Nat). Id Two (nat_lsb (nat_bit_cons bit q)) bit
    let nat_lsb_bit_cons = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let n = b.c0(c.nat);
            b.pi("bit", two, |b| {
                b.pi("q", n, |b| {
                    let bit = b.var("bit");
                    let q = b.var("q");
                    b.id(
                        two,
                        b.app1(bw.nat_lsb, b.app2(bw.nat_bit_cons, bit, q)),
                        bit,
                    )
                })
            })
        },
        |b| {
            let two = b.two();
            let n = b.c0(c.nat);
            b.lam("bit", two, |b| {
                b.lam("q", n, |b| {
                    let bit = b.var("bit");
                    let q = b.var("q");
                    let cm = b.lam("t", two, |b| {
                        let t = b.var("t");
                        let q1 = b.shift(q, 0, 1);
                        b.id(two, b.app1(bw.nat_lsb, b.app2(bw.nat_bit_cons, t, q1)), t)
                    });
                    b.case_two(
                        cm,
                        b.app1(nat_lsb_double, q),
                        b.app1(nat_lsb_succ_double, q),
                        bit,
                    )
                })
            })
        },
    )?;

    // 6. nat_half_bit_cons : Π(bit : Two) (q : Nat). Id Nat (nat_half (nat_bit_cons bit q)) q
    let nat_half_bit_cons = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let n = b.c0(c.nat);
            b.pi("bit", two, |b| {
                b.pi("q", n, |b| {
                    let bit = b.var("bit");
                    let q = b.var("q");
                    b.id(n, b.app1(bw.nat_half, b.app2(bw.nat_bit_cons, bit, q)), q)
                })
            })
        },
        |b| {
            let two = b.two();
            let n = b.c0(c.nat);
            b.lam("bit", two, |b| {
                b.lam("q", n, |b| {
                    let bit = b.var("bit");
                    let q = b.var("q");
                    let cm = b.lam("t", two, |b| {
                        let t = b.var("t");
                        let q1 = b.shift(q, 0, 1);
                        b.id(n, b.app1(bw.nat_half, b.app2(bw.nat_bit_cons, t, q1)), q1)
                    });
                    b.case_two(
                        cm,
                        b.app1(nat_half_double, q),
                        b.app1(nat_half_succ_double, q),
                        bit,
                    )
                })
            })
        },
    )?;

    // 7. nat_reconstruct : Π(a : Nat). Id Nat (nat_bit_cons (nat_lsb a) (nat_half a)) a
    let nat_reconstruct = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                let a = b.var("a");
                b.id(
                    n,
                    b.app2(
                        bw.nat_bit_cons,
                        b.app1(bw.nat_lsb, a),
                        b.app1(bw.nat_half, a),
                    ),
                    a,
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("a", n, |b| {
                let a = b.var("a");
                b.id(
                    n,
                    b.app2(
                        bw.nat_bit_cons,
                        b.app1(bw.nat_lsb, a),
                        b.app1(bw.nat_half, a),
                    ),
                    a,
                )
            });
            let z = b.refl(n, b.c0(c.nat_zero));
            let s = b.lam("k", n, |b| {
                let k = b.var("k");
                let ih_ty = b.id(
                    n,
                    b.app2(
                        bw.nat_bit_cons,
                        b.app1(bw.nat_lsb, k),
                        b.app1(bw.nat_half, k),
                    ),
                    k,
                );
                b.lam("ih", ih_ty, |b| {
                    let k = b.var("k");
                    let ih = b.var("ih");
                    let lk = b.app1(bw.nat_lsb, k);
                    // Dependent CaseTwo on `b = nat_lsb k` with equality `p : Id Two (nat_lsb k) b`
                    let cm = b.lam("t", two, |b| {
                        let t = b.var("t");
                        let k1 = b.shift(k, 0, 1);
                        let lk1 = b.app1(bw.nat_lsb, k1);
                        let sk1 = b.app1(c.nat_succ, k1);
                        let eq_ty = b.id(two, lk1, t);
                        b.arrow(
                            eq_ty,
                            b.id(
                                n,
                                b.app2(
                                    bw.nat_bit_cons,
                                    b.app1(bw.nat_lsb, sk1),
                                    b.app1(bw.nat_half, sk1),
                                ),
                                sk1,
                            ),
                        )
                    });
                    // Branch t = 0: lk = 0 -> lsb(S k) = 1, half(S k) = hk,
                    // bit_cons 1 hk = S (double hk) = S (bit_cons 0 hk) = S (bit_cons lk hk) = S k
                    let b0 = b.lam("p", b.id(two, lk, b.two_zero()), |b| {
                        let k1 = b.shift(k, 0, 1);
                        let ih1 = b.shift(ih, 0, 1);
                        let p = b.var("p");
                        let lk1 = b.app1(bw.nat_lsb, k1);
                        let hk1 = b.app1(bw.nat_half, k1);
                        let sk1 = b.app1(c.nat_succ, k1);
                        let f_lhs = b.lam("t", two, |b| {
                            let t = b.var("t");
                            let hk2 = b.shift(hk1, 0, 1);
                            let cm2 = b.lam("_", two, |_| two);
                            let cmn = b.lam("_", two, |_| n);
                            let l = b.case_two(cm2, b.two_one(), b.two_zero(), t);
                            let h = b.case_two(cmn, hk2, b.app1(c.nat_succ, hk2), t);
                            b.app2(bw.nat_bit_cons, l, h)
                        });
                        let e1 = b.cong(two, n, f_lhs, lk1, b.two_zero(), p);
                        // At t=0: f_lhs 0 = S (nat_double hk1) = S (bit_cons 0 hk1)
                        let f_rhs = b.lam("t", two, |b| {
                            let t = b.var("t");
                            let hk2 = b.shift(hk1, 0, 1);
                            b.app1(c.nat_succ, b.app2(bw.nat_bit_cons, t, hk2))
                        });
                        let e2 = b.cong(
                            two,
                            n,
                            f_rhs,
                            b.two_zero(),
                            lk1,
                            b.sym(two, lk1, b.two_zero(), p),
                        );
                        let e3 = b.cong(
                            n,
                            n,
                            b.c0(c.nat_succ),
                            b.app2(bw.nat_bit_cons, lk1, hk1),
                            k1,
                            ih1,
                        );
                        let lhs = b.app2(
                            bw.nat_bit_cons,
                            b.app1(bw.nat_lsb, sk1),
                            b.app1(bw.nat_half, sk1),
                        );
                        let m1 = b.app1(c.nat_succ, b.app1(c.nat_double, hk1));
                        let m2 = b.app1(c.nat_succ, b.app2(bw.nat_bit_cons, lk1, hk1));
                        let e12 = b.trans(n, lhs, m1, m2, e1, e2);
                        b.trans(n, lhs, m2, sk1, e12, e3)
                    });
                    // Branch t = 1: lk = 1 -> lsb(S k) = 0, half(S k) = S hk,
                    // bit_cons 0 (S hk) = nat_double (S hk) = S (S (nat_double hk)) = S (bit_cons 1 hk) = S (bit_cons lk hk) = S k
                    let b1 = b.lam("p", b.id(two, lk, b.two_one()), |b| {
                        let k1 = b.shift(k, 0, 1);
                        let ih1 = b.shift(ih, 0, 1);
                        let p = b.var("p");
                        let lk1 = b.app1(bw.nat_lsb, k1);
                        let hk1 = b.app1(bw.nat_half, k1);
                        let sk1 = b.app1(c.nat_succ, k1);
                        let f_lhs = b.lam("t", two, |b| {
                            let t = b.var("t");
                            let hk2 = b.shift(hk1, 0, 1);
                            let cm2 = b.lam("_", two, |_| two);
                            let cmn = b.lam("_", two, |_| n);
                            let l = b.case_two(cm2, b.two_one(), b.two_zero(), t);
                            let h = b.case_two(cmn, hk2, b.app1(c.nat_succ, hk2), t);
                            b.app2(bw.nat_bit_cons, l, h)
                        });
                        let e1 = b.cong(two, n, f_lhs, lk1, b.two_one(), p);
                        let f_rhs = b.lam("t", two, |b| {
                            let t = b.var("t");
                            let hk2 = b.shift(hk1, 0, 1);
                            b.app1(c.nat_succ, b.app2(bw.nat_bit_cons, t, hk2))
                        });
                        let e2 = b.cong(
                            two,
                            n,
                            f_rhs,
                            b.two_one(),
                            lk1,
                            b.sym(two, lk1, b.two_one(), p),
                        );
                        let e3 = b.cong(
                            n,
                            n,
                            b.c0(c.nat_succ),
                            b.app2(bw.nat_bit_cons, lk1, hk1),
                            k1,
                            ih1,
                        );
                        let lhs = b.app2(
                            bw.nat_bit_cons,
                            b.app1(bw.nat_lsb, sk1),
                            b.app1(bw.nat_half, sk1),
                        );
                        let m1 = b.app1(c.nat_succ, b.app1(c.nat_succ, b.app1(c.nat_double, hk1)));
                        let m2 = b.app1(c.nat_succ, b.app2(bw.nat_bit_cons, lk1, hk1));
                        let e12 = b.trans(n, lhs, m1, m2, e1, e2);
                        b.trans(n, lhs, m2, sk1, e12, e3)
                    });
                    let step_fn = b.case_two(cm, b0, b1, lk);
                    b.apps(step_fn, &[b.refl(two, lk)])
                })
            });
            b.lam("a", n, |b| {
                let a = b.var("a");
                b.apps(nrec, &[motive, z, s, a])
            })
        },
    )?;

    // 8. nat_le_succ_mono : Π(a y : Nat). int_le (NonNeg a) (NonNeg y) -> int_le (NonNeg (S a)) (NonNeg (S y))
    //    and nat_le_step : Π(a y : Nat). int_le (NonNeg a) (NonNeg y) -> int_le (NonNeg a) (NonNeg (S y))
    let nat_le_succ_mono = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, y)),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, a)),
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, y)),
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let na = b.app1(c.int_nonneg, a);
                    let ny = b.app1(c.int_nonneg, y);
                    b.lam("h", b.app2(c.int_le, na, ny), |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h = b.var("h");
                        let na = b.app1(c.int_nonneg, a);
                        let ny = b.app1(c.int_nonneg, y);
                        let sna = b.app1(c.int_nonneg, b.app1(c.nat_succ, a));
                        let sny = b.app1(c.int_nonneg, b.app1(c.nat_succ, y));
                        let one = b.c0(c.int_one);
                        let add1 = b.apps(b.c0(o.int_add_monotone), &[na, ny, one, h]);
                        let eq_l = b.apps(b.c0(o.int_add_succ_right), &[na, b.c0(c.int_zero)]);
                        let eq_l2 = b.trans(
                            i,
                            b.app2(c.int_add, na, one),
                            b.app1(c.int_succ, b.app2(c.int_add, na, b.c0(c.int_zero))),
                            sna,
                            eq_l,
                            b.cong(
                                i,
                                i,
                                b.c0(c.int_succ),
                                b.app2(c.int_add, na, b.c0(c.int_zero)),
                                na,
                                b.app1(o.int_add_zero_right, na),
                            ),
                        );
                        let eq_r = b.apps(b.c0(o.int_add_succ_right), &[ny, b.c0(c.int_zero)]);
                        let eq_r2 = b.trans(
                            i,
                            b.app2(c.int_add, ny, one),
                            b.app1(c.int_succ, b.app2(c.int_add, ny, b.c0(c.int_zero))),
                            sny,
                            eq_r,
                            b.cong(
                                i,
                                i,
                                b.c0(c.int_succ),
                                b.app2(c.int_add, ny, b.c0(c.int_zero)),
                                ny,
                                b.app1(o.int_add_zero_right, ny),
                            ),
                        );
                        let step1 = b.apps(
                            b.c0(o.int_le_subst_left),
                            &[
                                b.app2(c.int_add, na, one),
                                sna,
                                b.app2(c.int_add, ny, one),
                                eq_l2,
                                add1,
                            ],
                        );
                        b.apps(
                            b.c0(o.int_le_subst_right),
                            &[sna, b.app2(c.int_add, ny, one), sny, eq_r2, step1],
                        )
                    })
                })
            })
        },
    )?;

    // 9. nat_le_succ_self : Π(a : Nat). int_le (NonNeg a) (NonNeg (S a))
    let nat_le_succ_self = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                let a = b.var("a");
                b.app2(
                    c.int_le,
                    b.app1(c.int_nonneg, a),
                    b.app1(c.int_nonneg, b.app1(c.nat_succ, a)),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("a", n, |b| {
                let a = b.var("a");
                let na = b.app1(c.int_nonneg, a);
                let sna = b.app1(c.int_nonneg, b.app1(c.nat_succ, a));
                let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
                let ty = b.app2(c.int_le, na, sna);
                b.ascribe(ty, b.pair(one_n, b.refl(i, sna)))
            })
        },
    )?;

    // 10. nat_le_pred_of_succ : Π(a y : Nat). int_le (NonNeg (S a)) (NonNeg (S y)) -> int_le (NonNeg a) (NonNeg y)
    let nat_le_pred_of_succ = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, a)),
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, y)),
                        ),
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, y)),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let sna = b.app1(c.int_nonneg, b.app1(c.nat_succ, a));
                    let sny = b.app1(c.int_nonneg, b.app1(c.nat_succ, y));
                    b.lam("h", b.app2(c.int_le, sna, sny), |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let h = b.var("h");
                        let na = b.app1(c.int_nonneg, a);
                        let ny = b.app1(c.int_nonneg, y);
                        let sna = b.app1(c.int_nonneg, b.app1(c.nat_succ, a));
                        let sny = b.app1(c.int_nonneg, b.app1(c.nat_succ, y));
                        let k = b.fst(h);
                        let eq = b.snd(h); // int_add (NonNeg (S a)) (NonNeg k) = NonNeg (S y)
                        // int_add (int_succ na) (NonNeg k) = int_succ (int_add na (NonNeg k))
                        let nk = b.app1(c.int_nonneg, k);
                        let lhs = b.app2(c.int_add, sna, nk);
                        let mid = b.app1(c.int_succ, b.app2(c.int_add, na, nk));
                        let e1 = b.sym(i, lhs, mid, b.app2(o.int_add_succ_left, na, nk));
                        let e_full = b.trans(i, mid, lhs, sny, e1, eq);
                        let e_pred = b.cong(i, i, b.c0(c.int_pred), mid, sny, e_full);
                        // int_pred (int_succ (na + nk)) = na + nk, int_pred sny = ny
                        let e_l = b.app1(o.int_pred_succ, b.app2(c.int_add, na, nk));
                        let e_final = b.trans(
                            i,
                            b.app2(c.int_add, na, nk),
                            b.app1(c.int_pred, mid),
                            ny,
                            b.sym(i, b.app1(c.int_pred, mid), b.app2(c.int_add, na, nk), e_l),
                            e_pred,
                        );
                        b.ascribe(b.app2(c.int_le, na, ny), b.pair(k, e_final))
                    })
                })
            })
        },
    )?;

    // 11. nat_half_succ_le : Π(a : Nat). int_le (NonNeg (nat_half (S a))) (NonNeg a)
    let nat_half_succ_le = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                let a = b.var("a");
                b.app2(
                    c.int_le,
                    b.app1(c.int_nonneg, b.app1(bw.nat_half, b.app1(c.nat_succ, a))),
                    b.app1(c.int_nonneg, a),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("a", n, |b| {
                let a = b.var("a");
                b.app2(
                    c.int_le,
                    b.app1(c.int_nonneg, b.app1(bw.nat_half, b.app1(c.nat_succ, a))),
                    b.app1(c.int_nonneg, a),
                )
            });
            let z = b.app1(o.int_le_refl, b.c0(c.int_zero));
            let s = b.lam("k", n, |b| {
                let k = b.var("k");
                let ih_ty = b.app2(
                    c.int_le,
                    b.app1(c.int_nonneg, b.app1(bw.nat_half, b.app1(c.nat_succ, k))),
                    b.app1(c.int_nonneg, k),
                );
                b.lam("ih", ih_ty, |b| {
                    let k = b.var("k");
                    let ih = b.var("ih");
                    let sk = b.app1(c.nat_succ, k);
                    let hsk = b.app1(bw.nat_half, sk);
                    let cm = b.lam("t", two, |b| {
                        let t = b.var("t");
                        let hsk1 = b.shift(hsk, 0, 1);
                        let sk1 = b.shift(sk, 0, 1);
                        let cmn = b.lam("_", two, |_| n);
                        let res = b.case_two(cmn, hsk1, b.app1(c.nat_succ, hsk1), t);
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, res),
                            b.app1(c.int_nonneg, sk1),
                        )
                    });
                    let b0 = b.apps(
                        b.c0(o.int_le_trans),
                        &[
                            b.app1(c.int_nonneg, hsk),
                            b.app1(c.int_nonneg, k),
                            b.app1(c.int_nonneg, sk),
                            ih,
                            b.app1(nat_le_succ_self, k),
                        ],
                    );
                    let b1 = b.apps(b.c0(nat_le_succ_mono), &[hsk, k, ih]);
                    b.case_two(cm, b0, b1, b.app1(bw.nat_lsb, sk))
                })
            });
            b.lam("a", n, |b| {
                let a = b.var("a");
                b.apps(nrec, &[motive, z, s, a])
            })
        },
    )?;

    // 12. nat_half_le_self : Π(a : Nat). int_le (NonNeg (nat_half a)) (NonNeg a)
    let nat_half_le_self = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                let a = b.var("a");
                b.app2(
                    c.int_le,
                    b.app1(c.int_nonneg, b.app1(bw.nat_half, a)),
                    b.app1(c.int_nonneg, a),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("a", n, |b| {
                let a = b.var("a");
                b.app2(
                    c.int_le,
                    b.app1(c.int_nonneg, b.app1(bw.nat_half, a)),
                    b.app1(c.int_nonneg, a),
                )
            });
            let z = b.app1(o.int_le_refl, b.c0(c.int_zero));
            let s = b.lam("k", n, |b| {
                let k = b.var("k");
                let ih_ty = b.app2(
                    c.int_le,
                    b.app1(c.int_nonneg, b.app1(bw.nat_half, k)),
                    b.app1(c.int_nonneg, k),
                );
                b.lam("_ih", ih_ty, |b| {
                    let k = b.var("k");
                    let sk = b.app1(c.nat_succ, k);
                    b.apps(
                        b.c0(o.int_le_trans),
                        &[
                            b.app1(c.int_nonneg, b.app1(bw.nat_half, sk)),
                            b.app1(c.int_nonneg, k),
                            b.app1(c.int_nonneg, sk),
                            b.app1(nat_half_succ_le, k),
                            b.app1(nat_le_succ_self, k),
                        ],
                    )
                })
            });
            b.lam("a", n, |b| {
                let a = b.var("a");
                b.apps(nrec, &[motive, z, s, a])
            })
        },
    )?;

    // 13. nat_half_le_pred : Π(a f : Nat). int_le (NonNeg a) (NonNeg (S f)) -> int_le (NonNeg (nat_half a)) (NonNeg f)
    let nat_half_le_pred = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("f", n, |b| {
                    let a = b.var("a");
                    let f = b.var("f");
                    b.arrow(
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, a),
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, f)),
                        ),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(bw.nat_half, a)),
                            b.app1(c.int_nonneg, f),
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("a", n, |b| {
                b.pi("f", n, |b| {
                    let a = b.var("a");
                    let f = b.var("f");
                    b.arrow(
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, a),
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, f)),
                        ),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(bw.nat_half, a)),
                            b.app1(c.int_nonneg, f),
                        ),
                    )
                })
            });
            let z = b.lam("f", n, |b| {
                let f = b.var("f");
                let sf = b.app1(c.nat_succ, f);
                b.lam(
                    "_h",
                    b.app2(c.int_le, b.c0(c.int_zero), b.app1(c.int_nonneg, sf)),
                    |b| {
                        let f = b.var("f");
                        let nf = b.app1(c.int_nonneg, f);
                        b.ascribe(
                            b.app2(c.int_le, b.c0(c.int_zero), nf),
                            b.pair(f, b.app1(o.int_add_zero_left, nf)),
                        )
                    },
                )
            });
            let s = b.lam("k", n, |b| {
                let k = b.var("k");
                let ih_ty = b.pi("f", n, |b| {
                    let k1 = b.shift(k, 0, 1);
                    let f = b.var("f");
                    b.arrow(
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, k1),
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, f)),
                        ),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(bw.nat_half, k1)),
                            b.app1(c.int_nonneg, f),
                        ),
                    )
                });
                b.lam("_ih", ih_ty, |b| {
                    b.lam("f", n, |b| {
                        let k = b.var("k");
                        let f = b.var("f");
                        let sk = b.app1(c.nat_succ, k);
                        let sf = b.app1(c.nat_succ, f);
                        b.lam(
                            "h",
                            b.app2(c.int_le, b.app1(c.int_nonneg, sk), b.app1(c.int_nonneg, sf)),
                            |b| {
                                let k = b.var("k");
                                let f = b.var("f");
                                let h = b.var("h");
                                let sk = b.app1(c.nat_succ, k);
                                let k_le_f = b.apps(b.c0(nat_le_pred_of_succ), &[k, f, h]);
                                b.apps(
                                    b.c0(o.int_le_trans),
                                    &[
                                        b.app1(c.int_nonneg, b.app1(bw.nat_half, sk)),
                                        b.app1(c.int_nonneg, k),
                                        b.app1(c.int_nonneg, f),
                                        b.app1(nat_half_succ_le, k),
                                        k_le_f,
                                    ],
                                )
                            },
                        )
                    })
                })
            });
            b.lam("a", n, |b| {
                let a = b.var("a");
                b.apps(nrec, &[motive, z, s, a])
            })
        },
    )?;

    // 14. nat_eq_zero_of_le_zero : Π(a : Nat). int_le (NonNeg a) (NonNeg 0) -> Id Nat a 0
    let nat_eq_zero_of_le_zero = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                let a = b.var("a");
                b.arrow(
                    b.app2(c.int_le, b.app1(c.int_nonneg, a), b.c0(c.int_zero)),
                    b.id(n, a, b.c0(c.nat_zero)),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            b.lam("a", n, |b| {
                let a = b.var("a");
                b.lam(
                    "h",
                    b.app2(c.int_le, b.app1(c.int_nonneg, a), b.c0(c.int_zero)),
                    |b| {
                        let a = b.var("a");
                        let h = b.var("h");
                        let na = b.app1(c.int_nonneg, a);
                        let z0 = b.c0(c.int_zero);
                        let zero_le_a = b.ascribe(
                            b.app2(c.int_le, z0, na),
                            b.pair(a, b.app1(o.int_add_zero_left, na)),
                        );
                        let eq_i = b.apps(b.c0(o.int_le_antisym), &[na, z0, h, zero_le_a]);
                        b.apps(b.c0(int_nonneg_inj), &[a, b.c0(c.nat_zero), eq_i])
                    },
                )
            })
        },
    )?;

    // 15. nat_bit_op_zero_zero : Π(op). Id Two (op 0 0) 0 -> Π(f : Nat). Id Nat (nat_bit_op op f 0 0) 0
    let nat_bit_op_zero_zero = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            b.pi("op", op_ty, |b| {
                let op = b.var("op");
                let h00_ty = b.id(two, b.apps(op, &[b.two_zero(), b.two_zero()]), b.two_zero());
                b.pi("_h00", h00_ty, |b| {
                    b.pi("f", n, |b| {
                        let op = b.var("op");
                        let f = b.var("f");
                        let nz = b.c0(c.nat_zero);
                        b.id(n, b.apps(b.c0(bw.nat_bit_op), &[op, f, nz, nz]), nz)
                    })
                })
            })
        },
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("op", op_ty, |b| {
                let op = b.var("op");
                let h00_ty = b.id(two, b.apps(op, &[b.two_zero(), b.two_zero()]), b.two_zero());
                b.lam("h00", h00_ty, |b| {
                    let op = b.var("op");
                    let h00 = b.var("h00");
                    let nz = b.c0(c.nat_zero);
                    let motive = b.lam("f", n, |b| {
                        let op1 = b.shift(op, 0, 1);
                        let f = b.var("f");
                        b.id(n, b.apps(b.c0(bw.nat_bit_op), &[op1, f, nz, nz]), nz)
                    });
                    let z = b.refl(n, nz);
                    let s = b.lam("f", n, |b| {
                        let op1 = b.shift(op, 0, 1);
                        let f = b.var("f");
                        let cur = b.apps(b.c0(bw.nat_bit_op), &[op1, f, nz, nz]);
                        b.lam("ih", b.id(n, cur, nz), |b| {
                            let op2 = b.shift(op, 0, 2);
                            let h002 = b.shift(h00, 0, 2);
                            let f = b.var("f");
                            let ih = b.var("ih");
                            let cur = b.apps(b.c0(bw.nat_bit_op), &[op2, f, nz, nz]);
                            let op00 = b.apps(op2, &[b.two_zero(), b.two_zero()]);
                            let f_bit = b.lam("t", two, |b| {
                                let t = b.var("t");
                                let cur1 = b.shift(cur, 0, 1);
                                b.app2(bw.nat_bit_cons, t, cur1)
                            });
                            let e1 = b.cong(two, n, f_bit, op00, b.two_zero(), h002);
                            let e2 = b.cong(n, n, b.c0(c.nat_double), cur, nz, ih);
                            b.trans(
                                n,
                                b.app2(bw.nat_bit_cons, op00, cur),
                                b.app1(c.nat_double, cur),
                                nz,
                                e1,
                                e2,
                            )
                        })
                    });
                    b.lam("f", n, |b| {
                        let f = b.var("f");
                        b.apps(
                            nrec,
                            &[b.shift(motive, 0, 1), b.shift(z, 0, 1), b.shift(s, 0, 1), f],
                        )
                    })
                })
            })
        },
    )?;

    // 16. nat_bit_op_fuel_indep :
    //     Π(op). Id Two (op 0 0) 0 ->
    //     Π(f1 f2 a y : Nat).
    //       NonNeg a <= NonNeg f1 -> NonNeg y <= NonNeg f1 ->
    //       NonNeg a <= NonNeg f2 -> NonNeg y <= NonNeg f2 ->
    //       Id Nat (nat_bit_op op f1 a y) (nat_bit_op op f2 a y)
    let nat_bit_op_fuel_indep = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            b.pi("op", op_ty, |b| {
                let op = b.var("op");
                let h00_ty = b.id(two, b.apps(op, &[b.two_zero(), b.two_zero()]), b.two_zero());
                b.pi("_h00", h00_ty, |b| {
                    b.pi("f1", n, |b| {
                        b.pi("f2", n, |b| {
                            b.pi("a", n, |b| {
                                b.pi("y", n, |b| {
                                    let op = b.var("op");
                                    let f1 = b.var("f1");
                                    let f2 = b.var("f2");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let na = b.app1(c.int_nonneg, a);
                                    let ny = b.app1(c.int_nonneg, y);
                                    let nf1 = b.app1(c.int_nonneg, f1);
                                    let nf2 = b.app1(c.int_nonneg, f2);
                                    let goal = b.id(
                                        n,
                                        b.apps(b.c0(bw.nat_bit_op), &[op, f1, a, y]),
                                        b.apps(b.c0(bw.nat_bit_op), &[op, f2, a, y]),
                                    );
                                    b.arrow(
                                        b.app2(c.int_le, na, nf1),
                                        b.arrow(
                                            b.app2(c.int_le, ny, nf1),
                                            b.arrow(
                                                b.app2(c.int_le, na, nf2),
                                                b.arrow(b.app2(c.int_le, ny, nf2), goal),
                                            ),
                                        ),
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let nz = b.c0(c.nat_zero);
            b.lam("op", op_ty, |b| {
                let op = b.var("op");
                let h00_ty = b.id(two, b.apps(op, &[b.two_zero(), b.two_zero()]), b.two_zero());
                b.lam("h00", h00_ty, |b| {
                    let op = b.var("op");
                    let motive = b.lam("f1", n, |b| {
                        let op1 = b.shift(op, 0, 1);
                        b.pi("f2", n, |b| {
                            b.pi("a", n, |b| {
                                b.pi("y", n, |b| {
                                    let op4 = b.shift(op1, 0, 3);
                                    let f1 = b.var("f1");
                                    let f2 = b.var("f2");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let na = b.app1(c.int_nonneg, a);
                                    let ny = b.app1(c.int_nonneg, y);
                                    let nf1 = b.app1(c.int_nonneg, f1);
                                    let nf2 = b.app1(c.int_nonneg, f2);
                                    let goal = b.id(
                                        n,
                                        b.apps(b.c0(bw.nat_bit_op), &[op4, f1, a, y]),
                                        b.apps(b.c0(bw.nat_bit_op), &[op4, f2, a, y]),
                                    );
                                    b.arrow(
                                        b.app2(c.int_le, na, nf1),
                                        b.arrow(
                                            b.app2(c.int_le, ny, nf1),
                                            b.arrow(
                                                b.app2(c.int_le, na, nf2),
                                                b.arrow(b.app2(c.int_le, ny, nf2), goal),
                                            ),
                                        ),
                                    )
                                })
                            })
                        })
                    });
                    // Base f1 = 0: a = 0, y = 0 -> 0 = nat_bit_op op f2 0 0 = nat_bit_op op f2 a y
                    let z_case = b.lam("f2", n, |b| {
                        b.lam("a", n, |b| {
                            b.lam("y", n, |b| {
                                let ha1_ty = b.app2(
                                    c.int_le,
                                    b.app1(c.int_nonneg, b.var("a")),
                                    b.c0(c.int_zero),
                                );
                                b.lam("ha1", ha1_ty, |b| {
                                    let hy1_ty = b.app2(
                                        c.int_le,
                                        b.app1(c.int_nonneg, b.var("y")),
                                        b.c0(c.int_zero),
                                    );
                                    b.lam("hy1", hy1_ty, |b| {
                                        let ha2_ty = b.app2(
                                            c.int_le,
                                            b.app1(c.int_nonneg, b.var("a")),
                                            b.app1(c.int_nonneg, b.var("f2")),
                                        );
                                        b.lam("_ha2", ha2_ty, |b| {
                                            let hy2_ty = b.app2(
                                                c.int_le,
                                                b.app1(c.int_nonneg, b.var("y")),
                                                b.app1(c.int_nonneg, b.var("f2")),
                                            );
                                            b.lam("_hy2", hy2_ty, |b| {
                                                let op = b.var("op");
                                                let h00 = b.var("h00");
                                                let f2 = b.var("f2");
                                                let a = b.var("a");
                                                let y = b.var("y");
                                                let ha1 = b.var("ha1");
                                                let hy1 = b.var("hy1");
                                                let a0 =
                                                    b.apps(b.c0(nat_eq_zero_of_le_zero), &[a, ha1]);
                                                let y0 =
                                                    b.apps(b.c0(nat_eq_zero_of_le_zero), &[y, hy1]);
                                                let rhs_00 =
                                                    b.apps(b.c0(bw.nat_bit_op), &[op, f2, nz, nz]);
                                                let rhs_0y =
                                                    b.apps(b.c0(bw.nat_bit_op), &[op, f2, nz, y]);
                                                let rhs_ay =
                                                    b.apps(b.c0(bw.nat_bit_op), &[op, f2, a, y]);
                                                let e1 = b.sym(
                                                    n,
                                                    rhs_00,
                                                    nz,
                                                    b.apps(
                                                        b.c0(nat_bit_op_zero_zero),
                                                        &[op, h00, f2],
                                                    ),
                                                );
                                                let f_y = b.lam("t", n, |b| {
                                                    let op1 = b.shift(op, 0, 1);
                                                    let f21 = b.shift(f2, 0, 1);
                                                    let t = b.var("t");
                                                    b.apps(b.c0(bw.nat_bit_op), &[op1, f21, nz, t])
                                                });
                                                let e2 =
                                                    b.cong(n, n, f_y, nz, y, b.sym(n, y, nz, y0));
                                                let f_a = b.lam("t", n, |b| {
                                                    let op1 = b.shift(op, 0, 1);
                                                    let f21 = b.shift(f2, 0, 1);
                                                    let y1 = b.shift(y, 0, 1);
                                                    let t = b.var("t");
                                                    b.apps(b.c0(bw.nat_bit_op), &[op1, f21, t, y1])
                                                });
                                                let e3 =
                                                    b.cong(n, n, f_a, nz, a, b.sym(n, a, nz, a0));
                                                let e12 = b.trans(n, nz, rhs_00, rhs_0y, e1, e2);
                                                b.trans(n, nz, rhs_0y, rhs_ay, e12, e3)
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    });
                    // Step f1 = S f1': case split on f2
                    let s_case = b.lam("f1", n, |b| {
                        let f1 = b.var("f1");
                        let ih_ty = b.apps(b.shift(motive, 0, 1), &[f1]);
                        b.lam("ih", ih_ty, |b| {
                            let f1 = b.var("f1");
                            let sf1 = b.app1(c.nat_succ, f1);
                            let mot_f2 = b.lam("f2", n, |b| {
                                let op3 = b.shift(op, 0, 3);
                                let sf1_1 = b.shift(sf1, 0, 1);
                                b.pi("a", n, |b| {
                                    b.pi("y", n, |b| {
                                        let op5 = b.shift(op3, 0, 2);
                                        let sf1_3 = b.shift(sf1_1, 0, 2);
                                        let f2 = b.var("f2");
                                        let a = b.var("a");
                                        let y = b.var("y");
                                        let na = b.app1(c.int_nonneg, a);
                                        let ny = b.app1(c.int_nonneg, y);
                                        let nsf1 = b.app1(c.int_nonneg, sf1_3);
                                        let nf2 = b.app1(c.int_nonneg, f2);
                                        let goal = b.id(
                                            n,
                                            b.apps(b.c0(bw.nat_bit_op), &[op5, sf1_3, a, y]),
                                            b.apps(b.c0(bw.nat_bit_op), &[op5, f2, a, y]),
                                        );
                                        b.arrow(
                                            b.app2(c.int_le, na, nsf1),
                                            b.arrow(
                                                b.app2(c.int_le, ny, nsf1),
                                                b.arrow(
                                                    b.app2(c.int_le, na, nf2),
                                                    b.arrow(b.app2(c.int_le, ny, nf2), goal),
                                                ),
                                            ),
                                        )
                                    })
                                })
                            });
                            // f2 = 0: a = 0, y = 0 -> nat_bit_op op (S f1) a y = nat_bit_op op (S f1) 0 0 = 0
                            let f2_z = b.lam("a", n, |b| {
                                b.lam("y", n, |b| {
                                    let ha1_ty = b.app2(
                                        c.int_le,
                                        b.app1(c.int_nonneg, b.var("a")),
                                        b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("f1"))),
                                    );
                                    b.lam("_ha1", ha1_ty, |b| {
                                        let hy1_ty = b.app2(
                                            c.int_le,
                                            b.app1(c.int_nonneg, b.var("y")),
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("f1"))),
                                        );
                                        b.lam("_hy1", hy1_ty, |b| {
                                            let ha2_ty = b.app2(
                                                c.int_le,
                                                b.app1(c.int_nonneg, b.var("a")),
                                                b.c0(c.int_zero),
                                            );
                                            b.lam("ha2", ha2_ty, |b| {
                                                let hy2_ty = b.app2(
                                                    c.int_le,
                                                    b.app1(c.int_nonneg, b.var("y")),
                                                    b.c0(c.int_zero),
                                                );
                                                b.lam("hy2", hy2_ty, |b| {
                                                    let op = b.var("op");
                                                    let h00 = b.var("h00");
                                                    let sf1 = b.app1(c.nat_succ, b.var("f1"));
                                                    let a = b.var("a");
                                                    let y = b.var("y");
                                                    let ha2 = b.var("ha2");
                                                    let hy2 = b.var("hy2");
                                                    let a0 = b.apps(
                                                        b.c0(nat_eq_zero_of_le_zero),
                                                        &[a, ha2],
                                                    );
                                                    let y0 = b.apps(
                                                        b.c0(nat_eq_zero_of_le_zero),
                                                        &[y, hy2],
                                                    );
                                                    let lhs_ay = b.apps(
                                                        b.c0(bw.nat_bit_op),
                                                        &[op, sf1, a, y],
                                                    );
                                                    let lhs_0y = b.apps(
                                                        b.c0(bw.nat_bit_op),
                                                        &[op, sf1, nz, y],
                                                    );
                                                    let lhs_00 = b.apps(
                                                        b.c0(bw.nat_bit_op),
                                                        &[op, sf1, nz, nz],
                                                    );
                                                    let f_a = b.lam("t", n, |b| {
                                                        let op1 = b.shift(op, 0, 1);
                                                        let sf11 = b.shift(sf1, 0, 1);
                                                        let y1 = b.shift(y, 0, 1);
                                                        let t = b.var("t");
                                                        b.apps(
                                                            b.c0(bw.nat_bit_op),
                                                            &[op1, sf11, t, y1],
                                                        )
                                                    });
                                                    let e1 = b.cong(n, n, f_a, a, nz, a0);
                                                    let f_y = b.lam("t", n, |b| {
                                                        let op1 = b.shift(op, 0, 1);
                                                        let sf11 = b.shift(sf1, 0, 1);
                                                        let t = b.var("t");
                                                        b.apps(
                                                            b.c0(bw.nat_bit_op),
                                                            &[op1, sf11, nz, t],
                                                        )
                                                    });
                                                    let e2 = b.cong(n, n, f_y, y, nz, y0);
                                                    let e3 = b.apps(
                                                        b.c0(nat_bit_op_zero_zero),
                                                        &[op, h00, sf1],
                                                    );
                                                    let e12 =
                                                        b.trans(n, lhs_ay, lhs_0y, lhs_00, e1, e2);
                                                    b.trans(n, lhs_ay, lhs_00, nz, e12, e3)
                                                })
                                            })
                                        })
                                    })
                                })
                            });
                            // f2 = S f2': apply ih on (f2', half a, half y)
                            let f2_s = b.lam("f2", n, |b| {
                                let f2 = b.var("f2");
                                let ih2_ty = b.apps(b.shift(mot_f2, 0, 1), &[f2]);
                                b.lam("_ih2", ih2_ty, |b| {
                                    b.lam("a", n, |b| {
                                        b.lam("y", n, |b| {
                                            let ha1_ty = b.app2(
                                                c.int_le,
                                                b.app1(c.int_nonneg, b.var("a")),
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app1(c.nat_succ, b.var("f1")),
                                                ),
                                            );
                                            b.lam("ha1", ha1_ty, |b| {
                                                let hy1_ty = b.app2(
                                                    c.int_le,
                                                    b.app1(c.int_nonneg, b.var("y")),
                                                    b.app1(
                                                        c.int_nonneg,
                                                        b.app1(c.nat_succ, b.var("f1")),
                                                    ),
                                                );
                                                b.lam("hy1", hy1_ty, |b| {
                                                    let ha2_ty = b.app2(
                                                        c.int_le,
                                                        b.app1(c.int_nonneg, b.var("a")),
                                                        b.app1(
                                                            c.int_nonneg,
                                                            b.app1(c.nat_succ, b.var("f2")),
                                                        ),
                                                    );
                                                    b.lam("ha2", ha2_ty, |b| {
                                                        let hy2_ty = b.app2(
                                                            c.int_le,
                                                            b.app1(c.int_nonneg, b.var("y")),
                                                            b.app1(
                                                                c.int_nonneg,
                                                                b.app1(c.nat_succ, b.var("f2")),
                                                            ),
                                                        );
                                                        b.lam("hy2", hy2_ty, |b| {
                                                            let op = b.var("op");
                                                            let f1 = b.var("f1");
                                                            let f2 = b.var("f2");
                                                            let a = b.var("a");
                                                            let y = b.var("y");
                                                            let ih_v = b.var("ih");
                                                            let ha1 = b.var("ha1");
                                                            let hy1 = b.var("hy1");
                                                            let ha2 = b.var("ha2");
                                                            let hy2 = b.var("hy2");
                                                            let ha = b.app1(bw.nat_half, a);
                                                            let hy = b.app1(bw.nat_half, y);
                                                            let h_ha1 = b.apps(
                                                                b.c0(nat_half_le_pred),
                                                                &[a, f1, ha1],
                                                            );
                                                            let h_hy1 = b.apps(
                                                                b.c0(nat_half_le_pred),
                                                                &[y, f1, hy1],
                                                            );
                                                            let h_ha2 = b.apps(
                                                                b.c0(nat_half_le_pred),
                                                                &[a, f2, ha2],
                                                            );
                                                            let h_hy2 = b.apps(
                                                                b.c0(nat_half_le_pred),
                                                                &[y, f2, hy2],
                                                            );
                                                            let hi_eq = b.apps(
                                                                ih_v,
                                                                &[
                                                                    f2, ha, hy, h_ha1, h_hy1,
                                                                    h_ha2, h_hy2,
                                                                ],
                                                            );
                                                            let bit = b.apps(
                                                                op,
                                                                &[
                                                                    b.app1(bw.nat_lsb, a),
                                                                    b.app1(bw.nat_lsb, y),
                                                                ],
                                                            );
                                                            let f_cons = b.lam("t", n, |b| {
                                                                let bit1 = b.shift(bit, 0, 1);
                                                                let t = b.var("t");
                                                                b.app2(bw.nat_bit_cons, bit1, t)
                                                            });
                                                            b.cong(
                                                                n,
                                                                n,
                                                                f_cons,
                                                                b.apps(
                                                                    b.c0(bw.nat_bit_op),
                                                                    &[op, f1, ha, hy],
                                                                ),
                                                                b.apps(
                                                                    b.c0(bw.nat_bit_op),
                                                                    &[op, f2, ha, hy],
                                                                ),
                                                                hi_eq,
                                                            )
                                                        })
                                                    })
                                                })
                                            })
                                        })
                                    })
                                })
                            });
                            b.lam("f2", n, |b| {
                                let f2 = b.var("f2");
                                b.apps(
                                    nrec,
                                    &[
                                        b.shift(mot_f2, 0, 1),
                                        b.shift(f2_z, 0, 1),
                                        b.shift(f2_s, 0, 1),
                                        f2,
                                    ],
                                )
                            })
                        })
                    });
                    b.lam("f1", n, |b| {
                        let f1 = b.var("f1");
                        b.apps(
                            nrec,
                            &[
                                b.shift(motive, 0, 1),
                                b.shift(z_case, 0, 1),
                                b.shift(s_case, 0, 1),
                                f1,
                            ],
                        )
                    })
                })
            })
        },
    )?;

    // 17. Helper: nat_le_add_left : Π(a y : Nat). NonNeg a <= NonNeg (nat_add a y)
    //     and nat_le_add_right : Π(a y : Nat). NonNeg y <= NonNeg (nat_add a y)
    let nat_le_add_left = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, a),
                        b.app1(c.int_nonneg, b.app2(c.nat_add, a, y)),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let na = b.app1(c.int_nonneg, a);
                    let nay = b.app1(c.int_nonneg, b.app2(c.nat_add, a, y));
                    let eq = b.app2(o.int_add_nonneg_add, a, y);
                    b.ascribe(b.app2(c.int_le, na, nay), b.pair(y, eq))
                })
            })
        },
    )?;

    let nat_le_add_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, y),
                        b.app1(c.int_nonneg, b.app2(c.nat_add, a, y)),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let na = b.app1(c.int_nonneg, a);
                    let ny = b.app1(c.int_nonneg, y);
                    let nay = b.app1(c.int_nonneg, b.app2(c.nat_add, a, y));
                    let eq = b.trans(
                        i,
                        b.app2(c.int_add, ny, na),
                        b.app2(c.int_add, na, ny),
                        nay,
                        b.app2(o.int_add_comm, ny, na),
                        b.app2(o.int_add_nonneg_add, a, y),
                    );
                    b.ascribe(b.app2(c.int_le, ny, nay), b.pair(a, eq))
                })
            })
        },
    )?;

    // 18. nat_bit_op_unfold :
    //     Π(op). Id Two (op 0 0) 0 -> Π(a y : Nat).
    //       Id Nat (nat_bit_op op (nat_add a y) a y)
    //              (nat_bit_cons (op (nat_lsb a) (nat_lsb y))
    //                            (nat_bit_op op (nat_add (nat_half a) (nat_half y)) (nat_half a) (nat_half y)))
    let nat_bit_op_unfold = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            b.pi("op", op_ty, |b| {
                let op = b.var("op");
                let h00_ty = b.id(two, b.apps(op, &[b.two_zero(), b.two_zero()]), b.two_zero());
                b.pi("_h00", h00_ty, |b| {
                    b.pi("a", n, |b| {
                        b.pi("y", n, |b| {
                            let op = b.var("op");
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.app1(bw.nat_half, a);
                            let hy = b.app1(bw.nat_half, y);
                            let lhs =
                                b.apps(b.c0(bw.nat_bit_op), &[op, b.app2(c.nat_add, a, y), a, y]);
                            let rhs = b.app2(
                                bw.nat_bit_cons,
                                b.apps(op, &[b.app1(bw.nat_lsb, a), b.app1(bw.nat_lsb, y)]),
                                b.apps(
                                    b.c0(bw.nat_bit_op),
                                    &[op, b.app2(c.nat_add, ha, hy), ha, hy],
                                ),
                            );
                            b.id(n, lhs, rhs)
                        })
                    })
                })
            })
        },
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            b.lam("op", op_ty, |b| {
                let op = b.var("op");
                let h00_ty = b.id(two, b.apps(op, &[b.two_zero(), b.two_zero()]), b.two_zero());
                b.lam("h00", h00_ty, |b| {
                    b.lam("a", n, |b| {
                        b.lam("y", n, |b| {
                            let op = b.var("op");
                            let h00 = b.var("h00");
                            let a = b.var("a");
                            let y = b.var("y");
                            let f = b.app2(c.nat_add, a, y);
                            let sf = b.app1(c.nat_succ, f);
                            let ha = b.app1(bw.nat_half, a);
                            let hy = b.app1(bw.nat_half, y);
                            let hf = b.app2(c.nat_add, ha, hy);
                            let na = b.app1(c.int_nonneg, a);
                            let ny = b.app1(c.int_nonneg, y);
                            let nf = b.app1(c.int_nonneg, f);
                            let nsf = b.app1(c.int_nonneg, sf);
                            let nha = b.app1(c.int_nonneg, ha);
                            let nhy = b.app1(c.int_nonneg, hy);
                            let a_le_f = b.app2(nat_le_add_left, a, y);
                            let y_le_f = b.app2(nat_le_add_right, a, y);
                            let f_le_sf = b.app1(nat_le_succ_self, f);
                            let a_le_sf =
                                b.apps(b.c0(o.int_le_trans), &[na, nf, nsf, a_le_f, f_le_sf]);
                            let y_le_sf =
                                b.apps(b.c0(o.int_le_trans), &[ny, nf, nsf, y_le_f, f_le_sf]);
                            // Step 1: fuel f -> S f
                            let e1 = b.apps(
                                b.c0(nat_bit_op_fuel_indep),
                                &[op, h00, f, sf, a, y, a_le_f, y_le_f, a_le_sf, y_le_sf],
                            );
                            // Step 2: inside S f, fuel f -> hf on (ha, hy)
                            let ha_le_f = b.apps(
                                b.c0(o.int_le_trans),
                                &[nha, na, nf, b.app1(nat_half_le_self, a), a_le_f],
                            );
                            let hy_le_f = b.apps(
                                b.c0(o.int_le_trans),
                                &[nhy, ny, nf, b.app1(nat_half_le_self, y), y_le_f],
                            );
                            let ha_le_hf = b.app2(nat_le_add_left, ha, hy);
                            let hy_le_hf = b.app2(nat_le_add_right, ha, hy);
                            let hi_eq = b.apps(
                                b.c0(nat_bit_op_fuel_indep),
                                &[op, h00, f, hf, ha, hy, ha_le_f, hy_le_f, ha_le_hf, hy_le_hf],
                            );
                            let bit = b.apps(op, &[b.app1(bw.nat_lsb, a), b.app1(bw.nat_lsb, y)]);
                            let f_cons = b.lam("t", n, |b| {
                                let bit1 = b.shift(bit, 0, 1);
                                let t = b.var("t");
                                b.app2(bw.nat_bit_cons, bit1, t)
                            });
                            let e2 = b.cong(
                                n,
                                n,
                                f_cons,
                                b.apps(b.c0(bw.nat_bit_op), &[op, f, ha, hy]),
                                b.apps(b.c0(bw.nat_bit_op), &[op, hf, ha, hy]),
                                hi_eq,
                            );
                            b.trans(
                                n,
                                b.apps(b.c0(bw.nat_bit_op), &[op, f, a, y]),
                                b.apps(b.c0(bw.nat_bit_op), &[op, sf, a, y]),
                                b.app2(
                                    bw.nat_bit_cons,
                                    bit,
                                    b.apps(b.c0(bw.nat_bit_op), &[op, hf, ha, hy]),
                                ),
                                e1,
                                e2,
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 19. nat_bit_op_step_cons :
    //     Π(op). Id Two (op 0 0) 0 -> Π(ba bb : Two) (a y : Nat).
    //       Id Nat (nat_bit_op op (nat_add (bit_cons ba a) (bit_cons bb y)) (bit_cons ba a) (bit_cons bb y))
    //              (bit_cons (op ba bb) (nat_bit_op op (nat_add a y) a y))
    let nat_bit_op_step_cons = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            b.pi("op", op_ty, |b| {
                let op = b.var("op");
                let h00_ty = b.id(two, b.apps(op, &[b.two_zero(), b.two_zero()]), b.two_zero());
                b.pi("_h00", h00_ty, |b| {
                    b.pi("ba", two, |b| {
                        b.pi("bb", two, |b| {
                            b.pi("a", n, |b| {
                                b.pi("y", n, |b| {
                                    let op = b.var("op");
                                    let ba = b.var("ba");
                                    let bb = b.var("bb");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let ca = b.app2(bw.nat_bit_cons, ba, a);
                                    let cy = b.app2(bw.nat_bit_cons, bb, y);
                                    let lhs = b.apps(
                                        b.c0(bw.nat_bit_op),
                                        &[op, b.app2(c.nat_add, ca, cy), ca, cy],
                                    );
                                    let rhs = b.app2(
                                        bw.nat_bit_cons,
                                        b.apps(op, &[ba, bb]),
                                        b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[op, b.app2(c.nat_add, a, y), a, y],
                                        ),
                                    );
                                    b.id(n, lhs, rhs)
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            b.lam("op", op_ty, |b| {
                let op = b.var("op");
                let h00_ty = b.id(two, b.apps(op, &[b.two_zero(), b.two_zero()]), b.two_zero());
                b.lam("h00", h00_ty, |b| {
                    b.lam("ba", two, |b| {
                        b.lam("bb", two, |b| {
                            b.lam("a", n, |b| {
                                b.lam("y", n, |b| {
                                    let op = b.var("op");
                                    let h00 = b.var("h00");
                                    let ba = b.var("ba");
                                    let bb = b.var("bb");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let ca = b.app2(bw.nat_bit_cons, ba, a);
                                    let cy = b.app2(bw.nat_bit_cons, bb, y);
                                    let lca = b.app1(bw.nat_lsb, ca);
                                    let lcy = b.app1(bw.nat_lsb, cy);
                                    let hca = b.app1(bw.nat_half, ca);
                                    let hcy = b.app1(bw.nat_half, cy);
                                    let e_unfold =
                                        b.apps(b.c0(nat_bit_op_unfold), &[op, h00, ca, cy]);
                                    let e_la = b.app2(nat_lsb_bit_cons, ba, a);
                                    let e_ly = b.app2(nat_lsb_bit_cons, bb, y);
                                    let e_ha = b.app2(nat_half_bit_cons, ba, a);
                                    let e_hy = b.app2(nat_half_bit_cons, bb, y);
                                    let hi_h = b.apps(
                                        b.c0(bw.nat_bit_op),
                                        &[op, b.app2(c.nat_add, hca, hcy), hca, hcy],
                                    );
                                    let hi_ay = b.apps(
                                        b.c0(bw.nat_bit_op),
                                        &[op, b.app2(c.nat_add, a, y), a, y],
                                    );
                                    let hi_a_hcy = b.apps(
                                        b.c0(bw.nat_bit_op),
                                        &[op, b.app2(c.nat_add, a, hcy), a, hcy],
                                    );
                                    let e_b1 = b.cong(
                                        two,
                                        n,
                                        b.lam("t", two, |b| {
                                            let op1 = b.shift(op, 0, 1);
                                            let lcy1 = b.shift(lcy, 0, 1);
                                            let hi_h1 = b.shift(hi_h, 0, 1);
                                            let t = b.var("t");
                                            b.app2(bw.nat_bit_cons, b.apps(op1, &[t, lcy1]), hi_h1)
                                        }),
                                        lca,
                                        ba,
                                        e_la,
                                    );
                                    let e_b2 = b.cong(
                                        two,
                                        n,
                                        b.lam("t", two, |b| {
                                            let op1 = b.shift(op, 0, 1);
                                            let ba1 = b.shift(ba, 0, 1);
                                            let hi_h1 = b.shift(hi_h, 0, 1);
                                            let t = b.var("t");
                                            b.app2(bw.nat_bit_cons, b.apps(op1, &[ba1, t]), hi_h1)
                                        }),
                                        lcy,
                                        bb,
                                        e_ly,
                                    );
                                    let bit = b.apps(op, &[ba, bb]);
                                    let e_h1 = b.cong(
                                        n,
                                        n,
                                        b.lam("t", n, |b| {
                                            let op1 = b.shift(op, 0, 1);
                                            let bit1 = b.shift(bit, 0, 1);
                                            let hcy1 = b.shift(hcy, 0, 1);
                                            let t = b.var("t");
                                            b.app2(
                                                bw.nat_bit_cons,
                                                bit1,
                                                b.apps(
                                                    b.c0(bw.nat_bit_op),
                                                    &[op1, b.app2(c.nat_add, t, hcy1), t, hcy1],
                                                ),
                                            )
                                        }),
                                        hca,
                                        a,
                                        e_ha,
                                    );
                                    let e_h2 = b.cong(
                                        n,
                                        n,
                                        b.lam("t", n, |b| {
                                            let op1 = b.shift(op, 0, 1);
                                            let bit1 = b.shift(bit, 0, 1);
                                            let a1 = b.shift(a, 0, 1);
                                            let t = b.var("t");
                                            b.app2(
                                                bw.nat_bit_cons,
                                                bit1,
                                                b.apps(
                                                    b.c0(bw.nat_bit_op),
                                                    &[op1, b.app2(c.nat_add, a1, t), a1, t],
                                                ),
                                            )
                                        }),
                                        hcy,
                                        y,
                                        e_hy,
                                    );
                                    let lhs = b.apps(
                                        b.c0(bw.nat_bit_op),
                                        &[op, b.app2(c.nat_add, ca, cy), ca, cy],
                                    );
                                    let s1 = b.app2(bw.nat_bit_cons, b.apps(op, &[lca, lcy]), hi_h);
                                    let s2 = b.app2(bw.nat_bit_cons, b.apps(op, &[ba, lcy]), hi_h);
                                    let s3 = b.app2(bw.nat_bit_cons, bit, hi_h);
                                    let s4 = b.app2(bw.nat_bit_cons, bit, hi_a_hcy);
                                    let s5 = b.app2(bw.nat_bit_cons, bit, hi_ay);
                                    let t1 = b.trans(n, lhs, s1, s2, e_unfold, e_b1);
                                    let t2 = b.trans(n, lhs, s2, s3, t1, e_b2);
                                    let t3 = b.trans(n, lhs, s3, s4, t2, e_h1);
                                    b.trans(n, lhs, s4, s5, t3, e_h2)
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;
    Some(NatBitLemmas {
        int_nonneg_inj,
        nat_lsb_double,
        nat_lsb_succ_double,
        nat_half_double,
        nat_half_succ_double,
        nat_lsb_bit_cons,
        nat_half_bit_cons,
        nat_reconstruct,
        nat_le_succ_mono,
        nat_le_succ_self,
        nat_le_pred_of_succ,
        nat_half_succ_le,
        nat_half_le_self,
        nat_half_le_pred,
        nat_eq_zero_of_le_zero,
        nat_bit_op_zero_zero,
        nat_bit_op_fuel_indep,
        nat_le_add_left,
        nat_le_add_right,
        nat_bit_op_unfold,
        nat_bit_op_step_cons,
    })
}
