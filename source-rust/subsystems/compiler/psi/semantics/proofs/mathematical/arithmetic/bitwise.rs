use super::*;

pub(super) fn emit_bitwise_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
) -> Option<IntegerBitwiseOps> {
    // 1. nat_lsb : Nat -> Two
    //    nat_lsb 0 = 0
    //    nat_lsb (S n) = CaseTwo (nat_lsb n) [0 => 1, 1 => 0]
    let nat_lsb = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            b.arrow(n, two)
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("_", n, |_| two);
            let z = b.two_zero();
            let s = b.lam("_k", n, |b| {
                b.lam("ih", two, |b| {
                    let ih = b.var("ih");
                    let cm = b.lam("_", two, |_| two);
                    b.case_two(cm, b.two_one(), b.two_zero(), ih)
                })
            });
            b.lam("x", n, |b| {
                let x = b.var("x");
                b.apps(nrec, &[motive, z, s, x])
            })
        },
    )?;

    // 2. nat_half : Nat -> Nat
    //    nat_half 0 = 0
    //    nat_half (S n) = CaseTwo (nat_lsb n) [0 => nat_half n, 1 => S (nat_half n)]
    let nat_half = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.arrow(n, n)
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("_", n, |_| n);
            let z = b.c0(c.nat_zero);
            let s = b.lam("k", n, |b| {
                b.lam("ih", n, |b| {
                    let k = b.var("k");
                    let ih = b.var("ih");
                    let cm = b.lam("_", two, |_| n);
                    b.case_two(cm, ih, b.app1(c.nat_succ, ih), b.app1(nat_lsb, k))
                })
            });
            b.lam("x", n, |b| {
                let x = b.var("x");
                b.apps(nrec, &[motive, z, s, x])
            })
        },
    )?;

    // 3. nat_bit_cons : Two -> Nat -> Nat
    //    nat_bit_cons 0 q = nat_double q
    //    nat_bit_cons 1 q = S (nat_double q)
    let nat_bit_cons = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let n = b.c0(c.nat);
            let nn = b.arrow(n, n);
            b.arrow(two, nn)
        },
        |b| {
            let two = b.two();
            let n = b.c0(c.nat);
            b.lam("bit", two, |b| {
                b.lam("q", n, |b| {
                    let bit = b.var("bit");
                    let q = b.var("q");
                    let dq = b.app1(c.nat_double, q);
                    let cm = b.lam("_", two, |_| n);
                    b.case_two(cm, dq, b.app1(c.nat_succ, dq), bit)
                })
            })
        },
    )?;

    // 4. nat_bit_op : (Two -> Two -> Two) -> Nat -> Nat -> Nat -> Nat
    //    nat_bit_op op 0 a y = 0
    //    nat_bit_op op (S f) a y =
    //      nat_bit_cons (op (nat_lsb a) (nat_lsb y)) (nat_bit_op op f (nat_half a) (nat_half y))
    let nat_bit_op = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            let nn = b.arrow(n, n);
            let nnn = b.arrow(n, nn);
            let nnnn = b.arrow(n, nnn);
            b.arrow(op_ty, nnnn)
        },
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let ih_ty = b.arrow(n, b.arrow(n, n));
            b.lam("op", op_ty, |b| {
                b.lam("fuel", n, |b| {
                    let fuel = b.var("fuel");
                    let motive = b.lam("_", n, |_| ih_ty);
                    let z = b.lam("_a", n, |b| b.lam("_y", n, |b| b.c0(c.nat_zero)));
                    let s = b.lam("_f", n, |b| {
                        b.lam("ih", ih_ty, |b| {
                            b.lam("a", n, |b| {
                                b.lam("y", n, |b| {
                                    let op = b.var("op");
                                    let ih = b.var("ih");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let bit = b.apps(op, &[b.app1(nat_lsb, a), b.app1(nat_lsb, y)]);
                                    let hi =
                                        b.apps(ih, &[b.app1(nat_half, a), b.app1(nat_half, y)]);
                                    b.app2(nat_bit_cons, bit, hi)
                                })
                            })
                        })
                    });
                    b.apps(nrec, &[motive, z, s, fuel])
                })
            })
        },
    )?;

    // 5. bool_and, bool_or, bool_and_not : Two -> Two -> Two
    let bool_and = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            b.arrow(two, b.arrow(two, two))
        },
        |b| {
            let two = b.two();
            b.lam("x", two, |b| {
                b.lam("y", two, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let cm = b.lam("_", two, |_| two);
                    b.case_two(cm, b.two_zero(), y, x)
                })
            })
        },
    )?;

    let bool_or = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            b.arrow(two, b.arrow(two, two))
        },
        |b| {
            let two = b.two();
            b.lam("x", two, |b| {
                b.lam("y", two, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let cm = b.lam("_", two, |_| two);
                    b.case_two(cm, y, b.two_one(), x)
                })
            })
        },
    )?;

    let bool_and_not = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            b.arrow(two, b.arrow(two, two))
        },
        |b| {
            let two = b.two();
            b.lam("x", two, |b| {
                b.lam("y", two, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let cm = b.lam("_", two, |_| two);
                    b.case_two(cm, x, b.two_zero(), y)
                })
            })
        },
    )?;

    // 6. nat_and, nat_or, nat_and_not : Nat -> Nat -> Nat
    let nat_and = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.arrow(n, b.arrow(n, n))
        },
        |b| {
            let n = b.c0(c.nat);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.apps(
                        b.c0(nat_bit_op),
                        &[b.c0(bool_and), b.app2(c.nat_add, a, y), a, y],
                    )
                })
            })
        },
    )?;

    let nat_or = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.arrow(n, b.arrow(n, n))
        },
        |b| {
            let n = b.c0(c.nat);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.apps(
                        b.c0(nat_bit_op),
                        &[b.c0(bool_or), b.app2(c.nat_add, a, y), a, y],
                    )
                })
            })
        },
    )?;

    let nat_and_not = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.arrow(n, b.arrow(n, n))
        },
        |b| {
            let n = b.c0(c.nat);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.apps(
                        b.c0(nat_bit_op),
                        &[b.c0(bool_and_not), b.app2(c.nat_add, a, y), a, y],
                    )
                })
            })
        },
    )?;

    // 7. int_and : Int -> Int -> Int (two's-complement bitwise AND, agreeing with all fixed widths)
    //    int_and (NonNeg a)  (NonNeg y)  = NonNeg  (nat_and a y)
    //    int_and (NonNeg a)  (NegSucc y) = NonNeg  (nat_and_not a y)
    //    int_and (NegSucc a) (NonNeg y)  = NonNeg  (nat_and_not y a)
    //    int_and (NegSucc a) (NegSucc y) = NegSucc (nat_or a y)
    let int_and = push_def(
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
            b.lam("x", i, |b| {
                b.lam("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let ma = b.lam("_", i, |_| i);
                    let a_nn = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("_", i, |_| i);
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_nonneg, b.app2(nat_and, na1, nb))
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_nonneg, b.app2(nat_and_not, na1, nb))
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    let a_ns = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("_", i, |_| i);
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_nonneg, b.app2(nat_and_not, nb, na1))
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_negsucc, b.app2(nat_or, na1, nb))
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    b.apps(irec, &[ma, a_nn, a_ns, x])
                })
            })
        },
    )?;

    // 8. int_or : Int -> Int -> Int (two's-complement bitwise OR, agreeing with all fixed widths)
    //    int_or (NonNeg a)  (NonNeg y)  = NonNeg  (nat_or a y)
    //    int_or (NonNeg a)  (NegSucc y) = NegSucc (nat_and_not y a)
    //    int_or (NegSucc a) (NonNeg y)  = NegSucc (nat_and_not a y)
    //    int_or (NegSucc a) (NegSucc y) = NegSucc (nat_and a y)
    let int_or = push_def(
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
            b.lam("x", i, |b| {
                b.lam("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let ma = b.lam("_", i, |_| i);
                    let a_nn = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("_", i, |_| i);
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_nonneg, b.app2(nat_or, na1, nb))
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_negsucc, b.app2(nat_and_not, nb, na1))
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    let a_ns = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("_", i, |_| i);
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_negsucc, b.app2(nat_and_not, na1, nb))
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_negsucc, b.app2(nat_and, na1, nb))
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    b.apps(irec, &[ma, a_nn, a_ns, x])
                })
            })
        },
    )?;

    Some(IntegerBitwiseOps {
        nat_lsb,
        nat_half,
        nat_bit_cons,
        nat_bit_op,
        bool_and,
        bool_or,
        bool_and_not,
        nat_and,
        nat_or,
        nat_and_not,
        int_and,
        int_or,
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_bitwise_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    p: IntegerPow2Laws,
    bw: IntegerBitwiseOps,
    ba: IntegerBinaryAddLaws,
) -> Option<IntegerBitwiseLaws> {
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

    // 20. nat_bit_op_comm :
    //     Π(op). (Π(x y : Two). Id Two (op x y) (op y x)) ->
    //     Π(f a y : Nat). Id Nat (nat_bit_op op f a y) (nat_bit_op op f y a)
    let nat_bit_op_comm = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            b.pi("op", op_ty, |b| {
                let op = b.var("op");
                let hcomm_ty = b.pi("x", two, |b| {
                    b.pi("y", two, |b| {
                        let op2 = b.shift(op, 0, 2);
                        let x = b.var("x");
                        let y = b.var("y");
                        b.id(two, b.apps(op2, &[x, y]), b.apps(op2, &[y, x]))
                    })
                });
                b.pi("_hc", hcomm_ty, |b| {
                    b.pi("f", n, |b| {
                        b.pi("a", n, |b| {
                            b.pi("y", n, |b| {
                                let op = b.var("op");
                                let f = b.var("f");
                                let a = b.var("a");
                                let y = b.var("y");
                                b.id(
                                    n,
                                    b.apps(b.c0(bw.nat_bit_op), &[op, f, a, y]),
                                    b.apps(b.c0(bw.nat_bit_op), &[op, f, y, a]),
                                )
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
            b.lam("op", op_ty, |b| {
                let op = b.var("op");
                let hcomm_ty = b.pi("x", two, |b| {
                    b.pi("y", two, |b| {
                        let op2 = b.shift(op, 0, 2);
                        let x = b.var("x");
                        let y = b.var("y");
                        b.id(two, b.apps(op2, &[x, y]), b.apps(op2, &[y, x]))
                    })
                });
                b.lam("hc", hcomm_ty, |b| {
                    let op = b.var("op");
                    let hc = b.var("hc");
                    let motive = b.lam("f", n, |b| {
                        let op1 = b.shift(op, 0, 1);
                        b.pi("a", n, |b| {
                            b.pi("y", n, |b| {
                                let op3 = b.shift(op1, 0, 2);
                                let f = b.var("f");
                                let a = b.var("a");
                                let y = b.var("y");
                                b.id(
                                    n,
                                    b.apps(b.c0(bw.nat_bit_op), &[op3, f, a, y]),
                                    b.apps(b.c0(bw.nat_bit_op), &[op3, f, y, a]),
                                )
                            })
                        })
                    });
                    let z = b.lam("_a", n, |b| b.lam("_y", n, |b| b.refl(n, b.c0(c.nat_zero))));
                    let s = b.lam("f", n, |b| {
                        let f = b.var("f");
                        let ih_ty = b.apps(b.shift(motive, 0, 1), &[f]);
                        b.lam("ih", ih_ty, |b| {
                            b.lam("a", n, |b| {
                                b.lam("y", n, |b| {
                                    let op4 = b.shift(op, 0, 4);
                                    let hc4 = b.shift(hc, 0, 4);
                                    let f = b.var("f");
                                    let ih = b.var("ih");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let la = b.app1(bw.nat_lsb, a);
                                    let ly = b.app1(bw.nat_lsb, y);
                                    let ha = b.app1(bw.nat_half, a);
                                    let hy = b.app1(bw.nat_half, y);
                                    let bit1 = b.apps(op4, &[la, ly]);
                                    let bit2 = b.apps(op4, &[ly, la]);
                                    let hi1 = b.apps(b.c0(bw.nat_bit_op), &[op4, f, ha, hy]);
                                    let hi2 = b.apps(b.c0(bw.nat_bit_op), &[op4, f, hy, ha]);
                                    let e1 = b.cong(
                                        two,
                                        n,
                                        b.lam("t", two, |b| {
                                            let hi1_1 = b.shift(hi1, 0, 1);
                                            b.app2(bw.nat_bit_cons, b.var("t"), hi1_1)
                                        }),
                                        bit1,
                                        bit2,
                                        b.apps(hc4, &[la, ly]),
                                    );
                                    let e2 = b.cong(
                                        n,
                                        n,
                                        b.lam("t", n, |b| {
                                            let bit2_1 = b.shift(bit2, 0, 1);
                                            b.app2(bw.nat_bit_cons, bit2_1, b.var("t"))
                                        }),
                                        hi1,
                                        hi2,
                                        b.apps(ih, &[ha, hy]),
                                    );
                                    b.trans(
                                        n,
                                        b.app2(bw.nat_bit_cons, bit1, hi1),
                                        b.app2(bw.nat_bit_cons, bit2, hi1),
                                        b.app2(bw.nat_bit_cons, bit2, hi2),
                                        e1,
                                        e2,
                                    )
                                })
                            })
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

    // 21. nat_add_comm : Π(a y : Nat). Id Nat (nat_add a y) (nat_add y a)
    let nat_add_comm = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(n, b.app2(c.nat_add, a, y), b.app2(c.nat_add, y, a))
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
                    let ay = b.app2(c.nat_add, a, y);
                    let ya = b.app2(c.nat_add, y, a);
                    let e1 = b.sym(
                        i,
                        b.app2(c.int_add, na, ny),
                        b.app1(c.int_nonneg, ay),
                        b.app2(o.int_add_nonneg_add, a, y),
                    );
                    let e2 = b.app2(o.int_add_comm, na, ny);
                    let e3 = b.app2(o.int_add_nonneg_add, y, a);
                    let e12 = b.trans(
                        i,
                        b.app1(c.int_nonneg, ay),
                        b.app2(c.int_add, na, ny),
                        b.app2(c.int_add, ny, na),
                        e1,
                        e2,
                    );
                    let eq_i = b.trans(
                        i,
                        b.app1(c.int_nonneg, ay),
                        b.app2(c.int_add, ny, na),
                        b.app1(c.int_nonneg, ya),
                        e12,
                        e3,
                    );
                    b.apps(b.c0(int_nonneg_inj), &[ay, ya, eq_i])
                })
            })
        },
    )?;

    // 22. nat_and_comm, nat_or_comm, int_and_comm, int_or_comm
    let bool_comm = |b: &Builder<'_>, op_decl: u32| {
        let two = b.two();
        b.lam("x", two, |b| {
            b.lam("y", two, |b| {
                let x = b.var("x");
                let y = b.var("y");
                let cmx = b.lam("tx", two, |b| {
                    let tx = b.var("tx");
                    let y1 = b.shift(y, 0, 1);
                    b.id(two, b.app2(op_decl, tx, y1), b.app2(op_decl, y1, tx))
                });
                let b0 = {
                    let cmy = b.lam("ty", two, |b| {
                        let ty = b.var("ty");
                        b.id(
                            two,
                            b.app2(op_decl, b.two_zero(), ty),
                            b.app2(op_decl, ty, b.two_zero()),
                        )
                    });
                    b.case_two(
                        cmy,
                        b.refl(two, b.app2(op_decl, b.two_zero(), b.two_zero())),
                        b.refl(two, b.app2(op_decl, b.two_zero(), b.two_one())),
                        y,
                    )
                };
                let b1 = {
                    let cmy = b.lam("ty", two, |b| {
                        let ty = b.var("ty");
                        b.id(
                            two,
                            b.app2(op_decl, b.two_one(), ty),
                            b.app2(op_decl, ty, b.two_one()),
                        )
                    });
                    b.case_two(
                        cmy,
                        b.refl(two, b.app2(op_decl, b.two_one(), b.two_zero())),
                        b.refl(two, b.app2(op_decl, b.two_one(), b.two_one())),
                        y,
                    )
                };
                b.case_two(cmx, b0, b1, x)
            })
        })
    };

    let nat_and_comm = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(n, b.app2(bw.nat_and, a, y), b.app2(bw.nat_and, y, a))
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let hc = bool_comm(b, bw.bool_and);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.nat_add, a, y);
                    let ya = b.app2(c.nat_add, y, a);
                    let e1 = b.apps(b.c0(nat_bit_op_comm), &[b.c0(bw.bool_and), hc, ay, a, y]);
                    let e2 = b.cong(
                        n,
                        n,
                        b.lam("t", n, |b| {
                            let y1 = b.shift(y, 0, 1);
                            let a1 = b.shift(a, 0, 1);
                            b.apps(
                                b.c0(bw.nat_bit_op),
                                &[b.c0(bw.bool_and), b.var("t"), y1, a1],
                            )
                        }),
                        ay,
                        ya,
                        b.app2(nat_add_comm, a, y),
                    );
                    b.trans(
                        n,
                        b.app2(bw.nat_and, a, y),
                        b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and), ay, y, a]),
                        b.app2(bw.nat_and, y, a),
                        e1,
                        e2,
                    )
                })
            })
        },
    )?;

    let nat_or_comm = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(n, b.app2(bw.nat_or, a, y), b.app2(bw.nat_or, y, a))
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let hc = bool_comm(b, bw.bool_or);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.nat_add, a, y);
                    let ya = b.app2(c.nat_add, y, a);
                    let e1 = b.apps(b.c0(nat_bit_op_comm), &[b.c0(bw.bool_or), hc, ay, a, y]);
                    let e2 = b.cong(
                        n,
                        n,
                        b.lam("t", n, |b| {
                            let y1 = b.shift(y, 0, 1);
                            let a1 = b.shift(a, 0, 1);
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), b.var("t"), y1, a1])
                        }),
                        ay,
                        ya,
                        b.app2(nat_add_comm, a, y),
                    );
                    b.trans(
                        n,
                        b.app2(bw.nat_or, a, y),
                        b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), ay, y, a]),
                        b.app2(bw.nat_or, y, a),
                        e1,
                        e2,
                    )
                })
            })
        },
    )?;

    let int_and_comm = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(i, b.app2(bw.int_and, a, y), b.app2(bw.int_and, y, a))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ma = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let y1 = b.shift(y, 0, 1);
                        b.id(i, b.app2(bw.int_and, x, y1), b.app2(bw.int_and, y1, x))
                    });
                    let a_nn = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("z", i, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let z = b.var("z");
                            b.id(
                                i,
                                b.app2(bw.int_and, b.app1(c.int_nonneg, na1), z),
                                b.app2(bw.int_and, z, b.app1(c.int_nonneg, na1)),
                            )
                        });
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.cong(
                                n,
                                i,
                                b.c0(c.int_nonneg),
                                b.app2(bw.nat_and, na1, nb),
                                b.app2(bw.nat_and, nb, na1),
                                b.app2(nat_and_comm, na1, nb),
                            )
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.refl(i, b.app1(c.int_nonneg, b.app2(bw.nat_and_not, na1, nb)))
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    let a_ns = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("z", i, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let z = b.var("z");
                            b.id(
                                i,
                                b.app2(bw.int_and, b.app1(c.int_negsucc, na1), z),
                                b.app2(bw.int_and, z, b.app1(c.int_negsucc, na1)),
                            )
                        });
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.refl(i, b.app1(c.int_nonneg, b.app2(bw.nat_and_not, nb, na1)))
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.cong(
                                n,
                                i,
                                b.c0(c.int_negsucc),
                                b.app2(bw.nat_or, na1, nb),
                                b.app2(bw.nat_or, nb, na1),
                                b.app2(nat_or_comm, na1, nb),
                            )
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    b.apps(irec, &[ma, a_nn, a_ns, a])
                })
            })
        },
    )?;

    let int_or_comm = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(i, b.app2(bw.int_or, a, y), b.app2(bw.int_or, y, a))
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ma = b.lam("x", i, |b| {
                        let x = b.var("x");
                        let y1 = b.shift(y, 0, 1);
                        b.id(i, b.app2(bw.int_or, x, y1), b.app2(bw.int_or, y1, x))
                    });
                    let a_nn = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("z", i, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let z = b.var("z");
                            b.id(
                                i,
                                b.app2(bw.int_or, b.app1(c.int_nonneg, na1), z),
                                b.app2(bw.int_or, z, b.app1(c.int_nonneg, na1)),
                            )
                        });
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.cong(
                                n,
                                i,
                                b.c0(c.int_nonneg),
                                b.app2(bw.nat_or, na1, nb),
                                b.app2(bw.nat_or, nb, na1),
                                b.app2(nat_or_comm, na1, nb),
                            )
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.refl(i, b.app1(c.int_negsucc, b.app2(bw.nat_and_not, nb, na1)))
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    let a_ns = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("z", i, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let z = b.var("z");
                            b.id(
                                i,
                                b.app2(bw.int_or, b.app1(c.int_negsucc, na1), z),
                                b.app2(bw.int_or, z, b.app1(c.int_negsucc, na1)),
                            )
                        });
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.refl(i, b.app1(c.int_negsucc, b.app2(bw.nat_and_not, na1, nb)))
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.cong(
                                n,
                                i,
                                b.c0(c.int_negsucc),
                                b.app2(bw.nat_and, na1, nb),
                                b.app2(bw.nat_and, nb, na1),
                                b.app2(nat_and_comm, na1, nb),
                            )
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    b.apps(irec, &[ma, a_nn, a_ns, a])
                })
            })
        },
    )?;

    // 23. Zero laws on Nat & Int:
    //     nat_bit_op_zero_left_zero (for bool_and and bool_and_not):
    //       Π(f y : Nat). Id Nat (nat_bit_op op f 0 y) 0
    //     nat_bit_op_zero_left_id (for bool_or):
    //       Π(f y : Nat). NonNeg y <= NonNeg f -> Id Nat (nat_bit_op bool_or f 0 y) y
    //     nat_bit_op_and_not_zero_right:
    //       Π(f a : Nat). NonNeg a <= NonNeg f -> Id Nat (nat_bit_op bool_and_not f a 0) a
    let emit_zero_left_zero = |arena: &mut TermArena,
                               declarations: &mut Vec<Declaration>,
                               op_decl: u32| {
        push_def(
            arena,
            declarations,
            |b| {
                let n = b.c0(c.nat);
                let nz = b.c0(c.nat_zero);
                b.pi("f", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let y = b.var("y");
                        b.id(
                            n,
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(op_decl), f, nz, y]),
                            nz,
                        )
                    })
                })
            },
            |b| {
                let n = b.c0(c.nat);
                let two = b.two();
                let nrec = b.c_level(c.nat_rec, 0);
                let nz = b.c0(c.nat_zero);
                let motive = b.lam("f", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let y = b.var("y");
                        b.id(
                            n,
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(op_decl), f, nz, y]),
                            nz,
                        )
                    })
                });
                let z = b.lam("_y", n, |b| b.refl(n, nz));
                let s = b.lam("f", n, |b| {
                    let f = b.var("f");
                    let ih_ty = b.apps(motive, &[f]);
                    b.lam("ih", ih_ty, |b| {
                        b.lam("y", n, |b| {
                            let f = b.var("f");
                            let ih = b.var("ih");
                            let y = b.var("y");
                            let hy = b.app1(bw.nat_half, y);
                            let ly = b.app1(bw.nat_lsb, y);
                            let cur = b.apps(b.c0(bw.nat_bit_op), &[b.c0(op_decl), f, nz, hy]);
                            let op0_ly = b.app2(op_decl, b.two_zero(), ly);
                            // op 0 t = 0 for all t : Two
                            let cm = b.lam("t", two, |b| {
                                let t = b.var("t");
                                b.id(two, b.app2(op_decl, b.two_zero(), t), b.two_zero())
                            });
                            let e_bit = b.case_two(
                                cm,
                                b.refl(two, b.two_zero()),
                                b.refl(two, b.two_zero()),
                                ly,
                            );
                            let e1 = b.cong(
                                two,
                                n,
                                b.lam("t", two, |b| {
                                    let cur1 = b.shift(cur, 0, 1);
                                    b.app2(bw.nat_bit_cons, b.var("t"), cur1)
                                }),
                                op0_ly,
                                b.two_zero(),
                                e_bit,
                            );
                            let e2 = b.cong(n, n, b.c0(c.nat_double), cur, nz, b.apps(ih, &[hy]));
                            b.trans(
                                n,
                                b.app2(bw.nat_bit_cons, op0_ly, cur),
                                b.app1(c.nat_double, cur),
                                nz,
                                e1,
                                e2,
                            )
                        })
                    })
                });
                b.lam("f", n, |b| {
                    let f = b.var("f");
                    b.apps(nrec, &[motive, z, s, f])
                })
            },
        )
    };

    let nat_and_fuel_zero_left = emit_zero_left_zero(arena, declarations, bw.bool_and)?;
    let nat_and_not_fuel_zero_left = emit_zero_left_zero(arena, declarations, bw.bool_and_not)?;

    let nat_or_fuel_zero_left = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let nz = b.c0(c.nat_zero);
            b.pi("f", n, |b| {
                b.pi("y", n, |b| {
                    let f = b.var("f");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, y), b.app1(c.int_nonneg, f)),
                        b.id(
                            n,
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), f, nz, y]),
                            y,
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let nz = b.c0(c.nat_zero);
            let motive = b.lam("f", n, |b| {
                b.pi("y", n, |b| {
                    let f = b.var("f");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, y), b.app1(c.int_nonneg, f)),
                        b.id(
                            n,
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), f, nz, y]),
                            y,
                        ),
                    )
                })
            });
            let z = b.lam("y", n, |b| {
                let y = b.var("y");
                b.lam(
                    "hy",
                    b.app2(c.int_le, b.app1(c.int_nonneg, y), b.c0(c.int_zero)),
                    |b| {
                        let y = b.var("y");
                        let hy = b.var("hy");
                        b.sym(n, y, nz, b.apps(b.c0(nat_eq_zero_of_le_zero), &[y, hy]))
                    },
                )
            });
            let s = b.lam("f", n, |b| {
                let f = b.var("f");
                let ih_ty = b.apps(motive, &[f]);
                b.lam("ih", ih_ty, |b| {
                    b.lam("y", n, |b| {
                        let f = b.var("f");
                        let y = b.var("y");
                        b.lam(
                            "hy",
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, y),
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, f)),
                            ),
                            |b| {
                                let f = b.var("f");
                                let ih = b.var("ih");
                                let y = b.var("y");
                                let hy_le = b.var("hy");
                                let hy = b.app1(bw.nat_half, y);
                                let ly = b.app1(bw.nat_lsb, y);
                                let cur =
                                    b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), f, nz, hy]);
                                let e_ih = b.apps(
                                    ih,
                                    &[hy, b.apps(b.c0(nat_half_le_pred), &[y, f, hy_le])],
                                );
                                // bool_or 0 ly reduces definitionally to ly!
                                let e1 = b.cong(
                                    n,
                                    n,
                                    b.lam("t", n, |b| {
                                        let ly1 = b.shift(ly, 0, 1);
                                        b.app2(bw.nat_bit_cons, ly1, b.var("t"))
                                    }),
                                    cur,
                                    hy,
                                    e_ih,
                                );
                                b.trans(
                                    n,
                                    b.app2(bw.nat_bit_cons, ly, cur),
                                    b.app2(bw.nat_bit_cons, ly, hy),
                                    y,
                                    e1,
                                    b.app1(nat_reconstruct, y),
                                )
                            },
                        )
                    })
                })
            });
            b.lam("f", n, |b| {
                let f = b.var("f");
                b.apps(nrec, &[motive, z, s, f])
            })
        },
    )?;

    let nat_and_not_fuel_zero_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let nz = b.c0(c.nat_zero);
            b.pi("f", n, |b| {
                b.pi("a", n, |b| {
                    let f = b.var("f");
                    let a = b.var("a");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, f)),
                        b.id(
                            n,
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and_not), f, a, nz]),
                            a,
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let nz = b.c0(c.nat_zero);
            let motive = b.lam("f", n, |b| {
                b.pi("a", n, |b| {
                    let f = b.var("f");
                    let a = b.var("a");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, f)),
                        b.id(
                            n,
                            b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and_not), f, a, nz]),
                            a,
                        ),
                    )
                })
            });
            let z = b.lam("a", n, |b| {
                let a = b.var("a");
                b.lam(
                    "ha",
                    b.app2(c.int_le, b.app1(c.int_nonneg, a), b.c0(c.int_zero)),
                    |b| {
                        let a = b.var("a");
                        let ha = b.var("ha");
                        b.sym(n, a, nz, b.apps(b.c0(nat_eq_zero_of_le_zero), &[a, ha]))
                    },
                )
            });
            let s = b.lam("f", n, |b| {
                let f = b.var("f");
                let ih_ty = b.apps(motive, &[f]);
                b.lam("ih", ih_ty, |b| {
                    b.lam("a", n, |b| {
                        let f = b.var("f");
                        let a = b.var("a");
                        b.lam(
                            "ha",
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, a),
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, f)),
                            ),
                            |b| {
                                let f = b.var("f");
                                let ih = b.var("ih");
                                let a = b.var("a");
                                let ha_le = b.var("ha");
                                let ha = b.app1(bw.nat_half, a);
                                let la = b.app1(bw.nat_lsb, a);
                                let cur = b
                                    .apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and_not), f, ha, nz]);
                                let e_ih = b.apps(
                                    ih,
                                    &[ha, b.apps(b.c0(nat_half_le_pred), &[a, f, ha_le])],
                                );
                                // bool_and_not la 0 reduces definitionally to la!
                                let e1 = b.cong(
                                    n,
                                    n,
                                    b.lam("t", n, |b| {
                                        let la1 = b.shift(la, 0, 1);
                                        b.app2(bw.nat_bit_cons, la1, b.var("t"))
                                    }),
                                    cur,
                                    ha,
                                    e_ih,
                                );
                                b.trans(
                                    n,
                                    b.app2(bw.nat_bit_cons, la, cur),
                                    b.app2(bw.nat_bit_cons, la, ha),
                                    a,
                                    e1,
                                    b.app1(nat_reconstruct, a),
                                )
                            },
                        )
                    })
                })
            });
            b.lam("f", n, |b| {
                let f = b.var("f");
                b.apps(nrec, &[motive, z, s, f])
            })
        },
    )?;

    let int_and_zero_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("y", i, |b| {
                let y = b.var("y");
                b.id(i, b.app2(bw.int_and, b.c0(c.int_zero), y), b.c0(c.int_zero))
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nz = b.c0(c.nat_zero);
            let motive = b.lam("y", i, |b| {
                let y = b.var("y");
                b.id(i, b.app2(bw.int_and, b.c0(c.int_zero), y), b.c0(c.int_zero))
            });
            let nn = b.lam("k", n, |b| {
                let k = b.var("k");
                b.cong(
                    n,
                    i,
                    b.c0(c.int_nonneg),
                    b.app2(bw.nat_and, nz, k),
                    nz,
                    b.app2(nat_and_fuel_zero_left, k, k),
                )
            });
            let ns = b.lam("k", n, |b| {
                let k = b.var("k");
                b.cong(
                    n,
                    i,
                    b.c0(c.int_nonneg),
                    b.app2(bw.nat_and_not, nz, k),
                    nz,
                    b.app2(nat_and_not_fuel_zero_left, k, k),
                )
            });
            b.lam("y", i, |b| {
                let y = b.var("y");
                b.apps(irec, &[motive, nn, ns, y])
            })
        },
    )?;

    let int_and_zero_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                b.id(i, b.app2(bw.int_and, a, b.c0(c.int_zero)), b.c0(c.int_zero))
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                let z = b.c0(c.int_zero);
                b.trans(
                    i,
                    b.app2(bw.int_and, a, z),
                    b.app2(bw.int_and, z, a),
                    z,
                    b.app2(int_and_comm, a, z),
                    b.app1(int_and_zero_left, a),
                )
            })
        },
    )?;

    let int_or_zero_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("y", i, |b| {
                let y = b.var("y");
                b.id(i, b.app2(bw.int_or, b.c0(c.int_zero), y), y)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let nz = b.c0(c.nat_zero);
            let motive = b.lam("y", i, |b| {
                let y = b.var("y");
                b.id(i, b.app2(bw.int_or, b.c0(c.int_zero), y), y)
            });
            let nn = b.lam("k", n, |b| {
                let k = b.var("k");
                b.cong(
                    n,
                    i,
                    b.c0(c.int_nonneg),
                    b.app2(bw.nat_or, nz, k),
                    k,
                    b.apps(
                        b.c0(nat_or_fuel_zero_left),
                        &[k, k, b.app1(o.int_le_refl, b.app1(c.int_nonneg, k))],
                    ),
                )
            });
            let ns = b.lam("k", n, |b| {
                let k = b.var("k");
                b.cong(
                    n,
                    i,
                    b.c0(c.int_negsucc),
                    b.app2(bw.nat_and_not, k, nz),
                    k,
                    b.apps(
                        b.c0(nat_and_not_fuel_zero_right),
                        &[b.app2(c.nat_add, k, nz), k, b.app2(nat_le_add_left, k, nz)],
                    ),
                )
            });
            b.lam("y", i, |b| {
                let y = b.var("y");
                b.apps(irec, &[motive, nn, ns, y])
            })
        },
    )?;

    let int_or_zero_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                b.id(i, b.app2(bw.int_or, a, b.c0(c.int_zero)), a)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                let z = b.c0(c.int_zero);
                b.trans(
                    i,
                    b.app2(bw.int_or, a, z),
                    b.app2(bw.int_or, z, a),
                    a,
                    b.app2(int_or_comm, a, z),
                    b.app1(int_or_zero_left, a),
                )
            })
        },
    )?;

    // 24a. int_double_nonneg / int_odd_nonneg :
    //      Π(a a_full : Int). Id Int (f a) a_full -> 0 <= a -> 0 <= a_full
    let emit_nonneg_step = |arena: &mut TermArena,
                            declarations: &mut Vec<Declaration>,
                            is_odd: bool| {
        let f_decl = if is_odd { c.int_odd } else { c.int_double };
        push_def(
            arena,
            declarations,
            |b| {
                let i = b.c0(c.int);
                let z = b.c0(c.int_zero);
                b.pi("a", i, |b| {
                    b.pi("af", i, |b| {
                        let a = b.var("a");
                        let af = b.var("af");
                        b.arrow(
                            b.id(i, b.app1(f_decl, a), af),
                            b.arrow(b.app2(c.int_le, z, a), b.app2(c.int_le, z, af)),
                        )
                    })
                })
            },
            |b| {
                let i = b.c0(c.int);
                let z = b.c0(c.int_zero);
                b.lam("a", i, |b| {
                    b.lam("af", i, |b| {
                        let eq_ty = b.id(i, b.app1(f_decl, b.var("a")), b.var("af"));
                        b.lam("eq", eq_ty, |b| {
                            let ha_ty = b.app2(c.int_le, z, b.var("a"));
                            b.lam("ha", ha_ty, |b| {
                                let a = b.var("a");
                                let af = b.var("af");
                                let eq = b.var("eq");
                                let ha = b.var("ha");
                                let aa = b.app2(c.int_add, a, a);
                                let da = b.app1(c.int_double, a);
                                let sum_ev =
                                    b.apps(b.c0(o.int_add_monotone_both), &[z, a, z, a, ha, ha]);
                                let z_le_da = b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[
                                        z,
                                        aa,
                                        da,
                                        b.sym(i, da, aa, b.app1(o.int_double_eq_add, a)),
                                        sum_ev,
                                    ],
                                );
                                let z_le_fa = if is_odd {
                                    let oa = b.app1(c.int_odd, a);
                                    let da_le_oa = b.apps(
                                        b.c0(o.int_lt_to_le),
                                        &[da, oa, b.app1(o.int_even_before_odd, a)],
                                    );
                                    b.apps(b.c0(o.int_le_trans), &[z, da, oa, z_le_da, da_le_oa])
                                } else {
                                    z_le_da
                                };
                                b.apps(
                                    b.c0(o.int_le_subst_right),
                                    &[z, b.app1(f_decl, a), af, eq, z_le_fa],
                                )
                            })
                        })
                    })
                })
            },
        )
    };

    let int_double_nonneg = emit_nonneg_step(arena, declarations, false)?;
    let int_odd_nonneg = emit_nonneg_step(arena, declarations, true)?;

    // 24b. int_pow2_step :
    //      Π(k : Nat) (cur next : Int).
    //        Id Int (nat_pow2 k) cur -> Id Int (int_double cur) next -> Id Int (nat_pow2 (S k)) next
    let int_pow2_step = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.pi("k", n, |b| {
                b.pi("cur", i, |b| {
                    b.pi("next", i, |b| {
                        let k = b.var("k");
                        let cur = b.var("cur");
                        let next = b.var("next");
                        b.arrow(
                            b.id(i, b.app1(p.nat_pow2, k), cur),
                            b.arrow(
                                b.id(i, b.app1(c.int_double, cur), next),
                                b.id(i, b.app1(p.nat_pow2, b.app1(c.nat_succ, k)), next),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("k", n, |b| {
                b.lam("cur", i, |b| {
                    b.lam("next", i, |b| {
                        let e1_ty = b.id(i, b.app1(p.nat_pow2, b.var("k")), b.var("cur"));
                        b.lam("e1", e1_ty, |b| {
                            let e2_ty = b.id(i, b.app1(c.int_double, b.var("cur")), b.var("next"));
                            b.lam("e2", e2_ty, |b| {
                                let k = b.var("k");
                                let cur = b.var("cur");
                                let next = b.var("next");
                                let e1 = b.var("e1");
                                let e2 = b.var("e2");
                                let pk = b.app1(p.nat_pow2, k);
                                let dpk = b.app1(c.int_double, pk);
                                let dcur = b.app1(c.int_double, cur);
                                let c1 = b.cong(i, i, b.c0(c.int_double), pk, cur, e1);
                                b.trans(i, dpk, dcur, next, c1, e2)
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 24c0. int_mul_pow2_zero : Π(a : Int). Id Int (int_mul a (nat_pow2 0)) a
    let int_mul_pow2_zero = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                b.id(
                    i,
                    b.app2(c.int_mul, a, b.app1(p.nat_pow2, b.c0(c.nat_zero))),
                    a,
                )
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| b.app1(m.int_mul_one_right, b.var("a")))
        },
    )?;

    // 24c. int_mul_pow2_step :
    //      Π(a : Int) (k : Nat) (cur next : Int).
    //        Id Int (int_mul a (nat_pow2 k)) cur -> Id Int (int_double cur) next ->
    //        Id Int (int_mul a (nat_pow2 (S k))) next
    let int_mul_pow2_step = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("k", n, |b| {
                    b.pi("cur", i, |b| {
                        b.pi("next", i, |b| {
                            let a = b.var("a");
                            let k = b.var("k");
                            let cur = b.var("cur");
                            let next = b.var("next");
                            b.arrow(
                                b.id(i, b.app2(c.int_mul, a, b.app1(p.nat_pow2, k)), cur),
                                b.arrow(
                                    b.id(i, b.app1(c.int_double, cur), next),
                                    b.id(
                                        i,
                                        b.app2(
                                            c.int_mul,
                                            a,
                                            b.app1(p.nat_pow2, b.app1(c.nat_succ, k)),
                                        ),
                                        next,
                                    ),
                                ),
                            )
                        })
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("k", n, |b| {
                    b.lam("cur", i, |b| {
                        b.lam("next", i, |b| {
                            let e1_ty = b.id(
                                i,
                                b.app2(c.int_mul, b.var("a"), b.app1(p.nat_pow2, b.var("k"))),
                                b.var("cur"),
                            );
                            b.lam("e1", e1_ty, |b| {
                                let e2_ty =
                                    b.id(i, b.app1(c.int_double, b.var("cur")), b.var("next"));
                                b.lam("e2", e2_ty, |b| {
                                    let a = b.var("a");
                                    let k = b.var("k");
                                    let cur = b.var("cur");
                                    let next = b.var("next");
                                    let e1 = b.var("e1");
                                    let e2 = b.var("e2");
                                    let pk = b.app1(p.nat_pow2, k);
                                    let dpk = b.app1(c.int_double, pk);
                                    let lhs = b.app2(c.int_mul, a, dpk);
                                    let s1 = b.app2(c.int_mul, dpk, a);
                                    let s2 = b.app1(c.int_double, b.app2(c.int_mul, pk, a));
                                    let s3 = b.app1(c.int_double, b.app2(c.int_mul, a, pk));
                                    let s4 = b.app1(c.int_double, cur);
                                    let p1 = b.app2(m.int_mul_comm, a, dpk);
                                    let p2 = b.app2(m.int_double_mul, pk, a);
                                    let p3 = b.cong(
                                        i,
                                        i,
                                        b.c0(c.int_double),
                                        b.app2(c.int_mul, pk, a),
                                        b.app2(c.int_mul, a, pk),
                                        b.app2(m.int_mul_comm, pk, a),
                                    );
                                    let p4 = b.cong(
                                        i,
                                        i,
                                        b.c0(c.int_double),
                                        b.app2(c.int_mul, a, pk),
                                        cur,
                                        e1,
                                    );
                                    let t1 = b.trans(i, lhs, s1, s2, p1, p2);
                                    let t2 = b.trans(i, lhs, s2, s3, t1, p3);
                                    let t3 = b.trans(i, lhs, s3, s4, t2, p4);
                                    b.trans(i, lhs, s4, next, t3, e2)
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 24d. Eight 1-bit binary numeral evaluation step laws:
    //      int_{and,or}_{double,odd}_{double,odd} :
    //        Π(af yf rf a y r : Int).
    //          Id Int af (fa a) -> Id Int yf (fy y) -> Id Int (fres r) rf ->
    //          0 <= a -> 0 <= y -> Id Int (int_op a y) r ->
    //          Id Int (int_op af yf) rf
    let emit_bin_step = |arena: &mut TermArena,
                         declarations: &mut Vec<Declaration>,
                         is_and: bool,
                         odd_a: bool,
                         odd_y: bool| {
        let int_op = if is_and { bw.int_and } else { bw.int_or };
        let nat_op = if is_and { bw.nat_and } else { bw.nat_or };
        let bool_op = if is_and { bw.bool_and } else { bw.bool_or };
        let fa = if odd_a { c.int_odd } else { c.int_double };
        let fy = if odd_y { c.int_odd } else { c.int_double };
        let res_odd = if is_and {
            odd_a && odd_y
        } else {
            odd_a || odd_y
        };
        let fres = if res_odd { c.int_odd } else { c.int_double };
        push_def(
            arena,
            declarations,
            |b| {
                let i = b.c0(c.int);
                let z = b.c0(c.int_zero);
                b.pi("af", i, |b| {
                    b.pi("yf", i, |b| {
                        b.pi("rf", i, |b| {
                            b.pi("a", i, |b| {
                                b.pi("y", i, |b| {
                                    b.pi("r", i, |b| {
                                        let af = b.var("af");
                                        let yf = b.var("yf");
                                        let rf = b.var("rf");
                                        let a = b.var("a");
                                        let y = b.var("y");
                                        let r = b.var("r");
                                        b.arrow(
                                            b.id(i, af, b.app1(fa, a)),
                                            b.arrow(
                                                b.id(i, yf, b.app1(fy, y)),
                                                b.arrow(
                                                    b.id(i, b.app1(fres, r), rf),
                                                    b.arrow(
                                                        b.app2(c.int_le, z, a),
                                                        b.arrow(
                                                            b.app2(c.int_le, z, y),
                                                            b.arrow(
                                                                b.id(i, b.app2(int_op, a, y), r),
                                                                b.id(i, b.app2(int_op, af, yf), rf),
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
            },
            |b| {
                let i = b.c0(c.int);
                let n = b.c0(c.nat);
                let two = b.two();
                let z = b.c0(c.int_zero);
                b.lam("af", i, |b| {
                    b.lam("yf", i, |b| {
                        b.lam("rf", i, |b| {
                            b.lam("a", i, |b| {
                                b.lam("y", i, |b| {
                                    b.lam("r", i, |b| {
                                        let eq_a_ty = b.id(i, b.var("af"), b.app1(fa, b.var("a")));
                                        b.lam("eq_a", eq_a_ty, |b| {
                                            let eq_y_ty =
                                                b.id(i, b.var("yf"), b.app1(fy, b.var("y")));
                                            b.lam("eq_y", eq_y_ty, |b| {
                                                let eq_r_ty =
                                                    b.id(i, b.app1(fres, b.var("r")), b.var("rf"));
                                                b.lam("eq_r", eq_r_ty, |b| {
                                                    let ha_ty = b.app2(c.int_le, z, b.var("a"));
                                                    b.lam("ha", ha_ty, |b| {
                                                        let hy_ty = b.app2(c.int_le, z, b.var("y"));
                                                        b.lam("hy", hy_ty, |b| {
                                                            let hr_ty = b.id(
                                                                i,
                                                                b.app2(
                                                                    int_op,
                                                                    b.var("a"),
                                                                    b.var("y"),
                                                                ),
                                                                b.var("r"),
                                                            );
                                                            b.lam("hr", hr_ty, |b| {
                                                                let af = b.var("af");
                                                                let yf = b.var("yf");
                                                                let rf = b.var("rf");
                                                                let a = b.var("a");
                                                                let y = b.var("y");
                                                                let r = b.var("r");
                                                                let eq_a = b.var("eq_a");
                                                                let eq_y = b.var("eq_y");
                                                                let eq_r = b.var("eq_r");
                                                                let ha = b.var("ha");
                                                                let hy = b.var("hy");
                                                                let hr = b.var("hr");
                                                                let ka = b.fst(ha);
                                                                let nka = b.app1(c.int_nonneg, ka);
                                                                let ea = b.trans(
                                                                    i,
                                                                    nka,
                                                                    b.app2(c.int_add, z, nka),
                                                                    a,
                                                                    b.sym(
                                                                        i,
                                                                        b.app2(c.int_add, z, nka),
                                                                        nka,
                                                                        b.app1(
                                                                            o.int_add_zero_left,
                                                                            nka,
                                                                        ),
                                                                    ),
                                                                    b.snd(ha),
                                                                );
                                                                let ky = b.fst(hy);
                                                                let nky = b.app1(c.int_nonneg, ky);
                                                                let ey = b.trans(
                                                                    i,
                                                                    nky,
                                                                    b.app2(c.int_add, z, nky),
                                                                    y,
                                                                    b.sym(
                                                                        i,
                                                                        b.app2(c.int_add, z, nky),
                                                                        nky,
                                                                        b.app1(
                                                                            o.int_add_zero_left,
                                                                            nky,
                                                                        ),
                                                                    ),
                                                                    b.snd(hy),
                                                                );
                                                                let ba = if odd_a {
                                                                    b.two_one()
                                                                } else {
                                                                    b.two_zero()
                                                                };
                                                                let bb = if odd_y {
                                                                    b.two_one()
                                                                } else {
                                                                    b.two_zero()
                                                                };
                                                                let nat_eq = b.apps(
                                                                    b.c0(nat_bit_op_step_cons),
                                                                    &[
                                                                        b.c0(bool_op),
                                                                        b.refl(two, b.two_zero()),
                                                                        ba,
                                                                        bb,
                                                                        ka,
                                                                        ky,
                                                                    ],
                                                                );
                                                                let base = b.cong(
                                                                    n,
                                                                    i,
                                                                    b.c0(c.int_nonneg),
                                                                    b.app2(
                                                                        nat_op,
                                                                        b.app2(
                                                                            bw.nat_bit_cons,
                                                                            ba,
                                                                            ka,
                                                                        ),
                                                                        b.app2(
                                                                            bw.nat_bit_cons,
                                                                            bb,
                                                                            ky,
                                                                        ),
                                                                    ),
                                                                    b.app2(
                                                                        bw.nat_bit_cons,
                                                                        b.app2(bool_op, ba, bb),
                                                                        b.app2(nat_op, ka, ky),
                                                                    ),
                                                                    nat_eq,
                                                                );
                                                                let step_a = b.transport(
                                                                    i,
                                                                    b.lam("t", i, |b| {
                                                                        let t = b.var("t");
                                                                        let nky1 =
                                                                            b.shift(nky, 0, 1);
                                                                        b.id(
                                                                            i,
                                                                            b.app2(
                                                                                int_op,
                                                                                b.app1(fa, t),
                                                                                b.app1(fy, nky1),
                                                                            ),
                                                                            b.app1(
                                                                                fres,
                                                                                b.app2(
                                                                                    int_op, t, nky1,
                                                                                ),
                                                                            ),
                                                                        )
                                                                    }),
                                                                    nka,
                                                                    a,
                                                                    ea,
                                                                    base,
                                                                );
                                                                let core_step = b.transport(
                                                                    i,
                                                                    b.lam("t", i, |b| {
                                                                        let t = b.var("t");
                                                                        let a1 = b.shift(a, 0, 1);
                                                                        b.id(
                                                                            i,
                                                                            b.app2(
                                                                                int_op,
                                                                                b.app1(fa, a1),
                                                                                b.app1(fy, t),
                                                                            ),
                                                                            b.app1(
                                                                                fres,
                                                                                b.app2(
                                                                                    int_op, a1, t,
                                                                                ),
                                                                            ),
                                                                        )
                                                                    }),
                                                                    nky,
                                                                    y,
                                                                    ey,
                                                                    step_a,
                                                                );
                                                                let fa_a = b.app1(fa, a);
                                                                let fy_y = b.app1(fy, y);
                                                                let p1 = b.cong(
                                                                    i,
                                                                    i,
                                                                    b.lam("t", i, |b| {
                                                                        b.app2(
                                                                            int_op,
                                                                            b.var("t"),
                                                                            b.shift(yf, 0, 1),
                                                                        )
                                                                    }),
                                                                    af,
                                                                    fa_a,
                                                                    eq_a,
                                                                );
                                                                let p2 = b.cong(
                                                                    i,
                                                                    i,
                                                                    b.lam("t", i, |b| {
                                                                        b.app2(
                                                                            int_op,
                                                                            b.shift(fa_a, 0, 1),
                                                                            b.var("t"),
                                                                        )
                                                                    }),
                                                                    yf,
                                                                    fy_y,
                                                                    eq_y,
                                                                );
                                                                let p4 = b.cong(
                                                                    i,
                                                                    i,
                                                                    b.c0(fres),
                                                                    b.app2(int_op, a, y),
                                                                    r,
                                                                    hr,
                                                                );
                                                                let lhs = b.app2(int_op, af, yf);
                                                                let s1 = b.app2(int_op, fa_a, yf);
                                                                let s2 = b.app2(int_op, fa_a, fy_y);
                                                                let s3 = b.app1(
                                                                    fres,
                                                                    b.app2(int_op, a, y),
                                                                );
                                                                let s4 = b.app1(fres, r);
                                                                let t1 =
                                                                    b.trans(i, lhs, s1, s2, p1, p2);
                                                                let t2 = b.trans(
                                                                    i, lhs, s2, s3, t1, core_step,
                                                                );
                                                                let t3 =
                                                                    b.trans(i, lhs, s3, s4, t2, p4);
                                                                b.trans(i, lhs, s4, rf, t3, eq_r)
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
        )
    };

    let int_and_double_double = emit_bin_step(arena, declarations, true, false, false)?;
    let int_and_double_odd = emit_bin_step(arena, declarations, true, false, true)?;
    let int_and_odd_double = emit_bin_step(arena, declarations, true, true, false)?;
    let int_and_odd_odd = emit_bin_step(arena, declarations, true, true, true)?;
    let int_or_double_double = emit_bin_step(arena, declarations, false, false, false)?;
    let int_or_double_odd = emit_bin_step(arena, declarations, false, false, true)?;
    let int_or_odd_double = emit_bin_step(arena, declarations, false, true, false)?;
    let int_or_odd_odd = emit_bin_step(arena, declarations, false, true, true)?;

    // 25. Order helpers for nat_bit_cons:
    //     nat_le_double : Π(a y : Nat). NonNeg a <= NonNeg y -> NonNeg (nat_double a) <= NonNeg (nat_double y)
    //     nat_le_bit_cons : Π(b1 b2 : Two) (a y : Nat).
    //       (if b1 <= b2: (0,0), (0,1), (1,1)) -> NonNeg a <= NonNeg y -> NonNeg (bit_cons b1 a) <= NonNeg (bit_cons b2 y)
    let nat_le_double = push_def(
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
                            b.app1(c.int_nonneg, b.app1(c.nat_double, a)),
                            b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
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
                    b.lam(
                        "h",
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, y)),
                        |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let h = b.var("h");
                            let na = b.app1(c.int_nonneg, a);
                            let ny = b.app1(c.int_nonneg, y);
                            let da = b.app1(c.int_double, na);
                            let dy = b.app1(c.int_double, ny);
                            let raw =
                                b.apps(b.c0(o.int_add_monotone_both), &[na, ny, na, ny, h, h]);
                            let e_l = b.sym(
                                i,
                                da,
                                b.app2(c.int_add, na, na),
                                b.app1(o.int_double_eq_add, na),
                            );
                            let e_r = b.sym(
                                i,
                                dy,
                                b.app2(c.int_add, ny, ny),
                                b.app1(o.int_double_eq_add, ny),
                            );
                            let s1 = b.apps(
                                b.c0(o.int_le_subst_left),
                                &[
                                    b.app2(c.int_add, na, na),
                                    da,
                                    b.app2(c.int_add, ny, ny),
                                    e_l,
                                    raw,
                                ],
                            );
                            b.apps(
                                b.c0(o.int_le_subst_right),
                                &[da, b.app2(c.int_add, ny, ny), dy, e_r, s1],
                            )
                        },
                    )
                })
            })
        },
    )?;

    // 26. nat_and_fuel_le_right : Π(f a y : Nat). NonNeg (nat_bit_op bool_and f a y) <= NonNeg y
    let nat_and_fuel_le_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("f", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let a = b.var("a");
                        let y = b.var("y");
                        b.app2(
                            c.int_le,
                            b.app1(
                                c.int_nonneg,
                                b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and), f, a, y]),
                            ),
                            b.app1(c.int_nonneg, y),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("f", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let a = b.var("a");
                        let y = b.var("y");
                        b.app2(
                            c.int_le,
                            b.app1(
                                c.int_nonneg,
                                b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and), f, a, y]),
                            ),
                            b.app1(c.int_nonneg, y),
                        )
                    })
                })
            });
            let z = b.lam("_a", n, |b| {
                b.lam("y", n, |b| {
                    let y = b.var("y");
                    let ny = b.app1(c.int_nonneg, y);
                    b.ascribe(
                        b.app2(c.int_le, b.c0(c.int_zero), ny),
                        b.pair(y, b.app1(o.int_add_zero_left, ny)),
                    )
                })
            });
            let s = b.lam("f", n, |b| {
                let f = b.var("f");
                let ih_ty = b.apps(motive, &[f]);
                b.lam("ih", ih_ty, |b| {
                    b.lam("a", n, |b| {
                        b.lam("y", n, |b| {
                            let f = b.var("f");
                            let ih = b.var("ih");
                            let a = b.var("a");
                            let y = b.var("y");
                            let la = b.app1(bw.nat_lsb, a);
                            let ly = b.app1(bw.nat_lsb, y);
                            let ha = b.app1(bw.nat_half, a);
                            let hy = b.app1(bw.nat_half, y);
                            let hi = b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and), f, ha, hy]);
                            let h_hi = b.apps(ih, &[ha, hy]); // NonNeg hi <= NonNeg hy
                            let h_dbl = b.apps(b.c0(nat_le_double), &[hi, hy, h_hi]);
                            // Prove NonNeg (bit_cons (bool_and la ly) hi) <= NonNeg (bit_cons ly hy)
                            let cm_x = b.lam("tx", two, |b| {
                                let tx = b.var("tx");
                                let ly1 = b.shift(ly, 0, 1);
                                let hi1 = b.shift(hi, 0, 1);
                                let hy1 = b.shift(hy, 0, 1);
                                b.app2(
                                    c.int_le,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app2(bw.nat_bit_cons, b.app2(bw.bool_and, tx, ly1), hi1),
                                    ),
                                    b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ly1, hy1)),
                                )
                            });
                            let b0 = {
                                let cm_y = b.lam("ty", two, |b| {
                                    let ty = b.var("ty");
                                    let hi1 = b.shift(hi, 0, 1);
                                    let hy1 = b.shift(hy, 0, 1);
                                    b.app2(
                                        c.int_le,
                                        b.app1(c.int_nonneg, b.app1(c.nat_double, hi1)),
                                        b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ty, hy1)),
                                    )
                                });
                                let y1_le = b.apps(
                                    b.c0(o.int_le_trans),
                                    &[
                                        b.app1(c.int_nonneg, b.app1(c.nat_double, hi)),
                                        b.app1(c.int_nonneg, b.app1(c.nat_double, hy)),
                                        b.app1(
                                            c.int_nonneg,
                                            b.app1(c.nat_succ, b.app1(c.nat_double, hy)),
                                        ),
                                        h_dbl,
                                        b.app1(nat_le_succ_self, b.app1(c.nat_double, hy)),
                                    ],
                                );
                                b.case_two(cm_y, h_dbl, y1_le, ly)
                            };
                            let b1 = {
                                let cm_y = b.lam("ty", two, |b| {
                                    let ty = b.var("ty");
                                    let hi1 = b.shift(hi, 0, 1);
                                    let hy1 = b.shift(hy, 0, 1);
                                    b.app2(
                                        c.int_le,
                                        b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ty, hi1)),
                                        b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ty, hy1)),
                                    )
                                });
                                let y1_le = b.apps(
                                    b.c0(nat_le_succ_mono),
                                    &[b.app1(c.nat_double, hi), b.app1(c.nat_double, hy), h_dbl],
                                );
                                b.case_two(cm_y, h_dbl, y1_le, ly)
                            };
                            let raw = b.case_two(cm_x, b0, b1, la);
                            let eq_y = b.cong(
                                n,
                                i,
                                b.c0(c.int_nonneg),
                                b.app2(bw.nat_bit_cons, ly, hy),
                                y,
                                b.app1(nat_reconstruct, y),
                            );
                            b.apps(
                                b.c0(o.int_le_subst_right),
                                &[
                                    b.app1(
                                        c.int_nonneg,
                                        b.app2(bw.nat_bit_cons, b.app2(bw.bool_and, la, ly), hi),
                                    ),
                                    b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ly, hy)),
                                    b.app1(c.int_nonneg, y),
                                    eq_y,
                                    raw,
                                ],
                            )
                        })
                    })
                })
            });
            b.lam("f", n, |b| {
                let f = b.var("f");
                b.apps(nrec, &[motive, z, s, f])
            })
        },
    )?;

    // 27. nat_or_fuel_ge_right : Π(f a y : Nat). NonNeg y <= NonNeg f -> NonNeg y <= NonNeg (nat_bit_op bool_or f a y)
    let nat_or_fuel_ge_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("f", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let a = b.var("a");
                        let y = b.var("y");
                        b.arrow(
                            b.app2(c.int_le, b.app1(c.int_nonneg, y), b.app1(c.int_nonneg, f)),
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, y),
                                b.app1(
                                    c.int_nonneg,
                                    b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), f, a, y]),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("f", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let a = b.var("a");
                        let y = b.var("y");
                        b.arrow(
                            b.app2(c.int_le, b.app1(c.int_nonneg, y), b.app1(c.int_nonneg, f)),
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, y),
                                b.app1(
                                    c.int_nonneg,
                                    b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), f, a, y]),
                                ),
                            ),
                        )
                    })
                })
            });
            let z = b.lam("_a", n, |b| {
                b.lam("y", n, |b| {
                    let y = b.var("y");
                    b.lam(
                        "hy",
                        b.app2(c.int_le, b.app1(c.int_nonneg, y), b.c0(c.int_zero)),
                        |b| b.var("hy"),
                    )
                })
            });
            let s = b.lam("f", n, |b| {
                let f = b.var("f");
                let ih_ty = b.apps(motive, &[f]);
                b.lam("ih", ih_ty, |b| {
                    b.lam("a", n, |b| {
                        b.lam("y", n, |b| {
                            let f = b.var("f");
                            let y = b.var("y");
                            b.lam(
                                "hy_le",
                                b.app2(
                                    c.int_le,
                                    b.app1(c.int_nonneg, y),
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, f)),
                                ),
                                |b| {
                                    let f = b.var("f");
                                    let ih = b.var("ih");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let hy_le = b.var("hy_le");
                                    let la = b.app1(bw.nat_lsb, a);
                                    let ly = b.app1(bw.nat_lsb, y);
                                    let ha = b.app1(bw.nat_half, a);
                                    let hy = b.app1(bw.nat_half, y);
                                    let hi =
                                        b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_or), f, ha, hy]);
                                    let h_hi = b.apps(
                                        ih,
                                        &[ha, hy, b.apps(b.c0(nat_half_le_pred), &[y, f, hy_le])],
                                    );
                                    let h_dbl = b.apps(b.c0(nat_le_double), &[hy, hi, h_hi]);
                                    let cm_x = b.lam("tx", two, |b| {
                                        let tx = b.var("tx");
                                        let ly1 = b.shift(ly, 0, 1);
                                        let hi1 = b.shift(hi, 0, 1);
                                        let hy1 = b.shift(hy, 0, 1);
                                        b.app2(
                                            c.int_le,
                                            b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ly1, hy1)),
                                            b.app1(
                                                c.int_nonneg,
                                                b.app2(
                                                    bw.nat_bit_cons,
                                                    b.app2(bw.bool_or, tx, ly1),
                                                    hi1,
                                                ),
                                            ),
                                        )
                                    });
                                    let b0 = {
                                        let cm_y = b.lam("ty", two, |b| {
                                            let ty = b.var("ty");
                                            let hi1 = b.shift(hi, 0, 1);
                                            let hy1 = b.shift(hy, 0, 1);
                                            b.app2(
                                                c.int_le,
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app2(bw.nat_bit_cons, ty, hy1),
                                                ),
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app2(bw.nat_bit_cons, ty, hi1),
                                                ),
                                            )
                                        });
                                        let y1_le = b.apps(
                                            b.c0(nat_le_succ_mono),
                                            &[
                                                b.app1(c.nat_double, hy),
                                                b.app1(c.nat_double, hi),
                                                h_dbl,
                                            ],
                                        );
                                        b.case_two(cm_y, h_dbl, y1_le, ly)
                                    };
                                    let b1 = {
                                        let cm_y = b.lam("ty", two, |b| {
                                            let ty = b.var("ty");
                                            let hi1 = b.shift(hi, 0, 1);
                                            let hy1 = b.shift(hy, 0, 1);
                                            b.app2(
                                                c.int_le,
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app2(bw.nat_bit_cons, ty, hy1),
                                                ),
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app1(c.nat_succ, b.app1(c.nat_double, hi1)),
                                                ),
                                            )
                                        });
                                        let y0_le = b.apps(
                                            b.c0(o.int_le_trans),
                                            &[
                                                b.app1(c.int_nonneg, b.app1(c.nat_double, hy)),
                                                b.app1(c.int_nonneg, b.app1(c.nat_double, hi)),
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app1(c.nat_succ, b.app1(c.nat_double, hi)),
                                                ),
                                                h_dbl,
                                                b.app1(nat_le_succ_self, b.app1(c.nat_double, hi)),
                                            ],
                                        );
                                        let y1_le = b.apps(
                                            b.c0(nat_le_succ_mono),
                                            &[
                                                b.app1(c.nat_double, hy),
                                                b.app1(c.nat_double, hi),
                                                h_dbl,
                                            ],
                                        );
                                        b.case_two(cm_y, y0_le, y1_le, ly)
                                    };
                                    let raw = b.case_two(cm_x, b0, b1, la);
                                    let eq_y = b.cong(
                                        n,
                                        i,
                                        b.c0(c.int_nonneg),
                                        b.app2(bw.nat_bit_cons, ly, hy),
                                        y,
                                        b.app1(nat_reconstruct, y),
                                    );
                                    b.apps(
                                        b.c0(o.int_le_subst_left),
                                        &[
                                            b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, ly, hy)),
                                            b.app1(c.int_nonneg, y),
                                            b.app1(
                                                c.int_nonneg,
                                                b.app2(
                                                    bw.nat_bit_cons,
                                                    b.app2(bw.bool_or, la, ly),
                                                    hi,
                                                ),
                                            ),
                                            eq_y,
                                            raw,
                                        ],
                                    )
                                },
                            )
                        })
                    })
                })
            });
            b.lam("f", n, |b| {
                let f = b.var("f");
                b.apps(nrec, &[motive, z, s, f])
            })
        },
    )?;

    // 28. Int-level range bounds:
    //     int_and_nonneg : Π(a y : Int). 0 <= a -> 0 <= y -> 0 <= int_and a y
    //     int_and_le_right : Π(a y : Int). 0 <= a -> 0 <= y -> int_and a y <= y
    //     int_or_ge_right : Π(a y : Int). 0 <= a -> 0 <= y -> y <= int_or a y
    //     int_or_ge_left : Π(a y : Int). 0 <= a -> 0 <= y -> a <= int_or a y
    let int_and_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, z, a),
                        b.arrow(
                            b.app2(c.int_le, z, y),
                            b.app2(c.int_le, z, b.app2(bw.int_and, a, y)),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let ha_ty = b.app2(c.int_le, z, b.var("a"));
                    b.lam("ha", ha_ty, |b| {
                        let hy_ty = b.app2(c.int_le, z, b.var("y"));
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
                            let ka = b.fst(ha);
                            let nka = b.app1(c.int_nonneg, ka);
                            let ea = b.trans(
                                i,
                                nka,
                                b.app2(c.int_add, z, nka),
                                a,
                                b.sym(
                                    i,
                                    b.app2(c.int_add, z, nka),
                                    nka,
                                    b.app1(o.int_add_zero_left, nka),
                                ),
                                b.snd(ha),
                            );
                            let ky = b.fst(hy);
                            let nky = b.app1(c.int_nonneg, ky);
                            let ey = b.trans(
                                i,
                                nky,
                                b.app2(c.int_add, z, nky),
                                y,
                                b.sym(
                                    i,
                                    b.app2(c.int_add, z, nky),
                                    nky,
                                    b.app1(o.int_add_zero_left, nky),
                                ),
                                b.snd(hy),
                            );
                            let res = b.app2(bw.nat_and, ka, ky);
                            let nres = b.app1(c.int_nonneg, res);
                            let base = b.ascribe(
                                b.app2(c.int_le, z, nres),
                                b.pair(res, b.app1(o.int_add_zero_left, nres)),
                            );
                            let s1 = b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    b.app2(
                                        c.int_le,
                                        z,
                                        b.app2(bw.int_and, b.var("t"), b.shift(nky, 0, 1)),
                                    )
                                }),
                                nka,
                                a,
                                ea,
                                base,
                            );
                            b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    b.app2(
                                        c.int_le,
                                        z,
                                        b.app2(bw.int_and, b.shift(a, 0, 1), b.var("t")),
                                    )
                                }),
                                nky,
                                y,
                                ey,
                                s1,
                            )
                        })
                    })
                })
            })
        },
    )?;

    let int_and_le_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, z, a),
                        b.arrow(
                            b.app2(c.int_le, z, y),
                            b.app2(c.int_le, b.app2(bw.int_and, a, y), y),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let ha_ty = b.app2(c.int_le, z, b.var("a"));
                    b.lam("ha", ha_ty, |b| {
                        let hy_ty = b.app2(c.int_le, z, b.var("y"));
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
                            let ka = b.fst(ha);
                            let nka = b.app1(c.int_nonneg, ka);
                            let ea = b.trans(
                                i,
                                nka,
                                b.app2(c.int_add, z, nka),
                                a,
                                b.sym(
                                    i,
                                    b.app2(c.int_add, z, nka),
                                    nka,
                                    b.app1(o.int_add_zero_left, nka),
                                ),
                                b.snd(ha),
                            );
                            let ky = b.fst(hy);
                            let nky = b.app1(c.int_nonneg, ky);
                            let ey = b.trans(
                                i,
                                nky,
                                b.app2(c.int_add, z, nky),
                                y,
                                b.sym(
                                    i,
                                    b.app2(c.int_add, z, nky),
                                    nky,
                                    b.app1(o.int_add_zero_left, nky),
                                ),
                                b.snd(hy),
                            );
                            let base = b.apps(
                                b.c0(nat_and_fuel_le_right),
                                &[b.app2(c.nat_add, ka, ky), ka, ky],
                            );
                            let s1 = b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    let nky1 = b.shift(nky, 0, 1);
                                    b.app2(c.int_le, b.app2(bw.int_and, b.var("t"), nky1), nky1)
                                }),
                                nka,
                                a,
                                ea,
                                base,
                            );
                            b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    let t = b.var("t");
                                    b.app2(c.int_le, b.app2(bw.int_and, b.shift(a, 0, 1), t), t)
                                }),
                                nky,
                                y,
                                ey,
                                s1,
                            )
                        })
                    })
                })
            })
        },
    )?;

    let int_or_ge_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, z, a),
                        b.arrow(
                            b.app2(c.int_le, z, y),
                            b.app2(c.int_le, y, b.app2(bw.int_or, a, y)),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let ha_ty = b.app2(c.int_le, z, b.var("a"));
                    b.lam("ha", ha_ty, |b| {
                        let hy_ty = b.app2(c.int_le, z, b.var("y"));
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
                            let ka = b.fst(ha);
                            let nka = b.app1(c.int_nonneg, ka);
                            let ea = b.trans(
                                i,
                                nka,
                                b.app2(c.int_add, z, nka),
                                a,
                                b.sym(
                                    i,
                                    b.app2(c.int_add, z, nka),
                                    nka,
                                    b.app1(o.int_add_zero_left, nka),
                                ),
                                b.snd(ha),
                            );
                            let ky = b.fst(hy);
                            let nky = b.app1(c.int_nonneg, ky);
                            let ey = b.trans(
                                i,
                                nky,
                                b.app2(c.int_add, z, nky),
                                y,
                                b.sym(
                                    i,
                                    b.app2(c.int_add, z, nky),
                                    nky,
                                    b.app1(o.int_add_zero_left, nky),
                                ),
                                b.snd(hy),
                            );
                            let base = b.apps(
                                b.c0(nat_or_fuel_ge_right),
                                &[
                                    b.app2(c.nat_add, ka, ky),
                                    ka,
                                    ky,
                                    b.app2(nat_le_add_right, ka, ky),
                                ],
                            );
                            let s1 = b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    let nky1 = b.shift(nky, 0, 1);
                                    b.app2(c.int_le, nky1, b.app2(bw.int_or, b.var("t"), nky1))
                                }),
                                nka,
                                a,
                                ea,
                                base,
                            );
                            b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    let t = b.var("t");
                                    b.app2(c.int_le, t, b.app2(bw.int_or, b.shift(a, 0, 1), t))
                                }),
                                nky,
                                y,
                                ey,
                                s1,
                            )
                        })
                    })
                })
            })
        },
    )?;

    let int_or_ge_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, z, a),
                        b.arrow(
                            b.app2(c.int_le, z, y),
                            b.app2(c.int_le, a, b.app2(bw.int_or, a, y)),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let ha_ty = b.app2(c.int_le, z, b.var("a"));
                    b.lam("ha", ha_ty, |b| {
                        let hy_ty = b.app2(c.int_le, z, b.var("y"));
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
                            let raw = b.apps(b.c0(int_or_ge_right), &[y, a, hy, ha]);
                            b.apps(
                                b.c0(o.int_le_subst_right),
                                &[
                                    a,
                                    b.app2(bw.int_or, y, a),
                                    b.app2(bw.int_or, a, y),
                                    b.app2(int_or_comm, y, a),
                                    raw,
                                ],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 29. nat_half_lt_of_lt_double :
    //     Π(a : Nat) (y : Int). int_lt (NonNeg a) (int_double y) -> int_lt (NonNeg (nat_half a)) y
    //     Proof: NonNeg (nat_double (nat_half a)) <= NonNeg a < int_double y,
    //     write int_double y = NonNeg (nat_double (nat_half a)) + NonNeg (S k),
    //     if y <= NonNeg (nat_half a) then int_double y <= int_double (NonNeg (nat_half a)) < int_double y -> Empty!
    //     Wait: we can prove it directly without contradiction using `int_le` witness on `NonNeg (nat_half a)` vs `y`!
    //     Even cleaner: for `y = nat_pow2 k`, `y` is a `NonNeg`, so prove it on `Nat`:
    //     nat_half_lt_of_lt_double_nat : Π(a y : Nat). int_lt (NonNeg a) (NonNeg (nat_double y)) -> int_lt (NonNeg (nat_half a)) (NonNeg y)
    //     Proof by induction on `y`? Wait: if `int_add (NonNeg a) (NonNeg (S k)) = NonNeg (nat_double y)`,
    //     then `a + 1 + k = 2y`, and `2 * half a <= a`, so `2 * half a + 1 + k <= 2y`,
    //     Wait: `2 * half a + 2 <= 2y` because `2 * half a` and `2y` are BOTH EVEN!
    //     So `nat_lt_of_double_lt : Π(x y : Nat). int_lt (NonNeg (nat_double x)) (NonNeg (nat_double y)) -> int_lt (NonNeg x) (NonNeg y)`!
    //     Proof of `nat_lt_of_double_lt` by 8-line `nat_rec` on `x` (generalizing `y`):
    //       x = 0: y = 0 -> 0 < 0 (Empty!); y = S y' -> 0 < S y' (refl!).
    //       x = S x': y = 0 -> S (S (2x')) < 0 (Empty!); y = S y' -> peel two S's via `nat_le_pred_of_succ` twice -> IH x' y'!
    let nat_le_zero_empty = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("k", n, |b| {
                let k = b.var("k");
                b.arrow(
                    b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, b.app1(c.nat_succ, k)),
                        b.c0(c.int_zero),
                    ),
                    b.empty(),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("k", n, |b| {
                let k = b.var("k");
                let sk = b.app1(c.nat_succ, k);
                b.lam(
                    "h",
                    b.app2(c.int_le, b.app1(c.int_nonneg, sk), b.c0(c.int_zero)),
                    |b| {
                        let k = b.var("k");
                        let h = b.var("h");
                        let m = b.fst(h);
                        let eq = b.snd(h); // int_add (NonNeg (S k)) (NonNeg m) = int_zero
                        let e_add = b.app2(o.int_add_nonneg_add, b.app1(c.nat_succ, k), m);
                        let e_zero = b.trans(
                            i,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app2(c.nat_add, k, m))),
                            b.app2(
                                c.int_add,
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, k)),
                                b.app1(c.int_nonneg, m),
                            ),
                            b.c0(c.int_zero),
                            b.sym(
                                i,
                                b.app2(
                                    c.int_add,
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, k)),
                                    b.app1(c.int_nonneg, m),
                                ),
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app2(c.nat_add, k, m))),
                                e_add,
                            ),
                            eq,
                        );
                        b.apps(
                            b.c0(o.int_nonneg_succ_ne_zero),
                            &[b.app2(c.nat_add, k, m), e_zero],
                        )
                    },
                )
            })
        },
    )?;

    let nat_lt_of_double_lt = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("x", n, |b| {
                b.pi("y", n, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app1(c.nat_double, x))),
                            b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                        ),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, x)),
                            b.app1(c.int_nonneg, y),
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("x", n, |b| {
                b.pi("y", n, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app1(c.nat_double, x))),
                            b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                        ),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, x)),
                            b.app1(c.int_nonneg, y),
                        ),
                    )
                })
            });
            let z = {
                let mot_y = b.lam("y", n, |b| {
                    let y = b.var("y");
                    b.arrow(
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.c0(c.nat_zero))),
                            b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                        ),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.c0(c.nat_zero))),
                            b.app1(c.int_nonneg, y),
                        ),
                    )
                });
                let y_z = b.lam(
                    "h",
                    b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, b.app1(c.nat_succ, b.c0(c.nat_zero))),
                        b.c0(c.int_zero),
                    ),
                    |b| b.var("h"),
                );
                let y_s = b.lam("k", n, |b| {
                    let k = b.var("k");
                    let ih_ty = b.apps(mot_y, &[k]);
                    b.lam("_ih", ih_ty, |b| {
                        let k = b.var("k");
                        let sk = b.app1(c.nat_succ, k);
                        b.lam(
                            "_h",
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, b.c0(c.nat_zero))),
                                b.app1(c.int_nonneg, b.app1(c.nat_double, sk)),
                            ),
                            |b| {
                                let k = b.var("k");
                                let sk = b.app1(c.nat_succ, k);
                                let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
                                let n1 = b.app1(c.int_nonneg, one_n);
                                let nsk = b.app1(c.int_nonneg, sk);
                                let eq = b.app2(o.int_add_nonneg_add, one_n, k);
                                b.ascribe(b.app2(c.int_le, n1, nsk), b.pair(k, eq))
                            },
                        )
                    })
                });
                b.lam("y", n, |b| {
                    let y = b.var("y");
                    b.apps(nrec, &[mot_y, y_z, y_s, y])
                })
            };
            let s = b.lam("x", n, |b| {
                let x = b.var("x");
                let ih_ty = b.apps(motive, &[x]);
                b.lam("ih", ih_ty, |b| {
                    let x = b.var("x");
                    let ih = b.var("ih");
                    let sx = b.app1(c.nat_succ, x);
                    let mot_y = b.lam("y", n, |b| {
                        let sx1 = b.shift(sx, 0, 1);
                        let y = b.var("y");
                        b.arrow(
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app1(c.nat_double, sx1))),
                                b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                            ),
                            b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, sx1)),
                                b.app1(c.int_nonneg, y),
                            ),
                        )
                    });
                    let y_z = b.lam(
                        "h",
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app1(c.nat_double, sx))),
                            b.c0(c.int_zero),
                        ),
                        |b| {
                            let sx1 = b.shift(sx, 0, 1);
                            let h = b.var("h");
                            let emp =
                                b.apps(b.c0(nat_le_zero_empty), &[b.app1(c.nat_double, sx1), h]);
                            b.empty_elim(
                                b.app2(
                                    c.int_le,
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, sx1)),
                                    b.c0(c.int_zero),
                                ),
                                emp,
                            )
                        },
                    );
                    let y_s = b.lam("y", n, |b| {
                        let y = b.var("y");
                        let ih_y_ty = b.apps(b.shift(mot_y, 0, 1), &[y]);
                        b.lam("_ihy", ih_y_ty, |b| {
                            let sx2 = b.shift(sx, 0, 2);
                            let sy = b.app1(c.nat_succ, b.var("y"));
                            b.lam(
                                "h",
                                b.app2(
                                    c.int_le,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app1(c.nat_succ, b.app1(c.nat_double, sx2)),
                                    ),
                                    b.app1(c.int_nonneg, b.app1(c.nat_double, sy)),
                                ),
                                |b| {
                                    let x3 = b.shift(x, 0, 3);
                                    let ih3 = b.shift(ih, 0, 3);
                                    let y = b.var("y");
                                    let h = b.var("h");
                                    let dx = b.app1(c.nat_double, x3);
                                    let dy = b.app1(c.nat_double, y);
                                    // h : S (S (S dx)) <= S (S dy) -> peel S twice
                                    let h1 = b.apps(
                                        b.c0(nat_le_pred_of_succ),
                                        &[
                                            b.app1(c.nat_succ, b.app1(c.nat_succ, dx)),
                                            b.app1(c.nat_succ, dy),
                                            h,
                                        ],
                                    );
                                    let h2 = b.apps(
                                        b.c0(nat_le_pred_of_succ),
                                        &[b.app1(c.nat_succ, dx), dy, h1],
                                    );
                                    let sub = b.apps(ih3, &[y, h2]);
                                    b.apps(
                                        b.c0(nat_le_succ_mono),
                                        &[b.app1(c.nat_succ, x3), y, sub],
                                    )
                                },
                            )
                        })
                    });
                    b.lam("y", n, |b| {
                        let y = b.var("y");
                        b.apps(
                            nrec,
                            &[
                                b.shift(mot_y, 0, 1),
                                b.shift(y_z, 0, 1),
                                b.shift(y_s, 0, 1),
                                y,
                            ],
                        )
                    })
                })
            });
            b.lam("x", n, |b| {
                let x = b.var("x");
                b.apps(nrec, &[motive, z, s, x])
            })
        },
    )?;

    // 30. nat_half_lt_of_lt_double :
    //     Π(a y : Nat). int_le (NonNeg (S a)) (NonNeg (nat_double y)) -> int_le (NonNeg (S (nat_half a))) (NonNeg y)
    let nat_half_lt_of_lt_double = push_def(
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
                            b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                        ),
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.app1(bw.nat_half, a))),
                            b.app1(c.int_nonneg, y),
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let two = b.two();
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.lam(
                        "h",
                        b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, a)),
                            b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                        ),
                        |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let h = b.var("h");
                            let ha = b.app1(bw.nat_half, a);
                            let la = b.app1(bw.nat_lsb, a);
                            let dha = b.app1(c.nat_double, ha);
                            // NonNeg (nat_double ha) <= NonNeg (bit_cons la ha) = NonNeg a
                            let cm = b.lam("t", two, |b| {
                                let t = b.var("t");
                                let ha1 = b.shift(ha, 0, 1);
                                b.app2(
                                    c.int_le,
                                    b.app1(c.int_nonneg, b.app1(c.nat_double, ha1)),
                                    b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, t, ha1)),
                                )
                            });
                            let raw = b.case_two(
                                cm,
                                b.app1(o.int_le_refl, b.app1(c.int_nonneg, dha)),
                                b.app1(nat_le_succ_self, dha),
                                la,
                            );
                            let dha_le_a = b.apps(
                                b.c0(o.int_le_subst_right),
                                &[
                                    b.app1(c.int_nonneg, dha),
                                    b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, la, ha)),
                                    b.app1(c.int_nonneg, a),
                                    b.cong(
                                        n,
                                        i,
                                        b.c0(c.int_nonneg),
                                        b.app2(bw.nat_bit_cons, la, ha),
                                        a,
                                        b.app1(nat_reconstruct, a),
                                    ),
                                    raw,
                                ],
                            );
                            let sdha_le_sa = b.apps(b.c0(nat_le_succ_mono), &[dha, a, dha_le_a]);
                            let sdha_le_dy = b.apps(
                                b.c0(o.int_le_trans),
                                &[
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, dha)),
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, a)),
                                    b.app1(c.int_nonneg, b.app1(c.nat_double, y)),
                                    sdha_le_sa,
                                    h,
                                ],
                            );
                            b.apps(b.c0(nat_lt_of_double_lt), &[ha, y, sdha_le_dy])
                        },
                    )
                })
            })
        },
    )?;

    // 31. nat_pow2_nat : Nat -> Nat (0 => 1, S k => nat_double (nat_pow2_nat k))
    //     and nonneg_nat_pow2_nat : Π(k : Nat). Id Int (NonNeg (nat_pow2_nat k)) (nat_pow2 k)
    let nat_pow2_nat = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.arrow(n, n)
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("_", n, |_| n);
            let z = b.app1(c.nat_succ, b.c0(c.nat_zero));
            let s = b.lam("_k", n, |b| {
                b.lam("ih", n, |b| b.app1(c.nat_double, b.var("ih")))
            });
            b.lam("k", n, |b| b.apps(nrec, &[motive, z, s, b.var("k")]))
        },
    )?;

    let nonneg_nat_pow2_nat = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.pi("k", n, |b| {
                let k = b.var("k");
                b.id(
                    i,
                    b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k)),
                    b.app1(p.nat_pow2, k),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("k", n, |b| {
                let k = b.var("k");
                b.id(
                    i,
                    b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k)),
                    b.app1(p.nat_pow2, k),
                )
            });
            let z = b.refl(i, b.c0(c.int_one));
            let s = b.lam("k", n, |b| {
                let k = b.var("k");
                let lhs = b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k));
                let rhs = b.app1(p.nat_pow2, k);
                b.lam("ih", b.id(i, lhs, rhs), |b| {
                    let k = b.var("k");
                    let ih = b.var("ih");
                    b.cong(
                        i,
                        i,
                        b.c0(c.int_double),
                        b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k)),
                        b.app1(p.nat_pow2, k),
                        ih,
                    )
                })
            });
            b.lam("k", n, |b| b.apps(nrec, &[motive, z, s, b.var("k")]))
        },
    )?;

    // 32. nat_or_lt_pow2 :
    //     Π(k a y : Nat).
    //       NonNeg (S a) <= NonNeg (nat_pow2_nat k) ->
    //       NonNeg (S y) <= NonNeg (nat_pow2_nat k) ->
    //       NonNeg (S (nat_or a y)) <= NonNeg (nat_pow2_nat k)
    let nat_or_lt_pow2 = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("k", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let k = b.var("k");
                        let a = b.var("a");
                        let y = b.var("y");
                        let pk = b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k));
                        b.arrow(
                            b.app2(c.int_le, b.app1(c.int_nonneg, b.app1(c.nat_succ, a)), pk),
                            b.arrow(
                                b.app2(c.int_le, b.app1(c.int_nonneg, b.app1(c.nat_succ, y)), pk),
                                b.app2(
                                    c.int_le,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app1(c.nat_succ, b.app2(bw.nat_or, a, y)),
                                    ),
                                    pk,
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("k", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let k = b.var("k");
                        let a = b.var("a");
                        let y = b.var("y");
                        let pk = b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k));
                        b.arrow(
                            b.app2(c.int_le, b.app1(c.int_nonneg, b.app1(c.nat_succ, a)), pk),
                            b.arrow(
                                b.app2(c.int_le, b.app1(c.int_nonneg, b.app1(c.nat_succ, y)), pk),
                                b.app2(
                                    c.int_le,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app1(c.nat_succ, b.app2(bw.nat_or, a, y)),
                                    ),
                                    pk,
                                ),
                            ),
                        )
                    })
                })
            });
            // Base k = 0: S a <= 1 => a = 0, S y <= 1 => y = 0 => nat_or 0 0 = 0 => S 0 <= 1
            let z = b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let one = b.c0(c.int_one);
                    let ha_ty = b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("a"))),
                        one,
                    );
                    b.lam("ha", ha_ty, |b| {
                        let hy_ty = b.app2(
                            c.int_le,
                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("y"))),
                            one,
                        );
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
                            let nz = b.c0(c.nat_zero);
                            let a0 = b.apps(
                                b.c0(nat_eq_zero_of_le_zero),
                                &[a, b.apps(b.c0(nat_le_pred_of_succ), &[a, nz, ha])],
                            );
                            let y0 = b.apps(
                                b.c0(nat_eq_zero_of_le_zero),
                                &[y, b.apps(b.c0(nat_le_pred_of_succ), &[y, nz, hy])],
                            );
                            let e1 = b.cong(
                                n,
                                n,
                                b.lam("t", n, |b| b.app2(bw.nat_or, b.var("t"), b.shift(y, 0, 1))),
                                a,
                                nz,
                                a0,
                            );
                            let e2 = b.cong(
                                n,
                                n,
                                b.lam("t", n, |b| b.app2(bw.nat_or, nz, b.var("t"))),
                                y,
                                nz,
                                y0,
                            );
                            let e_or = b.trans(
                                n,
                                b.app2(bw.nat_or, a, y),
                                b.app2(bw.nat_or, nz, y),
                                nz,
                                e1,
                                e2,
                            );
                            let e_s = b.cong(
                                n,
                                i,
                                b.lam("t", n, |b| {
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("t")))
                                }),
                                b.app2(bw.nat_or, a, y),
                                nz,
                                e_or,
                            );
                            b.apps(
                                b.c0(o.int_le_subst_left),
                                &[
                                    one,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app1(c.nat_succ, b.app2(bw.nat_or, a, y)),
                                    ),
                                    one,
                                    b.sym(
                                        i,
                                        b.app1(
                                            c.int_nonneg,
                                            b.app1(c.nat_succ, b.app2(bw.nat_or, a, y)),
                                        ),
                                        one,
                                        e_s,
                                    ),
                                    b.app1(o.int_le_refl, one),
                                ],
                            )
                        })
                    })
                })
            });
            // Step k = S k':
            let s = b.lam("k", n, |b| {
                let k = b.var("k");
                let ih_ty = b.apps(motive, &[k]);
                b.lam("ih", ih_ty, |b| {
                    b.lam("a", n, |b| {
                        b.lam("y", n, |b| {
                            let ha_ty = b.app2(
                                c.int_le,
                                b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("a"))),
                                b.app1(
                                    c.int_nonneg,
                                    b.app1(c.nat_double, b.app1(nat_pow2_nat, b.var("k"))),
                                ),
                            );
                            b.lam("ha", ha_ty, |b| {
                                let hy_ty = b.app2(
                                    c.int_le,
                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("y"))),
                                    b.app1(
                                        c.int_nonneg,
                                        b.app1(c.nat_double, b.app1(nat_pow2_nat, b.var("k"))),
                                    ),
                                );
                                b.lam("hy", hy_ty, |b| {
                                    let k = b.var("k");
                                    let ih = b.var("ih");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let ha_le = b.var("ha");
                                    let hy_le = b.var("hy");
                                    let pk_n = b.app1(nat_pow2_nat, k);
                                    let dpk_n = b.app1(c.nat_double, pk_n);
                                    let ha = b.app1(bw.nat_half, a);
                                    let hy = b.app1(bw.nat_half, y);
                                    let la = b.app1(bw.nat_lsb, a);
                                    let ly = b.app1(bw.nat_lsb, y);
                                    let hi = b.app2(bw.nat_or, ha, hy);
                                    let h_ha =
                                        b.apps(b.c0(nat_half_lt_of_lt_double), &[a, pk_n, ha_le]);
                                    let h_hy =
                                        b.apps(b.c0(nat_half_lt_of_lt_double), &[y, pk_n, hy_le]);
                                    let h_hi = b.apps(ih, &[ha, hy, h_ha, h_hy]); // S hi <= pk_n
                                    // double (S hi) = S (S (double hi)) <= double pk_n
                                    let h_dbl = b.apps(
                                        b.c0(nat_le_double),
                                        &[b.app1(c.nat_succ, hi), pk_n, h_hi],
                                    );
                                    // For any bit b : Two, S (bit_cons b hi) <= S (S (double hi)) <= dpk_n
                                    let bit = b.app2(bw.bool_or, la, ly);
                                    let cm = b.lam("t", two, |b| {
                                        let t = b.var("t");
                                        let hi1 = b.shift(hi, 0, 1);
                                        let dpk1 = b.shift(dpk_n, 0, 1);
                                        b.app2(
                                            c.int_le,
                                            b.app1(
                                                c.int_nonneg,
                                                b.app1(c.nat_succ, b.app2(bw.nat_bit_cons, t, hi1)),
                                            ),
                                            b.app1(c.int_nonneg, dpk1),
                                        )
                                    });
                                    let b0 = b.apps(
                                        b.c0(o.int_le_trans),
                                        &[
                                            b.app1(
                                                c.int_nonneg,
                                                b.app1(c.nat_succ, b.app1(c.nat_double, hi)),
                                            ),
                                            b.app1(
                                                c.int_nonneg,
                                                b.app1(
                                                    c.nat_succ,
                                                    b.app1(c.nat_succ, b.app1(c.nat_double, hi)),
                                                ),
                                            ),
                                            b.app1(c.int_nonneg, dpk_n),
                                            b.app1(
                                                nat_le_succ_self,
                                                b.app1(c.nat_succ, b.app1(c.nat_double, hi)),
                                            ),
                                            h_dbl,
                                        ],
                                    );
                                    let raw = b.case_two(cm, b0, h_dbl, bit);
                                    let e_unfold = b.apps(
                                        b.c0(nat_bit_op_unfold),
                                        &[b.c0(bw.bool_or), b.refl(two, b.two_zero()), a, y],
                                    );
                                    let e_s = b.cong(
                                        n,
                                        i,
                                        b.lam("t", n, |b| {
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("t")))
                                        }),
                                        b.app2(bw.nat_bit_cons, bit, hi),
                                        b.app2(bw.nat_or, a, y),
                                        b.sym(
                                            n,
                                            b.app2(bw.nat_or, a, y),
                                            b.app2(bw.nat_bit_cons, bit, hi),
                                            e_unfold,
                                        ),
                                    );
                                    b.apps(
                                        b.c0(o.int_le_subst_left),
                                        &[
                                            b.app1(
                                                c.int_nonneg,
                                                b.app1(
                                                    c.nat_succ,
                                                    b.app2(bw.nat_bit_cons, bit, hi),
                                                ),
                                            ),
                                            b.app1(
                                                c.int_nonneg,
                                                b.app1(c.nat_succ, b.app2(bw.nat_or, a, y)),
                                            ),
                                            b.app1(c.int_nonneg, dpk_n),
                                            e_s,
                                            raw,
                                        ],
                                    )
                                })
                            })
                        })
                    })
                })
            });
            b.lam("k", n, |b| b.apps(nrec, &[motive, z, s, b.var("k")]))
        },
    )?;

    // 33. int_or_lt_pow2 :
    //     Π(k : Nat) (a y : Int).
    //       0 <= a -> int_lt a (nat_pow2 k) -> 0 <= y -> int_lt y (nat_pow2 k) -> int_lt (int_or a y) (nat_pow2 k)
    let int_or_lt_pow2 = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("k", n, |b| {
                b.pi("a", i, |b| {
                    b.pi("y", i, |b| {
                        let k = b.var("k");
                        let a = b.var("a");
                        let y = b.var("y");
                        let pk = b.app1(p.nat_pow2, k);
                        b.arrow(
                            b.app2(c.int_le, z, a),
                            b.arrow(
                                b.app2(c.int_lt, a, pk),
                                b.arrow(
                                    b.app2(c.int_le, z, y),
                                    b.arrow(
                                        b.app2(c.int_lt, y, pk),
                                        b.app2(c.int_lt, b.app2(bw.int_or, a, y), pk),
                                    ),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.lam("k", n, |b| {
                b.lam("a", i, |b| {
                    b.lam("y", i, |b| {
                        let ha_ty = b.app2(c.int_le, z, b.var("a"));
                        b.lam("ha", ha_ty, |b| {
                            let lta_ty =
                                b.app2(c.int_lt, b.var("a"), b.app1(p.nat_pow2, b.var("k")));
                            b.lam("lta", lta_ty, |b| {
                                let hy_ty = b.app2(c.int_le, z, b.var("y"));
                                b.lam("hy", hy_ty, |b| {
                                    let lty_ty = b.app2(
                                        c.int_lt,
                                        b.var("y"),
                                        b.app1(p.nat_pow2, b.var("k")),
                                    );
                                    b.lam("lty", lty_ty, |b| {
                                        let k = b.var("k");
                                        let a = b.var("a");
                                        let y = b.var("y");
                                        let ha = b.var("ha");
                                        let lta = b.var("lta");
                                        let hy = b.var("hy");
                                        let lty = b.var("lty");
                                        let ka = b.fst(ha);
                                        let nka = b.app1(c.int_nonneg, ka);
                                        let ea = b.trans(
                                            i,
                                            nka,
                                            b.app2(c.int_add, z, nka),
                                            a,
                                            b.sym(
                                                i,
                                                b.app2(c.int_add, z, nka),
                                                nka,
                                                b.app1(o.int_add_zero_left, nka),
                                            ),
                                            b.snd(ha),
                                        );
                                        let ky = b.fst(hy);
                                        let nky = b.app1(c.int_nonneg, ky);
                                        let ey = b.trans(
                                            i,
                                            nky,
                                            b.app2(c.int_add, z, nky),
                                            y,
                                            b.sym(
                                                i,
                                                b.app2(c.int_add, z, nky),
                                                nky,
                                                b.app1(o.int_add_zero_left, nky),
                                            ),
                                            b.snd(hy),
                                        );
                                        let pk = b.app1(p.nat_pow2, k);
                                        let npk = b.app1(c.int_nonneg, b.app1(nat_pow2_nat, k));
                                        let epk = b.app1(nonneg_nat_pow2_nat, k);
                                        // Convert lta : a < pk -> NonNeg (S ka) <= npk
                                        let lta_n = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[a, nka, pk, b.sym(i, nka, a, ea), lta],
                                        );
                                        let lta_npk = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[nka, pk, npk, b.sym(i, npk, pk, epk), lta_n],
                                        );
                                        let lea_s = b.apps(
                                            b.c0(o.int_lt_to_add_one_le),
                                            &[nka, npk, lta_npk],
                                        );
                                        let lty_n = b.apps(
                                            b.c0(o.int_lt_subst_left),
                                            &[y, nky, pk, b.sym(i, nky, y, ey), lty],
                                        );
                                        let lty_npk = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[nky, pk, npk, b.sym(i, npk, pk, epk), lty_n],
                                        );
                                        let ley_s = b.apps(
                                            b.c0(o.int_lt_to_add_one_le),
                                            &[nky, npk, lty_npk],
                                        );
                                        // Note: int_add (NonNeg ka) int_one is definitionally NonNeg (S ka)!
                                        let le_or = b
                                            .apps(b.c0(nat_or_lt_pow2), &[k, ka, ky, lea_s, ley_s]);
                                        let n_or = b.app1(c.int_nonneg, b.app2(bw.nat_or, ka, ky));
                                        let lt_or_npk = b.apps(
                                            b.c0(o.int_add_one_le_to_lt),
                                            &[n_or, npk, le_or],
                                        );
                                        let lt_or_pk = b.apps(
                                            b.c0(o.int_lt_subst_right),
                                            &[n_or, npk, pk, epk, lt_or_npk],
                                        );
                                        let s1 = b.transport(
                                            i,
                                            b.lam("t", i, |b| {
                                                b.app2(
                                                    c.int_lt,
                                                    b.app2(
                                                        bw.int_or,
                                                        b.var("t"),
                                                        b.shift(nky, 0, 1),
                                                    ),
                                                    b.shift(pk, 0, 1),
                                                )
                                            }),
                                            nka,
                                            a,
                                            ea,
                                            lt_or_pk,
                                        );
                                        b.transport(
                                            i,
                                            b.lam("t", i, |b| {
                                                b.app2(
                                                    c.int_lt,
                                                    b.app2(bw.int_or, b.shift(a, 0, 1), b.var("t")),
                                                    b.shift(pk, 0, 1),
                                                )
                                            }),
                                            nky,
                                            y,
                                            ey,
                                            s1,
                                        )
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 34. Helpers for block splitting:
    //     nat_mul_double_right : Π(a y : Nat). Id Nat (nat_mul a (nat_double y)) (nat_double (nat_mul a y))
    //     nat_add_double_bit_cons : Π(x : Nat) (bit : Two) (y : Nat).
    //       Id Nat (nat_add (nat_double x) (bit_cons bit y)) (bit_cons bit (nat_add x y))
    //     nat_mul_one_right : Π(a : Nat). Id Nat (nat_mul a (S 0)) a
    //     nat_add_zero_right : Π(a : Nat). Id Nat (nat_add a 0) a
    let nat_mul_double_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.id(
                        n,
                        b.app2(c.nat_mul, a, b.app1(c.nat_double, y)),
                        b.app1(c.nat_double, b.app2(c.nat_mul, a, y)),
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
                    let dy = b.app1(c.nat_double, y);
                    let ndy = b.app1(c.int_nonneg, dy);
                    let lhs_n = b.app2(c.nat_mul, a, dy);
                    let rhs_n = b.app1(c.nat_double, b.app2(c.nat_mul, a, y));
                    let e1 = b.sym(
                        i,
                        b.app2(c.int_mul, na, ndy),
                        b.app1(c.int_nonneg, lhs_n),
                        b.app2(m.int_mul_nonneg_nat, a, dy),
                    );
                    let e2 = b.app2(m.int_mul_comm, na, ndy);
                    let e3 = b.app2(m.int_double_mul, ny, na);
                    let e4 = b.cong(
                        i,
                        i,
                        b.c0(c.int_double),
                        b.app2(c.int_mul, ny, na),
                        b.app2(c.int_mul, na, ny),
                        b.app2(m.int_mul_comm, ny, na),
                    );
                    let e5 = b.cong(
                        i,
                        i,
                        b.c0(c.int_double),
                        b.app2(c.int_mul, na, ny),
                        b.app1(c.int_nonneg, b.app2(c.nat_mul, a, y)),
                        b.app2(m.int_mul_nonneg_nat, a, y),
                    );
                    let t1 = b.trans(
                        i,
                        b.app1(c.int_nonneg, lhs_n),
                        b.app2(c.int_mul, na, ndy),
                        b.app2(c.int_mul, ndy, na),
                        e1,
                        e2,
                    );
                    let t2 = b.trans(
                        i,
                        b.app1(c.int_nonneg, lhs_n),
                        b.app2(c.int_mul, ndy, na),
                        b.app1(c.int_double, b.app2(c.int_mul, ny, na)),
                        t1,
                        e3,
                    );
                    let t3 = b.trans(
                        i,
                        b.app1(c.int_nonneg, lhs_n),
                        b.app1(c.int_double, b.app2(c.int_mul, ny, na)),
                        b.app1(c.int_double, b.app2(c.int_mul, na, ny)),
                        t2,
                        e4,
                    );
                    let eq_i = b.trans(
                        i,
                        b.app1(c.int_nonneg, lhs_n),
                        b.app1(c.int_double, b.app2(c.int_mul, na, ny)),
                        b.app1(c.int_nonneg, rhs_n),
                        t3,
                        e5,
                    );
                    b.apps(b.c0(int_nonneg_inj), &[lhs_n, rhs_n, eq_i])
                })
            })
        },
    )?;

    let nat_add_double_bit_cons = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            b.pi("x", n, |b| {
                b.pi("bit", two, |b| {
                    b.pi("y", n, |b| {
                        let x = b.var("x");
                        let bit = b.var("bit");
                        let y = b.var("y");
                        b.id(
                            n,
                            b.app2(
                                c.nat_add,
                                b.app1(c.nat_double, x),
                                b.app2(bw.nat_bit_cons, bit, y),
                            ),
                            b.app2(bw.nat_bit_cons, bit, b.app2(c.nat_add, x, y)),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("x", n, |b| {
                b.pi("bit", two, |b| {
                    b.pi("y", n, |b| {
                        let x = b.var("x");
                        let bit = b.var("bit");
                        let y = b.var("y");
                        b.id(
                            n,
                            b.app2(
                                c.nat_add,
                                b.app1(c.nat_double, x),
                                b.app2(bw.nat_bit_cons, bit, y),
                            ),
                            b.app2(bw.nat_bit_cons, bit, b.app2(c.nat_add, x, y)),
                        )
                    })
                })
            });
            let z = b.lam("bit", two, |b| {
                b.lam("y", n, |b| {
                    b.refl(n, b.app2(bw.nat_bit_cons, b.var("bit"), b.var("y")))
                })
            });
            let s = b.lam("x", n, |b| {
                let x = b.var("x");
                let ih_ty = b.apps(motive, &[x]);
                b.lam("ih", ih_ty, |b| {
                    b.lam("bit", two, |b| {
                        b.lam("y", n, |b| {
                            let x = b.var("x");
                            let ih = b.var("ih");
                            let bit = b.var("bit");
                            let y = b.var("y");
                            let ss = b.lam("t", n, |b| {
                                b.app1(c.nat_succ, b.app1(c.nat_succ, b.var("t")))
                            });
                            let e_ss = b.cong(
                                n,
                                n,
                                ss,
                                b.app2(
                                    c.nat_add,
                                    b.app1(c.nat_double, x),
                                    b.app2(bw.nat_bit_cons, bit, y),
                                ),
                                b.app2(bw.nat_bit_cons, bit, b.app2(c.nat_add, x, y)),
                                b.apps(ih, &[bit, y]),
                            );
                            // Show S (S (bit_cons bit q)) = bit_cons bit (S q) by CaseTwo on bit!
                            let q = b.app2(c.nat_add, x, y);
                            let cm = b.lam("t", two, |b| {
                                let t = b.var("t");
                                let q1 = b.shift(q, 0, 1);
                                b.id(
                                    n,
                                    b.app1(
                                        c.nat_succ,
                                        b.app1(c.nat_succ, b.app2(bw.nat_bit_cons, t, q1)),
                                    ),
                                    b.app2(bw.nat_bit_cons, t, b.app1(c.nat_succ, q1)),
                                )
                            });
                            let e_bit = b.case_two(
                                cm,
                                b.refl(
                                    n,
                                    b.app1(c.nat_succ, b.app1(c.nat_succ, b.app1(c.nat_double, q))),
                                ),
                                b.refl(
                                    n,
                                    b.app1(
                                        c.nat_succ,
                                        b.app1(
                                            c.nat_succ,
                                            b.app1(c.nat_succ, b.app1(c.nat_double, q)),
                                        ),
                                    ),
                                ),
                                bit,
                            );
                            b.trans(
                                n,
                                b.app2(
                                    c.nat_add,
                                    b.app1(c.nat_double, b.app1(c.nat_succ, x)),
                                    b.app2(bw.nat_bit_cons, bit, y),
                                ),
                                b.app1(
                                    c.nat_succ,
                                    b.app1(c.nat_succ, b.app2(bw.nat_bit_cons, bit, q)),
                                ),
                                b.app2(bw.nat_bit_cons, bit, b.app1(c.nat_succ, q)),
                                e_ss,
                                e_bit,
                            )
                        })
                    })
                })
            });
            b.lam("x", n, |b| b.apps(nrec, &[motive, z, s, b.var("x")]))
        },
    )?;

    let nat_mul_one_right = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
            b.pi("a", n, |b| {
                let a = b.var("a");
                b.id(n, b.app2(c.nat_mul, a, one_n), a)
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
            b.lam("a", n, |b| {
                let a = b.var("a");
                let na = b.app1(c.int_nonneg, a);
                let a1 = b.app2(c.nat_mul, a, one_n);
                let eq_i = b.trans(
                    i,
                    b.app1(c.int_nonneg, a1),
                    b.app2(c.int_mul, na, b.c0(c.int_one)),
                    na,
                    b.sym(
                        i,
                        b.app2(c.int_mul, na, b.c0(c.int_one)),
                        b.app1(c.int_nonneg, a1),
                        b.app2(m.int_mul_nonneg_nat, a, one_n),
                    ),
                    b.app1(m.int_mul_one_right, na),
                );
                b.apps(b.c0(int_nonneg_inj), &[a1, a, eq_i])
            })
        },
    )?;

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
            b.lam("a", n, |b| {
                let a = b.var("a");
                b.app2(nat_add_comm, a, b.c0(c.nat_zero))
            })
        },
    )?;

    // 35. nat_bit_op_split_pow2 :
    //     Π(op). Id Two (op 0 0) 0 ->
    //     Π(k : Nat) (a_hi a_lo b_hi b_lo : Nat).
    //       NonNeg (S a_lo) <= NonNeg (nat_pow2_nat k) ->
    //       NonNeg (S b_lo) <= NonNeg (nat_pow2_nat k) ->
    //       Id Nat
    //         (nat_op op (nat_add (nat_mul a_hi (nat_pow2_nat k)) a_lo)
    //                    (nat_add (nat_mul b_hi (nat_pow2_nat k)) b_lo))
    //         (nat_add (nat_mul (nat_op op a_hi b_hi) (nat_pow2_nat k))
    //                  (nat_op op a_lo b_lo))
    //     where nat_op op x y = nat_bit_op op (nat_add x y) x y
    let nat_bit_op_split_pow2 = push_def(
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
                    b.pi("k", n, |b| {
                        b.pi("ah", n, |b| {
                            b.pi("al", n, |b| {
                                b.pi("bh", n, |b| {
                                    b.pi("bl", n, |b| {
                                        let op = b.var("op");
                                        let k = b.var("k");
                                        let ah = b.var("ah");
                                        let al = b.var("al");
                                        let bh = b.var("bh");
                                        let bl = b.var("bl");
                                        let pk = b.app1(nat_pow2_nat, k);
                                        let npk = b.app1(c.int_nonneg, pk);
                                        let a_full =
                                            b.app2(c.nat_add, b.app2(c.nat_mul, ah, pk), al);
                                        let b_full =
                                            b.app2(c.nat_add, b.app2(c.nat_mul, bh, pk), bl);
                                        let hi_op = b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[op, b.app2(c.nat_add, ah, bh), ah, bh],
                                        );
                                        let lo_op = b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[op, b.app2(c.nat_add, al, bl), al, bl],
                                        );
                                        let lhs = b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[
                                                op,
                                                b.app2(c.nat_add, a_full, b_full),
                                                a_full,
                                                b_full,
                                            ],
                                        );
                                        let rhs =
                                            b.app2(c.nat_add, b.app2(c.nat_mul, hi_op, pk), lo_op);
                                        b.arrow(
                                            b.app2(
                                                c.int_le,
                                                b.app1(c.int_nonneg, b.app1(c.nat_succ, al)),
                                                npk,
                                            ),
                                            b.arrow(
                                                b.app2(
                                                    c.int_le,
                                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, bl)),
                                                    npk,
                                                ),
                                                b.id(n, lhs, rhs),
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
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let nz = b.c0(c.nat_zero);
            let one_n = b.app1(c.nat_succ, nz);
            b.lam("op", op_ty, |b| {
                let op = b.var("op");
                let h00_ty = b.id(two, b.apps(op, &[b.two_zero(), b.two_zero()]), b.two_zero());
                b.lam("h00", h00_ty, |b| {
                    let op = b.var("op");
                    let motive = b.lam("k", n, |b| {
                        let op1 = b.shift(op, 0, 1);
                        b.pi("ah", n, |b| {
                            b.pi("al", n, |b| {
                                b.pi("bh", n, |b| {
                                    b.pi("bl", n, |b| {
                                        let op5 = b.shift(op1, 0, 4);
                                        let k = b.var("k");
                                        let ah = b.var("ah");
                                        let al = b.var("al");
                                        let bh = b.var("bh");
                                        let bl = b.var("bl");
                                        let pk = b.app1(nat_pow2_nat, k);
                                        let npk = b.app1(c.int_nonneg, pk);
                                        let a_full = b.app2(c.nat_add, b.app2(c.nat_mul, ah, pk), al);
                                        let b_full = b.app2(c.nat_add, b.app2(c.nat_mul, bh, pk), bl);
                                        let hi_op = b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[op5, b.app2(c.nat_add, ah, bh), ah, bh],
                                        );
                                        let lo_op = b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[op5, b.app2(c.nat_add, al, bl), al, bl],
                                        );
                                        let lhs = b.apps(
                                            b.c0(bw.nat_bit_op),
                                            &[op5, b.app2(c.nat_add, a_full, b_full), a_full, b_full],
                                        );
                                        let rhs = b.app2(c.nat_add, b.app2(c.nat_mul, hi_op, pk), lo_op);
                                        b.arrow(
                                            b.app2(
                                                c.int_le,
                                                b.app1(c.int_nonneg, b.app1(c.nat_succ, al)),
                                                npk,
                                            ),
                                            b.arrow(
                                                b.app2(
                                                    c.int_le,
                                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, bl)),
                                                    npk,
                                                ),
                                                b.id(n, lhs, rhs),
                                            ),
                                        )
                                    })
                                })
                            })
                        })
                    });
                    // Base k = 0: al = 0, bl = 0, a_full = ah*1 + 0 = ah, b_full = bh*1 + 0 = bh, rhs = hi_op*1 + 0 = hi_op
                    let z_case = b.lam("ah", n, |b| {
                        b.lam("al", n, |b| {
                            b.lam("bh", n, |b| {
                                b.lam("bl", n, |b| {
                                    let one_i = b.c0(c.int_one);
                                    let hal_ty = b.app2(
                                        c.int_le,
                                        b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("al"))),
                                        one_i,
                                    );
                                    b.lam("hal", hal_ty, |b| {
                                        let hbl_ty = b.app2(
                                            c.int_le,
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("bl"))),
                                            one_i,
                                        );
                                        b.lam("hbl", hbl_ty, |b| {
                                                    let op = b.var("op");
                                                    let ah = b.var("ah");
                                                    let al = b.var("al");
                                                    let bh = b.var("bh");
                                                    let bl = b.var("bl");
                                                    let hal = b.var("hal");
                                                    let hbl = b.var("hbl");
                                                    let al0 = b.apps(
                                                        b.c0(nat_eq_zero_of_le_zero),
                                                        &[al, b.apps(b.c0(nat_le_pred_of_succ), &[al, nz, hal])],
                                                    );
                                                    let bl0 = b.apps(
                                                        b.c0(nat_eq_zero_of_le_zero),
                                                        &[bl, b.apps(b.c0(nat_le_pred_of_succ), &[bl, nz, hbl])],
                                                    );
                                                    let a_full = b.app2(c.nat_add, b.app2(c.nat_mul, ah, one_n), al);
                                                    let b_full = b.app2(c.nat_add, b.app2(c.nat_mul, bh, one_n), bl);
                                                    let e_af = {
                                                        let s1 = b.cong(
                                                            n,
                                                            n,
                                                            b.lam("t", n, |b| {
                                                                b.app2(
                                                                    c.nat_add,
                                                                    b.app2(c.nat_mul, b.shift(ah, 0, 1), one_n),
                                                                    b.var("t"),
                                                                )
                                                            }),
                                                            al,
                                                            nz,
                                                            al0,
                                                        );
                                                        let s2 = b.app1(nat_add_zero_right, b.app2(c.nat_mul, ah, one_n));
                                                        let s3 = b.app1(nat_mul_one_right, ah);
                                                        let t1 = b.trans(
                                                            n,
                                                            a_full,
                                                            b.app2(c.nat_add, b.app2(c.nat_mul, ah, one_n), nz),
                                                            b.app2(c.nat_mul, ah, one_n),
                                                            s1,
                                                            s2,
                                                        );
                                                        b.trans(n, a_full, b.app2(c.nat_mul, ah, one_n), ah, t1, s3)
                                                    };
                                                    let e_bf = {
                                                        let s1 = b.cong(
                                                            n,
                                                            n,
                                                            b.lam("t", n, |b| {
                                                                b.app2(
                                                                    c.nat_add,
                                                                    b.app2(c.nat_mul, b.shift(bh, 0, 1), one_n),
                                                                    b.var("t"),
                                                                )
                                                            }),
                                                            bl,
                                                            nz,
                                                            bl0,
                                                        );
                                                        let s2 = b.app1(nat_add_zero_right, b.app2(c.nat_mul, bh, one_n));
                                                        let s3 = b.app1(nat_mul_one_right, bh);
                                                        let t1 = b.trans(
                                                            n,
                                                            b_full,
                                                            b.app2(c.nat_add, b.app2(c.nat_mul, bh, one_n), nz),
                                                            b.app2(c.nat_mul, bh, one_n),
                                                            s1,
                                                            s2,
                                                        );
                                                        b.trans(n, b_full, b.app2(c.nat_mul, bh, one_n), bh, t1, s3)
                                                    };
                                                    let hi_op = b.apps(
                                                        b.c0(bw.nat_bit_op),
                                                        &[op, b.app2(c.nat_add, ah, bh), ah, bh],
                                                    );
                                                    let lo_op = b.apps(
                                                        b.c0(bw.nat_bit_op),
                                                        &[op, b.app2(c.nat_add, al, bl), al, bl],
                                                    );
                                                    let lhs = b.apps(
                                                        b.c0(bw.nat_bit_op),
                                                        &[op, b.app2(c.nat_add, a_full, b_full), a_full, b_full],
                                                    );
                                                    let mid_l = b.apps(
                                                        b.c0(bw.nat_bit_op),
                                                        &[op, b.app2(c.nat_add, ah, b_full), ah, b_full],
                                                    );
                                                    let e_l1 = b.cong(
                                                        n,
                                                        n,
                                                        b.lam("t", n, |b| {
                                                            let op1 = b.shift(op, 0, 1);
                                                            let bf1 = b.shift(b_full, 0, 1);
                                                            let t = b.var("t");
                                                            b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op1, b.app2(c.nat_add, t, bf1), t, bf1],
                                                            )
                                                        }),
                                                        a_full,
                                                        ah,
                                                        e_af,
                                                    );
                                                    let e_l2 = b.cong(
                                                        n,
                                                        n,
                                                        b.lam("t", n, |b| {
                                                            let op1 = b.shift(op, 0, 1);
                                                            let ah1 = b.shift(ah, 0, 1);
                                                            let t = b.var("t");
                                                            b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op1, b.app2(c.nat_add, ah1, t), ah1, t],
                                                            )
                                                        }),
                                                        b_full,
                                                        bh,
                                                        e_bf,
                                                    );
                                                    let e_lhs = b.trans(n, lhs, mid_l, hi_op, e_l1, e_l2);
                                                    // lo_op = 0
                                                    let e_lo1 = b.cong(
                                                        n,
                                                        n,
                                                        b.lam("t", n, |b| {
                                                            let op1 = b.shift(op, 0, 1);
                                                            let bl1 = b.shift(bl, 0, 1);
                                                            let t = b.var("t");
                                                            b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op1, b.app2(c.nat_add, t, bl1), t, bl1],
                                                            )
                                                        }),
                                                        al,
                                                        nz,
                                                        al0,
                                                    );
                                                    let e_lo2 = b.cong(
                                                        n,
                                                        n,
                                                        b.lam("t", n, |b| {
                                                            let op1 = b.shift(op, 0, 1);
                                                            let t = b.var("t");
                                                            b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op1, b.app2(c.nat_add, nz, t), nz, t],
                                                            )
                                                        }),
                                                        bl,
                                                        nz,
                                                        bl0,
                                                    );
                                                    let e_lo = b.trans(
                                                        n,
                                                        lo_op,
                                                        b.apps(b.c0(bw.nat_bit_op), &[op, b.app2(c.nat_add, nz, bl), nz, bl]),
                                                        nz,
                                                        e_lo1,
                                                        e_lo2,
                                                    );
                                                    let rhs = b.app2(c.nat_add, b.app2(c.nat_mul, hi_op, one_n), lo_op);
                                                    let e_r1 = b.cong(
                                                        n,
                                                        n,
                                                        b.lam("t", n, |b| {
                                                            b.app2(
                                                                c.nat_add,
                                                                b.app2(c.nat_mul, b.shift(hi_op, 0, 1), one_n),
                                                                b.var("t"),
                                                            )
                                                        }),
                                                        lo_op,
                                                        nz,
                                                        e_lo,
                                                    );
                                                    let e_r2 = b.app1(nat_add_zero_right, b.app2(c.nat_mul, hi_op, one_n));
                                                    let e_r3 = b.app1(nat_mul_one_right, hi_op);
                                                    let e_r12 = b.trans(
                                                        n,
                                                        rhs,
                                                        b.app2(c.nat_add, b.app2(c.nat_mul, hi_op, one_n), nz),
                                                        b.app2(c.nat_mul, hi_op, one_n),
                                                        e_r1,
                                                        e_r2,
                                                    );
                                                    let e_rhs = b.trans(n, rhs, b.app2(c.nat_mul, hi_op, one_n), hi_op, e_r12, e_r3);
                                                    b.trans(n, lhs, hi_op, rhs, e_lhs, b.sym(n, rhs, hi_op, e_rhs))
                                                },
                                            )
                                        },
                                    )
                                })
                            })
                        })
                    });
                    // Step k = S k': 6-step bit_cons rewrite!
                    let s_case = b.lam("k", n, |b| {
                        let k = b.var("k");
                        let ih_ty = b.apps(b.shift(motive, 0, 1), &[k]);
                        b.lam("ih", ih_ty, |b| {
                            b.lam("ah", n, |b| {
                                b.lam("al", n, |b| {
                                    b.lam("bh", n, |b| {
                                        b.lam("bl", n, |b| {
                                            let hal_ty = b.app2(
                                                c.int_le,
                                                b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("al"))),
                                                b.app1(
                                                    c.int_nonneg,
                                                    b.app1(c.nat_double, b.app1(nat_pow2_nat, b.var("k"))),
                                                ),
                                            );
                                            b.lam("hal", hal_ty, |b| {
                                                let hbl_ty = b.app2(
                                                    c.int_le,
                                                    b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("bl"))),
                                                    b.app1(
                                                        c.int_nonneg,
                                                        b.app1(c.nat_double, b.app1(nat_pow2_nat, b.var("k"))),
                                                    ),
                                                );
                                                b.lam("hbl", hbl_ty, |b| {
                                                            let op = b.var("op");
                                                            let h00 = b.var("h00");
                                                            let k = b.var("k");
                                                            let ih = b.var("ih");
                                                            let ah = b.var("ah");
                                                            let al = b.var("al");
                                                            let bh = b.var("bh");
                                                            let bl = b.var("bl");
                                                            let hal = b.var("hal");
                                                            let hbl = b.var("hbl");
                                                            let pk = b.app1(nat_pow2_nat, k);
                                                            let dpk = b.app1(c.nat_double, pk);
                                                            let hal_n = b.app1(bw.nat_half, al);
                                                            let lal = b.app1(bw.nat_lsb, al);
                                                            let hbl_n = b.app1(bw.nat_half, bl);
                                                            let lbl = b.app1(bw.nat_lsb, bl);
                                                            let qa = b.app2(c.nat_add, b.app2(c.nat_mul, ah, pk), hal_n);
                                                            let qb = b.app2(c.nat_add, b.app2(c.nat_mul, bh, pk), hbl_n);
                                                            let a_full = b.app2(c.nat_add, b.app2(c.nat_mul, ah, dpk), al);
                                                            let b_full = b.app2(c.nat_add, b.app2(c.nat_mul, bh, dpk), bl);
                                                            let ca = b.app2(bw.nat_bit_cons, lal, qa);
                                                            let cb = b.app2(bw.nat_bit_cons, lbl, qb);
                                                            // Helper: ah * (2*pk) + al = bit_cons lal (ah*pk + half al)
                                                            let decompose = |hi_v: TermHandle,
                                                                             lo_v: TermHandle,
                                                                             l_v: TermHandle,
                                                                             h_v: TermHandle| {
                                                                let mul_dpk = b.app2(c.nat_mul, hi_v, dpk);
                                                                let d_mul_pk = b.app1(c.nat_double, b.app2(c.nat_mul, hi_v, pk));
                                                                let full = b.app2(c.nat_add, mul_dpk, lo_v);
                                                                let m1 = b.app2(c.nat_add, d_mul_pk, lo_v);
                                                                let recon = b.app2(bw.nat_bit_cons, l_v, h_v);
                                                                let m2 = b.app2(c.nat_add, d_mul_pk, recon);
                                                                let q = b.app2(c.nat_add, b.app2(c.nat_mul, hi_v, pk), h_v);
                                                                let end = b.app2(bw.nat_bit_cons, l_v, q);
                                                                let e1 = b.cong(
                                                                    n,
                                                                    n,
                                                                    b.lam("t", n, |b| {
                                                                        b.app2(c.nat_add, b.var("t"), b.shift(lo_v, 0, 1))
                                                                    }),
                                                                    mul_dpk,
                                                                    d_mul_pk,
                                                                    b.app2(nat_mul_double_right, hi_v, pk),
                                                                );
                                                                let e2 = b.cong(
                                                                    n,
                                                                    n,
                                                                    b.lam("t", n, |b| {
                                                                        b.app2(c.nat_add, b.shift(d_mul_pk, 0, 1), b.var("t"))
                                                                    }),
                                                                    lo_v,
                                                                    recon,
                                                                    b.sym(n, recon, lo_v, b.app1(nat_reconstruct, lo_v)),
                                                                );
                                                                let e3 = b.apps(
                                                                    b.c0(nat_add_double_bit_cons),
                                                                    &[b.app2(c.nat_mul, hi_v, pk), l_v, h_v],
                                                                );
                                                                let e12 = b.trans(n, full, m1, m2, e1, e2);
                                                                b.trans(n, full, m2, end, e12, e3)
                                                            };
                                                            let e_a = decompose(ah, al, lal, hal_n);
                                                            let e_b = decompose(bh, bl, lbl, hbl_n);
                                                            let lhs = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, a_full, b_full), a_full, b_full],
                                                            );
                                                            let s1 = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, ca, b_full), ca, b_full],
                                                            );
                                                            let s2 = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, ca, cb), ca, cb],
                                                            );
                                                            let bit = b.apps(op, &[lal, lbl]);
                                                            let op_q = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, qa, qb), qa, qb],
                                                            );
                                                            let s3 = b.app2(bw.nat_bit_cons, bit, op_q);
                                                            let hi_op = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, ah, bh), ah, bh],
                                                            );
                                                            let lo_half_op = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, hal_n, hbl_n), hal_n, hbl_n],
                                                            );
                                                            let lo_op = b.apps(
                                                                b.c0(bw.nat_bit_op),
                                                                &[op, b.app2(c.nat_add, al, bl), al, bl],
                                                            );
                                                            let q_split = b.app2(
                                                                c.nat_add,
                                                                b.app2(c.nat_mul, hi_op, pk),
                                                                lo_half_op,
                                                            );
                                                            let s4 = b.app2(bw.nat_bit_cons, bit, q_split);
                                                            let d_hi_pk = b.app1(c.nat_double, b.app2(c.nat_mul, hi_op, pk));
                                                            let bit_lo_half = b.app2(bw.nat_bit_cons, bit, lo_half_op);
                                                            let s5 = b.app2(c.nat_add, d_hi_pk, bit_lo_half);
                                                            let hi_dpk = b.app2(c.nat_mul, hi_op, dpk);
                                                            let s6 = b.app2(c.nat_add, hi_dpk, bit_lo_half);
                                                            let rhs = b.app2(c.nat_add, hi_dpk, lo_op);

                                                            let p1 = b.cong(
                                                                n,
                                                                n,
                                                                b.lam("t", n, |b| {
                                                                    let op1 = b.shift(op, 0, 1);
                                                                    let bf1 = b.shift(b_full, 0, 1);
                                                                    let t = b.var("t");
                                                                    b.apps(
                                                                        b.c0(bw.nat_bit_op),
                                                                        &[op1, b.app2(c.nat_add, t, bf1), t, bf1],
                                                                    )
                                                                }),
                                                                a_full,
                                                                ca,
                                                                e_a,
                                                            );
                                                            let p2 = b.cong(
                                                                n,
                                                                n,
                                                                b.lam("t", n, |b| {
                                                                    let op1 = b.shift(op, 0, 1);
                                                                    let ca1 = b.shift(ca, 0, 1);
                                                                    let t = b.var("t");
                                                                    b.apps(
                                                                        b.c0(bw.nat_bit_op),
                                                                        &[op1, b.app2(c.nat_add, ca1, t), ca1, t],
                                                                    )
                                                                }),
                                                                b_full,
                                                                cb,
                                                                e_b,
                                                            );
                                                            let p3 = b.apps(
                                                                b.c0(nat_bit_op_step_cons),
                                                                &[op, h00, lal, lbl, qa, qb],
                                                            );
                                                            let ih_eq = b.apps(
                                                                ih,
                                                                &[
                                                                    ah,
                                                                    hal_n,
                                                                    bh,
                                                                    hbl_n,
                                                                    b.apps(b.c0(nat_half_lt_of_lt_double), &[al, pk, hal]),
                                                                    b.apps(b.c0(nat_half_lt_of_lt_double), &[bl, pk, hbl]),
                                                                ],
                                                            );
                                                            let p4 = b.cong(
                                                                n,
                                                                n,
                                                                b.lam("t", n, |b| {
                                                                    b.app2(bw.nat_bit_cons, b.shift(bit, 0, 1), b.var("t"))
                                                                }),
                                                                op_q,
                                                                q_split,
                                                                ih_eq,
                                                            );
                                                            let p5 = b.sym(
                                                                n,
                                                                s5,
                                                                s4,
                                                                b.apps(
                                                                    b.c0(nat_add_double_bit_cons),
                                                                    &[b.app2(c.nat_mul, hi_op, pk), bit, lo_half_op],
                                                                ),
                                                            );
                                                            let p6 = b.cong(
                                                                n,
                                                                n,
                                                                b.lam("t", n, |b| {
                                                                    b.app2(c.nat_add, b.var("t"), b.shift(bit_lo_half, 0, 1))
                                                                }),
                                                                d_hi_pk,
                                                                hi_dpk,
                                                                b.sym(n, hi_dpk, d_hi_pk, b.app2(nat_mul_double_right, hi_op, pk)),
                                                            );
                                                            let p7 = b.cong(
                                                                n,
                                                                n,
                                                                b.lam("t", n, |b| {
                                                                    b.app2(c.nat_add, b.shift(hi_dpk, 0, 1), b.var("t"))
                                                                }),
                                                                bit_lo_half,
                                                                lo_op,
                                                                b.sym(
                                                                    n,
                                                                    lo_op,
                                                                    bit_lo_half,
                                                                    b.apps(b.c0(nat_bit_op_unfold), &[op, h00, al, bl]),
                                                                ),
                                                            );
                                                            let t1 = b.trans(n, lhs, s1, s2, p1, p2);
                                                            let t2 = b.trans(n, lhs, s2, s3, t1, p3);
                                                            let t3 = b.trans(n, lhs, s3, s4, t2, p4);
                                                            let t4 = b.trans(n, lhs, s4, s5, t3, p5);
                                                            let t5 = b.trans(n, lhs, s5, s6, t4, p6);
                                                            b.trans(n, lhs, s6, rhs, t5, p7)
                                                        },
                                                    )
                                                },
                                            )
                                        })
                                    })
                                })
                            })
                        })
                    });
                    b.lam("k", n, |b| {
                        b.apps(
                            nrec,
                            &[
                                b.shift(motive, 0, 1),
                                b.shift(z_case, 0, 1),
                                b.shift(s_case, 0, 1),
                                b.var("k"),
                            ],
                        )
                    })
                })
            })
        },
    )?;

    // 36. Int-level block-splitting theorems: int_and_split_pow2 & int_or_split_pow2
    let emit_int_split = |arena: &mut TermArena,
                          declarations: &mut Vec<Declaration>,
                          is_and: bool| {
        let int_op = if is_and { bw.int_and } else { bw.int_or };
        let nat_op = if is_and { bw.nat_and } else { bw.nat_or };
        let bool_op = if is_and { bw.bool_and } else { bw.bool_or };
        push_def(
            arena,
            declarations,
            |b| {
                let n = b.c0(c.nat);
                let i = b.c0(c.int);
                let z = b.c0(c.int_zero);
                b.pi("k", n, |b| {
                    b.pi("ah", i, |b| {
                        b.pi("al", i, |b| {
                            b.pi("bh", i, |b| {
                                b.pi("bl", i, |b| {
                                    let k = b.var("k");
                                    let ah = b.var("ah");
                                    let al = b.var("al");
                                    let bh = b.var("bh");
                                    let bl = b.var("bl");
                                    let pk = b.app1(p.nat_pow2, k);
                                    let a_full = b.app2(c.int_add, b.app2(c.int_mul, ah, pk), al);
                                    let b_full = b.app2(c.int_add, b.app2(c.int_mul, bh, pk), bl);
                                    let rhs = b.app2(
                                        c.int_add,
                                        b.app2(c.int_mul, b.app2(int_op, ah, bh), pk),
                                        b.app2(int_op, al, bl),
                                    );
                                    b.arrow(
                                        b.app2(c.int_le, z, ah),
                                        b.arrow(
                                            b.app2(c.int_le, z, al),
                                            b.arrow(
                                                b.app2(c.int_lt, al, pk),
                                                b.arrow(
                                                    b.app2(c.int_le, z, bh),
                                                    b.arrow(
                                                        b.app2(c.int_le, z, bl),
                                                        b.arrow(
                                                            b.app2(c.int_lt, bl, pk),
                                                            b.id(
                                                                i,
                                                                b.app2(int_op, a_full, b_full),
                                                                rhs,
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
            },
            |b| {
                let n = b.c0(c.nat);
                let i = b.c0(c.int);
                let two = b.two();
                let z = b.c0(c.int_zero);
                b.lam("k", n, |b| {
                    b.lam("ah", i, |b| {
                        b.lam("al", i, |b| {
                            b.lam("bh", i, |b| {
                                b.lam("bl", i, |b| {
                                    let hah_ty = b.app2(c.int_le, z, b.var("ah"));
                                    b.lam("hah", hah_ty, |b| {
                                        let hal_ty = b.app2(c.int_le, z, b.var("al"));
                                        b.lam("hal", hal_ty, |b| {
                                            let lt_al_ty = b.app2(c.int_lt, b.var("al"), b.app1(p.nat_pow2, b.var("k")));
                                            b.lam("lt_al", lt_al_ty, |b| {
                                                let hbh_ty = b.app2(c.int_le, z, b.var("bh"));
                                                b.lam("hbh", hbh_ty, |b| {
                                                    let hbl_ty = b.app2(c.int_le, z, b.var("bl"));
                                                    b.lam("hbl", hbl_ty, |b| {
                                                        let lt_bl_ty = b.app2(c.int_lt, b.var("bl"), b.app1(p.nat_pow2, b.var("k")));
                                                        b.lam("lt_bl", lt_bl_ty, |b| {
                                                            let k = b.var("k");
                                                            let ah = b.var("ah");
                                                            let al = b.var("al");
                                                            let bh = b.var("bh");
                                                            let bl = b.var("bl");
                                                            let hah = b.var("hah");
                                                            let hal = b.var("hal");
                                                            let lt_al = b.var("lt_al");
                                                            let hbh = b.var("hbh");
                                                            let hbl = b.var("hbl");
                                                            let lt_bl = b.var("lt_bl");
                                                            let unpack = |x: TermHandle, h: TermHandle| {
                                                                let kx = b.fst(h);
                                                                let nx = b.app1(c.int_nonneg, kx);
                                                                let ex = b.trans(
                                                                    i,
                                                                    nx,
                                                                    b.app2(c.int_add, z, nx),
                                                                    x,
                                                                    b.sym(
                                                                        i,
                                                                        b.app2(c.int_add, z, nx),
                                                                        nx,
                                                                        b.app1(o.int_add_zero_left, nx),
                                                                    ),
                                                                    b.snd(h),
                                                                );
                                                                (kx, nx, ex)
                                                            };
                                                            let (kah, n_ah, eah) = unpack(ah, hah);
                                                            let (kal, n_al, eal) = unpack(al, hal);
                                                            let (kbh, n_bh, ebh) = unpack(bh, hbh);
                                                            let (kbl, n_bl, ebl) = unpack(bl, hbl);
                                                            let pk = b.app1(p.nat_pow2, k);
                                                            let pk_n = b.app1(nat_pow2_nat, k);
                                                            let npk = b.app1(c.int_nonneg, pk_n);
                                                            let epk = b.app1(nonneg_nat_pow2_nat, k);

                                                            let lta_npk = b.apps(
                                                                b.c0(o.int_lt_subst_right),
                                                                &[
                                                                    n_al,
                                                                    pk,
                                                                    npk,
                                                                    b.sym(i, npk, pk, epk),
                                                                    b.apps(
                                                                        b.c0(o.int_lt_subst_left),
                                                                        &[al, n_al, pk, b.sym(i, n_al, al, eal), lt_al],
                                                                    ),
                                                                ],
                                                            );
                                                            let ltb_npk = b.apps(
                                                                b.c0(o.int_lt_subst_right),
                                                                &[
                                                                    n_bl,
                                                                    pk,
                                                                    npk,
                                                                    b.sym(i, npk, pk, epk),
                                                                    b.apps(
                                                                        b.c0(o.int_lt_subst_left),
                                                                        &[bl, n_bl, pk, b.sym(i, n_bl, bl, ebl), lt_bl],
                                                                    ),
                                                                ],
                                                            );
                                                            let lea = b.apps(b.c0(o.int_lt_to_add_one_le), &[n_al, npk, lta_npk]);
                                                            let leb = b.apps(b.c0(o.int_lt_to_add_one_le), &[n_bl, npk, ltb_npk]);
                                                            let nat_eq = b.apps(
                                                                b.c0(nat_bit_op_split_pow2),
                                                                &[
                                                                    b.c0(bool_op),
                                                                    b.refl(two, b.two_zero()),
                                                                    k,
                                                                    kah,
                                                                    kal,
                                                                    kbh,
                                                                    kbl,
                                                                    lea,
                                                                    leb,
                                                                ],
                                                            );
                                                            let a_nat = b.app2(c.nat_add, b.app2(c.nat_mul, kah, pk_n), kal);
                                                            let b_nat = b.app2(c.nat_add, b.app2(c.nat_mul, kbh, pk_n), kbl);
                                                            let hi_nat = b.app2(nat_op, kah, kbh);
                                                            let lo_nat = b.app2(nat_op, kal, kbl);
                                                            let rhs_nat = b.app2(c.nat_add, b.app2(c.nat_mul, hi_nat, pk_n), lo_nat);

                                                            // Bridge int_add (int_mul (NonNeg x) npk) (NonNeg y) = NonNeg (nat_add (nat_mul x pk_n) y)
                                                            let bridge = |x: TermHandle, y: TermHandle| {
                                                                let nx = b.app1(c.int_nonneg, x);
                                                                let ny = b.app1(c.int_nonneg, y);
                                                                let m_int = b.app2(c.int_mul, nx, npk);
                                                                let m_nat = b.app1(c.int_nonneg, b.app2(c.nat_mul, x, pk_n));
                                                                let e1 = b.cong(
                                                                    i,
                                                                    i,
                                                                    b.lam("t", i, |b| b.app2(c.int_add, b.var("t"), b.shift(ny, 0, 1))),
                                                                    m_int,
                                                                    m_nat,
                                                                    b.app2(m.int_mul_nonneg_nat, x, pk_n),
                                                                );
                                                                let e2 = b.app2(o.int_add_nonneg_add, b.app2(c.nat_mul, x, pk_n), y);
                                                                b.trans(
                                                                    i,
                                                                    b.app2(c.int_add, m_int, ny),
                                                                    b.app2(c.int_add, m_nat, ny),
                                                                    b.app1(c.int_nonneg, b.app2(c.nat_add, b.app2(c.nat_mul, x, pk_n), y)),
                                                                    e1,
                                                                    e2,
                                                                )
                                                            };
                                                            let br_a = bridge(kah, kal);
                                                            let br_b = bridge(kbh, kbl);
                                                            let br_r = bridge(hi_nat, lo_nat);
                                                            let a_i_npk = b.app2(c.int_add, b.app2(c.int_mul, n_ah, npk), n_al);
                                                            let b_i_npk = b.app2(c.int_add, b.app2(c.int_mul, n_bh, npk), n_bl);
                                                            let r_i_npk = b.app2(
                                                                c.int_add,
                                                                b.app2(c.int_mul, b.app1(c.int_nonneg, hi_nat), npk),
                                                                b.app1(c.int_nonneg, lo_nat),
                                                            );
                                                            let c1 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| b.app2(int_op, b.var("t"), b.shift(b_i_npk, 0, 1))),
                                                                a_i_npk,
                                                                b.app1(c.int_nonneg, a_nat),
                                                                br_a,
                                                            );
                                                            let c2 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        int_op,
                                                                        b.shift(b.app1(c.int_nonneg, a_nat), 0, 1),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                b_i_npk,
                                                                b.app1(c.int_nonneg, b_nat),
                                                                br_b,
                                                            );
                                                            let c3 = b.cong(
                                                                n,
                                                                i,
                                                                b.c0(c.int_nonneg),
                                                                b.app2(nat_op, a_nat, b_nat),
                                                                rhs_nat,
                                                                nat_eq,
                                                            );
                                                            let c4 = b.sym(i, r_i_npk, b.app1(c.int_nonneg, rhs_nat), br_r);
                                                            let p12 = b.trans(
                                                                i,
                                                                b.app2(int_op, a_i_npk, b_i_npk),
                                                                b.app2(int_op, b.app1(c.int_nonneg, a_nat), b_i_npk),
                                                                b.app2(
                                                                    int_op,
                                                                    b.app1(c.int_nonneg, a_nat),
                                                                    b.app1(c.int_nonneg, b_nat),
                                                                ),
                                                                c1,
                                                                c2,
                                                            );
                                                            let p123 = b.trans(
                                                                i,
                                                                b.app2(int_op, a_i_npk, b_i_npk),
                                                                b.app2(
                                                                    int_op,
                                                                    b.app1(c.int_nonneg, a_nat),
                                                                    b.app1(c.int_nonneg, b_nat),
                                                                ),
                                                                b.app1(c.int_nonneg, rhs_nat),
                                                                p12,
                                                                c3,
                                                            );
                                                            let base_npk = b.trans(
                                                                i,
                                                                b.app2(int_op, a_i_npk, b_i_npk),
                                                                b.app1(c.int_nonneg, rhs_nat),
                                                                r_i_npk,
                                                                p123,
                                                                c4,
                                                            );
                                                            // Transport npk -> pk, n_ah -> ah, n_al -> al, n_bh -> bh, n_bl -> bl
                                                            let mk_goal = |b: &Builder<'_>,
                                                                           p_t: TermHandle,
                                                                           ah_t: TermHandle,
                                                                           al_t: TermHandle,
                                                                           bh_t: TermHandle,
                                                                           bl_t: TermHandle| {
                                                                let af = b.app2(c.int_add, b.app2(c.int_mul, ah_t, p_t), al_t);
                                                                let bf = b.app2(c.int_add, b.app2(c.int_mul, bh_t, p_t), bl_t);
                                                                let rh = b.app2(
                                                                    c.int_add,
                                                                    b.app2(c.int_mul, b.app2(int_op, ah_t, bh_t), p_t),
                                                                    b.app2(int_op, al_t, bl_t),
                                                                );
                                                                b.id(i, b.app2(int_op, af, bf), rh)
                                                            };
                                                            let s0 = b.transport(
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    mk_goal(
                                                                        b,
                                                                        b.var("t"),
                                                                        b.shift(n_ah, 0, 1),
                                                                        b.shift(n_al, 0, 1),
                                                                        b.shift(n_bh, 0, 1),
                                                                        b.shift(n_bl, 0, 1),
                                                                    )
                                                                }),
                                                                npk,
                                                                pk,
                                                                epk,
                                                                base_npk,
                                                            );
                                                            let s1 = b.transport(
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    mk_goal(
                                                                        b,
                                                                        b.shift(pk, 0, 1),
                                                                        b.var("t"),
                                                                        b.shift(n_al, 0, 1),
                                                                        b.shift(n_bh, 0, 1),
                                                                        b.shift(n_bl, 0, 1),
                                                                    )
                                                                }),
                                                                n_ah,
                                                                ah,
                                                                eah,
                                                                s0,
                                                            );
                                                            let s2 = b.transport(
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    mk_goal(
                                                                        b,
                                                                        b.shift(pk, 0, 1),
                                                                        b.shift(ah, 0, 1),
                                                                        b.var("t"),
                                                                        b.shift(n_bh, 0, 1),
                                                                        b.shift(n_bl, 0, 1),
                                                                    )
                                                                }),
                                                                n_al,
                                                                al,
                                                                eal,
                                                                s1,
                                                            );
                                                            let s3 = b.transport(
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    mk_goal(
                                                                        b,
                                                                        b.shift(pk, 0, 1),
                                                                        b.shift(ah, 0, 1),
                                                                        b.shift(al, 0, 1),
                                                                        b.var("t"),
                                                                        b.shift(n_bl, 0, 1),
                                                                    )
                                                                }),
                                                                n_bh,
                                                                bh,
                                                                ebh,
                                                                s2,
                                                            );
                                                            b.transport(
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    mk_goal(
                                                                        b,
                                                                        b.shift(pk, 0, 1),
                                                                        b.shift(ah, 0, 1),
                                                                        b.shift(al, 0, 1),
                                                                        b.shift(bh, 0, 1),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                n_bl,
                                                                bl,
                                                                ebl,
                                                                s3,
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
            },
        )
    };

    let int_and_split_pow2 = emit_int_split(arena, declarations, true)?;
    let int_or_split_pow2 = emit_int_split(arena, declarations, false)?;

    // int_sub_add_one : (x p : Int) -> Id Int (int_sub (int_add x int_one) p) (int_add (int_sub x p) int_one)
    let int_sub_add_one = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("p", i, |b| {
                    let x = b.var("x");
                    let p = b.var("p");
                    let one = b.c0(c.int_one);
                    b.id(
                        i,
                        b.app2(c.int_sub, b.app2(c.int_add, x, one), p),
                        b.app2(c.int_add, b.app2(c.int_sub, x, p), one),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("p", i, |b| {
                    let x = b.var("x");
                    let p = b.var("p");
                    let one = b.c0(c.int_one);
                    let neg_p = b.app1(c.int_neg, p);
                    let s0 = b.app2(c.int_sub, b.app2(c.int_add, x, one), p);
                    let one_negp = b.app2(c.int_add, one, neg_p);
                    let negp_one = b.app2(c.int_add, neg_p, one);
                    let s1 = b.app2(c.int_add, x, one_negp);
                    let s2 = b.app2(c.int_add, x, negp_one);
                    let s3 = b.app2(c.int_add, b.app2(c.int_sub, x, p), one);
                    let e01 = b.apps(b.c0(o.int_add_assoc), &[x, one, neg_p]);
                    let e12 = b.cong(
                        i,
                        i,
                        b.lam("t", i, |b| b.app2(c.int_add, b.shift(x, 0, 1), b.var("t"))),
                        one_negp,
                        negp_one,
                        b.app2(o.int_add_comm, one, neg_p),
                    );
                    let e23 = b.sym(i, s3, s2, b.apps(b.c0(o.int_add_assoc), &[x, neg_p, one]));
                    let t1 = b.trans(i, s0, s1, s2, e01, e12);
                    b.trans(i, s0, s2, s3, t1, e23)
                })
            })
        },
    )?;

    // nat_and_not_fuel_le_left : Π(f a y : Nat). NonNeg (nat_bit_op bool_and_not f a y) <= NonNeg a
    let nat_and_not_fuel_le_left = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("f", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let a = b.var("a");
                        let y = b.var("y");
                        b.app2(
                            c.int_le,
                            b.app1(
                                c.int_nonneg,
                                b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and_not), f, a, y]),
                            ),
                            b.app1(c.int_nonneg, a),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("f", n, |b| {
                b.pi("a", n, |b| {
                    b.pi("y", n, |b| {
                        let f = b.var("f");
                        let a = b.var("a");
                        let y = b.var("y");
                        b.app2(
                            c.int_le,
                            b.app1(
                                c.int_nonneg,
                                b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and_not), f, a, y]),
                            ),
                            b.app1(c.int_nonneg, a),
                        )
                    })
                })
            });
            let z = b.lam("a", n, |b| {
                b.lam("_y", n, |b| {
                    let a = b.var("a");
                    let na = b.app1(c.int_nonneg, a);
                    b.ascribe(
                        b.app2(c.int_le, b.c0(c.int_zero), na),
                        b.pair(a, b.app1(o.int_add_zero_left, na)),
                    )
                })
            });
            let s = b.lam("f", n, |b| {
                let f = b.var("f");
                let ih_ty = b.apps(motive, &[f]);
                b.lam("ih", ih_ty, |b| {
                    b.lam("a", n, |b| {
                        b.lam("y", n, |b| {
                            let f = b.var("f");
                            let ih = b.var("ih");
                            let a = b.var("a");
                            let y = b.var("y");
                            let la = b.app1(bw.nat_lsb, a);
                            let ly = b.app1(bw.nat_lsb, y);
                            let ha = b.app1(bw.nat_half, a);
                            let hy = b.app1(bw.nat_half, y);
                            let hi =
                                b.apps(b.c0(bw.nat_bit_op), &[b.c0(bw.bool_and_not), f, ha, hy]);
                            let h_hi = b.apps(ih, &[ha, hy]); // NonNeg hi <= NonNeg ha
                            let h_dbl = b.apps(b.c0(nat_le_double), &[hi, ha, h_hi]);
                            // bool_and_not tx ty: ty = 0 => tx, ty = 1 => 0
                            let cm_y = b.lam("ty", two, |b| {
                                let ty = b.var("ty");
                                let la1 = b.shift(la, 0, 1);
                                let hi1 = b.shift(hi, 0, 1);
                                let ha1 = b.shift(ha, 0, 1);
                                b.app2(
                                    c.int_le,
                                    b.app1(
                                        c.int_nonneg,
                                        b.app2(
                                            bw.nat_bit_cons,
                                            b.app2(bw.bool_and_not, la1, ty),
                                            hi1,
                                        ),
                                    ),
                                    b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, la1, ha1)),
                                )
                            });
                            let b0 = {
                                let cm_a = b.lam("tx", two, |b| {
                                    let tx = b.var("tx");
                                    let hi1 = b.shift(hi, 0, 1);
                                    let ha1 = b.shift(ha, 0, 1);
                                    b.app2(
                                        c.int_le,
                                        b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, tx, hi1)),
                                        b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, tx, ha1)),
                                    )
                                });
                                let a1_le = b.apps(
                                    b.c0(nat_le_succ_mono),
                                    &[b.app1(c.nat_double, hi), b.app1(c.nat_double, ha), h_dbl],
                                );
                                b.case_two(cm_a, h_dbl, a1_le, la)
                            };
                            let b1 = {
                                let cm_a = b.lam("tx", two, |b| {
                                    let tx = b.var("tx");
                                    let hi1 = b.shift(hi, 0, 1);
                                    let ha1 = b.shift(ha, 0, 1);
                                    b.app2(
                                        c.int_le,
                                        b.app1(c.int_nonneg, b.app1(c.nat_double, hi1)),
                                        b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, tx, ha1)),
                                    )
                                });
                                let a1_le = b.apps(
                                    b.c0(o.int_le_trans),
                                    &[
                                        b.app1(c.int_nonneg, b.app1(c.nat_double, hi)),
                                        b.app1(c.int_nonneg, b.app1(c.nat_double, ha)),
                                        b.app1(
                                            c.int_nonneg,
                                            b.app1(c.nat_succ, b.app1(c.nat_double, ha)),
                                        ),
                                        h_dbl,
                                        b.app1(nat_le_succ_self, b.app1(c.nat_double, ha)),
                                    ],
                                );
                                b.case_two(cm_a, h_dbl, a1_le, la)
                            };
                            let raw = b.case_two(cm_y, b0, b1, ly);
                            let eq_a = b.cong(
                                n,
                                i,
                                b.c0(c.int_nonneg),
                                b.app2(bw.nat_bit_cons, la, ha),
                                a,
                                b.app1(nat_reconstruct, a),
                            );
                            b.apps(
                                b.c0(o.int_le_subst_right),
                                &[
                                    b.app1(
                                        c.int_nonneg,
                                        b.app2(
                                            bw.nat_bit_cons,
                                            b.app2(bw.bool_and_not, la, ly),
                                            hi,
                                        ),
                                    ),
                                    b.app1(c.int_nonneg, b.app2(bw.nat_bit_cons, la, ha)),
                                    b.app1(c.int_nonneg, a),
                                    eq_a,
                                    raw,
                                ],
                            )
                        })
                    })
                })
            });
            b.lam("f", n, |b| {
                let f = b.var("f");
                b.apps(nrec, &[motive, z, s, f])
            })
        },
    )?;

    // int_negsucc_le_of_nat_le : Π(m k : Nat). NonNeg m <= NonNeg k -> NegSucc k <= NegSucc m
    let int_negsucc_le_of_nat_le = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("m", n, |b| {
                b.pi("k", n, |b| {
                    let m = b.var("m");
                    let k = b.var("k");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, m), b.app1(c.int_nonneg, k)),
                        b.app2(c.int_le, b.app1(c.int_negsucc, k), b.app1(c.int_negsucc, m)),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let z = b.c0(c.int_zero);
            b.lam("m", n, |b| {
                b.lam("k", n, |b| {
                    let h_ty = b.app2(
                        c.int_le,
                        b.app1(c.int_nonneg, b.var("m")),
                        b.app1(c.int_nonneg, b.var("k")),
                    );
                    b.lam("h", h_ty, |b| {
                        let m = b.var("m");
                        let k = b.var("k");
                        let h = b.var("h");
                        let sm = b.app1(c.nat_succ, m);
                        let sk = b.app1(c.nat_succ, k);
                        let h_succ = b.apps(b.c0(nat_le_succ_mono), &[m, k, h]);
                        let nsm = b.app1(c.int_nonneg, sm);
                        let nsk = b.app1(c.int_nonneg, sk);
                        let sub_le = b.apps(
                            b.c0(o.int_sub_monotone_antitone),
                            &[z, z, nsk, nsm, b.app1(o.int_le_refl, z), h_succ],
                        );
                        let neg_k = b.app1(c.int_negsucc, k);
                        let neg_m = b.app1(c.int_negsucc, m);
                        let sub_zk = b.app2(c.int_sub, z, nsk);
                        let sub_zm = b.app2(c.int_sub, z, nsm);
                        // int_sub z (NonNeg (S x)) = int_add z (NegSucc x)
                        let s1 = b.apps(
                            b.c0(o.int_le_subst_left),
                            &[
                                sub_zk,
                                neg_k,
                                sub_zm,
                                b.app1(o.int_add_zero_left, neg_k),
                                sub_le,
                            ],
                        );
                        b.apps(
                            b.c0(o.int_le_subst_right),
                            &[neg_k, sub_zm, neg_m, b.app1(o.int_add_zero_left, neg_m), s1],
                        )
                    })
                })
            })
        },
    )?;

    // int_and_nonneg_any_left : Π(a y : Int). 0 <= y -> 0 <= int_and a y
    let int_and_nonneg_any_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, z, y),
                        b.app2(c.int_le, z, b.app2(bw.int_and, a, y)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let z = b.c0(c.int_zero);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let hy_ty = b.app2(c.int_le, z, b.var("y"));
                    b.lam("hy", hy_ty, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let hy = b.var("hy");
                        let ky = b.fst(hy);
                        let nky = b.app1(c.int_nonneg, ky);
                        let ey = b.trans(
                            i,
                            nky,
                            b.app2(c.int_add, z, nky),
                            y,
                            b.sym(
                                i,
                                b.app2(c.int_add, z, nky),
                                nky,
                                b.app1(o.int_add_zero_left, nky),
                            ),
                            b.snd(hy),
                        );
                        let motive = b.lam("t", i, |b| {
                            b.app2(
                                c.int_le,
                                z,
                                b.app2(bw.int_and, b.var("t"), b.shift(nky, 0, 1)),
                            )
                        });
                        let b_nn = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let ky1 = b.shift(ky, 0, 1);
                            let res = b.app2(bw.nat_and, na, ky1);
                            let nres = b.app1(c.int_nonneg, res);
                            b.ascribe(
                                b.app2(c.int_le, z, nres),
                                b.pair(res, b.app1(o.int_add_zero_left, nres)),
                            )
                        });
                        let b_ns = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let ky1 = b.shift(ky, 0, 1);
                            let res = b.app2(bw.nat_and_not, ky1, na);
                            let nres = b.app1(c.int_nonneg, res);
                            b.ascribe(
                                b.app2(c.int_le, z, nres),
                                b.pair(res, b.app1(o.int_add_zero_left, nres)),
                            )
                        });
                        let at_nky = b.apps(irec, &[motive, b_nn, b_ns, a]);
                        b.transport(
                            i,
                            b.lam("t", i, |b| {
                                b.app2(
                                    c.int_le,
                                    z,
                                    b.app2(bw.int_and, b.shift(a, 0, 1), b.var("t")),
                                )
                            }),
                            nky,
                            y,
                            ey,
                            at_nky,
                        )
                    })
                })
            })
        },
    )?;

    // int_and_le_right_any_left : Π(a y : Int). 0 <= y -> int_and a y <= y
    let int_and_le_right_any_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, z, y),
                        b.app2(c.int_le, b.app2(bw.int_and, a, y), y),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let z = b.c0(c.int_zero);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let hy_ty = b.app2(c.int_le, z, b.var("y"));
                    b.lam("hy", hy_ty, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let hy = b.var("hy");
                        let ky = b.fst(hy);
                        let nky = b.app1(c.int_nonneg, ky);
                        let ey = b.trans(
                            i,
                            nky,
                            b.app2(c.int_add, z, nky),
                            y,
                            b.sym(
                                i,
                                b.app2(c.int_add, z, nky),
                                nky,
                                b.app1(o.int_add_zero_left, nky),
                            ),
                            b.snd(hy),
                        );
                        let motive = b.lam("t", i, |b| {
                            let nky1 = b.shift(nky, 0, 1);
                            b.app2(c.int_le, b.app2(bw.int_and, b.var("t"), nky1), nky1)
                        });
                        let b_nn = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let ky1 = b.shift(ky, 0, 1);
                            b.apps(
                                b.c0(nat_and_fuel_le_right),
                                &[b.app2(c.nat_add, na, ky1), na, ky1],
                            )
                        });
                        let b_ns = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let ky1 = b.shift(ky, 0, 1);
                            b.apps(
                                b.c0(nat_and_not_fuel_le_left),
                                &[b.app2(c.nat_add, ky1, na), ky1, na],
                            )
                        });
                        let at_nky = b.apps(irec, &[motive, b_nn, b_ns, a]);
                        b.transport(
                            i,
                            b.lam("t", i, |b| {
                                let t = b.var("t");
                                b.app2(c.int_le, b.app2(bw.int_and, b.shift(a, 0, 1), t), t)
                            }),
                            nky,
                            y,
                            ey,
                            at_nky,
                        )
                    })
                })
            })
        },
    )?;

    // int_or_ge_left_any_left : Π(a y : Int). 0 <= y -> a <= int_or a y
    let int_or_ge_left_any_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_le, z, y),
                        b.app2(c.int_le, a, b.app2(bw.int_or, a, y)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let z = b.c0(c.int_zero);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let hy_ty = b.app2(c.int_le, z, b.var("y"));
                    b.lam("hy", hy_ty, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let hy = b.var("hy");
                        let ky = b.fst(hy);
                        let nky = b.app1(c.int_nonneg, ky);
                        let ey = b.trans(
                            i,
                            nky,
                            b.app2(c.int_add, z, nky),
                            y,
                            b.sym(
                                i,
                                b.app2(c.int_add, z, nky),
                                nky,
                                b.app1(o.int_add_zero_left, nky),
                            ),
                            b.snd(hy),
                        );
                        let motive = b.lam("t", i, |b| {
                            let t = b.var("t");
                            b.app2(c.int_le, t, b.app2(bw.int_or, t, b.shift(nky, 0, 1)))
                        });
                        let b_nn = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let nna = b.app1(c.int_nonneg, na);
                            let nky1 = b.shift(nky, 0, 1);
                            let ky1 = b.shift(ky, 0, 1);
                            let h_na = b.ascribe(
                                b.app2(c.int_le, z, nna),
                                b.pair(na, b.app1(o.int_add_zero_left, nna)),
                            );
                            let h_ky = b.ascribe(
                                b.app2(c.int_le, z, nky1),
                                b.pair(ky1, b.app1(o.int_add_zero_left, nky1)),
                            );
                            b.apps(b.c0(int_or_ge_left), &[nna, nky1, h_na, h_ky])
                        });
                        let b_ns = b.lam("na", n, |b| {
                            let na = b.var("na");
                            let ky1 = b.shift(ky, 0, 1);
                            let res = b.app2(bw.nat_and_not, na, ky1);
                            let le_na = b.apps(
                                b.c0(nat_and_not_fuel_le_left),
                                &[b.app2(c.nat_add, na, ky1), na, ky1],
                            );
                            b.apps(b.c0(int_negsucc_le_of_nat_le), &[res, na, le_na])
                        });
                        let at_nky = b.apps(irec, &[motive, b_nn, b_ns, a]);
                        b.transport(
                            i,
                            b.lam("t", i, |b| {
                                let a1 = b.shift(a, 0, 1);
                                b.app2(c.int_le, a1, b.app2(bw.int_or, a1, b.var("t")))
                            }),
                            nky,
                            y,
                            ey,
                            at_nky,
                        )
                    })
                })
            })
        },
    )?;

    // int_or_neg_le_neg_one : Π(a y : Int). a < 0 -> 0 <= y -> int_or a y <= int_neg int_one
    let int_or_neg_le_neg_one = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            let neg1 = b.app1(c.int_neg, b.c0(c.int_one));
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.arrow(
                        b.app2(c.int_lt, a, z),
                        b.arrow(
                            b.app2(c.int_le, z, y),
                            b.app2(c.int_le, b.app2(bw.int_or, a, y), neg1),
                        ),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let z = b.c0(c.int_zero);
            let nz = b.c0(c.nat_zero);
            let neg1 = b.app1(c.int_neg, b.c0(c.int_one));
            let irec = b.c_level(c.int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let ha_ty = b.app2(c.int_lt, b.var("a"), z);
                    b.lam("ha", ha_ty, |b| {
                        let hy_ty = b.app2(c.int_le, z, b.var("y"));
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
                            let ky = b.fst(hy);
                            let nky = b.app1(c.int_nonneg, ky);
                            let ey = b.trans(
                                i,
                                nky,
                                b.app2(c.int_add, z, nky),
                                y,
                                b.sym(
                                    i,
                                    b.app2(c.int_add, z, nky),
                                    nky,
                                    b.app1(o.int_add_zero_left, nky),
                                ),
                                b.snd(hy),
                            );
                            let motive = b.lam("t", i, |b| {
                                let t = b.var("t");
                                b.arrow(
                                    b.app2(c.int_lt, t, z),
                                    b.app2(
                                        c.int_le,
                                        b.app2(bw.int_or, t, b.shift(nky, 0, 1)),
                                        neg1,
                                    ),
                                )
                            });
                            let b_nn = b.lam("na", n, |b| {
                                let na = b.var("na");
                                let nna = b.app1(c.int_nonneg, na);
                                let lt_ty = b.app2(c.int_lt, nna, z);
                                b.lam("hlt", lt_ty, |b| {
                                    let na1 = b.var("na");
                                    let nna1 = b.app1(c.int_nonneg, na1);
                                    let hlt = b.var("hlt");
                                    let z_le_na = b.ascribe(
                                        b.app2(c.int_le, z, nna1),
                                        b.pair(na1, b.app1(o.int_add_zero_left, nna1)),
                                    );
                                    let z_lt_z = b
                                        .apps(b.c0(o.int_le_lt_trans), &[z, nna1, z, z_le_na, hlt]);
                                    let absurd = b.apps(b.c0(o.int_lt_irrefl), &[z, z_lt_z]);
                                    let nky2 = b.shift(nky, 0, 2);
                                    let goal_ty =
                                        b.app2(c.int_le, b.app2(bw.int_or, nna1, nky2), neg1);
                                    b.empty_elim(goal_ty, absurd)
                                })
                            });
                            let b_ns = b.lam("na", n, |b| {
                                let na = b.var("na");
                                let lt_ty = b.app2(c.int_lt, b.app1(c.int_negsucc, na), z);
                                b.lam("_hlt", lt_ty, |b| {
                                    let na1 = b.var("na");
                                    let ky2 = b.shift(ky, 0, 2);
                                    let res = b.app2(bw.nat_and_not, na1, ky2);
                                    let nres = b.app1(c.int_nonneg, res);
                                    let z_le_res = b.ascribe(
                                        b.app2(c.int_le, z, nres),
                                        b.pair(res, b.app1(o.int_add_zero_left, nres)),
                                    );
                                    b.apps(b.c0(int_negsucc_le_of_nat_le), &[nz, res, z_le_res])
                                })
                            });
                            let at_nky = b.apps(b.apps(irec, &[motive, b_nn, b_ns, a]), &[ha]);
                            b.transport(
                                i,
                                b.lam("t", i, |b| {
                                    b.app2(
                                        c.int_le,
                                        b.app2(bw.int_or, b.shift(a, 0, 1), b.var("t")),
                                        neg1,
                                    )
                                }),
                                nky,
                                y,
                                ey,
                                at_nky,
                            )
                        })
                    })
                })
            })
        },
    )?;

    // int_or_lt_pow2_any_left :
    //     Π(k : Nat) (a y : Int). a < nat_pow2 k -> 0 <= y -> y < nat_pow2 k -> int_or a y < nat_pow2 k
    let int_or_lt_pow2_any_left = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            b.pi("k", n, |b| {
                b.pi("a", i, |b| {
                    b.pi("y", i, |b| {
                        let k = b.var("k");
                        let a = b.var("a");
                        let y = b.var("y");
                        let pk = b.app1(p.nat_pow2, k);
                        b.arrow(
                            b.app2(c.int_lt, a, pk),
                            b.arrow(
                                b.app2(c.int_le, z, y),
                                b.arrow(
                                    b.app2(c.int_lt, y, pk),
                                    b.app2(c.int_lt, b.app2(bw.int_or, a, y), pk),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            let one = b.c0(c.int_one);
            let neg1 = b.app1(c.int_neg, one);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("k", n, |b| {
                b.lam("a", i, |b| {
                    b.lam("y", i, |b| {
                        let pk = b.app1(p.nat_pow2, b.var("k"));
                        let lta_ty = b.app2(c.int_lt, b.var("a"), pk);
                        b.lam("lta", lta_ty, |b| {
                            let hy_ty = b.app2(c.int_le, z, b.var("y"));
                            b.lam("hy", hy_ty, |b| {
                                let pk2 = b.app1(p.nat_pow2, b.var("k"));
                                let lty_ty = b.app2(c.int_lt, b.var("y"), pk2);
                                b.lam("lty", lty_ty, |b| {
                                    let k = b.var("k");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let lta = b.var("lta");
                                    let hy = b.var("hy");
                                    let lty = b.var("lty");
                                    let pk = b.app1(p.nat_pow2, k);
                                    let motive = b.lam("t", i, |b| {
                                        let t = b.var("t");
                                        let pk1 = b.shift(pk, 0, 1);
                                        let y1 = b.shift(y, 0, 1);
                                        b.arrow(
                                            b.app2(c.int_lt, t, pk1),
                                            b.app2(c.int_lt, b.app2(bw.int_or, t, y1), pk1),
                                        )
                                    });
                                    let b_nn = b.lam("na", n, |b| {
                                        let na = b.var("na");
                                        let nna = b.app1(c.int_nonneg, na);
                                        let pk1 = b.shift(pk, 0, 1);
                                        let h_ty = b.app2(c.int_lt, nna, pk1);
                                        b.lam("hlta", h_ty, |b| {
                                            let na1 = b.var("na");
                                            let nna1 = b.app1(c.int_nonneg, na1);
                                            let hlta = b.var("hlta");
                                            let k2 = b.shift(k, 0, 2);
                                            let y2 = b.shift(y, 0, 2);
                                            let hy2 = b.shift(hy, 0, 2);
                                            let lty2 = b.shift(lty, 0, 2);
                                            let z_le_na = b.ascribe(
                                                b.app2(c.int_le, z, nna1),
                                                b.pair(na1, b.app1(o.int_add_zero_left, nna1)),
                                            );
                                            b.apps(
                                                b.c0(int_or_lt_pow2),
                                                &[k2, nna1, y2, z_le_na, hlta, hy2, lty2],
                                            )
                                        })
                                    });
                                    let b_ns = b.lam("na", n, |b| {
                                        let na = b.var("na");
                                        let nsa = b.app1(c.int_negsucc, na);
                                        let pk1 = b.shift(pk, 0, 1);
                                        let h_ty = b.app2(c.int_lt, nsa, pk1);
                                        b.lam("_hlta", h_ty, |b| {
                                            let na1 = b.var("na");
                                            let nsa1 = b.app1(c.int_negsucc, na1);
                                            let k2 = b.shift(k, 0, 2);
                                            let y2 = b.shift(y, 0, 2);
                                            let hy2 = b.shift(hy, 0, 2);
                                            let pk2 = b.shift(pk, 0, 2);
                                            // NegSucc na1 < 0: 0 < NonNeg (S na1), negate order => NegSucc na1 < 0
                                            let sna = b.app1(c.nat_succ, na1);
                                            let nna1 = b.app1(c.int_nonneg, na1);
                                            let nsna = b.app1(c.int_nonneg, sna);
                                            let z_lt_sna = b.ascribe(
                                                b.app2(c.int_lt, z, nsna),
                                                b.pair(na1, b.app2(o.int_add_comm, one, nna1)),
                                            );
                                            let raw_lt = b.apps(
                                                b.c0(o.int_negate_order),
                                                &[z, nsna, z_lt_sna],
                                            );
                                            let nsa_lt_z = b.apps(
                                                b.c0(o.int_lt_subst_right),
                                                &[
                                                    nsa1,
                                                    b.app1(c.int_neg, z),
                                                    z,
                                                    b.c0(o.int_negate_zero),
                                                    raw_lt,
                                                ],
                                            );
                                            let or_le_neg1 = b.apps(
                                                b.c0(int_or_neg_le_neg_one),
                                                &[nsa1, y2, nsa_lt_z, hy2],
                                            );
                                            // -1 < 0: 0 < 1, negate order => -1 < 0
                                            let nz = b.c0(c.nat_zero);
                                            let z_lt_one = b.ascribe(
                                                b.app2(c.int_lt, z, one),
                                                b.pair(nz, b.refl(i, one)),
                                            );
                                            let raw_neg1 = b.apps(
                                                b.c0(o.int_negate_order),
                                                &[z, one, z_lt_one],
                                            );
                                            let neg1_lt_z = b.apps(
                                                b.c0(o.int_lt_subst_right),
                                                &[
                                                    neg1,
                                                    b.app1(c.int_neg, z),
                                                    z,
                                                    b.c0(o.int_negate_zero),
                                                    raw_neg1,
                                                ],
                                            );
                                            let or_t = b.app2(bw.int_or, nsa1, y2);
                                            let or_lt_z = b.apps(
                                                b.c0(o.int_le_lt_trans),
                                                &[or_t, neg1, z, or_le_neg1, neg1_lt_z],
                                            );
                                            let z_le_pk = b.app1(p.nat_pow2_nonneg, k2);
                                            b.apps(
                                                b.c0(o.int_lt_le_trans),
                                                &[or_t, z, pk2, or_lt_z, z_le_pk],
                                            )
                                        })
                                    });
                                    b.apps(b.apps(irec, &[motive, b_nn, b_ns, a]), &[lta])
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    Some(IntegerBitwiseLaws {
        int_and_comm,
        int_or_comm,
        int_and_zero_left,
        int_and_zero_right,
        int_or_zero_left,
        int_or_zero_right,
        int_double_nonneg,
        int_odd_nonneg,
        int_pow2_step,
        int_mul_pow2_zero,
        int_mul_pow2_step,
        int_and_double_double,
        int_and_double_odd,
        int_and_odd_double,
        int_and_odd_odd,
        int_or_double_double,
        int_or_double_odd,
        int_or_odd_double,
        int_or_odd_odd,
        int_and_nonneg,
        int_and_le_right,
        int_or_ge_left,
        int_or_ge_right,
        int_or_lt_pow2,
        int_and_nonneg_any_left,
        int_and_le_right_any_left,
        int_or_ge_left_any_left,
        int_or_neg_le_neg_one,
        int_or_lt_pow2_any_left,
        int_and_split_pow2,
        int_or_split_pow2,
        int_sub_add_one,
        int_sub_add_cancel_right: ba.int_sub_add_cancel_right,
        int_succ_double: ba.int_succ_double,
        int_succ_odd: ba.int_succ_odd,
        int_add_dd: ba.int_add_dd,
        int_add_do: ba.int_add_do,
        int_add_od: ba.int_add_od,
        int_add_oo: ba.int_add_oo,
    })
}

pub(super) fn emit_binary_add_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
) -> Option<IntegerBinaryAddLaws> {
    // Helper: int_double_add : (a b : Int) -> Id Int (int_add (int_double a) (int_double b)) (int_double (int_add a b))
    let int_double_add = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    let a = b.var("a");
                    let y = b.var("b");
                    b.id(
                        i,
                        b.app2(c.int_add, b.app1(c.int_double, a), b.app1(c.int_double, y)),
                        b.app1(c.int_double, b.app2(c.int_add, a, y)),
                    )
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("b", i, |b| {
                    let a = b.var("a");
                    let y = b.var("b");
                    let da = b.app1(c.int_double, a);
                    let dy = b.app1(c.int_double, y);
                    let aa = b.app2(c.int_add, a, a);
                    let yy = b.app2(c.int_add, y, y);
                    let ay = b.app2(c.int_add, a, y);
                    let s0 = b.app2(c.int_add, da, dy);
                    let s1 = b.app2(c.int_add, aa, dy);
                    let s2 = b.app2(c.int_add, aa, yy);
                    let s3 = b.app2(c.int_add, a, b.app2(c.int_add, a, yy));
                    let s4 = b.app2(c.int_add, a, b.app2(c.int_add, ay, y));
                    let s5 = b.app2(c.int_add, a, b.app2(c.int_add, y, ay));
                    let s6 = b.app2(c.int_add, ay, ay);
                    let s7 = b.app1(c.int_double, ay);
                    let e01 = b.cong(
                        i,
                        i,
                        b.lam("t", i, |b| b.app2(c.int_add, b.var("t"), b.shift(dy, 0, 1))),
                        da,
                        aa,
                        b.app1(o.int_double_eq_add, a),
                    );
                    let e12 = b.cong(
                        i,
                        i,
                        b.lam("t", i, |b| b.app2(c.int_add, b.shift(aa, 0, 1), b.var("t"))),
                        dy,
                        yy,
                        b.app1(o.int_double_eq_add, y),
                    );
                    let e23 = b.apps(b.c0(o.int_add_assoc), &[a, a, yy]);
                    let e34 = b.cong(
                        i,
                        i,
                        b.lam("t", i, |b| b.app2(c.int_add, b.shift(a, 0, 1), b.var("t"))),
                        b.app2(c.int_add, a, yy),
                        b.app2(c.int_add, ay, y),
                        b.sym(
                            i,
                            b.app2(c.int_add, ay, y),
                            b.app2(c.int_add, a, yy),
                            b.apps(b.c0(o.int_add_assoc), &[a, y, y]),
                        ),
                    );
                    let e45 = b.cong(
                        i,
                        i,
                        b.lam("t", i, |b| b.app2(c.int_add, b.shift(a, 0, 1), b.var("t"))),
                        b.app2(c.int_add, ay, y),
                        b.app2(c.int_add, y, ay),
                        b.app2(o.int_add_comm, ay, y),
                    );
                    let e56 = b.sym(i, s6, s5, b.apps(b.c0(o.int_add_assoc), &[a, y, ay]));
                    let e67 = b.sym(i, s7, s6, b.app1(o.int_double_eq_add, ay));
                    let t1 = b.trans(i, s0, s1, s2, e01, e12);
                    let t2 = b.trans(i, s0, s2, s3, t1, e23);
                    let t3 = b.trans(i, s0, s3, s4, t2, e34);
                    let t4 = b.trans(i, s0, s4, s5, t3, e45);
                    let t5 = b.trans(i, s0, s5, s6, t4, e56);
                    b.trans(i, s0, s6, s7, t5, e67)
                })
            })
        },
    )?;

    // int_sub_add_cancel_right : (x y : Int) -> Id Int (int_sub (int_add x y) y) x
    let int_sub_add_cancel_right = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.id(i, b.app2(c.int_sub, b.app2(c.int_add, x, y), y), x)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let neg_y = b.app1(c.int_neg, y);
                    let zero = b.c0(c.int_zero);
                    let s0 = b.app2(c.int_sub, b.app2(c.int_add, x, y), y);
                    let y_negy = b.app2(c.int_add, y, neg_y);
                    let s1 = b.app2(c.int_add, x, y_negy);
                    let s2 = b.app2(c.int_add, x, zero);
                    let e01 = b.apps(b.c0(o.int_add_assoc), &[x, y, neg_y]);
                    let e12 = b.cong(
                        i,
                        i,
                        b.lam("t", i, |b| b.app2(c.int_add, b.shift(x, 0, 1), b.var("t"))),
                        y_negy,
                        zero,
                        b.app1(o.int_add_neg_right, y),
                    );
                    let e23 = b.app1(o.int_add_zero_right, x);
                    let t1 = b.trans(i, s0, s1, s2, e01, e12);
                    b.trans(i, s0, s2, x, t1, e23)
                })
            })
        },
    )?;

    // int_succ_double : (x dx ox : Int) -> Id Int (int_double x) dx -> Id Int (int_odd x) ox -> Id Int (int_add dx int_one) ox
    let int_succ_double = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("dx", i, |b| {
                    b.pi("ox", i, |b| {
                        let x = b.var("x");
                        let dx = b.var("dx");
                        let ox = b.var("ox");
                        let one = b.c0(c.int_one);
                        let h1 = b.id(i, b.app1(c.int_double, x), dx);
                        let h2 = b.id(i, b.app1(c.int_odd, x), ox);
                        let g = b.id(i, b.app2(c.int_add, dx, one), ox);
                        b.arrow(h1, b.arrow(h2, g))
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("dx", i, |b| {
                    b.lam("ox", i, |b| {
                        let x = b.var("x");
                        let dx = b.var("dx");
                        let h1 = b.id(i, b.app1(c.int_double, x), dx);
                        b.lam("eq_dx", h1, |b| {
                            let x = b.var("x");
                            let ox = b.var("ox");
                            let h2 = b.id(i, b.app1(c.int_odd, x), ox);
                            b.lam("eq_ox", h2, |b| {
                                let x = b.var("x");
                                let dx = b.var("dx");
                                let ox = b.var("ox");
                                let eq_dx = b.var("eq_dx");
                                let eq_ox = b.var("eq_ox");
                                let one = b.c0(c.int_one);
                                let d_x = b.app1(c.int_double, x);
                                let o_x = b.app1(c.int_odd, x);
                                let s0 = b.app2(c.int_add, dx, one);
                                let s1 = b.app2(c.int_add, d_x, one);
                                let e01 = b.cong(
                                    i,
                                    i,
                                    b.lam("t", i, |b| b.app2(c.int_add, b.var("t"), one)),
                                    dx,
                                    d_x,
                                    b.sym(i, d_x, dx, eq_dx),
                                );
                                let e12 = b.sym(i, o_x, s1, b.app1(o.int_odd_eq_add, x));
                                let t1 = b.trans(i, s0, s1, o_x, e01, e12);
                                b.trans(i, s0, o_x, ox, t1, eq_ox)
                            })
                        })
                    })
                })
            })
        },
    )?;

    // int_succ_odd : (x s ox ds : Int) -> Id Int (int_odd x) ox -> Id Int (int_add x int_one) s -> Id Int (int_double s) ds -> Id Int (int_add ox int_one) ds
    let int_succ_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("x", i, |b| {
                b.pi("s", i, |b| {
                    b.pi("ox", i, |b| {
                        b.pi("ds", i, |b| {
                            let x = b.var("x");
                            let s = b.var("s");
                            let ox = b.var("ox");
                            let ds = b.var("ds");
                            let one = b.c0(c.int_one);
                            let h1 = b.id(i, b.app1(c.int_odd, x), ox);
                            let h2 = b.id(i, b.app2(c.int_add, x, one), s);
                            let h3 = b.id(i, b.app1(c.int_double, s), ds);
                            let g = b.id(i, b.app2(c.int_add, ox, one), ds);
                            b.arrow(h1, b.arrow(h2, b.arrow(h3, g)))
                        })
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("x", i, |b| {
                b.lam("s", i, |b| {
                    b.lam("ox", i, |b| {
                        b.lam("ds", i, |b| {
                            let x = b.var("x");
                            let ox = b.var("ox");
                            let h1 = b.id(i, b.app1(c.int_odd, x), ox);
                            b.lam("eq_ox", h1, |b| {
                                let x = b.var("x");
                                let s = b.var("s");
                                let one = b.c0(c.int_one);
                                let h2 = b.id(i, b.app2(c.int_add, x, one), s);
                                b.lam("eq_s", h2, |b| {
                                    let s = b.var("s");
                                    let ds = b.var("ds");
                                    let h3 = b.id(i, b.app1(c.int_double, s), ds);
                                    b.lam("eq_ds", h3, |b| {
                                        let x = b.var("x");
                                        let s = b.var("s");
                                        let ox = b.var("ox");
                                        let ds = b.var("ds");
                                        let eq_ox = b.var("eq_ox");
                                        let eq_s = b.var("eq_s");
                                        let eq_ds = b.var("eq_ds");
                                        let one = b.c0(c.int_one);
                                        let d_x = b.app1(c.int_double, x);
                                        let o_x = b.app1(c.int_odd, x);
                                        let d_1 = b.app1(c.int_double, one);
                                        let two_sum = b.app2(c.int_add, one, one);
                                        let x1 = b.app2(c.int_add, x, one);
                                        let s0 = b.app2(c.int_add, ox, one);
                                        let s1 = b.app2(c.int_add, o_x, one);
                                        let s2 =
                                            b.app2(c.int_add, b.app2(c.int_add, d_x, one), one);
                                        let s3 = b.app2(c.int_add, d_x, two_sum);
                                        let s4 = b.app2(c.int_add, d_x, d_1);
                                        let s5 = b.app1(c.int_double, x1);
                                        let s6 = b.app1(c.int_double, s);
                                        let e01 = b.cong(
                                            i,
                                            i,
                                            b.lam("t", i, |b| b.app2(c.int_add, b.var("t"), one)),
                                            ox,
                                            o_x,
                                            b.sym(i, o_x, ox, eq_ox),
                                        );
                                        let e12 = b.cong(
                                            i,
                                            i,
                                            b.lam("t", i, |b| b.app2(c.int_add, b.var("t"), one)),
                                            o_x,
                                            b.app2(c.int_add, d_x, one),
                                            b.app1(o.int_odd_eq_add, x),
                                        );
                                        let e23 = b.apps(b.c0(o.int_add_assoc), &[d_x, one, one]);
                                        let e34 = b.cong(
                                            i,
                                            i,
                                            b.lam("t", i, |b| {
                                                b.app2(c.int_add, b.shift(d_x, 0, 1), b.var("t"))
                                            }),
                                            two_sum,
                                            d_1,
                                            b.sym(
                                                i,
                                                d_1,
                                                two_sum,
                                                b.app1(o.int_double_eq_add, one),
                                            ),
                                        );
                                        let e45 = b.app2(int_double_add, x, one);
                                        let e56 = b.cong(i, i, b.c0(c.int_double), x1, s, eq_s);
                                        let t1 = b.trans(i, s0, s1, s2, e01, e12);
                                        let t2 = b.trans(i, s0, s2, s3, t1, e23);
                                        let t3 = b.trans(i, s0, s3, s4, t2, e34);
                                        let t4 = b.trans(i, s0, s4, s5, t3, e45);
                                        let t5 = b.trans(i, s0, s5, s6, t4, e56);
                                        b.trans(i, s0, s6, ds, t5, eq_ds)
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // int_add_dd : (a b s ah bh sh : Int) -> Id Int (int_double ah) a -> Id Int (int_double bh) b -> Id Int (int_double sh) s -> Id Int (int_add ah bh) sh -> Id Int (int_add a b) s
    let int_add_dd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("s", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bh", i, |b| {
                                b.pi("sh", i, |b| {
                                    let a = b.var("a");
                                    let y = b.var("b");
                                    let s = b.var("s");
                                    let ah = b.var("ah");
                                    let bh = b.var("bh");
                                    let sh = b.var("sh");
                                    let h1 = b.id(i, b.app1(c.int_double, ah), a);
                                    let h2 = b.id(i, b.app1(c.int_double, bh), y);
                                    let h3 = b.id(i, b.app1(c.int_double, sh), s);
                                    let h4 = b.id(i, b.app2(c.int_add, ah, bh), sh);
                                    let g = b.id(i, b.app2(c.int_add, a, y), s);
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
                    b.lam("s", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bh", i, |b| {
                                b.lam("sh", i, |b| {
                                    let h1 = b.id(i, b.app1(c.int_double, b.var("ah")), b.var("a"));
                                    b.lam("ea", h1, |b| {
                                        let h2 =
                                            b.id(i, b.app1(c.int_double, b.var("bh")), b.var("b"));
                                        b.lam("eb", h2, |b| {
                                            let h3 = b.id(
                                                i,
                                                b.app1(c.int_double, b.var("sh")),
                                                b.var("s"),
                                            );
                                            b.lam("es", h3, |b| {
                                                let h4 = b.id(
                                                    i,
                                                    b.app2(c.int_add, b.var("ah"), b.var("bh")),
                                                    b.var("sh"),
                                                );
                                                b.lam("eh", h4, |b| {
                                                    let a = b.var("a");
                                                    let y = b.var("b");
                                                    let s = b.var("s");
                                                    let ah = b.var("ah");
                                                    let bh = b.var("bh");
                                                    let sh = b.var("sh");
                                                    let ea = b.var("ea");
                                                    let eb = b.var("eb");
                                                    let es = b.var("es");
                                                    let eh = b.var("eh");
                                                    let dah = b.app1(c.int_double, ah);
                                                    let dbh = b.app1(c.int_double, bh);
                                                    let dsh = b.app1(c.int_double, sh);
                                                    let abh = b.app2(c.int_add, ah, bh);
                                                    let s0 = b.app2(c.int_add, a, y);
                                                    let s1 = b.app2(c.int_add, dah, y);
                                                    let s2 = b.app2(c.int_add, dah, dbh);
                                                    let s3 = b.app1(c.int_double, abh);
                                                    let e01 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(y, 0, 1),
                                                            )
                                                        }),
                                                        a,
                                                        dah,
                                                        b.sym(i, dah, a, ea),
                                                    );
                                                    let e12 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.shift(dah, 0, 1),
                                                                b.var("t"),
                                                            )
                                                        }),
                                                        y,
                                                        dbh,
                                                        b.sym(i, dbh, y, eb),
                                                    );
                                                    let e23 = b.app2(int_double_add, ah, bh);
                                                    let e34 = b.cong(
                                                        i,
                                                        i,
                                                        b.c0(c.int_double),
                                                        abh,
                                                        sh,
                                                        eh,
                                                    );
                                                    let t1 = b.trans(i, s0, s1, s2, e01, e12);
                                                    let t2 = b.trans(i, s0, s2, s3, t1, e23);
                                                    let t3 = b.trans(i, s0, s3, dsh, t2, e34);
                                                    b.trans(i, s0, dsh, s, t3, es)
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

    // int_add_do : (a b s ah bh sh : Int) -> Id Int (int_double ah) a -> Id Int (int_odd bh) b -> Id Int (int_odd sh) s -> Id Int (int_add ah bh) sh -> Id Int (int_add a b) s
    let int_add_do = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("s", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bh", i, |b| {
                                b.pi("sh", i, |b| {
                                    let a = b.var("a");
                                    let y = b.var("b");
                                    let s = b.var("s");
                                    let ah = b.var("ah");
                                    let bh = b.var("bh");
                                    let sh = b.var("sh");
                                    let h1 = b.id(i, b.app1(c.int_double, ah), a);
                                    let h2 = b.id(i, b.app1(c.int_odd, bh), y);
                                    let h3 = b.id(i, b.app1(c.int_odd, sh), s);
                                    let h4 = b.id(i, b.app2(c.int_add, ah, bh), sh);
                                    let g = b.id(i, b.app2(c.int_add, a, y), s);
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
                    b.lam("s", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bh", i, |b| {
                                b.lam("sh", i, |b| {
                                    let h1 = b.id(i, b.app1(c.int_double, b.var("ah")), b.var("a"));
                                    b.lam("ea", h1, |b| {
                                        let h2 =
                                            b.id(i, b.app1(c.int_odd, b.var("bh")), b.var("b"));
                                        b.lam("eb", h2, |b| {
                                            let h3 =
                                                b.id(i, b.app1(c.int_odd, b.var("sh")), b.var("s"));
                                            b.lam("es", h3, |b| {
                                                let h4 = b.id(
                                                    i,
                                                    b.app2(c.int_add, b.var("ah"), b.var("bh")),
                                                    b.var("sh"),
                                                );
                                                b.lam("eh", h4, |b| {
                                                    let a = b.var("a");
                                                    let y = b.var("b");
                                                    let s = b.var("s");
                                                    let ah = b.var("ah");
                                                    let bh = b.var("bh");
                                                    let sh = b.var("sh");
                                                    let ea = b.var("ea");
                                                    let eb = b.var("eb");
                                                    let es = b.var("es");
                                                    let eh = b.var("eh");
                                                    let one = b.c0(c.int_one);
                                                    let dah = b.app1(c.int_double, ah);
                                                    let dbh = b.app1(c.int_double, bh);
                                                    let obh = b.app1(c.int_odd, bh);
                                                    let dsh = b.app1(c.int_double, sh);
                                                    let osh = b.app1(c.int_odd, sh);
                                                    let abh = b.app2(c.int_add, ah, bh);
                                                    let dbh1 = b.app2(c.int_add, dbh, one);
                                                    let s0 = b.app2(c.int_add, a, y);
                                                    let s1 = b.app2(c.int_add, dah, y);
                                                    let s2 = b.app2(c.int_add, dah, obh);
                                                    let s3 = b.app2(c.int_add, dah, dbh1);
                                                    let s4 = b.app2(
                                                        c.int_add,
                                                        b.app2(c.int_add, dah, dbh),
                                                        one,
                                                    );
                                                    let s5 = b.app2(
                                                        c.int_add,
                                                        b.app1(c.int_double, abh),
                                                        one,
                                                    );
                                                    let s6 = b.app2(c.int_add, dsh, one);
                                                    let e01 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("t"),
                                                                b.shift(y, 0, 1),
                                                            )
                                                        }),
                                                        a,
                                                        dah,
                                                        b.sym(i, dah, a, ea),
                                                    );
                                                    let e12 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.shift(dah, 0, 1),
                                                                b.var("t"),
                                                            )
                                                        }),
                                                        y,
                                                        obh,
                                                        b.sym(i, obh, y, eb),
                                                    );
                                                    let e23 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.shift(dah, 0, 1),
                                                                b.var("t"),
                                                            )
                                                        }),
                                                        obh,
                                                        dbh1,
                                                        b.app1(o.int_odd_eq_add, bh),
                                                    );
                                                    let e34 = b.sym(
                                                        i,
                                                        s4,
                                                        s3,
                                                        b.apps(
                                                            b.c0(o.int_add_assoc),
                                                            &[dah, dbh, one],
                                                        ),
                                                    );
                                                    let e45 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(c.int_add, b.var("t"), one)
                                                        }),
                                                        b.app2(c.int_add, dah, dbh),
                                                        b.app1(c.int_double, abh),
                                                        b.app2(int_double_add, ah, bh),
                                                    );
                                                    let e56 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("t", i, |b| {
                                                            b.app2(c.int_add, b.var("t"), one)
                                                        }),
                                                        b.app1(c.int_double, abh),
                                                        dsh,
                                                        b.cong(
                                                            i,
                                                            i,
                                                            b.c0(c.int_double),
                                                            abh,
                                                            sh,
                                                            eh,
                                                        ),
                                                    );
                                                    let e67 = b.sym(
                                                        i,
                                                        osh,
                                                        s6,
                                                        b.app1(o.int_odd_eq_add, sh),
                                                    );
                                                    let t1 = b.trans(i, s0, s1, s2, e01, e12);
                                                    let t2 = b.trans(i, s0, s2, s3, t1, e23);
                                                    let t3 = b.trans(i, s0, s3, s4, t2, e34);
                                                    let t4 = b.trans(i, s0, s4, s5, t3, e45);
                                                    let t5 = b.trans(i, s0, s5, s6, t4, e56);
                                                    let t6 = b.trans(i, s0, s6, osh, t5, e67);
                                                    b.trans(i, s0, osh, s, t6, es)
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

    // int_add_od : (a b s ah bh sh : Int) -> Id Int (int_odd ah) a -> Id Int (int_double bh) b -> Id Int (int_odd sh) s -> Id Int (int_add ah bh) sh -> Id Int (int_add a b) s
    let int_add_od = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("s", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bh", i, |b| {
                                b.pi("sh", i, |b| {
                                    let a = b.var("a");
                                    let y = b.var("b");
                                    let s = b.var("s");
                                    let ah = b.var("ah");
                                    let bh = b.var("bh");
                                    let sh = b.var("sh");
                                    let h1 = b.id(i, b.app1(c.int_odd, ah), a);
                                    let h2 = b.id(i, b.app1(c.int_double, bh), y);
                                    let h3 = b.id(i, b.app1(c.int_odd, sh), s);
                                    let h4 = b.id(i, b.app2(c.int_add, ah, bh), sh);
                                    let g = b.id(i, b.app2(c.int_add, a, y), s);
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
                    b.lam("s", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bh", i, |b| {
                                b.lam("sh", i, |b| {
                                    let h1 = b.id(i, b.app1(c.int_odd, b.var("ah")), b.var("a"));
                                    b.lam("ea", h1, |b| {
                                        let h2 =
                                            b.id(i, b.app1(c.int_double, b.var("bh")), b.var("b"));
                                        b.lam("eb", h2, |b| {
                                            let h3 =
                                                b.id(i, b.app1(c.int_odd, b.var("sh")), b.var("s"));
                                            b.lam("es", h3, |b| {
                                                let h4 = b.id(
                                                    i,
                                                    b.app2(c.int_add, b.var("ah"), b.var("bh")),
                                                    b.var("sh"),
                                                );
                                                b.lam("eh", h4, |b| {
                                                    let a = b.var("a");
                                                    let y = b.var("b");
                                                    let s = b.var("s");
                                                    let ah = b.var("ah");
                                                    let bh = b.var("bh");
                                                    let sh = b.var("sh");
                                                    let ea = b.var("ea");
                                                    let eb = b.var("eb");
                                                    let es = b.var("es");
                                                    let eh = b.var("eh");
                                                    let ba_eq = b.trans(
                                                        i,
                                                        b.app2(c.int_add, bh, ah),
                                                        b.app2(c.int_add, ah, bh),
                                                        sh,
                                                        b.app2(o.int_add_comm, bh, ah),
                                                        eh,
                                                    );
                                                    let step = b.apps(
                                                        b.c0(int_add_do),
                                                        &[y, a, s, bh, ah, sh, eb, ea, es, ba_eq],
                                                    );
                                                    b.trans(
                                                        i,
                                                        b.app2(c.int_add, a, y),
                                                        b.app2(c.int_add, y, a),
                                                        s,
                                                        b.app2(o.int_add_comm, a, y),
                                                        step,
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

    // int_add_oo : (a b s ah bh sh sh1 : Int) -> Id Int (int_odd ah) a -> Id Int (int_odd bh) b -> Id Int (int_double sh1) s -> Id Int (int_add ah bh) sh -> Id Int (int_add sh int_one) sh1 -> Id Int (int_add a b) s
    let int_add_oo = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("b", i, |b| {
                    b.pi("s", i, |b| {
                        b.pi("ah", i, |b| {
                            b.pi("bh", i, |b| {
                                b.pi("sh", i, |b| {
                                    b.pi("sh1", i, |b| {
                                        let a = b.var("a");
                                        let y = b.var("b");
                                        let s = b.var("s");
                                        let ah = b.var("ah");
                                        let bh = b.var("bh");
                                        let sh = b.var("sh");
                                        let sh1 = b.var("sh1");
                                        let one = b.c0(c.int_one);
                                        let h1 = b.id(i, b.app1(c.int_odd, ah), a);
                                        let h2 = b.id(i, b.app1(c.int_odd, bh), y);
                                        let h3 = b.id(i, b.app1(c.int_double, sh1), s);
                                        let h4 = b.id(i, b.app2(c.int_add, ah, bh), sh);
                                        let h5 = b.id(i, b.app2(c.int_add, sh, one), sh1);
                                        let g = b.id(i, b.app2(c.int_add, a, y), s);
                                        b.arrow(
                                            h1,
                                            b.arrow(h2, b.arrow(h3, b.arrow(h4, b.arrow(h5, g)))),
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
                    b.lam("s", i, |b| {
                        b.lam("ah", i, |b| {
                            b.lam("bh", i, |b| {
                                b.lam("sh", i, |b| {
                                    b.lam("sh1", i, |b| {
                                        let h1 =
                                            b.id(i, b.app1(c.int_odd, b.var("ah")), b.var("a"));
                                        b.lam("ea", h1, |b| {
                                            let h2 =
                                                b.id(i, b.app1(c.int_odd, b.var("bh")), b.var("b"));
                                            b.lam("eb", h2, |b| {
                                                let h3 = b.id(
                                                    i,
                                                    b.app1(c.int_double, b.var("sh1")),
                                                    b.var("s"),
                                                );
                                                b.lam("es", h3, |b| {
                                                    let h4 = b.id(
                                                        i,
                                                        b.app2(c.int_add, b.var("ah"), b.var("bh")),
                                                        b.var("sh"),
                                                    );
                                                    b.lam("eh", h4, |b| {
                                                        let h5 = b.id(
                                                            i,
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("sh"),
                                                                b.c0(c.int_one),
                                                            ),
                                                            b.var("sh1"),
                                                        );
                                                        b.lam("eh1", h5, |b| {
                                                            let a = b.var("a");
                                                            let y = b.var("b");
                                                            let s = b.var("s");
                                                            let ah = b.var("ah");
                                                            let bh = b.var("bh");
                                                            let sh = b.var("sh");
                                                            let sh1 = b.var("sh1");
                                                            let ea = b.var("ea");
                                                            let eb = b.var("eb");
                                                            let es = b.var("es");
                                                            let eh = b.var("eh");
                                                            let eh1 = b.var("eh1");
                                                            let one = b.c0(c.int_one);
                                                            let dah = b.app1(c.int_double, ah);
                                                            let oah = b.app1(c.int_odd, ah);
                                                            let dbh = b.app1(c.int_double, bh);
                                                            let obh = b.app1(c.int_odd, bh);
                                                            let d1 = b.app1(c.int_double, one);
                                                            let two_sum =
                                                                b.app2(c.int_add, one, one);
                                                            let dah1 = b.app2(c.int_add, dah, one);
                                                            let dbh1 = b.app2(c.int_add, dbh, one);
                                                            let abh = b.app2(c.int_add, ah, bh);
                                                            let s0 = b.app2(c.int_add, a, y);
                                                            let s1 = b.app2(c.int_add, oah, y);
                                                            let s2 = b.app2(c.int_add, oah, obh);
                                                            let s3 = b.app2(c.int_add, dah1, obh);
                                                            let s4 = b.app2(c.int_add, dah1, dbh1);
                                                            let s5 = b.app2(
                                                                c.int_add,
                                                                dah,
                                                                b.app2(c.int_add, one, dbh1),
                                                            );
                                                            let s6 = b.app2(
                                                                c.int_add,
                                                                dah,
                                                                b.app2(c.int_add, dbh1, one),
                                                            );
                                                            let s7 = b.app2(
                                                                c.int_add,
                                                                dah,
                                                                b.app2(c.int_add, dbh, two_sum),
                                                            );
                                                            let s8 = b.app2(
                                                                c.int_add,
                                                                b.app2(c.int_add, dah, dbh),
                                                                two_sum,
                                                            );
                                                            let s9 = b.app2(
                                                                c.int_add,
                                                                b.app1(c.int_double, abh),
                                                                two_sum,
                                                            );
                                                            let s10 = b.app2(
                                                                c.int_add,
                                                                b.app1(c.int_double, abh),
                                                                d1,
                                                            );
                                                            let s11 = b.app1(
                                                                c.int_double,
                                                                b.app2(c.int_add, abh, one),
                                                            );
                                                            let s12 = b.app1(
                                                                c.int_double,
                                                                b.app2(c.int_add, sh, one),
                                                            );
                                                            let s13 = b.app1(c.int_double, sh1);
                                                            let e01 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.var("t"),
                                                                        b.shift(y, 0, 1),
                                                                    )
                                                                }),
                                                                a,
                                                                oah,
                                                                b.sym(i, oah, a, ea),
                                                            );
                                                            let e12 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.shift(oah, 0, 1),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                y,
                                                                obh,
                                                                b.sym(i, obh, y, eb),
                                                            );
                                                            let e23 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.var("t"),
                                                                        b.shift(obh, 0, 1),
                                                                    )
                                                                }),
                                                                oah,
                                                                dah1,
                                                                b.app1(o.int_odd_eq_add, ah),
                                                            );
                                                            let e34 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.shift(dah1, 0, 1),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                obh,
                                                                dbh1,
                                                                b.app1(o.int_odd_eq_add, bh),
                                                            );
                                                            let e45 = b.apps(
                                                                b.c0(o.int_add_assoc),
                                                                &[dah, one, dbh1],
                                                            );
                                                            let e56 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.shift(dah, 0, 1),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                b.app2(c.int_add, one, dbh1),
                                                                b.app2(c.int_add, dbh1, one),
                                                                b.app2(o.int_add_comm, one, dbh1),
                                                            );
                                                            let e67 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.shift(dah, 0, 1),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                b.app2(c.int_add, dbh1, one),
                                                                b.app2(c.int_add, dbh, two_sum),
                                                                b.apps(
                                                                    b.c0(o.int_add_assoc),
                                                                    &[dbh, one, one],
                                                                ),
                                                            );
                                                            let e78 = b.sym(
                                                                i,
                                                                s8,
                                                                s7,
                                                                b.apps(
                                                                    b.c0(o.int_add_assoc),
                                                                    &[dah, dbh, two_sum],
                                                                ),
                                                            );
                                                            let e89 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.var("t"),
                                                                        two_sum,
                                                                    )
                                                                }),
                                                                b.app2(c.int_add, dah, dbh),
                                                                b.app1(c.int_double, abh),
                                                                b.app2(int_double_add, ah, bh),
                                                            );
                                                            let e910 = b.cong(
                                                                i,
                                                                i,
                                                                b.lam("t", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.shift(
                                                                            b.app1(
                                                                                c.int_double,
                                                                                abh,
                                                                            ),
                                                                            0,
                                                                            1,
                                                                        ),
                                                                        b.var("t"),
                                                                    )
                                                                }),
                                                                two_sum,
                                                                d1,
                                                                b.sym(
                                                                    i,
                                                                    d1,
                                                                    two_sum,
                                                                    b.app1(
                                                                        o.int_double_eq_add,
                                                                        one,
                                                                    ),
                                                                ),
                                                            );
                                                            let e1011 =
                                                                b.app2(int_double_add, abh, one);
                                                            let e1112 = b.cong(
                                                                i,
                                                                i,
                                                                b.c0(c.int_double),
                                                                b.app2(c.int_add, abh, one),
                                                                b.app2(c.int_add, sh, one),
                                                                b.cong(
                                                                    i,
                                                                    i,
                                                                    b.lam("t", i, |b| {
                                                                        b.app2(
                                                                            c.int_add,
                                                                            b.var("t"),
                                                                            one,
                                                                        )
                                                                    }),
                                                                    abh,
                                                                    sh,
                                                                    eh,
                                                                ),
                                                            );
                                                            let e1213 = b.cong(
                                                                i,
                                                                i,
                                                                b.c0(c.int_double),
                                                                b.app2(c.int_add, sh, one),
                                                                sh1,
                                                                eh1,
                                                            );
                                                            let t =
                                                                b.trans(i, s0, s1, s2, e01, e12);
                                                            let t = b.trans(i, s0, s2, s3, t, e23);
                                                            let t = b.trans(i, s0, s3, s4, t, e34);
                                                            let t = b.trans(i, s0, s4, s5, t, e45);
                                                            let t = b.trans(i, s0, s5, s6, t, e56);
                                                            let t = b.trans(i, s0, s6, s7, t, e67);
                                                            let t = b.trans(i, s0, s7, s8, t, e78);
                                                            let t = b.trans(i, s0, s8, s9, t, e89);
                                                            let t =
                                                                b.trans(i, s0, s9, s10, t, e910);
                                                            let t =
                                                                b.trans(i, s0, s10, s11, t, e1011);
                                                            let t =
                                                                b.trans(i, s0, s11, s12, t, e1112);
                                                            let t =
                                                                b.trans(i, s0, s12, s13, t, e1213);
                                                            b.trans(i, s0, s13, s, t, es)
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
    Some(IntegerBinaryAddLaws {
        int_sub_add_cancel_right,
        int_succ_double,
        int_succ_odd,
        int_add_dd,
        int_add_do,
        int_add_od,
        int_add_oo,
    })
}
