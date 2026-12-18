// Emits checked power-of-two definitions (`nat_pow2`, `int_pow2`) and their monotonicity, additive, and binary step laws.

use super::*;

pub(super) fn emit_pow2_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
) -> Option<IntegerPow2Laws> {
    // 1. nat_pow2 : Nat -> Int
    //    nat_pow2 Zero = int_one
    //    nat_pow2 (Succ n) = int_double (nat_pow2 n)
    let nat_pow2 = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.arrow(n, i)
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("_", n, |_| i);
            let z = b.c0(c.int_one);
            let s = b.lam("_k", n, |b| {
                b.lam("ih", i, |b| {
                    let ih = b.var("ih");
                    b.app1(c.int_double, ih)
                })
            });
            b.lam("k", n, |b| {
                let k = b.var("k");
                b.apps(nrec, &[motive, z, s, k])
            })
        },
    )?;

    // 2. int_pow2 : Int -> Int
    //    int_pow2 (NonNeg k) = nat_pow2 k
    //    int_pow2 (NegSucc _) = int_zero
    let int_pow2 = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.arrow(i, i)
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            let motive = b.lam("_", i, |_| i);
            let nonneg = b.lam("k", n, |b| {
                let k = b.var("k");
                b.app1(nat_pow2, k)
            });
            let negsucc = b.lam("_k", n, |b| b.c0(c.int_zero));
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[motive, nonneg, negsucc, x])
            })
        },
    )?;

    // 3. nat_pow2_nonneg : Π(k : Nat). int_le int_zero (nat_pow2 k)
    let nat_pow2_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("k", n, |b| {
                let k = b.var("k");
                let z = b.c0(c.int_zero);
                let pk = b.app1(nat_pow2, k);
                b.app2(c.int_le, z, pk)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("k", n, |b| {
                let k = b.var("k");
                let z = b.c0(c.int_zero);
                let pk = b.app1(nat_pow2, k);
                b.app2(c.int_le, z, pk)
            });
            let z_case = {
                let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
                let zero = b.c0(c.int_zero);
                let one = b.c0(c.int_one);
                b.ascribe(b.app2(c.int_le, zero, one), b.pair(one_n, b.refl(i, one)))
            };
            let s_case = b.lam("k", n, |b| {
                let k = b.var("k");
                let z = b.c0(c.int_zero);
                let pk = b.app1(nat_pow2, k);
                let ih_ty = b.app2(c.int_le, z, pk);
                b.lam("ih", ih_ty, |b| {
                    let k = b.var("k");
                    let ih = b.var("ih");
                    let z = b.c0(c.int_zero);
                    let pk = b.app1(nat_pow2, k);
                    let pk_pk = b.app2(c.int_add, pk, pk);
                    let dpk = b.app1(c.int_double, pk);
                    let raw = b.apps(b.c0(o.int_add_monotone_both), &[z, pk, z, pk, ih, ih]);
                    let eq = b.sym(i, dpk, pk_pk, b.app1(o.int_double_eq_add, pk));
                    b.apps(b.c0(o.int_le_subst_right), &[z, pk_pk, dpk, eq, raw])
                })
            });
            b.lam("k", n, |b| {
                let k = b.var("k");
                b.apps(nrec, &[motive, z_case, s_case, k])
            })
        },
    )?;

    // 4. nat_pow2_le_double : Π(k : Nat). int_le (nat_pow2 k) (nat_pow2 (Succ k))
    let nat_pow2_le_double = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("k", n, |b| {
                let k = b.var("k");
                let sk = b.app1(c.nat_succ, k);
                let pk = b.app1(nat_pow2, k);
                let psk = b.app1(nat_pow2, sk);
                b.app2(c.int_le, pk, psk)
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            b.lam("k", n, |b| {
                // pk = pk + 0 <= pk + pk = int_double pk
                let k = b.var("k");
                let z = b.c0(c.int_zero);
                let pk = b.app1(nat_pow2, k);
                let pk_pk = b.app2(c.int_add, pk, pk);
                let dpk = b.app1(c.int_double, pk);
                let refl_pk = b.app1(o.int_le_refl, pk);
                let z_le_pk = b.app1(nat_pow2_nonneg, k);
                let raw = b.apps(
                    b.c0(o.int_add_monotone_both),
                    &[pk, pk, z, pk, refl_pk, z_le_pk],
                );
                let eq = b.sym(i, dpk, pk_pk, b.app1(o.int_double_eq_add, pk));
                b.apps(b.c0(o.int_le_subst_right), &[pk, pk_pk, dpk, eq, raw])
            })
        },
    )?;

    // 5. nat_pow2_mono : Π(d k : Nat). int_le (nat_pow2 k) (nat_pow2 (nat_add d k))
    //    We quantify `d` before `k` so `nat_add (Succ d) k` reduces definitionally
    //    to `Succ (nat_add d k)` under `Nat.rec` on `d`, avoiding a commutativity rewrite.
    let nat_pow2_mono = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("d", n, |b| {
                b.pi("k", n, |b| {
                    let d = b.var("d");
                    let k = b.var("k");
                    let dk = b.app2(c.nat_add, d, k);
                    let pk = b.app1(nat_pow2, k);
                    let pdk = b.app1(nat_pow2, dk);
                    b.app2(c.int_le, pk, pdk)
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("d", n, |b| {
                b.pi("k", n, |b| {
                    let d = b.var("d");
                    let k = b.var("k");
                    let dk = b.app2(c.nat_add, d, k);
                    let pk = b.app1(nat_pow2, k);
                    let pdk = b.app1(nat_pow2, dk);
                    b.app2(c.int_le, pk, pdk)
                })
            });
            let z_case = b.lam("k", n, |b| {
                let k = b.var("k");
                let pk = b.app1(nat_pow2, k);
                b.app1(o.int_le_refl, pk)
            });
            let s_case = b.lam("d", n, |b| {
                let ih_ty = b.pi("k", n, |b| {
                    let d = b.var("d");
                    let k = b.var("k");
                    let dk = b.app2(c.nat_add, d, k);
                    let pk = b.app1(nat_pow2, k);
                    let pdk = b.app1(nat_pow2, dk);
                    b.app2(c.int_le, pk, pdk)
                });
                b.lam("ih", ih_ty, |b| {
                    b.lam("k", n, |b| {
                        let d = b.var("d");
                        let ih = b.var("ih");
                        let k = b.var("k");
                        let dk = b.app2(c.nat_add, d, k);
                        let sdk = b.app1(c.nat_succ, dk);
                        let pk = b.app1(nat_pow2, k);
                        let pdk = b.app1(nat_pow2, dk);
                        let psdk = b.app1(nat_pow2, sdk);
                        let step1 = b.apps(ih, &[k]);
                        let step2 = b.app1(nat_pow2_le_double, dk);
                        b.apps(b.c0(o.int_le_trans), &[pk, pdk, psdk, step1, step2])
                    })
                })
            });
            b.lam("d", n, |b| {
                let d = b.var("d");
                b.apps(nrec, &[motive, z_case, s_case, d])
            })
        },
    )?;

    // 6. nat_pow2_add : Π(a y : Nat). Id Int (nat_pow2 (nat_add a y)) (int_mul (nat_pow2 a) (nat_pow2 y))
    let nat_pow2_add = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.nat_add, a, y);
                    let lhs = b.app1(nat_pow2, ay);
                    let pa = b.app1(nat_pow2, a);
                    let py = b.app1(nat_pow2, y);
                    let rhs = b.app2(c.int_mul, pa, py);
                    b.id(i, lhs, rhs)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("a", n, |b| {
                b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.nat_add, a, y);
                    let lhs = b.app1(nat_pow2, ay);
                    let pa = b.app1(nat_pow2, a);
                    let py = b.app1(nat_pow2, y);
                    let rhs = b.app2(c.int_mul, pa, py);
                    b.id(i, lhs, rhs)
                })
            });
            let z_case = b.lam("y", n, |b| {
                let y = b.var("y");
                let py = b.app1(nat_pow2, y);
                let one = b.c0(c.int_one);
                let o_py = b.app2(c.int_mul, one, py);
                b.sym(i, o_py, py, b.app1(m.int_mul_one_left, py))
            });
            let s_case = b.lam("a", n, |b| {
                let ih_ty = b.pi("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ay = b.app2(c.nat_add, a, y);
                    let lhs = b.app1(nat_pow2, ay);
                    let pa = b.app1(nat_pow2, a);
                    let py = b.app1(nat_pow2, y);
                    let rhs = b.app2(c.int_mul, pa, py);
                    b.id(i, lhs, rhs)
                });
                b.lam("ih", ih_ty, |b| {
                    b.lam("y", n, |b| {
                        let a = b.var("a");
                        let ih = b.var("ih");
                        let y = b.var("y");
                        let ay = b.app2(c.nat_add, a, y);
                        let pay = b.app1(nat_pow2, ay);
                        let lhs = b.app1(c.int_double, pay);
                        let pa = b.app1(nat_pow2, a);
                        let py = b.app1(nat_pow2, y);
                        let pa_py = b.app2(c.int_mul, pa, py);
                        let mid = b.app1(c.int_double, pa_py);
                        let dpa = b.app1(c.int_double, pa);
                        let rhs = b.app2(c.int_mul, dpa, py);
                        let dbl_fn = b.c0(c.int_double);
                        let e1 = b.cong(i, i, dbl_fn, pay, pa_py, b.apps(ih, &[y]));
                        let e2 = b.sym(i, rhs, mid, b.app2(m.int_double_mul, pa, py));
                        b.trans(i, lhs, mid, rhs, e1, e2)
                    })
                })
            });
            b.lam("a", n, |b| {
                let a = b.var("a");
                b.apps(nrec, &[motive, z_case, s_case, a])
            })
        },
    )?;

    // 7. int_pow2_zero : Id Int (int_pow2 int_zero) int_one
    let int_pow2_zero = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let z = b.c0(c.int_zero);
            let one = b.c0(c.int_one);
            let pz = b.app1(int_pow2, z);
            b.id(i, pz, one)
        },
        |b| {
            let i = b.c0(c.int);
            let one = b.c0(c.int_one);
            b.refl(i, one)
        },
    )?;

    // 8. int_pow2_add : Π(a y : Int). 0 <= a -> 0 <= y -> Id Int (int_pow2 (a + y)) (int_pow2 a * int_pow2 y)
    let int_pow2_add = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let zero = b.c0(c.int_zero);
                    let ha = b.app2(c.int_le, zero, a);
                    let hy = b.app2(c.int_le, zero, y);
                    let ay = b.app2(c.int_add, a, y);
                    let lhs = b.app1(int_pow2, ay);
                    let pa = b.app1(int_pow2, a);
                    let py = b.app1(int_pow2, y);
                    let rhs = b.app2(c.int_mul, pa, py);
                    let concl = b.id(i, lhs, rhs);
                    let r = b.arrow(hy, concl);
                    b.arrow(ha, r)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let zero = b.c0(c.int_zero);
                    let ha_ty = b.app2(c.int_le, zero, a);
                    b.lam("ha", ha_ty, |b| {
                        let y = b.var("y");
                        let zero = b.c0(c.int_zero);
                        let hy_ty = b.app2(c.int_le, zero, y);
                        b.lam("hy", hy_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hy = b.var("hy");
                            let ka = b.fst(ha);
                            let ea = b.snd(ha);
                            let ky = b.fst(hy);
                            let ey = b.snd(hy);
                            let nka = b.app1(c.int_nonneg, ka);
                            let nky = b.app1(c.int_nonneg, ky);
                            let zero = b.c0(c.int_zero);
                            let z_nka = b.app2(c.int_add, zero, nka);
                            let z_nky = b.app2(c.int_add, zero, nky);
                            let nka_eq_a = b.trans(
                                i,
                                nka,
                                z_nka,
                                a,
                                b.sym(i, z_nka, nka, b.app1(o.int_add_zero_left, nka)),
                                ea,
                            );
                            let nky_eq_y = b.trans(
                                i,
                                nky,
                                z_nky,
                                y,
                                b.sym(i, z_nky, nky, b.app1(o.int_add_zero_left, nky)),
                                ey,
                            );
                            // int_pow2 (a + y)
                            // = int_pow2 (NonNeg ka + NonNeg ky)
                            // = int_pow2 (NonNeg (nat_add ka ky))
                            // = nat_pow2 (nat_add ka ky)
                            // = nat_pow2 ka * nat_pow2 ky
                            // = int_pow2 a * int_pow2 y
                            let ay = b.app2(c.int_add, a, y);
                            let nka_y = b.app2(c.int_add, nka, y);
                            let nka_nky = b.app2(c.int_add, nka, nky);
                            let sum_k = b.app2(c.nat_add, ka, ky);
                            let n_sum_k = b.app1(c.int_nonneg, sum_k);
                            let lhs = b.app1(int_pow2, ay);
                            let m1 = b.app1(int_pow2, nka_y);
                            let m2 = b.app1(int_pow2, nka_nky);
                            let m3 = b.app1(int_pow2, n_sum_k);
                            let pka = b.app1(int_pow2, nka);
                            let pky = b.app1(int_pow2, nky);
                            let pa = b.app1(int_pow2, a);
                            let py = b.app1(int_pow2, y);
                            let m4 = b.app2(c.int_mul, pka, pky);
                            let m5 = b.app2(c.int_mul, pa, pky);
                            let rhs = b.app2(c.int_mul, pa, py);
                            let f1 = b.lam("_w", i, |b| {
                                let w = b.var("_w");
                                let y = b.var("y");
                                b.app1(int_pow2, b.app2(c.int_add, w, y))
                            });
                            let f2 = b.lam("_w", i, |b| {
                                let nka = b.app1(c.int_nonneg, b.fst(b.var("ha")));
                                let w = b.var("_w");
                                b.app1(int_pow2, b.app2(c.int_add, nka, w))
                            });
                            let pow_fn = b.c0(int_pow2);
                            let f4 = b.lam("_w", i, |b| {
                                let w = b.var("_w");
                                let pky =
                                    b.app1(int_pow2, b.app1(c.int_nonneg, b.fst(b.var("hy"))));
                                b.app2(c.int_mul, b.app1(int_pow2, w), pky)
                            });
                            let f5 = b.lam("_w", i, |b| {
                                let pa = b.app1(int_pow2, b.var("a"));
                                let w = b.var("_w");
                                b.app2(c.int_mul, pa, b.app1(int_pow2, w))
                            });
                            let e1 = b.cong(i, i, f1, a, nka, b.sym(i, nka, a, nka_eq_a));
                            let e2 = b.cong(i, i, f2, y, nky, b.sym(i, nky, y, nky_eq_y));
                            let e3 = b.cong(
                                i,
                                i,
                                pow_fn,
                                nka_nky,
                                n_sum_k,
                                b.app2(o.int_add_nonneg_add, ka, ky),
                            );
                            let e4 = b.app2(nat_pow2_add, ka, ky);
                            let e5 = b.cong(i, i, f4, nka, a, nka_eq_a);
                            let e6 = b.cong(i, i, f5, nky, y, nky_eq_y);
                            b.trans_chain(
                                i,
                                lhs,
                                &[(m1, e1), (m2, e2), (m3, e3), (m4, e4), (m5, e5), (rhs, e6)],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 9. int_pow2_succ : Π(a : Int). 0 <= a -> Id Int (int_pow2 (a + 1)) (int_double (int_pow2 a))
    let int_pow2_succ = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                let zero = b.c0(c.int_zero);
                let one = b.c0(c.int_one);
                let ha = b.app2(c.int_le, zero, a);
                let a1 = b.app2(c.int_add, a, one);
                let lhs = b.app1(int_pow2, a1);
                let pa = b.app1(int_pow2, a);
                let rhs = b.app1(c.int_double, pa);
                let concl = b.id(i, lhs, rhs);
                b.arrow(ha, concl)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                let zero = b.c0(c.int_zero);
                let ha_ty = b.app2(c.int_le, zero, a);
                b.lam("ha", ha_ty, |b| {
                    // int_pow2 (a + 1) = int_pow2 (1 + a) = int_pow2 1 * int_pow2 a = double(1) * pa = double(1 * pa) = double pa
                    let a = b.var("a");
                    let ha = b.var("ha");
                    let one = b.c0(c.int_one);
                    let zero = b.c0(c.int_zero);
                    let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
                    let zero_le_one =
                        b.ascribe(b.app2(c.int_le, zero, one), b.pair(one_n, b.refl(i, one)));
                    let a1 = b.app2(c.int_add, a, one);
                    let one_a = b.app2(c.int_add, one, a);
                    let lhs = b.app1(int_pow2, a1);
                    let m1 = b.app1(int_pow2, one_a);
                    let p1 = b.app1(int_pow2, one);
                    let pa = b.app1(int_pow2, a);
                    let m2 = b.app2(c.int_mul, p1, pa);
                    let one_pa = b.app2(c.int_mul, one, pa);
                    let m3 = b.app1(c.int_double, one_pa);
                    let rhs = b.app1(c.int_double, pa);
                    let pow_fn = b.c0(int_pow2);
                    let dbl_fn = b.c0(c.int_double);
                    let e1 = b.cong(i, i, pow_fn, a1, one_a, b.app2(o.int_add_comm, a, one));
                    let e2 = b.apps(b.c0(int_pow2_add), &[one, a, zero_le_one, ha]);
                    let e3 = b.app2(m.int_double_mul, one, pa);
                    let e4 = b.cong(i, i, dbl_fn, one_pa, pa, b.app1(m.int_mul_one_left, pa));
                    b.trans_chain(i, lhs, &[(m1, e1), (m2, e2), (m3, e3), (rhs, e4)])
                })
            })
        },
    )?;

    // 10. int_pow2_double : Π(a : Int). 0 <= a -> Id Int (int_pow2 (int_double a)) (int_mul (int_pow2 a) (int_pow2 a))
    let int_pow2_double = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                let zero = b.c0(c.int_zero);
                let ha = b.app2(c.int_le, zero, a);
                let da = b.app1(c.int_double, a);
                let lhs = b.app1(int_pow2, da);
                let pa = b.app1(int_pow2, a);
                let rhs = b.app2(c.int_mul, pa, pa);
                let concl = b.id(i, lhs, rhs);
                b.arrow(ha, concl)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                let zero = b.c0(c.int_zero);
                let ha_ty = b.app2(c.int_le, zero, a);
                b.lam("ha", ha_ty, |b| {
                    let a = b.var("a");
                    let ha = b.var("ha");
                    let da = b.app1(c.int_double, a);
                    let aa = b.app2(c.int_add, a, a);
                    let lhs = b.app1(int_pow2, da);
                    let mid = b.app1(int_pow2, aa);
                    let pa = b.app1(int_pow2, a);
                    let rhs = b.app2(c.int_mul, pa, pa);
                    let pow_fn = b.c0(int_pow2);
                    let e1 = b.cong(i, i, pow_fn, da, aa, b.app1(o.int_double_eq_add, a));
                    let e2 = b.apps(b.c0(int_pow2_add), &[a, a, ha, ha]);
                    b.trans(i, lhs, mid, rhs, e1, e2)
                })
            })
        },
    )?;

    // 11. int_pow2_odd : Π(a : Int). 0 <= a -> Id Int (int_pow2 (int_odd a)) (int_double (int_mul (int_pow2 a) (int_pow2 a)))
    let int_pow2_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                let a = b.var("a");
                let zero = b.c0(c.int_zero);
                let ha = b.app2(c.int_le, zero, a);
                let oa = b.app1(c.int_odd, a);
                let lhs = b.app1(int_pow2, oa);
                let pa = b.app1(int_pow2, a);
                let papa = b.app2(c.int_mul, pa, pa);
                let rhs = b.app1(c.int_double, papa);
                let concl = b.id(i, lhs, rhs);
                b.arrow(ha, concl)
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                let a = b.var("a");
                let zero = b.c0(c.int_zero);
                let ha_ty = b.app2(c.int_le, zero, a);
                b.lam("ha", ha_ty, |b| {
                    let a = b.var("a");
                    let ha = b.var("ha");
                    let zero = b.c0(c.int_zero);
                    let one = b.c0(c.int_one);
                    let da = b.app1(c.int_double, a);
                    let aa = b.app2(c.int_add, a, a);
                    let zero_le_aa =
                        b.apps(b.c0(o.int_add_monotone_both), &[zero, a, zero, a, ha, ha]);
                    let zero_le_da = b.apps(
                        b.c0(o.int_le_subst_right),
                        &[
                            zero,
                            aa,
                            da,
                            b.sym(i, da, aa, b.app1(o.int_double_eq_add, a)),
                            zero_le_aa,
                        ],
                    );
                    let oa = b.app1(c.int_odd, a);
                    let da1 = b.app2(c.int_add, da, one);
                    let lhs = b.app1(int_pow2, oa);
                    let m0 = b.app1(int_pow2, da1);
                    let pda = b.app1(int_pow2, da);
                    let mid = b.app1(c.int_double, pda);
                    let pa = b.app1(int_pow2, a);
                    let papa = b.app2(c.int_mul, pa, pa);
                    let rhs = b.app1(c.int_double, papa);
                    let pow_fn = b.c0(int_pow2);
                    let dbl_fn = b.c0(c.int_double);
                    let e0 = b.cong(i, i, pow_fn, oa, da1, b.app1(o.int_odd_eq_add, a));
                    let e1 = b.apps(b.c0(int_pow2_succ), &[da, zero_le_da]);
                    let e2 = b.cong(
                        i,
                        i,
                        dbl_fn,
                        pda,
                        papa,
                        b.apps(b.c0(int_pow2_double), &[a, ha]),
                    );
                    b.trans_chain(i, lhs, &[(m0, e0), (mid, e1), (rhs, e2)])
                })
            })
        },
    )?;

    // 12. int_pow2_mono : Π(a y : Int). 0 <= a -> a <= y -> int_le (int_pow2 a) (int_pow2 y)
    let int_pow2_mono = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let zero = b.c0(c.int_zero);
                    let ha = b.app2(c.int_le, zero, a);
                    let hay = b.app2(c.int_le, a, y);
                    let pa = b.app1(int_pow2, a);
                    let py = b.app1(int_pow2, y);
                    let concl = b.app2(c.int_le, pa, py);
                    let r = b.arrow(hay, concl);
                    b.arrow(ha, r)
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let zero = b.c0(c.int_zero);
                    let ha_ty = b.app2(c.int_le, zero, a);
                    b.lam("ha", ha_ty, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let hay_ty = b.app2(c.int_le, a, y);
                        b.lam("hay", hay_ty, |b| {
                            // a = NonNeg ka, y = a + NonNeg d = NonNeg d + NonNeg ka = NonNeg (nat_add d ka)
                            // nat_pow2_mono d ka : int_le (nat_pow2 ka) (nat_pow2 (nat_add d ka))
                            let a = b.var("a");
                            let y = b.var("y");
                            let ha = b.var("ha");
                            let hay = b.var("hay");
                            let ka = b.fst(ha);
                            let ea = b.snd(ha);
                            let d = b.fst(hay);
                            let ed = b.snd(hay);
                            let nka = b.app1(c.int_nonneg, ka);
                            let nd = b.app1(c.int_nonneg, d);
                            let zero = b.c0(c.int_zero);
                            let z_nka = b.app2(c.int_add, zero, nka);
                            let nka_eq_a = b.trans(
                                i,
                                nka,
                                z_nka,
                                a,
                                b.sym(i, z_nka, nka, b.app1(o.int_add_zero_left, nka)),
                                ea,
                            );
                            let d_ka = b.app2(c.nat_add, d, ka);
                            let ndka = b.app1(c.int_nonneg, d_ka);
                            let nd_nka = b.app2(c.int_add, nd, nka);
                            let nka_nd = b.app2(c.int_add, nka, nd);
                            let a_nd = b.app2(c.int_add, a, nd);
                            let add_nd = b.lam("_w", i, |b| {
                                let w = b.var("_w");
                                let nd = b.app1(c.int_nonneg, b.fst(b.var("hay")));
                                b.app2(c.int_add, w, nd)
                            });
                            let ndka_eq_y = b.trans_chain(
                                i,
                                ndka,
                                &[
                                    (
                                        nd_nka,
                                        b.sym(i, nd_nka, ndka, b.app2(o.int_add_nonneg_add, d, ka)),
                                    ),
                                    (nka_nd, b.app2(o.int_add_comm, nd, nka)),
                                    (a_nd, b.cong(i, i, add_nd, nka, a, nka_eq_a)),
                                    (y, ed),
                                ],
                            );
                            let pow_fn = b.c0(int_pow2);
                            let pka = b.app1(int_pow2, nka);
                            let pa = b.app1(int_pow2, a);
                            let pdka = b.app1(int_pow2, ndka);
                            let py = b.app1(int_pow2, y);
                            let base = b.app2(nat_pow2_mono, d, ka);
                            let s1 = b.apps(
                                b.c0(o.int_le_subst_left),
                                &[pka, pa, pdka, b.cong(i, i, pow_fn, nka, a, nka_eq_a), base],
                            );
                            b.apps(
                                b.c0(o.int_le_subst_right),
                                &[pa, pdka, py, b.cong(i, i, pow_fn, ndka, y, ndka_eq_y), s1],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // int_pow2_double_step : Π(a pa sq : Int). 0 <= a -> Id Int (int_pow2 a) pa -> Id Int (int_mul pa pa) sq -> Id Int (int_pow2 (int_double a)) sq
    let int_pow2_double_step = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("pa", i, |b| {
                    b.pi("sq", i, |b| {
                        let a = b.var("a");
                        let pa = b.var("pa");
                        let sq = b.var("sq");
                        let zero = b.c0(c.int_zero);
                        let ha = b.app2(c.int_le, zero, a);
                        let p2a = b.app1(int_pow2, a);
                        let ih = b.id(i, p2a, pa);
                        let papa = b.app2(c.int_mul, pa, pa);
                        let emul = b.id(i, papa, sq);
                        let da = b.app1(c.int_double, a);
                        let p2da = b.app1(int_pow2, da);
                        let concl = b.id(i, p2da, sq);
                        let r1 = b.arrow(emul, concl);
                        let r2 = b.arrow(ih, r1);
                        b.arrow(ha, r2)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("pa", i, |b| {
                    b.lam("sq", i, |b| {
                        let a = b.var("a");
                        let zero = b.c0(c.int_zero);
                        let ha_ty = b.app2(c.int_le, zero, a);
                        b.lam("ha", ha_ty, |b| {
                            let a = b.var("a");
                            let pa = b.var("pa");
                            let p2a = b.app1(int_pow2, a);
                            let ih_ty = b.id(i, p2a, pa);
                            b.lam("ih", ih_ty, |b| {
                                let pa = b.var("pa");
                                let sq = b.var("sq");
                                let papa = b.app2(c.int_mul, pa, pa);
                                let emul_ty = b.id(i, papa, sq);
                                b.lam("emul", emul_ty, |b| {
                                    let a = b.var("a");
                                    let pa = b.var("pa");
                                    let sq = b.var("sq");
                                    let ha = b.var("ha");
                                    let ih = b.var("ih");
                                    let emul = b.var("emul");
                                    let da = b.app1(c.int_double, a);
                                    let p2a = b.app1(int_pow2, a);
                                    let lhs = b.app1(int_pow2, da);
                                    let m1 = b.app2(c.int_mul, p2a, p2a);
                                    let m2 = b.app2(c.int_mul, pa, p2a);
                                    let m3 = b.app2(c.int_mul, pa, pa);
                                    let e1 = b.app2(int_pow2_double, a, ha);
                                    let mul_r = b.lam("_w", i, |b| {
                                        let w = b.var("_w");
                                        let p2a = b.app1(int_pow2, b.var("a"));
                                        b.app2(c.int_mul, w, p2a)
                                    });
                                    let mul_l = b.lam("_w", i, |b| {
                                        let pa = b.var("pa");
                                        let w = b.var("_w");
                                        b.app2(c.int_mul, pa, w)
                                    });
                                    let e2 = b.cong(i, i, mul_r, p2a, pa, ih);
                                    let e3 = b.cong(i, i, mul_l, p2a, pa, ih);
                                    b.trans_chain(
                                        i,
                                        lhs,
                                        &[(m1, e1), (m2, e2), (m3, e3), (sq, emul)],
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // int_pow2_odd_step : Π(a pa sq : Int). 0 <= a -> Id Int (int_pow2 a) pa -> Id Int (int_mul pa pa) sq -> Id Int (int_pow2 (int_odd a)) (int_double sq)
    let int_pow2_odd_step = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("a", i, |b| {
                b.pi("pa", i, |b| {
                    b.pi("sq", i, |b| {
                        let a = b.var("a");
                        let pa = b.var("pa");
                        let sq = b.var("sq");
                        let zero = b.c0(c.int_zero);
                        let ha = b.app2(c.int_le, zero, a);
                        let p2a = b.app1(int_pow2, a);
                        let ih = b.id(i, p2a, pa);
                        let papa = b.app2(c.int_mul, pa, pa);
                        let emul = b.id(i, papa, sq);
                        let oa = b.app1(c.int_odd, a);
                        let p2oa = b.app1(int_pow2, oa);
                        let dsq = b.app1(c.int_double, sq);
                        let concl = b.id(i, p2oa, dsq);
                        let r1 = b.arrow(emul, concl);
                        let r2 = b.arrow(ih, r1);
                        b.arrow(ha, r2)
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("a", i, |b| {
                b.lam("pa", i, |b| {
                    b.lam("sq", i, |b| {
                        let a = b.var("a");
                        let zero = b.c0(c.int_zero);
                        let ha_ty = b.app2(c.int_le, zero, a);
                        b.lam("ha", ha_ty, |b| {
                            let a = b.var("a");
                            let pa = b.var("pa");
                            let p2a = b.app1(int_pow2, a);
                            let ih_ty = b.id(i, p2a, pa);
                            b.lam("ih", ih_ty, |b| {
                                let pa = b.var("pa");
                                let sq = b.var("sq");
                                let papa = b.app2(c.int_mul, pa, pa);
                                let emul_ty = b.id(i, papa, sq);
                                b.lam("emul", emul_ty, |b| {
                                    let a = b.var("a");
                                    let pa = b.var("pa");
                                    let sq = b.var("sq");
                                    let ha = b.var("ha");
                                    let ih = b.var("ih");
                                    let emul = b.var("emul");
                                    let oa = b.app1(c.int_odd, a);
                                    let p2a = b.app1(int_pow2, a);
                                    let lhs = b.app1(int_pow2, oa);
                                    let m1 = b.app2(c.int_mul, p2a, p2a);
                                    let m2 = b.app2(c.int_mul, pa, p2a);
                                    let m3 = b.app2(c.int_mul, pa, pa);
                                    let d_m1 = b.app1(c.int_double, m1);
                                    let dsq = b.app1(c.int_double, sq);
                                    let e1 = b.app2(int_pow2_odd, a, ha);
                                    let mul_r = b.lam("_w", i, |b| {
                                        let w = b.var("_w");
                                        let p2a = b.app1(int_pow2, b.var("a"));
                                        b.app2(c.int_mul, w, p2a)
                                    });
                                    let mul_l = b.lam("_w", i, |b| {
                                        let pa = b.var("pa");
                                        let w = b.var("_w");
                                        b.app2(c.int_mul, pa, w)
                                    });
                                    let e2 = b.cong(i, i, mul_r, p2a, pa, ih);
                                    let e3 = b.cong(i, i, mul_l, p2a, pa, ih);
                                    let sq_eq =
                                        b.trans_chain(i, m1, &[(m2, e2), (m3, e3), (sq, emul)]);
                                    let dbl_fn = b.c0(c.int_double);
                                    let e_dbl = b.cong(i, i, dbl_fn, m1, sq, sq_eq);
                                    b.trans(i, lhs, d_m1, dsq, e1, e_dbl)
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    Some(IntegerPow2Laws {
        nat_pow2,
        int_pow2,
        nat_pow2_nonneg,
        nat_pow2_le_double,
        nat_pow2_mono,
        nat_pow2_add,
        int_pow2_zero,
        int_pow2_succ,
        int_pow2_add,
        int_pow2_double,
        int_pow2_odd,
        int_pow2_double_step,
        int_pow2_odd_step,
        int_pow2_mono,
    })
}
