// Emits checked power-of-two definitions (`nat_pow2`, `int_pow2`) and their monotonicity, additive, and binary step laws.

use super::*;

pub(super) fn emit_pow2_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
) -> Option<IntegerPow2Laws> {
    // 1. nat_pow2 : Nat -> Int
    //    nat_pow2 Zero = int_one
    //    nat_pow2 (Succ n) = int_double (nat_pow2 n)
    let nat_pow2 = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            builder.arrow(nat_type, int_type)
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let int_type = builder.c0(core.int);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("_", nat_type, |_| int_type);
            let zero_case = builder.c0(core.int_one);
            let succ_case = builder.lam("_k", nat_type, |builder| {
                builder.lam("ih", int_type, |builder| {
                    let ih = builder.var("ih");
                    builder.app1(core.int_double, ih)
                })
            });
            builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                builder.apps(nrec, &[motive, zero_case, succ_case, step_nat])
            })
        },
    )?;

    // 2. int_pow2 : Int -> Int
    //    int_pow2 (NonNeg k) = nat_pow2 k
    //    int_pow2 (NegSucc _) = int_zero
    let int_pow2 = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.arrow(int_type, int_type)
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let motive = builder.lam("_", int_type, |_| int_type);
            let nonneg = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                builder.app1(nat_pow2, step_nat)
            });
            let negsucc = builder.lam("_k", nat_type, |builder| builder.c0(core.int_zero));
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[motive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 3. nat_pow2_nonneg : Π(k : Nat). int_le int_zero (nat_pow2 k)
    let nat_pow2_nonneg = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let int_zero_term = builder.c0(core.int_zero);
                let pk = builder.app1(nat_pow2, step_nat);
                builder.app2(core.int_le, int_zero_term, pk)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let int_zero_term = builder.c0(core.int_zero);
                let pk = builder.app1(nat_pow2, step_nat);
                builder.app2(core.int_le, int_zero_term, pk)
            });
            let z_case = {
                let one_n = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                let zero = builder.c0(core.int_zero);
                let one = builder.c0(core.int_one);
                builder.ascribe(
                    builder.app2(core.int_le, zero, one),
                    builder.pair(one_n, builder.refl(int_type, one)),
                )
            };
            let s_case = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let int_zero_term = builder.c0(core.int_zero);
                let pk = builder.app1(nat_pow2, step_nat);
                let ih_ty = builder.app2(core.int_le, int_zero_term, pk);
                builder.lam("ih", ih_ty, |builder| {
                    let step_nat = builder.var("k");
                    let ih = builder.var("ih");
                    let int_zero_term = builder.c0(core.int_zero);
                    let pk = builder.app1(nat_pow2, step_nat);
                    let pk_pk = builder.app2(core.int_add, pk, pk);
                    let dpk = builder.app1(core.int_double, pk);
                    let raw = builder.apps(
                        builder.c0(order_laws.int_add_monotone_both),
                        &[int_zero_term, pk, int_zero_term, pk, ih, ih],
                    );
                    let eq = builder.sym(
                        int_type,
                        dpk,
                        pk_pk,
                        builder.app1(order_laws.int_double_eq_add, pk),
                    );
                    builder.apps(
                        builder.c0(order_laws.int_le_subst_right),
                        &[int_zero_term, pk_pk, dpk, eq, raw],
                    )
                })
            });
            builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                builder.apps(nrec, &[motive, z_case, s_case, step_nat])
            })
        },
    )?;

    // 4. nat_pow2_le_double : Π(k : Nat). int_le (nat_pow2 k) (nat_pow2 (Succ k))
    let nat_pow2_le_double = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let sk = builder.app1(core.nat_succ, step_nat);
                let pk = builder.app1(nat_pow2, step_nat);
                let psk = builder.app1(nat_pow2, sk);
                builder.app2(core.int_le, pk, psk)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            builder.lam("k", nat_type, |builder| {
                // pk = pk + 0 <= pk + pk = int_double pk
                let step_nat = builder.var("k");
                let int_zero_term = builder.c0(core.int_zero);
                let pk = builder.app1(nat_pow2, step_nat);
                let pk_pk = builder.app2(core.int_add, pk, pk);
                let dpk = builder.app1(core.int_double, pk);
                let refl_pk = builder.app1(order_laws.int_le_refl, pk);
                let z_le_pk = builder.app1(nat_pow2_nonneg, step_nat);
                let raw = builder.apps(
                    builder.c0(order_laws.int_add_monotone_both),
                    &[pk, pk, int_zero_term, pk, refl_pk, z_le_pk],
                );
                let eq = builder.sym(
                    int_type,
                    dpk,
                    pk_pk,
                    builder.app1(order_laws.int_double_eq_add, pk),
                );
                builder.apps(
                    builder.c0(order_laws.int_le_subst_right),
                    &[pk, pk_pk, dpk, eq, raw],
                )
            })
        },
    )?;

    // 5. nat_pow2_mono : Π(d k : Nat). int_le (nat_pow2 k) (nat_pow2 (nat_add d k))
    //    We quantify `d` before `k` so `nat_add (Succ d) k` reduces definitionally
    //    to `Succ (nat_add d k)` under `Nat.rec` on `d`, avoiding a commutativity rewrite.
    let nat_pow2_mono = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("d", nat_type, |builder| {
                builder.pi("k", nat_type, |builder| {
                    let divisor = builder.var("d");
                    let step_nat = builder.var("k");
                    let dk = builder.app2(core.nat_add, divisor, step_nat);
                    let pk = builder.app1(nat_pow2, step_nat);
                    let pdk = builder.app1(nat_pow2, dk);
                    builder.app2(core.int_le, pk, pdk)
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("d", nat_type, |builder| {
                builder.pi("k", nat_type, |builder| {
                    let divisor = builder.var("d");
                    let step_nat = builder.var("k");
                    let dk = builder.app2(core.nat_add, divisor, step_nat);
                    let pk = builder.app1(nat_pow2, step_nat);
                    let pdk = builder.app1(nat_pow2, dk);
                    builder.app2(core.int_le, pk, pdk)
                })
            });
            let z_case = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let pk = builder.app1(nat_pow2, step_nat);
                builder.app1(order_laws.int_le_refl, pk)
            });
            let s_case = builder.lam("d", nat_type, |builder| {
                let ih_ty = builder.pi("k", nat_type, |builder| {
                    let divisor = builder.var("d");
                    let step_nat = builder.var("k");
                    let dk = builder.app2(core.nat_add, divisor, step_nat);
                    let pk = builder.app1(nat_pow2, step_nat);
                    let pdk = builder.app1(nat_pow2, dk);
                    builder.app2(core.int_le, pk, pdk)
                });
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("k", nat_type, |builder| {
                        let divisor = builder.var("d");
                        let ih = builder.var("ih");
                        let step_nat = builder.var("k");
                        let dk = builder.app2(core.nat_add, divisor, step_nat);
                        let sdk = builder.app1(core.nat_succ, dk);
                        let pk = builder.app1(nat_pow2, step_nat);
                        let pdk = builder.app1(nat_pow2, dk);
                        let psdk = builder.app1(nat_pow2, sdk);
                        let step1 = builder.apps(ih, &[step_nat]);
                        let step2 = builder.app1(nat_pow2_le_double, dk);
                        builder.apps(
                            builder.c0(order_laws.int_le_trans),
                            &[pk, pdk, psdk, step1, step2],
                        )
                    })
                })
            });
            builder.lam("d", nat_type, |builder| {
                let divisor = builder.var("d");
                builder.apps(nrec, &[motive, z_case, s_case, divisor])
            })
        },
    )?;

    // 6. nat_pow2_add : Π(a y : Nat). Id Int (nat_pow2 (nat_add a y)) (int_mul (nat_pow2 a) (nat_pow2 y))
    let nat_pow2_add = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ay = builder.app2(core.nat_add, left_term, right_term);
                    let lhs = builder.app1(nat_pow2, ay);
                    let pa = builder.app1(nat_pow2, left_term);
                    let py = builder.app1(nat_pow2, right_term);
                    let rhs = builder.app2(core.int_mul, pa, py);
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("a", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ay = builder.app2(core.nat_add, left_term, right_term);
                    let lhs = builder.app1(nat_pow2, ay);
                    let pa = builder.app1(nat_pow2, left_term);
                    let py = builder.app1(nat_pow2, right_term);
                    let rhs = builder.app2(core.int_mul, pa, py);
                    builder.id(int_type, lhs, rhs)
                })
            });
            let z_case = builder.lam("y", nat_type, |builder| {
                let right_term = builder.var("y");
                let py = builder.app1(nat_pow2, right_term);
                let one = builder.c0(core.int_one);
                let o_py = builder.app2(core.int_mul, one, py);
                builder.sym(
                    int_type,
                    o_py,
                    py,
                    builder.app1(mul_laws.int_mul_one_left, py),
                )
            });
            let s_case = builder.lam("a", nat_type, |builder| {
                let ih_ty = builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ay = builder.app2(core.nat_add, left_term, right_term);
                    let lhs = builder.app1(nat_pow2, ay);
                    let pa = builder.app1(nat_pow2, left_term);
                    let py = builder.app1(nat_pow2, right_term);
                    let rhs = builder.app2(core.int_mul, pa, py);
                    builder.id(int_type, lhs, rhs)
                });
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("y", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let ih = builder.var("ih");
                        let right_term = builder.var("y");
                        let ay = builder.app2(core.nat_add, left_term, right_term);
                        let pay = builder.app1(nat_pow2, ay);
                        let lhs = builder.app1(core.int_double, pay);
                        let pa = builder.app1(nat_pow2, left_term);
                        let py = builder.app1(nat_pow2, right_term);
                        let pa_py = builder.app2(core.int_mul, pa, py);
                        let mid = builder.app1(core.int_double, pa_py);
                        let dpa = builder.app1(core.int_double, pa);
                        let rhs = builder.app2(core.int_mul, dpa, py);
                        let dbl_fn = builder.c0(core.int_double);
                        let e1 = builder.cong(
                            int_type,
                            int_type,
                            dbl_fn,
                            pay,
                            pa_py,
                            builder.apps(ih, &[right_term]),
                        );
                        let e2 = builder.sym(
                            int_type,
                            rhs,
                            mid,
                            builder.app2(mul_laws.int_double_mul, pa, py),
                        );
                        builder.trans(int_type, lhs, mid, rhs, e1, e2)
                    })
                })
            });
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.apps(nrec, &[motive, z_case, s_case, left_term])
            })
        },
    )?;

    // 7. int_pow2_zero : Id Int (int_pow2 int_zero) int_one
    let int_pow2_zero = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let int_zero_term = builder.c0(core.int_zero);
            let one = builder.c0(core.int_one);
            let pz = builder.app1(int_pow2, int_zero_term);
            builder.id(int_type, pz, one)
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let one = builder.c0(core.int_one);
            builder.refl(int_type, one)
        },
    )?;

    // 8. int_pow2_add : Π(a y : Int). 0 <= a -> 0 <= y -> Id Int (int_pow2 (a + y)) (int_pow2 a * int_pow2 y)
    let int_pow2_add = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let zero = builder.c0(core.int_zero);
                    let ha = builder.app2(core.int_le, zero, left_term);
                    let hy = builder.app2(core.int_le, zero, right_term);
                    let ay = builder.app2(core.int_add, left_term, right_term);
                    let lhs = builder.app1(int_pow2, ay);
                    let pa = builder.app1(int_pow2, left_term);
                    let py = builder.app1(int_pow2, right_term);
                    let rhs = builder.app2(core.int_mul, pa, py);
                    let concl = builder.id(int_type, lhs, rhs);
                    let result_type = builder.arrow(hy, concl);
                    builder.arrow(ha, result_type)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let zero = builder.c0(core.int_zero);
                    let ha_ty = builder.app2(core.int_le, zero, left_term);
                    builder.lam("ha", ha_ty, |builder| {
                        let right_term = builder.var("y");
                        let zero = builder.c0(core.int_zero);
                        let hy_ty = builder.app2(core.int_le, zero, right_term);
                        builder.lam("hy", hy_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let ha = builder.var("ha");
                            let hy = builder.var("hy");
                            let ka = builder.fst(ha);
                            let ea = builder.snd(ha);
                            let ky = builder.fst(hy);
                            let ey = builder.snd(hy);
                            let nka = builder.app1(core.int_nonneg, ka);
                            let nky = builder.app1(core.int_nonneg, ky);
                            let zero = builder.c0(core.int_zero);
                            let z_nka = builder.app2(core.int_add, zero, nka);
                            let z_nky = builder.app2(core.int_add, zero, nky);
                            let nka_eq_a = builder.trans(
                                int_type,
                                nka,
                                z_nka,
                                left_term,
                                builder.sym(
                                    int_type,
                                    z_nka,
                                    nka,
                                    builder.app1(order_laws.int_add_zero_left, nka),
                                ),
                                ea,
                            );
                            let nky_eq_y = builder.trans(
                                int_type,
                                nky,
                                z_nky,
                                right_term,
                                builder.sym(
                                    int_type,
                                    z_nky,
                                    nky,
                                    builder.app1(order_laws.int_add_zero_left, nky),
                                ),
                                ey,
                            );
                            // int_pow2 (a + y)
                            // = int_pow2 (NonNeg ka + NonNeg ky)
                            // = int_pow2 (NonNeg (nat_add ka ky))
                            // = nat_pow2 (nat_add ka ky)
                            // = nat_pow2 ka * nat_pow2 ky
                            // = int_pow2 a * int_pow2 y
                            let ay = builder.app2(core.int_add, left_term, right_term);
                            let nka_y = builder.app2(core.int_add, nka, right_term);
                            let nka_nky = builder.app2(core.int_add, nka, nky);
                            let sum_k = builder.app2(core.nat_add, ka, ky);
                            let n_sum_k = builder.app1(core.int_nonneg, sum_k);
                            let lhs = builder.app1(int_pow2, ay);
                            let m1 = builder.app1(int_pow2, nka_y);
                            let m2 = builder.app1(int_pow2, nka_nky);
                            let m3 = builder.app1(int_pow2, n_sum_k);
                            let pka = builder.app1(int_pow2, nka);
                            let pky = builder.app1(int_pow2, nky);
                            let pa = builder.app1(int_pow2, left_term);
                            let py = builder.app1(int_pow2, right_term);
                            let m4 = builder.app2(core.int_mul, pka, pky);
                            let m5 = builder.app2(core.int_mul, pa, pky);
                            let rhs = builder.app2(core.int_mul, pa, py);
                            let f1 = builder.lam("_w", int_type, |builder| {
                                let witness = builder.var("_w");
                                let right_term = builder.var("y");
                                builder
                                    .app1(int_pow2, builder.app2(core.int_add, witness, right_term))
                            });
                            let f2 = builder.lam("_w", int_type, |builder| {
                                let nka =
                                    builder.app1(core.int_nonneg, builder.fst(builder.var("ha")));
                                let witness = builder.var("_w");
                                builder.app1(int_pow2, builder.app2(core.int_add, nka, witness))
                            });
                            let pow_fn = builder.c0(int_pow2);
                            let f4 = builder.lam("_w", int_type, |builder| {
                                let witness = builder.var("_w");
                                let pky = builder.app1(
                                    int_pow2,
                                    builder.app1(core.int_nonneg, builder.fst(builder.var("hy"))),
                                );
                                builder.app2(core.int_mul, builder.app1(int_pow2, witness), pky)
                            });
                            let f5 = builder.lam("_w", int_type, |builder| {
                                let pa = builder.app1(int_pow2, builder.var("a"));
                                let witness = builder.var("_w");
                                builder.app2(core.int_mul, pa, builder.app1(int_pow2, witness))
                            });
                            let e1 = builder.cong(
                                int_type,
                                int_type,
                                f1,
                                left_term,
                                nka,
                                builder.sym(int_type, nka, left_term, nka_eq_a),
                            );
                            let e2 = builder.cong(
                                int_type,
                                int_type,
                                f2,
                                right_term,
                                nky,
                                builder.sym(int_type, nky, right_term, nky_eq_y),
                            );
                            let e3 = builder.cong(
                                int_type,
                                int_type,
                                pow_fn,
                                nka_nky,
                                n_sum_k,
                                builder.app2(order_laws.int_add_nonneg_add, ka, ky),
                            );
                            let e4 = builder.app2(nat_pow2_add, ka, ky);
                            let e5 = builder.cong(int_type, int_type, f4, nka, left_term, nka_eq_a);
                            let e6 =
                                builder.cong(int_type, int_type, f5, nky, right_term, nky_eq_y);
                            builder.trans_chain(
                                int_type,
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                let zero = builder.c0(core.int_zero);
                let one = builder.c0(core.int_one);
                let ha = builder.app2(core.int_le, zero, left_term);
                let a1 = builder.app2(core.int_add, left_term, one);
                let lhs = builder.app1(int_pow2, a1);
                let pa = builder.app1(int_pow2, left_term);
                let rhs = builder.app1(core.int_double, pa);
                let concl = builder.id(int_type, lhs, rhs);
                builder.arrow(ha, concl)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                let left_term = builder.var("a");
                let zero = builder.c0(core.int_zero);
                let ha_ty = builder.app2(core.int_le, zero, left_term);
                builder.lam("ha", ha_ty, |builder| {
                    // int_pow2 (a + 1) = int_pow2 (1 + a) = int_pow2 1 * int_pow2 a = double(1) * pa = double(1 * pa) = double pa
                    let left_term = builder.var("a");
                    let ha = builder.var("ha");
                    let one = builder.c0(core.int_one);
                    let zero = builder.c0(core.int_zero);
                    let one_n = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                    let zero_le_one = builder.ascribe(
                        builder.app2(core.int_le, zero, one),
                        builder.pair(one_n, builder.refl(int_type, one)),
                    );
                    let a1 = builder.app2(core.int_add, left_term, one);
                    let one_a = builder.app2(core.int_add, one, left_term);
                    let lhs = builder.app1(int_pow2, a1);
                    let m1 = builder.app1(int_pow2, one_a);
                    let p1 = builder.app1(int_pow2, one);
                    let pa = builder.app1(int_pow2, left_term);
                    let m2 = builder.app2(core.int_mul, p1, pa);
                    let one_pa = builder.app2(core.int_mul, one, pa);
                    let m3 = builder.app1(core.int_double, one_pa);
                    let rhs = builder.app1(core.int_double, pa);
                    let pow_fn = builder.c0(int_pow2);
                    let dbl_fn = builder.c0(core.int_double);
                    let e1 = builder.cong(
                        int_type,
                        int_type,
                        pow_fn,
                        a1,
                        one_a,
                        builder.app2(order_laws.int_add_comm, left_term, one),
                    );
                    let e2 =
                        builder.apps(builder.c0(int_pow2_add), &[one, left_term, zero_le_one, ha]);
                    let e3 = builder.app2(mul_laws.int_double_mul, one, pa);
                    let e4 = builder.cong(
                        int_type,
                        int_type,
                        dbl_fn,
                        one_pa,
                        pa,
                        builder.app1(mul_laws.int_mul_one_left, pa),
                    );
                    builder.trans_chain(int_type, lhs, &[(m1, e1), (m2, e2), (m3, e3), (rhs, e4)])
                })
            })
        },
    )?;

    // 10. int_pow2_double : Π(a : Int). 0 <= a -> Id Int (int_pow2 (int_double a)) (int_mul (int_pow2 a) (int_pow2 a))
    let int_pow2_double = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                let zero = builder.c0(core.int_zero);
                let ha = builder.app2(core.int_le, zero, left_term);
                let da = builder.app1(core.int_double, left_term);
                let lhs = builder.app1(int_pow2, da);
                let pa = builder.app1(int_pow2, left_term);
                let rhs = builder.app2(core.int_mul, pa, pa);
                let concl = builder.id(int_type, lhs, rhs);
                builder.arrow(ha, concl)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                let left_term = builder.var("a");
                let zero = builder.c0(core.int_zero);
                let ha_ty = builder.app2(core.int_le, zero, left_term);
                builder.lam("ha", ha_ty, |builder| {
                    let left_term = builder.var("a");
                    let ha = builder.var("ha");
                    let da = builder.app1(core.int_double, left_term);
                    let aa = builder.app2(core.int_add, left_term, left_term);
                    let lhs = builder.app1(int_pow2, da);
                    let mid = builder.app1(int_pow2, aa);
                    let pa = builder.app1(int_pow2, left_term);
                    let rhs = builder.app2(core.int_mul, pa, pa);
                    let pow_fn = builder.c0(int_pow2);
                    let e1 = builder.cong(
                        int_type,
                        int_type,
                        pow_fn,
                        da,
                        aa,
                        builder.app1(order_laws.int_double_eq_add, left_term),
                    );
                    let e2 =
                        builder.apps(builder.c0(int_pow2_add), &[left_term, left_term, ha, ha]);
                    builder.trans(int_type, lhs, mid, rhs, e1, e2)
                })
            })
        },
    )?;

    // 11. int_pow2_odd : Π(a : Int). 0 <= a -> Id Int (int_pow2 (int_odd a)) (int_double (int_mul (int_pow2 a) (int_pow2 a)))
    let int_pow2_odd = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                let zero = builder.c0(core.int_zero);
                let ha = builder.app2(core.int_le, zero, left_term);
                let oa = builder.app1(core.int_odd, left_term);
                let lhs = builder.app1(int_pow2, oa);
                let pa = builder.app1(int_pow2, left_term);
                let papa = builder.app2(core.int_mul, pa, pa);
                let rhs = builder.app1(core.int_double, papa);
                let concl = builder.id(int_type, lhs, rhs);
                builder.arrow(ha, concl)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                let left_term = builder.var("a");
                let zero = builder.c0(core.int_zero);
                let ha_ty = builder.app2(core.int_le, zero, left_term);
                builder.lam("ha", ha_ty, |builder| {
                    let left_term = builder.var("a");
                    let ha = builder.var("ha");
                    let zero = builder.c0(core.int_zero);
                    let one = builder.c0(core.int_one);
                    let da = builder.app1(core.int_double, left_term);
                    let aa = builder.app2(core.int_add, left_term, left_term);
                    let zero_le_aa = builder.apps(
                        builder.c0(order_laws.int_add_monotone_both),
                        &[zero, left_term, zero, left_term, ha, ha],
                    );
                    let zero_le_da = builder.apps(
                        builder.c0(order_laws.int_le_subst_right),
                        &[
                            zero,
                            aa,
                            da,
                            builder.sym(
                                int_type,
                                da,
                                aa,
                                builder.app1(order_laws.int_double_eq_add, left_term),
                            ),
                            zero_le_aa,
                        ],
                    );
                    let oa = builder.app1(core.int_odd, left_term);
                    let da1 = builder.app2(core.int_add, da, one);
                    let lhs = builder.app1(int_pow2, oa);
                    let m0 = builder.app1(int_pow2, da1);
                    let pda = builder.app1(int_pow2, da);
                    let mid = builder.app1(core.int_double, pda);
                    let pa = builder.app1(int_pow2, left_term);
                    let papa = builder.app2(core.int_mul, pa, pa);
                    let rhs = builder.app1(core.int_double, papa);
                    let pow_fn = builder.c0(int_pow2);
                    let dbl_fn = builder.c0(core.int_double);
                    let e0 = builder.cong(
                        int_type,
                        int_type,
                        pow_fn,
                        oa,
                        da1,
                        builder.app1(order_laws.int_odd_eq_add, left_term),
                    );
                    let e1 = builder.apps(builder.c0(int_pow2_succ), &[da, zero_le_da]);
                    let e2 = builder.cong(
                        int_type,
                        int_type,
                        dbl_fn,
                        pda,
                        papa,
                        builder.apps(builder.c0(int_pow2_double), &[left_term, ha]),
                    );
                    builder.trans_chain(int_type, lhs, &[(m0, e0), (mid, e1), (rhs, e2)])
                })
            })
        },
    )?;

    // 12. int_pow2_mono : Π(a y : Int). 0 <= a -> a <= y -> int_le (int_pow2 a) (int_pow2 y)
    let int_pow2_mono = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let zero = builder.c0(core.int_zero);
                    let ha = builder.app2(core.int_le, zero, left_term);
                    let hay = builder.app2(core.int_le, left_term, right_term);
                    let pa = builder.app1(int_pow2, left_term);
                    let py = builder.app1(int_pow2, right_term);
                    let concl = builder.app2(core.int_le, pa, py);
                    let result_type = builder.arrow(hay, concl);
                    builder.arrow(ha, result_type)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let zero = builder.c0(core.int_zero);
                    let ha_ty = builder.app2(core.int_le, zero, left_term);
                    builder.lam("ha", ha_ty, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let hay_ty = builder.app2(core.int_le, left_term, right_term);
                        builder.lam("hay", hay_ty, |builder| {
                            // a = NonNeg ka, y = a + NonNeg d = NonNeg d + NonNeg ka = NonNeg (nat_add d ka)
                            // nat_pow2_mono d ka : int_le (nat_pow2 ka) (nat_pow2 (nat_add d ka))
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let ha = builder.var("ha");
                            let hay = builder.var("hay");
                            let ka = builder.fst(ha);
                            let ea = builder.snd(ha);
                            let witness_diff = builder.fst(hay);
                            let ed = builder.snd(hay);
                            let nka = builder.app1(core.int_nonneg, ka);
                            let nd = builder.app1(core.int_nonneg, witness_diff);
                            let zero = builder.c0(core.int_zero);
                            let z_nka = builder.app2(core.int_add, zero, nka);
                            let nka_eq_a = builder.trans(
                                int_type,
                                nka,
                                z_nka,
                                left_term,
                                builder.sym(
                                    int_type,
                                    z_nka,
                                    nka,
                                    builder.app1(order_laws.int_add_zero_left, nka),
                                ),
                                ea,
                            );
                            let d_ka = builder.app2(core.nat_add, witness_diff, ka);
                            let ndka = builder.app1(core.int_nonneg, d_ka);
                            let nd_nka = builder.app2(core.int_add, nd, nka);
                            let nka_nd = builder.app2(core.int_add, nka, nd);
                            let a_nd = builder.app2(core.int_add, left_term, nd);
                            let add_nd = builder.lam("_w", int_type, |builder| {
                                let witness = builder.var("_w");
                                let nd =
                                    builder.app1(core.int_nonneg, builder.fst(builder.var("hay")));
                                builder.app2(core.int_add, witness, nd)
                            });
                            let ndka_eq_y = builder.trans_chain(
                                int_type,
                                ndka,
                                &[
                                    (
                                        nd_nka,
                                        builder.sym(
                                            int_type,
                                            nd_nka,
                                            ndka,
                                            builder.app2(
                                                order_laws.int_add_nonneg_add,
                                                witness_diff,
                                                ka,
                                            ),
                                        ),
                                    ),
                                    (nka_nd, builder.app2(order_laws.int_add_comm, nd, nka)),
                                    (
                                        a_nd,
                                        builder.cong(
                                            int_type, int_type, add_nd, nka, left_term, nka_eq_a,
                                        ),
                                    ),
                                    (right_term, ed),
                                ],
                            );
                            let pow_fn = builder.c0(int_pow2);
                            let pka = builder.app1(int_pow2, nka);
                            let pa = builder.app1(int_pow2, left_term);
                            let pdka = builder.app1(int_pow2, ndka);
                            let py = builder.app1(int_pow2, right_term);
                            let base = builder.app2(nat_pow2_mono, witness_diff, ka);
                            let s1 = builder.apps(
                                builder.c0(order_laws.int_le_subst_left),
                                &[
                                    pka,
                                    pa,
                                    pdka,
                                    builder
                                        .cong(int_type, int_type, pow_fn, nka, left_term, nka_eq_a),
                                    base,
                                ],
                            );
                            builder.apps(
                                builder.c0(order_laws.int_le_subst_right),
                                &[
                                    pa,
                                    pdka,
                                    py,
                                    builder.cong(
                                        int_type, int_type, pow_fn, ndka, right_term, ndka_eq_y,
                                    ),
                                    s1,
                                ],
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("pa", int_type, |builder| {
                    builder.pi("sq", int_type, |builder| {
                        let left_term = builder.var("a");
                        let pa = builder.var("pa");
                        let sq = builder.var("sq");
                        let zero = builder.c0(core.int_zero);
                        let ha = builder.app2(core.int_le, zero, left_term);
                        let p2a = builder.app1(int_pow2, left_term);
                        let ih = builder.id(int_type, p2a, pa);
                        let papa = builder.app2(core.int_mul, pa, pa);
                        let emul = builder.id(int_type, papa, sq);
                        let da = builder.app1(core.int_double, left_term);
                        let p2da = builder.app1(int_pow2, da);
                        let concl = builder.id(int_type, p2da, sq);
                        let r1 = builder.arrow(emul, concl);
                        let r2 = builder.arrow(ih, r1);
                        builder.arrow(ha, r2)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("pa", int_type, |builder| {
                    builder.lam("sq", int_type, |builder| {
                        let left_term = builder.var("a");
                        let zero = builder.c0(core.int_zero);
                        let ha_ty = builder.app2(core.int_le, zero, left_term);
                        builder.lam("ha", ha_ty, |builder| {
                            let left_term = builder.var("a");
                            let pa = builder.var("pa");
                            let p2a = builder.app1(int_pow2, left_term);
                            let ih_ty = builder.id(int_type, p2a, pa);
                            builder.lam("ih", ih_ty, |builder| {
                                let pa = builder.var("pa");
                                let sq = builder.var("sq");
                                let papa = builder.app2(core.int_mul, pa, pa);
                                let emul_ty = builder.id(int_type, papa, sq);
                                builder.lam("emul", emul_ty, |builder| {
                                    let left_term = builder.var("a");
                                    let pa = builder.var("pa");
                                    let sq = builder.var("sq");
                                    let ha = builder.var("ha");
                                    let ih = builder.var("ih");
                                    let emul = builder.var("emul");
                                    let da = builder.app1(core.int_double, left_term);
                                    let p2a = builder.app1(int_pow2, left_term);
                                    let lhs = builder.app1(int_pow2, da);
                                    let m1 = builder.app2(core.int_mul, p2a, p2a);
                                    let m2 = builder.app2(core.int_mul, pa, p2a);
                                    let m3 = builder.app2(core.int_mul, pa, pa);
                                    let e1 = builder.app2(int_pow2_double, left_term, ha);
                                    let mul_r = builder.lam("_w", int_type, |builder| {
                                        let witness = builder.var("_w");
                                        let p2a = builder.app1(int_pow2, builder.var("a"));
                                        builder.app2(core.int_mul, witness, p2a)
                                    });
                                    let mul_l = builder.lam("_w", int_type, |builder| {
                                        let pa = builder.var("pa");
                                        let witness = builder.var("_w");
                                        builder.app2(core.int_mul, pa, witness)
                                    });
                                    let e2 = builder.cong(int_type, int_type, mul_r, p2a, pa, ih);
                                    let e3 = builder.cong(int_type, int_type, mul_l, p2a, pa, ih);
                                    builder.trans_chain(
                                        int_type,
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("pa", int_type, |builder| {
                    builder.pi("sq", int_type, |builder| {
                        let left_term = builder.var("a");
                        let pa = builder.var("pa");
                        let sq = builder.var("sq");
                        let zero = builder.c0(core.int_zero);
                        let ha = builder.app2(core.int_le, zero, left_term);
                        let p2a = builder.app1(int_pow2, left_term);
                        let ih = builder.id(int_type, p2a, pa);
                        let papa = builder.app2(core.int_mul, pa, pa);
                        let emul = builder.id(int_type, papa, sq);
                        let oa = builder.app1(core.int_odd, left_term);
                        let p2oa = builder.app1(int_pow2, oa);
                        let dsq = builder.app1(core.int_double, sq);
                        let concl = builder.id(int_type, p2oa, dsq);
                        let r1 = builder.arrow(emul, concl);
                        let r2 = builder.arrow(ih, r1);
                        builder.arrow(ha, r2)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("pa", int_type, |builder| {
                    builder.lam("sq", int_type, |builder| {
                        let left_term = builder.var("a");
                        let zero = builder.c0(core.int_zero);
                        let ha_ty = builder.app2(core.int_le, zero, left_term);
                        builder.lam("ha", ha_ty, |builder| {
                            let left_term = builder.var("a");
                            let pa = builder.var("pa");
                            let p2a = builder.app1(int_pow2, left_term);
                            let ih_ty = builder.id(int_type, p2a, pa);
                            builder.lam("ih", ih_ty, |builder| {
                                let pa = builder.var("pa");
                                let sq = builder.var("sq");
                                let papa = builder.app2(core.int_mul, pa, pa);
                                let emul_ty = builder.id(int_type, papa, sq);
                                builder.lam("emul", emul_ty, |builder| {
                                    let left_term = builder.var("a");
                                    let pa = builder.var("pa");
                                    let sq = builder.var("sq");
                                    let ha = builder.var("ha");
                                    let ih = builder.var("ih");
                                    let emul = builder.var("emul");
                                    let oa = builder.app1(core.int_odd, left_term);
                                    let p2a = builder.app1(int_pow2, left_term);
                                    let lhs = builder.app1(int_pow2, oa);
                                    let m1 = builder.app2(core.int_mul, p2a, p2a);
                                    let m2 = builder.app2(core.int_mul, pa, p2a);
                                    let m3 = builder.app2(core.int_mul, pa, pa);
                                    let d_m1 = builder.app1(core.int_double, m1);
                                    let dsq = builder.app1(core.int_double, sq);
                                    let e1 = builder.app2(int_pow2_odd, left_term, ha);
                                    let mul_r = builder.lam("_w", int_type, |builder| {
                                        let witness = builder.var("_w");
                                        let p2a = builder.app1(int_pow2, builder.var("a"));
                                        builder.app2(core.int_mul, witness, p2a)
                                    });
                                    let mul_l = builder.lam("_w", int_type, |builder| {
                                        let pa = builder.var("pa");
                                        let witness = builder.var("_w");
                                        builder.app2(core.int_mul, pa, witness)
                                    });
                                    let e2 = builder.cong(int_type, int_type, mul_r, p2a, pa, ih);
                                    let e3 = builder.cong(int_type, int_type, mul_l, p2a, pa, ih);
                                    let sq_eq = builder.trans_chain(
                                        int_type,
                                        m1,
                                        &[(m2, e2), (m3, e3), (sq, emul)],
                                    );
                                    let dbl_fn = builder.c0(core.int_double);
                                    let e_dbl =
                                        builder.cong(int_type, int_type, dbl_fn, m1, sq, sq_eq);
                                    builder.trans(int_type, lhs, d_m1, dsq, e1, e_dbl)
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
