// Emits checked `int_le`/`int_lt` order laws, binary numeral order steps, and divisor case splits over `GroupLaws`.

use super::group_laws::GroupLaws;
use super::*;

pub(super) fn emit_order_core_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    group_laws: GroupLaws,
) -> Option<IntegerOrderLaws> {
    let GroupLaws {
        int_succ_pred,
        int_pred_succ,
        int_step_ind,
        int_add_zero_right,
        int_add_succ_right,
        int_add_pred_right,
        int_add_zero_left,
        int_add_succ_left,
        int_add_pred_left,
        int_add_comm,
        int_add_assoc,
        int_neg_succ,
        int_neg_pred,
        int_neg_neg,
        int_add_neg_right,
        int_add_neg_left,
        int_neg_add,
        int_sub_zero,
        int_sub_self_zero,
        int_add_cancel_sub,
        int_add_right_inv,
        int_sub_right_inv,
        int_add_nonneg_add,
        int_nonneg_succ_ne_zero,
        int_add_nonneg_succ_ne_self,
    } = group_laws;
    // 26. int_le_refl : Π(a : Int). int_le a a
    let int_le_refl = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                builder.app2(core.int_le, left_term, left_term)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                let left_term = builder.var("a");
                let nat_zero_term = builder.c0(core.nat_zero);
                let remainder_term = builder.refl(int_type, left_term);
                builder.pair(nat_zero_term, remainder_term)
            })
        },
    )?;

    // 27. int_eq_to_le : Π(a y : Int). Id Int a y -> int_le a y
    let int_eq_to_le = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let eq = builder.id(int_type, left_term, right_term);
                    let le = builder.app2(core.int_le, left_term, right_term);
                    builder.arrow(eq, le)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let eq_ty = builder.id(int_type, left_term, right_term);
                    builder.lam("h", eq_ty, |builder| {
                        let nat_zero_term = builder.c0(core.nat_zero);
                        let hypothesis = builder.var("h");
                        builder.pair(nat_zero_term, hypothesis)
                    })
                })
            })
        },
    )?;

    // 28. int_lt_to_le : Π(a y : Int). int_lt a y -> int_le a y
    let int_lt_to_le = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let lt = builder.app2(core.int_lt, left_term, right_term);
                    let le = builder.app2(core.int_le, left_term, right_term);
                    builder.arrow(lt, le)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let lt_ty = builder.app2(core.int_lt, left_term, right_term);
                    builder.lam("h", lt_ty, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let hypothesis = builder.var("h");
                        let witness_nat = builder.fst(hypothesis);
                        let equality_proof = builder.snd(hypothesis);
                        let one_n = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                        let sk = builder.app1(core.nat_succ, witness_nat);
                        let nsk = builder.app1(core.int_nonneg, sk);
                        let one = builder.c0(core.int_one);
                        let nk = builder.app1(core.int_nonneg, witness_nat);
                        let one_nk = builder.app2(core.int_add, one, nk);
                        let a_nsk = builder.app2(core.int_add, left_term, nsk);
                        let a_one_nk = builder.app2(core.int_add, left_term, one_nk);
                        let a_one = builder.app2(core.int_add, left_term, one);
                        let a1_nk = builder.app2(core.int_add, a_one, nk);
                        let add_a = builder.lam("_w", int_type, |builder| {
                            let left_term = builder.var("a");
                            let witness = builder.var("_w");
                            builder.app2(core.int_add, left_term, witness)
                        });
                        let e1 = builder.cong(
                            int_type,
                            int_type,
                            add_a,
                            nsk,
                            one_nk,
                            builder.sym(
                                int_type,
                                one_nk,
                                nsk,
                                builder.app2(int_add_nonneg_add, one_n, witness_nat),
                            ),
                        );
                        let e2 = builder.sym(
                            int_type,
                            a1_nk,
                            a_one_nk,
                            builder.apps(builder.c0(int_add_assoc), &[left_term, one, nk]),
                        );
                        let eq = builder.trans_chain(
                            int_type,
                            a_nsk,
                            &[(a_one_nk, e1), (a1_nk, e2), (right_term, equality_proof)],
                        );
                        builder.pair(sk, eq)
                    })
                })
            })
        },
    )?;

    // 29. int_le_trans : Π(a y z : Int). int_le a y -> int_le y z -> int_le a z
    let int_le_trans = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let h1 = builder.app2(core.int_le, left_term, right_term);
                        let h2 = builder.app2(core.int_le, right_term, third_term);
                        let concl = builder.app2(core.int_le, left_term, third_term);
                        let result_type = builder.arrow(h2, concl);
                        builder.arrow(h1, result_type)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let h1_ty = builder.app2(core.int_le, left_term, right_term);
                        builder.lam("h1", h1_ty, |builder| {
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let h2_ty = builder.app2(core.int_le, right_term, third_term);
                            builder.lam("h2", h2_ty, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let third_term = builder.var("z");
                                let h1 = builder.var("h1");
                                let h2 = builder.var("h2");
                                let k1 = builder.fst(h1);
                                let e1 = builder.snd(h1);
                                let k2 = builder.fst(h2);
                                let e2 = builder.snd(h2);
                                let k12 = builder.app2(core.nat_add, k1, k2);
                                let nk1 = builder.app1(core.int_nonneg, k1);
                                let nk2 = builder.app1(core.int_nonneg, k2);
                                let nk12 = builder.app1(core.int_nonneg, k12);
                                let nk1_nk2 = builder.app2(core.int_add, nk1, nk2);
                                let lhs = builder.app2(core.int_add, left_term, nk12);
                                let m1 = builder.app2(core.int_add, left_term, nk1_nk2);
                                let a_nk1 = builder.app2(core.int_add, left_term, nk1);
                                let m2 = builder.app2(core.int_add, a_nk1, nk2);
                                let m3 = builder.app2(core.int_add, right_term, nk2);
                                let add_a = builder.lam("_w", int_type, |builder| {
                                    let left_term = builder.var("a");
                                    let witness = builder.var("_w");
                                    builder.app2(core.int_add, left_term, witness)
                                });
                                let add_nk2 = builder.lam("_w", int_type, |builder| {
                                    let witness = builder.var("_w");
                                    let k2 = builder.fst(builder.var("h2"));
                                    let nk2 = builder.app1(core.int_nonneg, k2);
                                    builder.app2(core.int_add, witness, nk2)
                                });
                                let s1 = builder.cong(
                                    int_type,
                                    int_type,
                                    add_a,
                                    nk12,
                                    nk1_nk2,
                                    builder.sym(
                                        int_type,
                                        nk1_nk2,
                                        nk12,
                                        builder.app2(int_add_nonneg_add, k1, k2),
                                    ),
                                );
                                let s2 = builder.sym(
                                    int_type,
                                    m2,
                                    m1,
                                    builder.apps(builder.c0(int_add_assoc), &[left_term, nk1, nk2]),
                                );
                                let s3 = builder
                                    .cong(int_type, int_type, add_nk2, a_nk1, right_term, e1);
                                let eq = builder.trans_chain(
                                    int_type,
                                    lhs,
                                    &[(m1, s1), (m2, s2), (m3, s3), (third_term, e2)],
                                );
                                builder.pair(k12, eq)
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 30. int_add_monotone : Π(a y z : Int). int_le a y -> int_le (int_add a z) (int_add y z)
    let int_add_monotone = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let order_prop = builder.app2(core.int_le, left_term, right_term);
                        let az = builder.app2(core.int_add, left_term, third_term);
                        let yz = builder.app2(core.int_add, right_term, third_term);
                        let concl = builder.app2(core.int_le, az, yz);
                        builder.arrow(order_prop, concl)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let h_ty = builder.app2(core.int_le, left_term, right_term);
                        builder.lam("h", h_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let hypothesis = builder.var("h");
                            let witness_nat = builder.fst(hypothesis);
                            let equality_proof = builder.snd(hypothesis);
                            let nk = builder.app1(core.int_nonneg, witness_nat);
                            let az = builder.app2(core.int_add, left_term, third_term);
                            let lhs = builder.app2(core.int_add, az, nk);
                            let z_nk = builder.app2(core.int_add, third_term, nk);
                            let m1 = builder.app2(core.int_add, left_term, z_nk);
                            let nk_z = builder.app2(core.int_add, nk, third_term);
                            let m2 = builder.app2(core.int_add, left_term, nk_z);
                            let a_nk = builder.app2(core.int_add, left_term, nk);
                            let m3 = builder.app2(core.int_add, a_nk, third_term);
                            let rhs = builder.app2(core.int_add, right_term, third_term);
                            let add_a = builder.lam("_w", int_type, |builder| {
                                let left_term = builder.var("a");
                                let witness = builder.var("_w");
                                builder.app2(core.int_add, left_term, witness)
                            });
                            let add_z = builder.lam("_w", int_type, |builder| {
                                let witness = builder.var("_w");
                                let third_term = builder.var("z");
                                builder.app2(core.int_add, witness, third_term)
                            });
                            let s1 = builder
                                .apps(builder.c0(int_add_assoc), &[left_term, third_term, nk]);
                            let s2 = builder.cong(
                                int_type,
                                int_type,
                                add_a,
                                z_nk,
                                nk_z,
                                builder.app2(int_add_comm, third_term, nk),
                            );
                            let s3 = builder.sym(
                                int_type,
                                m3,
                                m2,
                                builder
                                    .apps(builder.c0(int_add_assoc), &[left_term, nk, third_term]),
                            );
                            let s4 = builder.cong(
                                int_type,
                                int_type,
                                add_z,
                                a_nk,
                                right_term,
                                equality_proof,
                            );
                            let eq = builder.trans_chain(
                                int_type,
                                lhs,
                                &[(m1, s1), (m2, s2), (m3, s3), (rhs, s4)],
                            );
                            builder.pair(witness_nat, eq)
                        })
                    })
                })
            })
        },
    )?;

    // 31. int_lt_le_trans : Π(a y z : Int). int_lt a y -> int_le y z -> int_lt a z
    let int_lt_le_trans = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let h1 = builder.app2(core.int_lt, left_term, right_term);
                        let h2 = builder.app2(core.int_le, right_term, third_term);
                        let concl = builder.app2(core.int_lt, left_term, third_term);
                        let result_type = builder.arrow(h2, concl);
                        builder.arrow(h1, result_type)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let h1_ty = builder.app2(core.int_lt, left_term, right_term);
                        builder.lam("h1", h1_ty, |builder| {
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let h2_ty = builder.app2(core.int_le, right_term, third_term);
                            builder.lam("h2", h2_ty, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let third_term = builder.var("z");
                                let h1 = builder.var("h1");
                                let h2 = builder.var("h2");
                                let a1 =
                                    builder.app2(core.int_add, left_term, builder.c0(core.int_one));
                                builder.apps(
                                    builder.c0(int_le_trans),
                                    &[a1, right_term, third_term, h1, h2],
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 32. int_le_lt_trans : Π(a y z : Int). int_le a y -> int_lt y z -> int_lt a z
    let int_le_lt_trans = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let h1 = builder.app2(core.int_le, left_term, right_term);
                        let h2 = builder.app2(core.int_lt, right_term, third_term);
                        let concl = builder.app2(core.int_lt, left_term, third_term);
                        let result_type = builder.arrow(h2, concl);
                        builder.arrow(h1, result_type)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let h1_ty = builder.app2(core.int_le, left_term, right_term);
                        builder.lam("h1", h1_ty, |builder| {
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let h2_ty = builder.app2(core.int_lt, right_term, third_term);
                            builder.lam("h2", h2_ty, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let third_term = builder.var("z");
                                let h1 = builder.var("h1");
                                let h2 = builder.var("h2");
                                let one = builder.c0(core.int_one);
                                let a1 = builder.app2(core.int_add, left_term, one);
                                let y1 = builder.app2(core.int_add, right_term, one);
                                let step = builder.apps(
                                    builder.c0(int_add_monotone),
                                    &[left_term, right_term, one, h1],
                                );
                                builder
                                    .apps(builder.c0(int_le_trans), &[a1, y1, third_term, step, h2])
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 33. int_lt_trans : Π(a y z : Int). int_lt a y -> int_lt y z -> int_lt a z
    let int_lt_trans = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let h1 = builder.app2(core.int_lt, left_term, right_term);
                        let h2 = builder.app2(core.int_lt, right_term, third_term);
                        let concl = builder.app2(core.int_lt, left_term, third_term);
                        let result_type = builder.arrow(h2, concl);
                        builder.arrow(h1, result_type)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let h1_ty = builder.app2(core.int_lt, left_term, right_term);
                        builder.lam("h1", h1_ty, |builder| {
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let h2_ty = builder.app2(core.int_lt, right_term, third_term);
                            builder.lam("h2", h2_ty, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let third_term = builder.var("z");
                                let h1 = builder.var("h1");
                                let h2 = builder.var("h2");
                                let y_le_z = builder
                                    .apps(builder.c0(int_lt_to_le), &[right_term, third_term, h2]);
                                builder.apps(
                                    builder.c0(int_lt_le_trans),
                                    &[left_term, right_term, third_term, h1, y_le_z],
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 34-37. Substitution laws by IdElim
    let make_subst = |arena: &mut TermArena,
                      declarations: &mut Vec<Declaration>,
                      rel: u32,
                      left_side: bool|
     -> Option<u32> {
        push_def(
            arena,
            declarations,
            |builder| {
                let int_type = builder.c0(core.int);
                builder.pi("a", int_type, |builder| {
                    builder.pi("y", int_type, |builder| {
                        builder.pi("z", int_type, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let (eq, prem, concl) = if left_side {
                                (
                                    builder.id(int_type, left_term, right_term),
                                    builder.app2(rel, left_term, third_term),
                                    builder.app2(rel, right_term, third_term),
                                )
                            } else {
                                (
                                    builder.id(int_type, right_term, third_term),
                                    builder.app2(rel, left_term, right_term),
                                    builder.app2(rel, left_term, third_term),
                                )
                            };
                            let result_type = builder.arrow(prem, concl);
                            builder.arrow(eq, result_type)
                        })
                    })
                })
            },
            |builder| {
                let int_type = builder.c0(core.int);
                builder.lam("a", int_type, |builder| {
                    builder.lam("y", int_type, |builder| {
                        builder.lam("z", int_type, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let eq_ty = if left_side {
                                builder.id(int_type, left_term, right_term)
                            } else {
                                builder.id(int_type, right_term, third_term)
                            };
                            builder.lam("eq", eq_ty, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let third_term = builder.var("z");
                                let prem_ty = if left_side {
                                    builder.app2(rel, left_term, third_term)
                                } else {
                                    builder.app2(rel, left_term, right_term)
                                };
                                builder.lam("h", prem_ty, |builder| {
                                    let eq = builder.var("eq");
                                    let hypothesis = builder.var("h");
                                    let (from, to, pred) = if left_side {
                                        let left_term = builder.var("a");
                                        let right_term = builder.var("y");
                                        let pred = builder.lam("_w", int_type, |builder| {
                                            let witness = builder.var("_w");
                                            let third_term = builder.var("z");
                                            builder.app2(rel, witness, third_term)
                                        });
                                        (left_term, right_term, pred)
                                    } else {
                                        let right_term = builder.var("y");
                                        let third_term = builder.var("z");
                                        let pred = builder.lam("_w", int_type, |builder| {
                                            let left_term = builder.var("a");
                                            let witness = builder.var("_w");
                                            builder.app2(rel, left_term, witness)
                                        });
                                        (right_term, third_term, pred)
                                    };
                                    builder.transport(int_type, pred, from, to, eq, hypothesis)
                                })
                            })
                        })
                    })
                })
            },
        )
    };
    let int_le_subst_left = make_subst(arena, declarations, core.int_le, true)?;
    let int_le_subst_right = make_subst(arena, declarations, core.int_le, false)?;
    let int_lt_subst_left = make_subst(arena, declarations, core.int_lt, true)?;
    let int_lt_subst_right = make_subst(arena, declarations, core.int_lt, false)?;

    // 38. int_lt_irrefl : Π(a : Int). int_lt a a -> Empty
    let int_lt_irrefl = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let empty = builder.empty();
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                let order_prop = builder.app2(core.int_lt, left_term, left_term);
                builder.arrow(order_prop, empty)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                let left_term = builder.var("a");
                let h_ty = builder.app2(core.int_lt, left_term, left_term);
                builder.lam("h", h_ty, |builder| {
                    let left_term = builder.var("a");
                    let hypothesis = builder.var("h");
                    // int_lt_to_le produces witness (Succ k) with a + NonNeg (Succ k) = a!
                    let witness_nat = builder.fst(hypothesis);
                    let equality_proof = builder.snd(hypothesis);
                    let one_n = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                    let sk = builder.app1(core.nat_succ, witness_nat);
                    let nsk = builder.app1(core.int_nonneg, sk);
                    let one = builder.c0(core.int_one);
                    let nk = builder.app1(core.int_nonneg, witness_nat);
                    let one_nk = builder.app2(core.int_add, one, nk);
                    let a_nsk = builder.app2(core.int_add, left_term, nsk);
                    let a_one_nk = builder.app2(core.int_add, left_term, one_nk);
                    let a_one = builder.app2(core.int_add, left_term, one);
                    let a1_nk = builder.app2(core.int_add, a_one, nk);
                    let add_a = builder.lam("_w", int_type, |builder| {
                        let left_term = builder.var("a");
                        let witness = builder.var("_w");
                        builder.app2(core.int_add, left_term, witness)
                    });
                    let e1 = builder.cong(
                        int_type,
                        int_type,
                        add_a,
                        nsk,
                        one_nk,
                        builder.sym(
                            int_type,
                            one_nk,
                            nsk,
                            builder.app2(int_add_nonneg_add, one_n, witness_nat),
                        ),
                    );
                    let e2 = builder.sym(
                        int_type,
                        a1_nk,
                        a_one_nk,
                        builder.apps(builder.c0(int_add_assoc), &[left_term, one, nk]),
                    );
                    let eq = builder.trans_chain(
                        int_type,
                        a_nsk,
                        &[(a_one_nk, e1), (a1_nk, e2), (left_term, equality_proof)],
                    );
                    builder.apps(
                        builder.c0(int_add_nonneg_succ_ne_self),
                        &[left_term, witness_nat, eq],
                    )
                })
            })
        },
    )?;

    // 39. int_le_antisym : Π(a y : Int). int_le a y -> int_le y a -> Id Int a y
    let int_le_antisym = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let h1 = builder.app2(core.int_le, left_term, right_term);
                    let h2 = builder.app2(core.int_le, right_term, left_term);
                    let concl = builder.id(int_type, left_term, right_term);
                    let result_type = builder.arrow(h2, concl);
                    builder.arrow(h1, result_type)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let h1_ty = builder.app2(core.int_le, left_term, right_term);
                    builder.lam("h1", h1_ty, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let h2_ty = builder.app2(core.int_le, right_term, left_term);
                        builder.lam("h2", h2_ty, |builder| {
                            let h1 = builder.var("h1");
                            let k1 = builder.fst(h1);
                            let e1 = builder.snd(h1);
                            // Case-split k1 : Nat
                            let motive = builder.lam("j", nat_type, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let inner_nat = builder.var("j");
                                let nj = builder.app1(core.int_nonneg, inner_nat);
                                let lhs = builder.app2(core.int_add, left_term, nj);
                                let ej = builder.id(int_type, lhs, right_term);
                                let concl = builder.id(int_type, left_term, right_term);
                                builder.arrow(ej, concl)
                            });
                            let z_case = builder.lam(
                                "ez",
                                builder.id(int_type, builder.var("a"), builder.var("y")),
                                |builder| builder.var("ez"),
                            );
                            let s_case = builder.lam("m", nat_type, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let magnitude = builder.var("m");
                                let nm = builder.app1(core.int_nonneg, magnitude);
                                let am = builder.app2(core.int_add, left_term, nm);
                                let ih_ty = builder.arrow(
                                    builder.id(int_type, am, right_term),
                                    builder.id(int_type, left_term, right_term),
                                );
                                builder.lam("_ih", ih_ty, |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let magnitude = builder.var("m");
                                    let sm = builder.app1(core.nat_succ, magnitude);
                                    let nsm = builder.app1(core.int_nonneg, sm);
                                    let asm = builder.app2(core.int_add, left_term, nsm);
                                    let es_ty = builder.id(int_type, asm, right_term);
                                    builder.lam("es", es_ty, |builder| {
                                        let left_term = builder.var("a");
                                        let right_term = builder.var("y");
                                        let magnitude = builder.var("m");
                                        let es = builder.var("es");
                                        let h2 = builder.var("h2");
                                        let k2 = builder.fst(h2);
                                        let e2 = builder.snd(h2);
                                        let sm = builder.app1(core.nat_succ, magnitude);
                                        let mk2 = builder.app2(core.nat_add, magnitude, k2);
                                        let smk2 = builder.app1(core.nat_succ, mk2);
                                        let nsm = builder.app1(core.int_nonneg, sm);
                                        let nk2 = builder.app1(core.int_nonneg, k2);
                                        let nsmk2 = builder.app1(core.int_nonneg, smk2);
                                        let nsm_nk2 = builder.app2(core.int_add, nsm, nk2);
                                        let lhs = builder.app2(core.int_add, left_term, nsmk2);
                                        let m1 = builder.app2(core.int_add, left_term, nsm_nk2);
                                        let a_nsm = builder.app2(core.int_add, left_term, nsm);
                                        let m2 = builder.app2(core.int_add, a_nsm, nk2);
                                        let m3 = builder.app2(core.int_add, right_term, nk2);
                                        let add_a = builder.lam("_w", int_type, |builder| {
                                            let left_term = builder.var("a");
                                            let witness = builder.var("_w");
                                            builder.app2(core.int_add, left_term, witness)
                                        });
                                        let add_nk2 = builder.lam("_w", int_type, |builder| {
                                            let witness = builder.var("_w");
                                            let k2 = builder.fst(builder.var("h2"));
                                            let nk2 = builder.app1(core.int_nonneg, k2);
                                            builder.app2(core.int_add, witness, nk2)
                                        });
                                        let p1 = builder.cong(
                                            int_type,
                                            int_type,
                                            add_a,
                                            nsmk2,
                                            nsm_nk2,
                                            builder.sym(
                                                int_type,
                                                nsm_nk2,
                                                nsmk2,
                                                builder.app2(int_add_nonneg_add, sm, k2),
                                            ),
                                        );
                                        let p2 = builder.sym(
                                            int_type,
                                            m2,
                                            m1,
                                            builder.apps(
                                                builder.c0(int_add_assoc),
                                                &[left_term, nsm, nk2],
                                            ),
                                        );
                                        let p3 = builder.cong(
                                            int_type, int_type, add_nk2, a_nsm, right_term, es,
                                        );
                                        let loop_eq = builder.trans_chain(
                                            int_type,
                                            lhs,
                                            &[(m1, p1), (m2, p2), (m3, p3), (left_term, e2)],
                                        );
                                        let absurd = builder.apps(
                                            builder.c0(int_add_nonneg_succ_ne_self),
                                            &[left_term, mk2, loop_eq],
                                        );
                                        let goal = builder.id(int_type, left_term, right_term);
                                        builder.empty_elim(goal, absurd)
                                    })
                                })
                            });
                            builder.apps(nrec, &[motive, z_case, s_case, k1, e1])
                        })
                    })
                })
            })
        },
    )?;

    // 40-41. Discreteness: int_lt_to_add_one_le and int_add_one_le_to_lt (definitional identity!)
    let int_lt_to_add_one_le = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let one = builder.c0(core.int_one);
                    let a1 = builder.app2(core.int_add, left_term, one);
                    let prem = builder.app2(core.int_lt, left_term, right_term);
                    let concl = builder.app2(core.int_le, a1, right_term);
                    builder.arrow(prem, concl)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let prem = builder.app2(core.int_lt, left_term, right_term);
                    builder.lam("h", prem, |builder| builder.var("h"))
                })
            })
        },
    )?;

    let int_add_one_le_to_lt = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let one = builder.c0(core.int_one);
                    let a1 = builder.app2(core.int_add, left_term, one);
                    let prem = builder.app2(core.int_le, a1, right_term);
                    let concl = builder.app2(core.int_lt, left_term, right_term);
                    builder.arrow(prem, concl)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let one = builder.c0(core.int_one);
                    let a1 = builder.app2(core.int_add, left_term, one);
                    let prem = builder.app2(core.int_le, a1, right_term);
                    builder.lam("h", prem, |builder| builder.var("h"))
                })
            })
        },
    )?;

    // 42. int_add_monotone_both : Π(a y z w : Int). int_le a y -> int_le z w -> int_le (a + z) (y + w)
    let int_add_monotone_both = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        builder.pi("w", int_type, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let witness = builder.var("w");
                            let h1 = builder.app2(core.int_le, left_term, right_term);
                            let h2 = builder.app2(core.int_le, third_term, witness);
                            let az = builder.app2(core.int_add, left_term, third_term);
                            let yw = builder.app2(core.int_add, right_term, witness);
                            let concl = builder.app2(core.int_le, az, yw);
                            let result_type = builder.arrow(h2, concl);
                            builder.arrow(h1, result_type)
                        })
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        builder.lam("w", int_type, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let h1_ty = builder.app2(core.int_le, left_term, right_term);
                            builder.lam("h1", h1_ty, |builder| {
                                let third_term = builder.var("z");
                                let witness = builder.var("w");
                                let h2_ty = builder.app2(core.int_le, third_term, witness);
                                builder.lam("h2", h2_ty, |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let third_term = builder.var("z");
                                    let witness = builder.var("w");
                                    let h1 = builder.var("h1");
                                    let h2 = builder.var("h2");
                                    let az = builder.app2(core.int_add, left_term, third_term);
                                    let yz = builder.app2(core.int_add, right_term, third_term);
                                    let zy = builder.app2(core.int_add, third_term, right_term);
                                    let wy = builder.app2(core.int_add, witness, right_term);
                                    let yw = builder.app2(core.int_add, right_term, witness);
                                    let step1 = builder.apps(
                                        builder.c0(int_add_monotone),
                                        &[left_term, right_term, third_term, h1],
                                    );
                                    let step2_raw = builder.apps(
                                        builder.c0(int_add_monotone),
                                        &[third_term, witness, right_term, h2],
                                    );
                                    let step2_l = builder.apps(
                                        builder.c0(int_le_subst_left),
                                        &[
                                            zy,
                                            yz,
                                            wy,
                                            builder.app2(int_add_comm, third_term, right_term),
                                            step2_raw,
                                        ],
                                    );
                                    let step2 = builder.apps(
                                        builder.c0(int_le_subst_right),
                                        &[
                                            yz,
                                            wy,
                                            yw,
                                            builder.app2(int_add_comm, witness, right_term),
                                            step2_l,
                                        ],
                                    );
                                    builder
                                        .apps(builder.c0(int_le_trans), &[az, yz, yw, step1, step2])
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 43. int_sub_le_antitone : Π(x a y : Int). int_le a y -> int_le (x - y) (x - a)
    let int_sub_le_antitone = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("a", int_type, |builder| {
                    builder.pi("y", int_type, |builder| {
                        let value_term = builder.var("x");
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let order_prop = builder.app2(core.int_le, left_term, right_term);
                        let xy = builder.app2(core.int_sub, value_term, right_term);
                        let xa = builder.app2(core.int_sub, value_term, left_term);
                        let concl = builder.app2(core.int_le, xy, xa);
                        builder.arrow(order_prop, concl)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("a", int_type, |builder| {
                    builder.lam("y", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let h_ty = builder.app2(core.int_le, left_term, right_term);
                        builder.lam("h", h_ty, |builder| {
                            // From a + nk = y:
                            // (x - y) + nk = (x + (-y)) + nk
                            //   = (x + (-(a + nk))) + nk
                            //   = (x + (-a + -nk)) + nk
                            //   = ((x + -a) + -nk) + nk
                            //   = (x + -a) + (-nk + nk)
                            //   = (x + -a) + 0 = x - a
                            let value_term = builder.var("x");
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let hypothesis = builder.var("h");
                            let witness_nat = builder.fst(hypothesis);
                            let equality_proof = builder.snd(hypothesis);
                            let nk = builder.app1(core.int_nonneg, witness_nat);
                            let a_nk = builder.app2(core.int_add, left_term, nk);
                            let ny = builder.app1(core.int_neg, right_term);
                            let n_ank = builder.app1(core.int_neg, a_nk);
                            let na = builder.app1(core.int_neg, left_term);
                            let nnk = builder.app1(core.int_neg, nk);
                            let na_nnk = builder.app2(core.int_add, na, nnk);
                            let x_ny = builder.app2(core.int_add, value_term, ny);
                            let lhs = builder.app2(core.int_add, x_ny, nk);
                            let m1 = builder.app2(
                                core.int_add,
                                builder.app2(core.int_add, value_term, n_ank),
                                nk,
                            );
                            let m2 = builder.app2(
                                core.int_add,
                                builder.app2(core.int_add, value_term, na_nnk),
                                nk,
                            );
                            let x_na = builder.app2(core.int_add, value_term, na);
                            let xna_nnk = builder.app2(core.int_add, x_na, nnk);
                            let m3 = builder.app2(core.int_add, xna_nnk, nk);
                            let nnk_nk = builder.app2(core.int_add, nnk, nk);
                            let m4 = builder.app2(core.int_add, x_na, nnk_nk);
                            let zero = builder.c0(core.int_zero);
                            let m5 = builder.app2(core.int_add, x_na, zero);
                            let wrap = builder.lam("_w", int_type, |builder| {
                                let value_term = builder.var("x");
                                let witness = builder.var("_w");
                                let witness_nat = builder.fst(builder.var("h"));
                                let nk = builder.app1(core.int_nonneg, witness_nat);
                                let xw = builder.app2(core.int_add, value_term, witness);
                                builder.app2(core.int_add, xw, nk)
                            });
                            let add_nk = builder.lam("_w", int_type, |builder| {
                                let witness = builder.var("_w");
                                let witness_nat = builder.fst(builder.var("h"));
                                let nk = builder.app1(core.int_nonneg, witness_nat);
                                builder.app2(core.int_add, witness, nk)
                            });
                            let add_xna = builder.lam("_w", int_type, |builder| {
                                let value_term = builder.var("x");
                                let na = builder.app1(core.int_neg, builder.var("a"));
                                let xna = builder.app2(core.int_add, value_term, na);
                                let witness = builder.var("_w");
                                builder.app2(core.int_add, xna, witness)
                            });
                            let neg_fn = builder.c0(core.int_neg);
                            let s1 = builder.cong(
                                int_type,
                                int_type,
                                wrap,
                                ny,
                                n_ank,
                                builder.cong(
                                    int_type,
                                    int_type,
                                    neg_fn,
                                    right_term,
                                    a_nk,
                                    builder.sym(int_type, a_nk, right_term, equality_proof),
                                ),
                            );
                            let s2 = builder.cong(
                                int_type,
                                int_type,
                                wrap,
                                n_ank,
                                na_nnk,
                                builder.app2(int_neg_add, left_term, nk),
                            );
                            let s3 = builder.cong(
                                int_type,
                                int_type,
                                add_nk,
                                builder.app2(core.int_add, value_term, na_nnk),
                                xna_nnk,
                                builder.sym(
                                    int_type,
                                    xna_nnk,
                                    builder.app2(core.int_add, value_term, na_nnk),
                                    builder.apps(builder.c0(int_add_assoc), &[value_term, na, nnk]),
                                ),
                            );
                            let s4 = builder.apps(builder.c0(int_add_assoc), &[x_na, nnk, nk]);
                            let s5 = builder.cong(
                                int_type,
                                int_type,
                                add_xna,
                                nnk_nk,
                                zero,
                                builder.app1(int_add_neg_left, nk),
                            );
                            let s6 = builder.app1(int_add_zero_right, x_na);
                            let eq = builder.trans_chain(
                                int_type,
                                lhs,
                                &[(m1, s1), (m2, s2), (m3, s3), (m4, s4), (m5, s5), (x_na, s6)],
                            );
                            builder.pair(witness_nat, eq)
                        })
                    })
                })
            })
        },
    )?;

    // 44. int_sub_antitone : Π(x a y : Int). int_lt a y -> int_lt (x - y) (x - a)
    let int_sub_antitone = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("a", int_type, |builder| {
                    builder.pi("y", int_type, |builder| {
                        let value_term = builder.var("x");
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let order_prop = builder.app2(core.int_lt, left_term, right_term);
                        let xy = builder.app2(core.int_sub, value_term, right_term);
                        let xa = builder.app2(core.int_sub, value_term, left_term);
                        let concl = builder.app2(core.int_lt, xy, xa);
                        builder.arrow(order_prop, concl)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("a", int_type, |builder| {
                    builder.lam("y", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let h_ty = builder.app2(core.int_lt, left_term, right_term);
                        builder.lam("h", h_ty, |builder| {
                            // From a + 1 <= y: x - y <= x - (a + 1), so (x - y) + 1 <= (x - (a + 1)) + 1 = x - a!
                            let value_term = builder.var("x");
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let hypothesis = builder.var("h");
                            let one = builder.c0(core.int_one);
                            let a1 = builder.app2(core.int_add, left_term, one);
                            let xy = builder.app2(core.int_sub, value_term, right_term);
                            let xa1 = builder.app2(core.int_sub, value_term, a1);
                            let step1 = builder.apps(
                                builder.c0(int_sub_le_antitone),
                                &[value_term, a1, right_term, hypothesis],
                            );
                            let step2 =
                                builder.apps(builder.c0(int_add_monotone), &[xy, xa1, one, step1]);
                            // Now show xa1 + 1 = x - a!
                            let na = builder.app1(core.int_neg, left_term);
                            let n1 = builder.app1(core.int_neg, one);
                            let na1 = builder.app1(core.int_neg, a1);
                            let na_n1 = builder.app2(core.int_add, na, n1);
                            let x_na = builder.app2(core.int_add, value_term, na);
                            let xa1_1 = builder.app2(core.int_add, xa1, one);
                            let m1 = builder.app2(
                                core.int_add,
                                builder.app2(core.int_add, value_term, na_n1),
                                one,
                            );
                            let xna_n1 = builder.app2(core.int_add, x_na, n1);
                            let m2 = builder.app2(core.int_add, xna_n1, one);
                            let n1_1 = builder.app2(core.int_add, n1, one);
                            let m3 = builder.app2(core.int_add, x_na, n1_1);
                            let zero = builder.c0(core.int_zero);
                            let m4 = builder.app2(core.int_add, x_na, zero);
                            let wrap = builder.lam("_w", int_type, |builder| {
                                let value_term = builder.var("x");
                                let witness = builder.var("_w");
                                let one = builder.c0(core.int_one);
                                builder.app2(
                                    core.int_add,
                                    builder.app2(core.int_add, value_term, witness),
                                    one,
                                )
                            });
                            let add_1 = builder.lam("_w", int_type, |builder| {
                                let witness = builder.var("_w");
                                let one = builder.c0(core.int_one);
                                builder.app2(core.int_add, witness, one)
                            });
                            let add_xna = builder.lam("_w", int_type, |builder| {
                                let value_term = builder.var("x");
                                let na = builder.app1(core.int_neg, builder.var("a"));
                                let xna = builder.app2(core.int_add, value_term, na);
                                let witness = builder.var("_w");
                                builder.app2(core.int_add, xna, witness)
                            });
                            let e1 = builder.cong(
                                int_type,
                                int_type,
                                wrap,
                                na1,
                                na_n1,
                                builder.app2(int_neg_add, left_term, one),
                            );
                            let e2 = builder.cong(
                                int_type,
                                int_type,
                                add_1,
                                builder.app2(core.int_add, value_term, na_n1),
                                xna_n1,
                                builder.sym(
                                    int_type,
                                    xna_n1,
                                    builder.app2(core.int_add, value_term, na_n1),
                                    builder.apps(builder.c0(int_add_assoc), &[value_term, na, n1]),
                                ),
                            );
                            let e3 = builder.apps(builder.c0(int_add_assoc), &[x_na, n1, one]);
                            let e4 = builder.cong(
                                int_type,
                                int_type,
                                add_xna,
                                n1_1,
                                zero,
                                builder.app1(int_add_neg_left, one),
                            );
                            let e5 = builder.app1(int_add_zero_right, x_na);
                            let eq = builder.trans_chain(
                                int_type,
                                xa1_1,
                                &[(m1, e1), (m2, e2), (m3, e3), (m4, e4), (x_na, e5)],
                            );
                            let xy1 = builder.app2(core.int_add, xy, one);
                            builder.apps(
                                builder.c0(int_le_subst_right),
                                &[xy1, xa1_1, x_na, eq, step2],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 45. int_sub_monotone_antitone : Π(a y z w : Int). a <= y -> w <= z -> (a - z) <= (y - w)
    let int_sub_monotone_antitone = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        builder.pi("w", int_type, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let witness = builder.var("w");
                            let h1 = builder.app2(core.int_le, left_term, right_term);
                            let h2 = builder.app2(core.int_le, witness, third_term);
                            let az = builder.app2(core.int_sub, left_term, third_term);
                            let yw = builder.app2(core.int_sub, right_term, witness);
                            let concl = builder.app2(core.int_le, az, yw);
                            let result_type = builder.arrow(h2, concl);
                            builder.arrow(h1, result_type)
                        })
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        builder.lam("w", int_type, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let h1_ty = builder.app2(core.int_le, left_term, right_term);
                            builder.lam("h1", h1_ty, |builder| {
                                let third_term = builder.var("z");
                                let witness = builder.var("w");
                                let h2_ty = builder.app2(core.int_le, witness, third_term);
                                builder.lam("h2", h2_ty, |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let third_term = builder.var("z");
                                    let witness = builder.var("w");
                                    let h1 = builder.var("h1");
                                    let h2 = builder.var("h2");
                                    let nz = builder.app1(core.int_neg, third_term);
                                    let az = builder.app2(core.int_sub, left_term, third_term);
                                    let yz = builder.app2(core.int_sub, right_term, third_term);
                                    let yw = builder.app2(core.int_sub, right_term, witness);
                                    let step1 = builder.apps(
                                        builder.c0(int_add_monotone),
                                        &[left_term, right_term, nz, h1],
                                    );
                                    let step2 = builder.apps(
                                        builder.c0(int_sub_le_antitone),
                                        &[right_term, witness, third_term, h2],
                                    );
                                    builder
                                        .apps(builder.c0(int_le_trans), &[az, yz, yw, step1, step2])
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 46. int_sub_cancel_add_left : Π(a y z : Int). (a + z) <= y -> a <= (y - z)
    let int_sub_cancel_add_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let az = builder.app2(core.int_add, left_term, third_term);
                        let order_prop = builder.app2(core.int_le, az, right_term);
                        let yz = builder.app2(core.int_sub, right_term, third_term);
                        let concl = builder.app2(core.int_le, left_term, yz);
                        builder.arrow(order_prop, concl)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let az = builder.app2(core.int_add, left_term, third_term);
                        let h_ty = builder.app2(core.int_le, az, right_term);
                        builder.lam("h", h_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let hypothesis = builder.var("h");
                            let az = builder.app2(core.int_add, left_term, third_term);
                            let nz = builder.app1(core.int_neg, third_term);
                            let yz = builder.app2(core.int_sub, right_term, third_term);
                            let az_nz = builder.app2(core.int_add, az, nz);
                            let step = builder.apps(
                                builder.c0(int_add_monotone),
                                &[az, right_term, nz, hypothesis],
                            );
                            let a_eq = builder.apps(
                                builder.c0(int_add_right_inv),
                                &[left_term, third_term, az, builder.refl(int_type, az)],
                            );
                            let eq = builder.sym(int_type, left_term, az_nz, a_eq);
                            builder.apps(
                                builder.c0(int_le_subst_left),
                                &[az_nz, left_term, yz, eq, step],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 47. int_sub_cancel_add_right : Π(a y z : Int). y <= (a + z) -> (y - z) <= a
    let int_sub_cancel_add_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    builder.pi("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let az = builder.app2(core.int_add, left_term, third_term);
                        let order_prop = builder.app2(core.int_le, right_term, az);
                        let yz = builder.app2(core.int_sub, right_term, third_term);
                        let concl = builder.app2(core.int_le, yz, left_term);
                        builder.arrow(order_prop, concl)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.lam("z", int_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let third_term = builder.var("z");
                        let az = builder.app2(core.int_add, left_term, third_term);
                        let h_ty = builder.app2(core.int_le, right_term, az);
                        builder.lam("h", h_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let third_term = builder.var("z");
                            let hypothesis = builder.var("h");
                            let az = builder.app2(core.int_add, left_term, third_term);
                            let nz = builder.app1(core.int_neg, third_term);
                            let yz = builder.app2(core.int_sub, right_term, third_term);
                            let az_nz = builder.app2(core.int_add, az, nz);
                            let step = builder.apps(
                                builder.c0(int_add_monotone),
                                &[right_term, az, nz, hypothesis],
                            );
                            let a_eq = builder.apps(
                                builder.c0(int_add_right_inv),
                                &[left_term, third_term, az, builder.refl(int_type, az)],
                            );
                            let eq = builder.sym(int_type, left_term, az_nz, a_eq);
                            builder.apps(
                                builder.c0(int_le_subst_right),
                                &[yz, az_nz, left_term, eq, step],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 48-52. Binary numeral laws
    let int_double_zero = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let int_zero_term = builder.c0(core.int_zero);
            let dz = builder.app1(core.int_double, int_zero_term);
            builder.id(int_type, dz, int_zero_term)
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let int_zero_term = builder.c0(core.int_zero);
            builder.refl(int_type, int_zero_term)
        },
    )?;

    let int_negate_zero = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let int_zero_term = builder.c0(core.int_zero);
            let nz = builder.app1(core.int_neg, int_zero_term);
            builder.id(int_type, nz, int_zero_term)
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let int_zero_term = builder.c0(core.int_zero);
            builder.refl(int_type, int_zero_term)
        },
    )?;

    // Helper: nat_add_succ_right : Π(a y : Nat). Id Nat (nat_add a (Succ y)) (Succ (nat_add a y))
    let nat_add_succ_right = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("a", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let sy = builder.app1(core.nat_succ, right_term);
                    let lhs = builder.app2(core.nat_add, left_term, sy);
                    let ay = builder.app2(core.nat_add, left_term, right_term);
                    let rhs = builder.app1(core.nat_succ, ay);
                    builder.id(nat_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("a", nat_type, |builder| {
                builder.pi("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let sy = builder.app1(core.nat_succ, right_term);
                    let lhs = builder.app2(core.nat_add, left_term, sy);
                    let ay = builder.app2(core.nat_add, left_term, right_term);
                    let rhs = builder.app1(core.nat_succ, ay);
                    builder.id(nat_type, lhs, rhs)
                })
            });
            let zero_case = builder.lam("y", nat_type, |builder| {
                let sy = builder.app1(core.nat_succ, builder.var("y"));
                builder.refl(nat_type, sy)
            });
            let succ_case = builder.lam("m", nat_type, |builder| {
                let ih_ty = builder.pi("y", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let right_term = builder.var("y");
                    let sy = builder.app1(core.nat_succ, right_term);
                    let lhs = builder.app2(core.nat_add, magnitude, sy);
                    let my = builder.app2(core.nat_add, magnitude, right_term);
                    let rhs = builder.app1(core.nat_succ, my);
                    builder.id(nat_type, lhs, rhs)
                });
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("y", nat_type, |builder| {
                        let magnitude = builder.var("m");
                        let ih = builder.var("ih");
                        let right_term = builder.var("y");
                        let sy = builder.app1(core.nat_succ, right_term);
                        let m_sy = builder.app2(core.nat_add, magnitude, sy);
                        let s_my = builder.app1(
                            core.nat_succ,
                            builder.app2(core.nat_add, magnitude, right_term),
                        );
                        let succ_fn = builder.c0(core.nat_succ);
                        builder.cong(
                            nat_type,
                            nat_type,
                            succ_fn,
                            m_sy,
                            s_my,
                            builder.apps(ih, &[right_term]),
                        )
                    })
                })
            });
            builder.lam("a", nat_type, |builder| {
                let left_term = builder.var("a");
                builder.apps(nrec, &[motive, zero_case, succ_case, left_term])
            })
        },
    )?;

    // Helper: nat_double_eq_add : Π(k : Nat). Id Nat (nat_double k) (nat_add k k)
    let nat_double_eq_add = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.pi("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let dk = builder.app1(core.nat_double, step_nat);
                let kk = builder.app2(core.nat_add, step_nat, step_nat);
                builder.id(nat_type, dk, kk)
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let dk = builder.app1(core.nat_double, step_nat);
                let kk = builder.app2(core.nat_add, step_nat, step_nat);
                builder.id(nat_type, dk, kk)
            });
            let nat_zero_term = builder.refl(nat_type, builder.c0(core.nat_zero));
            let succ_case = builder.lam("m", nat_type, |builder| {
                let magnitude = builder.var("m");
                let dm = builder.app1(core.nat_double, magnitude);
                let mm = builder.app2(core.nat_add, magnitude, magnitude);
                let ih_ty = builder.id(nat_type, dm, mm);
                builder.lam("ih", ih_ty, |builder| {
                    let magnitude = builder.var("m");
                    let ih = builder.var("ih");
                    let dm = builder.app1(core.nat_double, magnitude);
                    let mm = builder.app2(core.nat_add, magnitude, magnitude);
                    let sm = builder.app1(core.nat_succ, magnitude);
                    let sdm = builder.app1(core.nat_succ, dm);
                    let smm = builder.app1(core.nat_succ, mm);
                    let m_sm = builder.app2(core.nat_add, magnitude, sm);
                    let succ_fn = builder.c0(core.nat_succ);
                    let e1 = builder.cong(nat_type, nat_type, succ_fn, dm, mm, ih);
                    let e2 = builder.sym(
                        nat_type,
                        m_sm,
                        smm,
                        builder.app2(nat_add_succ_right, magnitude, magnitude),
                    );
                    let inner = builder.trans(nat_type, sdm, smm, m_sm, e1, e2);
                    builder.cong(nat_type, nat_type, succ_fn, sdm, m_sm, inner)
                })
            });
            builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                builder.apps(nrec, &[motive, nat_zero_term, succ_case, step_nat])
            })
        },
    )?;

    // int_double_eq_add : Π(x : Int). Id Int (int_double x) (int_add x x)
    let int_double_eq_add = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let dx = builder.app1(core.int_double, value_term);
                let xx = builder.app2(core.int_add, value_term, value_term);
                builder.id(int_type, dx, xx)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            let imotive = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let dx = builder.app1(core.int_double, value_term);
                let xx = builder.app2(core.int_add, value_term, value_term);
                builder.id(int_type, dx, xx)
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let dk = builder.app1(core.nat_double, step_nat);
                let kk = builder.app2(core.nat_add, step_nat, step_nat);
                let lhs = builder.app1(core.int_nonneg, dk);
                let mid = builder.app1(core.int_nonneg, kk);
                let nk = builder.app1(core.int_nonneg, step_nat);
                let rhs = builder.app2(core.int_add, nk, nk);
                let nonneg_fn = builder.c0(core.int_nonneg);
                let e1 = builder.cong(
                    nat_type,
                    int_type,
                    nonneg_fn,
                    dk,
                    kk,
                    builder.app1(nat_double_eq_add, step_nat),
                );
                let e2 = builder.sym(
                    int_type,
                    rhs,
                    mid,
                    builder.app2(int_add_nonneg_add, step_nat, step_nat),
                );
                builder.trans(int_type, lhs, mid, rhs, e1, e2)
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nmotive = builder.lam("j", nat_type, |builder| {
                    let inner_nat = builder.var("j");
                    let nj = builder.app1(core.int_negsucc, inner_nat);
                    let dj = builder.app1(core.int_double, nj);
                    let jj = builder.app2(core.int_add, nj, nj);
                    builder.id(int_type, dj, jj)
                });
                let zero_case = builder.refl(int_type, builder.c0(core.int_neg_two));
                let succ_case = builder.lam("m", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let nm = builder.app1(core.int_negsucc, magnitude);
                    let dm = builder.app1(core.int_double, nm);
                    let mm = builder.app2(core.int_add, nm, nm);
                    let ih_ty = builder.id(int_type, dm, mm);
                    builder.lam("ih", ih_ty, |builder| {
                        let magnitude = builder.var("m");
                        let ih = builder.var("ih");
                        let sm = builder.app1(core.nat_succ, magnitude);
                        let nm = builder.app1(core.int_negsucc, magnitude);
                        let nsm = builder.app1(core.int_negsucc, sm);
                        let dm = builder.app1(core.int_double, nm);
                        let mm = builder.app2(core.int_add, nm, nm);
                        let nm_nsm = builder.app2(core.int_add, nm, nsm);
                        let lhs = builder.app1(core.int_pred, builder.app1(core.int_pred, dm));
                        let m1 = builder.app1(core.int_pred, builder.app1(core.int_pred, mm));
                        let m2 = builder.app1(core.int_pred, nm_nsm);
                        let rhs = builder.app2(core.int_add, nsm, nsm);
                        let pred2 = builder.lam("_w", int_type, |builder| {
                            let witness = builder.var("_w");
                            builder.app1(core.int_pred, builder.app1(core.int_pred, witness))
                        });
                        let pred_fn = builder.c0(core.int_pred);
                        let e1 = builder.cong(int_type, int_type, pred2, dm, mm, ih);
                        let e2 = builder.cong(
                            int_type,
                            int_type,
                            pred_fn,
                            builder.app1(core.int_pred, mm),
                            nm_nsm,
                            builder.sym(
                                int_type,
                                nm_nsm,
                                builder.app1(core.int_pred, mm),
                                builder.app2(int_add_pred_right, nm, nm),
                            ),
                        );
                        let e3 = builder.sym(
                            int_type,
                            rhs,
                            m2,
                            builder.app2(int_add_pred_left, nm, nsm),
                        );
                        builder.trans_chain(int_type, lhs, &[(m1, e1), (m2, e2), (rhs, e3)])
                    })
                });
                builder.apps(nrec, &[nmotive, zero_case, succ_case, step_nat])
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[imotive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // int_odd_eq_add : Π(x : Int). Id Int (int_odd x) (int_add (int_double x) int_one)
    let int_odd_eq_add = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let ox = builder.app1(core.int_odd, value_term);
                let dx = builder.app1(core.int_double, value_term);
                let rhs = builder.app2(core.int_add, dx, builder.c0(core.int_one));
                builder.id(int_type, ox, rhs)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let imotive = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let ox = builder.app1(core.int_odd, value_term);
                let dx = builder.app1(core.int_double, value_term);
                let rhs = builder.app2(core.int_add, dx, builder.c0(core.int_one));
                builder.id(int_type, ox, rhs)
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let dk = builder.app1(core.nat_double, step_nat);
                let sdk = builder.app1(core.nat_succ, dk);
                let signed_value = builder.app1(core.int_nonneg, sdk);
                builder.refl(int_type, signed_value)
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let dk = builder.app1(core.nat_double, step_nat);
                let signed_value = builder.app1(core.int_negsucc, dk);
                builder.refl(int_type, signed_value)
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[imotive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // int_even_before_odd : Π(x : Int). int_lt (int_double x) (int_odd x)
    let int_even_before_odd = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let dx = builder.app1(core.int_double, value_term);
                let ox = builder.app1(core.int_odd, value_term);
                builder.app2(core.int_lt, dx, ox)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let dx = builder.app1(core.int_double, value_term);
                let ox = builder.app1(core.int_odd, value_term);
                let dx1 = builder.app2(core.int_add, dx, builder.c0(core.int_one));
                let eq = builder.sym(int_type, ox, dx1, builder.app1(int_odd_eq_add, value_term));
                builder.apps(builder.c0(int_eq_to_le), &[dx1, ox, eq])
            })
        },
    )?;

    // int_odd_before_next_even : Π(x y : Int). int_lt x y -> int_lt (int_odd x) (int_double y)
    let int_odd_before_next_even = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let order_prop = builder.app2(core.int_lt, value_term, right_term);
                    let ox = builder.app1(core.int_odd, value_term);
                    let dy = builder.app1(core.int_double, right_term);
                    let concl = builder.app2(core.int_lt, ox, dy);
                    builder.arrow(order_prop, concl)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let h_ty = builder.app2(core.int_lt, value_term, right_term);
                    builder.lam("h", h_ty, |builder| {
                        // h : x + 1 <= y
                        // By int_add_monotone_both: (x + 1) + (x + 1) <= y + y.
                        // Show ((x + x) + 1) + 1 = (x + 1) + (x + 1), then rewrite
                        // (x + x) + 1 = int_odd x and y + y = int_double y.
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        let hypothesis = builder.var("h");
                        let one = builder.c0(core.int_one);
                        let x1 = builder.app2(core.int_add, value_term, one);
                        let sum_x1 = builder.app2(core.int_add, x1, x1);
                        let yy = builder.app2(core.int_add, right_term, right_term);
                        let bound = builder.apps(
                            builder.c0(int_add_monotone_both),
                            &[x1, right_term, x1, right_term, hypothesis, hypothesis],
                        );
                        let xx = builder.app2(core.int_add, value_term, value_term);
                        let xx1 = builder.app2(core.int_add, xx, one);
                        let lhs_goal = builder.app2(core.int_add, xx1, one);
                        let x1_x = builder.app2(core.int_add, x1, value_term);
                        let m1 = builder.app2(core.int_add, x1_x, one);
                        let one_x = builder.app2(core.int_add, one, value_term);
                        let x_one_x = builder.app2(core.int_add, value_term, one_x);
                        let x_x1 = builder.app2(core.int_add, value_term, x1);
                        let add_x = builder.lam("_w", int_type, |builder| {
                            let value_term = builder.var("x");
                            let witness = builder.var("_w");
                            builder.app2(core.int_add, value_term, witness)
                        });
                        let add_1 = builder.lam("_w", int_type, |builder| {
                            let witness = builder.var("_w");
                            let one = builder.c0(core.int_one);
                            builder.app2(core.int_add, witness, one)
                        });
                        let e_inner = builder.trans_chain(
                            int_type,
                            x1_x,
                            &[
                                (
                                    x_one_x,
                                    builder.apps(
                                        builder.c0(int_add_assoc),
                                        &[value_term, one, value_term],
                                    ),
                                ),
                                (
                                    x_x1,
                                    builder.cong(
                                        int_type,
                                        int_type,
                                        add_x,
                                        one_x,
                                        x1,
                                        builder.app2(int_add_comm, one, value_term),
                                    ),
                                ),
                                (
                                    xx1,
                                    builder.sym(
                                        int_type,
                                        xx1,
                                        x_x1,
                                        builder.apps(
                                            builder.c0(int_add_assoc),
                                            &[value_term, value_term, one],
                                        ),
                                    ),
                                ),
                            ],
                        );
                        let eq = builder.trans(
                            int_type,
                            sum_x1,
                            m1,
                            lhs_goal,
                            builder.sym(
                                int_type,
                                m1,
                                sum_x1,
                                builder.apps(builder.c0(int_add_assoc), &[x1, value_term, one]),
                            ),
                            builder.cong(int_type, int_type, add_1, x1_x, xx1, e_inner),
                        );
                        let lt_add = builder.apps(
                            builder.c0(int_le_subst_left),
                            &[sum_x1, lhs_goal, yy, eq, bound],
                        );
                        let dx = builder.app1(core.int_double, value_term);
                        let dx1 = builder.app2(core.int_add, dx, one);
                        let ox = builder.app1(core.int_odd, value_term);
                        let dy = builder.app1(core.int_double, right_term);
                        let ox_eq_xx1 = builder.trans(
                            int_type,
                            ox,
                            dx1,
                            xx1,
                            builder.app1(int_odd_eq_add, value_term),
                            builder.cong(
                                int_type,
                                int_type,
                                add_1,
                                dx,
                                xx,
                                builder.app1(int_double_eq_add, value_term),
                            ),
                        );
                        let xx1_eq_ox = builder.sym(int_type, ox, xx1, ox_eq_xx1);
                        let yy_eq_dy = builder.sym(
                            int_type,
                            dy,
                            yy,
                            builder.app1(int_double_eq_add, right_term),
                        );
                        let step_l = builder.apps(
                            builder.c0(int_lt_subst_left),
                            &[xx1, ox, yy, xx1_eq_ox, lt_add],
                        );
                        builder.apps(
                            builder.c0(int_lt_subst_right),
                            &[ox, yy, dy, yy_eq_dy, step_l],
                        )
                    })
                })
            })
        },
    )?;

    // int_negate_order : Π(x y : Int). int_lt x y -> int_lt (int_neg y) (int_neg x)
    let int_negate_order = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let order_prop = builder.app2(core.int_lt, value_term, right_term);
                    let ny = builder.app1(core.int_neg, right_term);
                    let nx = builder.app1(core.int_neg, value_term);
                    let concl = builder.app2(core.int_lt, ny, nx);
                    builder.arrow(order_prop, concl)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let h_ty = builder.app2(core.int_lt, value_term, right_term);
                    builder.lam("h", h_ty, |builder| {
                        // int_sub_antitone 0 x y h : 0 - y < 0 - x, and 0 + (-a) = -a!
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        let hypothesis = builder.var("h");
                        let int_zero_term = builder.c0(core.int_zero);
                        let sub_y = builder.app2(core.int_sub, int_zero_term, right_term);
                        let sub_x = builder.app2(core.int_sub, int_zero_term, value_term);
                        let ny = builder.app1(core.int_neg, right_term);
                        let nx = builder.app1(core.int_neg, value_term);
                        let raw = builder.apps(
                            builder.c0(int_sub_antitone),
                            &[int_zero_term, value_term, right_term, hypothesis],
                        );
                        let s1 = builder.apps(
                            builder.c0(int_lt_subst_left),
                            &[sub_y, ny, sub_x, builder.app1(int_add_zero_left, ny), raw],
                        );
                        builder.apps(
                            builder.c0(int_lt_subst_right),
                            &[ny, sub_x, nx, builder.app1(int_add_zero_left, nx), s1],
                        )
                    })
                })
            })
        },
    )?;

    // 53. int_divisor_case_split : Π(d : Int). (d <= -2) + (d = -1) + (d = 0) + (1 <= d)
    // Helper lemma: Π(k : Nat). Id Int (int_add (NegSucc (Succ k)) (NonNeg k)) (NegSucc (Succ Zero))
    let negsucc_succ_add_nat = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            builder.pi("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let sk = builder.app1(core.nat_succ, step_nat);
                let nsk = builder.app1(core.int_negsucc, sk);
                let nk = builder.app1(core.int_nonneg, step_nat);
                let lhs = builder.app2(core.int_add, nsk, nk);
                let m2 = builder.c0(core.int_neg_two);
                builder.id(int_type, lhs, m2)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let sk = builder.app1(core.nat_succ, step_nat);
                let nsk = builder.app1(core.int_negsucc, sk);
                let nk = builder.app1(core.int_nonneg, step_nat);
                let lhs = builder.app2(core.int_add, nsk, nk);
                let m2 = builder.c0(core.int_neg_two);
                builder.id(int_type, lhs, m2)
            });
            let zero_case = {
                let m2 = builder.c0(core.int_neg_two);
                builder.refl(int_type, m2)
            };
            let succ_case = builder.lam("m", nat_type, |builder| {
                let magnitude = builder.var("m");
                let sm = builder.app1(core.nat_succ, magnitude);
                let nsm = builder.app1(core.int_negsucc, sm);
                let nm = builder.app1(core.int_nonneg, magnitude);
                let lhs = builder.app2(core.int_add, nsm, nm);
                let m2 = builder.c0(core.int_neg_two);
                let ih_ty = builder.id(int_type, lhs, m2);
                builder.lam("ih", ih_ty, |builder| {
                    // NegSucc (Succ (Succ m)) + NonNeg (Succ m)
                    // = int_pred (NegSucc (Succ m)) + int_succ (NonNeg m)
                    // = int_pred (NegSucc (Succ m) + int_succ (NonNeg m))   [add_pred_left]
                    // = int_pred (int_succ (NegSucc (Succ m) + NonNeg m))   [cong pred (add_succ_right)]
                    // = NegSucc (Succ m) + NonNeg m                         [pred_succ]
                    // = -2                                                  [ih]
                    let magnitude = builder.var("m");
                    let ih = builder.var("ih");
                    let sm = builder.app1(core.nat_succ, magnitude);
                    let ssm = builder.app1(core.nat_succ, sm);
                    let nsm = builder.app1(core.int_negsucc, sm);
                    let nssm = builder.app1(core.int_negsucc, ssm);
                    let nm = builder.app1(core.int_nonneg, magnitude);
                    let p_sm = builder.app1(core.int_nonneg, sm);
                    let lhs = builder.app2(core.int_add, nssm, p_sm);
                    let nsm_psm = builder.app2(core.int_add, nsm, p_sm);
                    let mid1 = builder.app1(core.int_pred, nsm_psm);
                    let nsm_nm = builder.app2(core.int_add, nsm, nm);
                    let s_nsm_nm = builder.app1(core.int_succ, nsm_nm);
                    let mid2 = builder.app1(core.int_pred, s_nsm_nm);
                    let m2 = builder.c0(core.int_neg_two);
                    let pred_fn = builder.c0(core.int_pred);
                    let e1 = builder.app2(int_add_pred_left, nsm, p_sm);
                    let e2 = builder.cong(
                        int_type,
                        int_type,
                        pred_fn,
                        nsm_psm,
                        s_nsm_nm,
                        builder.app2(int_add_succ_right, nsm, nm),
                    );
                    let e3 = builder.app1(int_pred_succ, nsm_nm);
                    builder.trans_chain(
                        int_type,
                        lhs,
                        &[(mid1, e1), (mid2, e2), (nsm_nm, e3), (m2, ih)],
                    )
                })
            });
            builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                builder.apps(nrec, &[motive, zero_case, succ_case, step_nat])
            })
        },
    )?;

    let int_divisor_case_split = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("d", int_type, |builder| {
                let divisor = builder.var("d");
                let int_zero_term = builder.c0(core.int_zero);
                let one = builder.c0(core.int_one);
                let m1 = builder.c0(core.int_neg_one);
                let m2 = builder.c0(core.int_neg_two);
                let cm2 = builder.app2(core.int_le, divisor, m2);
                let cm1 = builder.id(int_type, divisor, m1);
                let c0 = builder.id(int_type, divisor, int_zero_term);
                let c1 = builder.app2(core.int_le, one, divisor);
                let inner = builder.tagged_sum(c0, c1);
                let mid = builder.tagged_sum(cm1, inner);
                builder.tagged_sum(cm2, mid)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            let case_ty = |builder: &Builder<'_>, divisor: TermHandle| {
                let int_zero_term = builder.c0(core.int_zero);
                let one = builder.c0(core.int_one);
                let m1 = builder.c0(core.int_neg_one);
                let m2 = builder.c0(core.int_neg_two);
                let cm2 = builder.app2(core.int_le, divisor, m2);
                let cm1 = builder.id(int_type, divisor, m1);
                let c0 = builder.id(int_type, divisor, int_zero_term);
                let c1 = builder.app2(core.int_le, one, divisor);
                let inner = builder.tagged_sum(c0, c1);
                let mid = builder.tagged_sum(cm1, inner);
                builder.tagged_sum(cm2, mid)
            };
            let imotive = builder.lam("d", int_type, |builder| {
                let divisor = builder.var("d");
                case_ty(builder, divisor)
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nmotive = builder.lam("j", nat_type, |builder| {
                    let inner_nat = builder.var("j");
                    let nj = builder.app1(core.int_nonneg, inner_nat);
                    case_ty(builder, nj)
                });
                let z_case = {
                    let iz = builder.c0(core.int_zero);
                    let remainder_term = builder.refl(int_type, iz);
                    let t0 = builder.two_zero();
                    let t1 = builder.two_one();
                    let p1 = builder.pair(t0, remainder_term);
                    let p2 = builder.pair(t1, p1);
                    let target = case_ty(builder, iz);
                    builder.ascribe(target, builder.pair(t1, p2))
                };
                let s_case = builder.lam("m", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let nm = builder.app1(core.int_nonneg, magnitude);
                    let ih_ty = case_ty(builder, nm);
                    builder.lam("_ih", ih_ty, |builder| {
                        let magnitude = builder.var("m");
                        let sm = builder.app1(core.nat_succ, magnitude);
                        let nsm = builder.app1(core.int_nonneg, sm);
                        let one_n = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
                        let eq = builder.app2(int_add_nonneg_add, one_n, magnitude);
                        let le = builder.pair(magnitude, eq);
                        let t1 = builder.two_one();
                        let p1 = builder.pair(t1, le);
                        let p2 = builder.pair(t1, p1);
                        let target = case_ty(builder, nsm);
                        builder.ascribe(target, builder.pair(t1, p2))
                    })
                });
                builder.apps(nrec, &[nmotive, z_case, s_case, step_nat])
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nmotive = builder.lam("j", nat_type, |builder| {
                    let inner_nat = builder.var("j");
                    let nj = builder.app1(core.int_negsucc, inner_nat);
                    case_ty(builder, nj)
                });
                let z_case = {
                    let m1 = builder.c0(core.int_neg_one);
                    let remainder_term = builder.refl(int_type, m1);
                    let t0 = builder.two_zero();
                    let t1 = builder.two_one();
                    let p1 = builder.pair(t0, remainder_term);
                    let target = case_ty(builder, m1);
                    builder.ascribe(target, builder.pair(t1, p1))
                };
                let s_case = builder.lam("m", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let nm = builder.app1(core.int_negsucc, magnitude);
                    let ih_ty = case_ty(builder, nm);
                    builder.lam("_ih", ih_ty, |builder| {
                        let magnitude = builder.var("m");
                        let sm = builder.app1(core.nat_succ, magnitude);
                        let nsm = builder.app1(core.int_negsucc, sm);
                        let eq = builder.app1(negsucc_succ_add_nat, magnitude);
                        let le = builder.pair(magnitude, eq);
                        let t0 = builder.two_zero();
                        let target = case_ty(builder, nsm);
                        builder.ascribe(target, builder.pair(t0, le))
                    })
                });
                builder.apps(nrec, &[nmotive, z_case, s_case, step_nat])
            });
            builder.lam("d", int_type, |builder| {
                let divisor = builder.var("d");
                builder.apps(irec, &[imotive, nonneg, negsucc, divisor])
            })
        },
    )?;

    // Compact single-step binary numeral order lemmas checked once in the
    // frozen prefix so binary literal order proofs need one application per bit
    // instead of chained transitivity steps.
    // int_zero_lt_one : int_lt int_zero (int_odd int_zero)
    let int_zero_lt_one = push_def(
        arena,
        declarations,
        |builder| {
            let zero = builder.c0(core.int_zero);
            let one_app = builder.app1(core.int_odd, zero);
            builder.app2(core.int_lt, zero, one_app)
        },
        |builder| {
            let zero = builder.c0(core.int_zero);
            let dbl_zero = builder.app1(core.int_double, zero);
            let one_app = builder.app1(core.int_odd, zero);
            let ev0 = builder.app1(int_even_before_odd, zero);
            let dz = builder.c0(int_double_zero);
            builder.apps(
                builder.c0(int_lt_subst_left),
                &[dbl_zero, zero, one_app, dz, ev0],
            )
        },
    )?;

    // int_pos_double : Π(x : Int). int_lt 0 x -> int_lt 0 (int_double x)
    let int_pos_double = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let zero = builder.c0(core.int_zero);
                let order_prop = builder.app2(core.int_lt, zero, value_term);
                let dx = builder.app1(core.int_double, value_term);
                let concl = builder.app2(core.int_lt, zero, dx);
                builder.arrow(order_prop, concl)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let zero = builder.c0(core.int_zero);
                let h_ty = builder.app2(core.int_lt, zero, value_term);
                builder.lam("h", h_ty, |builder| {
                    let value_term = builder.var("x");
                    let hypothesis = builder.var("h");
                    let zero = builder.c0(core.int_zero);
                    let one_app = builder.app1(core.int_odd, zero);
                    let dx = builder.app1(core.int_double, value_term);
                    let p1 = builder.c0(int_zero_lt_one);
                    let p2 = builder.apps(
                        builder.c0(int_odd_before_next_even),
                        &[zero, value_term, hypothesis],
                    );
                    builder.apps(builder.c0(int_lt_trans), &[zero, one_app, dx, p1, p2])
                })
            })
        },
    )?;

    // int_pos_odd : Π(x : Int). int_lt 0 x -> int_lt 0 (int_odd x)
    let int_pos_odd = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let zero = builder.c0(core.int_zero);
                let order_prop = builder.app2(core.int_lt, zero, value_term);
                let ox = builder.app1(core.int_odd, value_term);
                let concl = builder.app2(core.int_lt, zero, ox);
                builder.arrow(order_prop, concl)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let zero = builder.c0(core.int_zero);
                let h_ty = builder.app2(core.int_lt, zero, value_term);
                builder.lam("h", h_ty, |builder| {
                    let value_term = builder.var("x");
                    let hypothesis = builder.var("h");
                    let zero = builder.c0(core.int_zero);
                    let dx = builder.app1(core.int_double, value_term);
                    let ox = builder.app1(core.int_odd, value_term);
                    let p1 = builder.app2(int_pos_double, value_term, hypothesis);
                    let p2 = builder.app1(int_even_before_odd, value_term);
                    builder.apps(builder.c0(int_lt_trans), &[zero, dx, ox, p1, p2])
                })
            })
        },
    )?;

    // int_double_before_double : Π(x y : Int). int_lt x y -> int_lt (int_double x) (int_double y)
    let int_double_before_double = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let order_prop = builder.app2(core.int_lt, value_term, right_term);
                    let dx = builder.app1(core.int_double, value_term);
                    let dy = builder.app1(core.int_double, right_term);
                    let concl = builder.app2(core.int_lt, dx, dy);
                    builder.arrow(order_prop, concl)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let h_ty = builder.app2(core.int_lt, value_term, right_term);
                    builder.lam("h", h_ty, |builder| {
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        let hypothesis = builder.var("h");
                        let dx = builder.app1(core.int_double, value_term);
                        let ox = builder.app1(core.int_odd, value_term);
                        let dy = builder.app1(core.int_double, right_term);
                        let p1 = builder.app1(int_even_before_odd, value_term);
                        let p2 = builder.apps(
                            builder.c0(int_odd_before_next_even),
                            &[value_term, right_term, hypothesis],
                        );
                        builder.apps(builder.c0(int_lt_trans), &[dx, ox, dy, p1, p2])
                    })
                })
            })
        },
    )?;

    // int_double_before_odd : Π(x y : Int). int_lt x y -> int_lt (int_double x) (int_odd y)
    let int_double_before_odd = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let order_prop = builder.app2(core.int_lt, value_term, right_term);
                    let dx = builder.app1(core.int_double, value_term);
                    let oy = builder.app1(core.int_odd, right_term);
                    let concl = builder.app2(core.int_lt, dx, oy);
                    builder.arrow(order_prop, concl)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let h_ty = builder.app2(core.int_lt, value_term, right_term);
                    builder.lam("h", h_ty, |builder| {
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        let hypothesis = builder.var("h");
                        let dx = builder.app1(core.int_double, value_term);
                        let dy = builder.app1(core.int_double, right_term);
                        let oy = builder.app1(core.int_odd, right_term);
                        let p1 = builder.apps(
                            builder.c0(int_double_before_double),
                            &[value_term, right_term, hypothesis],
                        );
                        let p2 = builder.app1(int_even_before_odd, right_term);
                        builder.apps(builder.c0(int_lt_trans), &[dx, dy, oy, p1, p2])
                    })
                })
            })
        },
    )?;

    // int_odd_before_odd : Π(x y : Int). int_lt x y -> int_lt (int_odd x) (int_odd y)
    let int_odd_before_odd = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let order_prop = builder.app2(core.int_lt, value_term, right_term);
                    let ox = builder.app1(core.int_odd, value_term);
                    let oy = builder.app1(core.int_odd, right_term);
                    let concl = builder.app2(core.int_lt, ox, oy);
                    builder.arrow(order_prop, concl)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let h_ty = builder.app2(core.int_lt, value_term, right_term);
                    builder.lam("h", h_ty, |builder| {
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        let hypothesis = builder.var("h");
                        let ox = builder.app1(core.int_odd, value_term);
                        let dy = builder.app1(core.int_double, right_term);
                        let oy = builder.app1(core.int_odd, right_term);
                        let p1 = builder.apps(
                            builder.c0(int_odd_before_next_even),
                            &[value_term, right_term, hypothesis],
                        );
                        let p2 = builder.app1(int_even_before_odd, right_term);
                        builder.apps(builder.c0(int_lt_trans), &[ox, dy, oy, p1, p2])
                    })
                })
            })
        },
    )?;

    Some(IntegerOrderLaws {
        int_succ_pred,
        int_pred_succ,
        int_step_ind,
        int_add_zero_right,
        int_add_succ_right,
        int_add_pred_right,
        int_add_zero_left,
        int_add_succ_left,
        int_add_pred_left,
        int_add_comm,
        int_add_assoc,
        int_neg_succ,
        int_neg_pred,
        int_neg_neg,
        int_add_neg_right,
        int_add_neg_left,
        int_neg_add,
        int_sub_zero,
        int_sub_self_zero,
        int_add_cancel_sub,
        int_add_right_inv,
        int_sub_right_inv,
        int_add_nonneg_add,
        int_nonneg_succ_ne_zero,
        int_add_nonneg_succ_ne_self,
        int_le_refl,
        int_eq_to_le,
        int_lt_to_le,
        int_le_trans,
        int_lt_trans,
        int_lt_le_trans,
        int_le_lt_trans,
        int_le_subst_left,
        int_le_subst_right,
        int_lt_subst_left,
        int_lt_subst_right,
        int_lt_irrefl,
        int_le_antisym,
        int_lt_to_add_one_le,
        int_add_one_le_to_lt,
        int_add_monotone,
        int_add_monotone_both,
        int_sub_le_antitone,
        int_sub_antitone,
        int_sub_monotone_antitone,
        int_sub_cancel_add_left,
        int_sub_cancel_add_right,
        int_double_zero,
        int_negate_zero,
        int_double_eq_add,
        int_odd_eq_add,
        int_even_before_odd,
        int_odd_before_next_even,
        int_zero_lt_one,
        int_pos_double,
        int_pos_odd,
        int_double_before_double,
        int_double_before_odd,
        int_odd_before_odd,
        int_negate_order,
        int_divisor_case_split,
    })
}
