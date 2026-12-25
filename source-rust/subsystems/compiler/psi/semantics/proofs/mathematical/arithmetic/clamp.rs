// Emits `int_clamp_nonneg`, `int_clamp_range`, and their order, identity, and
// monotonicity theorems (`IntegerClampLaws`).

use super::*;

pub(super) fn emit_clamp_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
) -> Option<IntegerClampLaws> {
    // 1. int_clamp_nonneg : Int -> Int
    //    int_clamp_nonneg (NonNeg n) = NonNeg n
    //    int_clamp_nonneg (NegSucc _) = int_zero
    let int_clamp_nonneg = push_def(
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
                builder.app1(core.int_nonneg, builder.var("k"))
            });
            let negsucc = builder.lam("_k", nat_type, |builder| builder.c0(core.int_zero));
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[motive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 2. int_clamp_nonneg_nonneg : Π(x : Int). int_le int_zero (int_clamp_nonneg x)
    let int_clamp_nonneg_nonneg = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let int_zero_term = builder.c0(core.int_zero);
                let cx = builder.app1(int_clamp_nonneg, builder.var("x"));
                builder.app2(core.int_le, int_zero_term, cx)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let motive = builder.lam("x", int_type, |builder| {
                let int_zero_term = builder.c0(core.int_zero);
                let cx = builder.app1(int_clamp_nonneg, builder.var("x"));
                builder.app2(core.int_le, int_zero_term, cx)
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let int_zero_term = builder.c0(core.int_zero);
                let nk = builder.app1(core.int_nonneg, step_nat);
                let eq = builder.app1(order_laws.int_add_zero_left, nk);
                builder.ascribe(
                    builder.app2(core.int_le, int_zero_term, nk),
                    builder.pair(step_nat, eq),
                )
            });
            let negsucc = builder.lam("_k", nat_type, |builder| {
                let int_zero_term = builder.c0(core.int_zero);
                builder.app1(order_laws.int_le_refl, int_zero_term)
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[motive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 3. int_clamp_nonneg_of_nonneg : Π(x : Int). int_le int_zero x -> Id Int (int_clamp_nonneg x) x
    let int_clamp_nonneg_of_nonneg = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let int_zero_term = builder.c0(core.int_zero);
                let h_ty = builder.app2(core.int_le, int_zero_term, value_term);
                let cx = builder.app1(int_clamp_nonneg, value_term);
                builder.arrow(h_ty, builder.id(int_type, cx, value_term))
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec0 = builder.c_level(core.int_rec, 0);
            let irec1 = builder.c_level(core.int_rec, 1);
            let motive = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let int_zero_term = builder.c0(core.int_zero);
                let h_ty = builder.app2(core.int_le, int_zero_term, value_term);
                let cx = builder.app1(int_clamp_nonneg, value_term);
                builder.arrow(h_ty, builder.id(int_type, cx, value_term))
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                let nk = builder.app1(core.int_nonneg, builder.var("k"));
                let int_zero_term = builder.c0(core.int_zero);
                let h_ty = builder.app2(core.int_le, int_zero_term, nk);
                builder.lam("_h", h_ty, |builder| {
                    let nk = builder.app1(core.int_nonneg, builder.var("k"));
                    builder.refl(int_type, nk)
                })
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let nk = builder.app1(core.int_negsucc, builder.var("k"));
                let int_zero_term = builder.c0(core.int_zero);
                let h_ty = builder.app2(core.int_le, int_zero_term, nk);
                builder.lam("h", h_ty, |builder| {
                    let nk = builder.app1(core.int_negsucc, builder.var("k"));
                    let int_zero_term = builder.c0(core.int_zero);
                    let hypothesis = builder.var("h");
                    let witness_diff = builder.fst(hypothesis);
                    let equality_proof = builder.snd(hypothesis);
                    let nd = builder.app1(core.int_nonneg, witness_diff);
                    let z_plus_nd = builder.app2(core.int_add, int_zero_term, nd);
                    let z_eq = builder.app1(order_laws.int_add_zero_left, nd);
                    let nd_eq_z = builder.sym(int_type, z_plus_nd, nd, z_eq);
                    let nd_eq_nk =
                        builder.trans(int_type, nd, z_plus_nd, nk, nd_eq_z, equality_proof);
                    let empty = builder.empty();
                    let box_empty = builder.boxed(empty);
                    let disc_motive = builder.lam("_", int_type, |builder| builder.type_n(0));
                    let disc_nonneg = builder.lam("_m", nat_type, |builder| builder.two());
                    let disc_negsucc = builder.lam("_m", nat_type, |_| box_empty);
                    let id_motive = builder.lam("w", int_type, |builder| {
                        let witness = builder.var("w");
                        let nd = builder.app1(core.int_nonneg, builder.fst(builder.var("h")));
                        let p_ty = builder.id(int_type, nd, witness);
                        builder.lam("_p", p_ty, |builder| {
                            let witness = builder.var("w");
                            builder.apps(irec1, &[disc_motive, disc_nonneg, disc_negsucc, witness])
                        })
                    });
                    let boxed_absurd = builder.id_elim(id_motive, builder.two_zero(), nk, nd_eq_nk);
                    let box_motive = builder.lam("_bx", box_empty, |builder| {
                        let nk = builder.app1(core.int_negsucc, builder.var("k"));
                        builder.id(int_type, int_zero_term, nk)
                    });
                    let box_body = builder.lam("e", empty, |builder| {
                        let nk = builder.app1(core.int_negsucc, builder.var("k"));
                        builder
                            .empty_elim(builder.id(int_type, int_zero_term, nk), builder.var("e"))
                    });
                    builder.box_elim(box_motive, box_body, boxed_absurd)
                })
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec0, &[motive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 4. int_le_clamp_nonneg : Π(x : Int). int_le x (int_clamp_nonneg x)
    let int_le_clamp_nonneg = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let cx = builder.app1(int_clamp_nonneg, value_term);
                builder.app2(core.int_le, value_term, cx)
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let motive = builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let cx = builder.app1(int_clamp_nonneg, value_term);
                builder.app2(core.int_le, value_term, cx)
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                let nk = builder.app1(core.int_nonneg, builder.var("k"));
                builder.app1(order_laws.int_le_refl, nk)
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let int_zero_term = builder.c0(core.int_zero);
                let sk = builder.app1(core.nat_succ, step_nat);
                let nk = builder.app1(core.int_negsucc, step_nat);
                // `int_neg (NegSucc k)` reduces definitionally to `NonNeg (Succ k)`.
                let eq = builder.app1(order_laws.int_add_neg_right, nk);
                builder.ascribe(
                    builder.app2(core.int_le, nk, int_zero_term),
                    builder.pair(sk, eq),
                )
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[motive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 5. int_clamp_nonneg_le_of_le : Π(a y : Int). int_le a y -> int_le int_zero y -> int_le (int_clamp_nonneg a) y
    let int_clamp_nonneg_le_of_le = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let int_zero_term = builder.c0(core.int_zero);
                    let h1 = builder.app2(core.int_le, left_term, right_term);
                    let h2 = builder.app2(core.int_le, int_zero_term, right_term);
                    let ca = builder.app1(int_clamp_nonneg, left_term);
                    let concl = builder.app2(core.int_le, ca, right_term);
                    builder.arrow(h1, builder.arrow(h2, concl))
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let motive = builder.lam("x", int_type, |builder| {
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        let int_zero_term = builder.c0(core.int_zero);
                        let h1 = builder.app2(core.int_le, value_term, right_term);
                        let h2 = builder.app2(core.int_le, int_zero_term, right_term);
                        let cx = builder.app1(int_clamp_nonneg, value_term);
                        let concl = builder.app2(core.int_le, cx, right_term);
                        builder.arrow(h1, builder.arrow(h2, concl))
                    });
                    let nonneg = builder.lam("k", nat_type, |builder| {
                        let nk = builder.app1(core.int_nonneg, builder.var("k"));
                        let right_term = builder.var("y");
                        let h1_ty = builder.app2(core.int_le, nk, right_term);
                        builder.lam("h1", h1_ty, |builder| {
                            let int_zero_term = builder.c0(core.int_zero);
                            let h2_ty = builder.app2(core.int_le, int_zero_term, builder.var("y"));
                            builder.lam("_h2", h2_ty, |builder| builder.var("h1"))
                        })
                    });
                    let negsucc = builder.lam("k", nat_type, |builder| {
                        let nk = builder.app1(core.int_negsucc, builder.var("k"));
                        let right_term = builder.var("y");
                        let h1_ty = builder.app2(core.int_le, nk, right_term);
                        builder.lam("_h1", h1_ty, |builder| {
                            let int_zero_term = builder.c0(core.int_zero);
                            let h2_ty = builder.app2(core.int_le, int_zero_term, builder.var("y"));
                            builder.lam("h2", h2_ty, |builder| builder.var("h2"))
                        })
                    });
                    let left_term = builder.var("a");
                    builder.apps(irec, &[motive, nonneg, negsucc, left_term])
                })
            })
        },
    )?;

    // 6. int_clamp_nonneg_lt_of_lt : Π(a y : Int). int_lt a y -> int_lt int_zero y -> int_lt (int_clamp_nonneg a) y
    let int_clamp_nonneg_lt_of_lt = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let int_zero_term = builder.c0(core.int_zero);
                    let h1 = builder.app2(core.int_lt, left_term, right_term);
                    let h2 = builder.app2(core.int_lt, int_zero_term, right_term);
                    let ca = builder.app1(int_clamp_nonneg, left_term);
                    let concl = builder.app2(core.int_lt, ca, right_term);
                    builder.arrow(h1, builder.arrow(h2, concl))
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let motive = builder.lam("x", int_type, |builder| {
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        let int_zero_term = builder.c0(core.int_zero);
                        let h1 = builder.app2(core.int_lt, value_term, right_term);
                        let h2 = builder.app2(core.int_lt, int_zero_term, right_term);
                        let cx = builder.app1(int_clamp_nonneg, value_term);
                        let concl = builder.app2(core.int_lt, cx, right_term);
                        builder.arrow(h1, builder.arrow(h2, concl))
                    });
                    let nonneg = builder.lam("k", nat_type, |builder| {
                        let nk = builder.app1(core.int_nonneg, builder.var("k"));
                        let right_term = builder.var("y");
                        let h1_ty = builder.app2(core.int_lt, nk, right_term);
                        builder.lam("h1", h1_ty, |builder| {
                            let int_zero_term = builder.c0(core.int_zero);
                            let h2_ty = builder.app2(core.int_lt, int_zero_term, builder.var("y"));
                            builder.lam("_h2", h2_ty, |builder| builder.var("h1"))
                        })
                    });
                    let negsucc = builder.lam("k", nat_type, |builder| {
                        let nk = builder.app1(core.int_negsucc, builder.var("k"));
                        let right_term = builder.var("y");
                        let h1_ty = builder.app2(core.int_lt, nk, right_term);
                        builder.lam("_h1", h1_ty, |builder| {
                            let int_zero_term = builder.c0(core.int_zero);
                            let h2_ty = builder.app2(core.int_lt, int_zero_term, builder.var("y"));
                            builder.lam("h2", h2_ty, |builder| builder.var("h2"))
                        })
                    });
                    let left_term = builder.var("a");
                    builder.apps(irec, &[motive, nonneg, negsucc, left_term])
                })
            })
        },
    )?;

    // 7. int_sub_lt_monotone_antitone_left :
    //    Π(m1 m2 b1 b2 : Int). int_lt m1 m2 -> int_le b2 b1 -> int_lt (m1 - b1) (m2 - b2)
    let int_sub_lt_monotone_antitone_left = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("m1", int_type, |builder| {
                builder.pi("m2", int_type, |builder| {
                    builder.pi("b1", int_type, |builder| {
                        builder.pi("b2", int_type, |builder| {
                            let m1 = builder.var("m1");
                            let m2 = builder.var("m2");
                            let b1 = builder.var("b1");
                            let b2 = builder.var("b2");
                            let h1 = builder.app2(core.int_lt, m1, m2);
                            let h2 = builder.app2(core.int_le, b2, b1);
                            let lhs = builder.app2(core.int_sub, m1, b1);
                            let rhs = builder.app2(core.int_sub, m2, b2);
                            let concl = builder.app2(core.int_lt, lhs, rhs);
                            builder.arrow(h1, builder.arrow(h2, concl))
                        })
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("m1", int_type, |builder| {
                builder.lam("m2", int_type, |builder| {
                    builder.lam("b1", int_type, |builder| {
                        builder.lam("b2", int_type, |builder| {
                            let h1_ty =
                                builder.app2(core.int_lt, builder.var("m1"), builder.var("m2"));
                            builder.lam("h1", h1_ty, |builder| {
                                let h2_ty =
                                    builder.app2(core.int_le, builder.var("b2"), builder.var("b1"));
                                builder.lam("h2", h2_ty, |builder| {
                                    let m1 = builder.var("m1");
                                    let m2 = builder.var("m2");
                                    let b1 = builder.var("b1");
                                    let b2 = builder.var("b2");
                                    let h1 = builder.var("h1");
                                    let h2 = builder.var("h2");
                                    let one = builder.c0(core.int_one);
                                    let m1_1 = builder.app2(core.int_add, m1, one);
                                    let le_m = builder.apps(
                                        builder.c0(order_laws.int_lt_to_add_one_le),
                                        &[m1, m2, h1],
                                    );
                                    // `(m1 + 1) - b1 <= m2 - b2`
                                    let le_sub = builder.apps(
                                        builder.c0(order_laws.int_sub_monotone_antitone),
                                        &[m1_1, m2, b1, b2, le_m, h2],
                                    );
                                    // Show `(m1 + 1) - b1 = (m1 - b1) + 1`:
                                    // `(m1 + 1) + (-b1) = m1 + (1 + (-b1)) = m1 + ((-b1) + 1) = (m1 + (-b1)) + 1`.
                                    let nb1 = builder.app1(core.int_neg, b1);
                                    let lhs = builder.app2(core.int_sub, m1_1, b1);
                                    let mid1 = builder.app2(
                                        core.int_add,
                                        m1,
                                        builder.app2(core.int_add, one, nb1),
                                    );
                                    let mid2 = builder.app2(
                                        core.int_add,
                                        m1,
                                        builder.app2(core.int_add, nb1, one),
                                    );
                                    let sub_m1_b1 = builder.app2(core.int_sub, m1, b1);
                                    let target = builder.app2(core.int_add, sub_m1_b1, one);
                                    let p1 = builder.apps(
                                        builder.c0(order_laws.int_add_assoc),
                                        &[m1, one, nb1],
                                    );
                                    let add_m1 = builder.lam("_w", int_type, |builder| {
                                        builder.app2(
                                            core.int_add,
                                            builder.var("m1"),
                                            builder.var("_w"),
                                        )
                                    });
                                    let p2 = builder.cong(
                                        int_type,
                                        int_type,
                                        add_m1,
                                        builder.app2(core.int_add, one, nb1),
                                        builder.app2(core.int_add, nb1, one),
                                        builder
                                            .apps(builder.c0(order_laws.int_add_comm), &[one, nb1]),
                                    );
                                    let p3 = builder.sym(
                                        int_type,
                                        target,
                                        mid2,
                                        builder.apps(
                                            builder.c0(order_laws.int_add_assoc),
                                            &[m1, nb1, one],
                                        ),
                                    );
                                    let p12 = builder.trans(int_type, lhs, mid1, mid2, p1, p2);
                                    let eq = builder.trans(int_type, lhs, mid2, target, p12, p3);
                                    let rhs = builder.app2(core.int_sub, m2, b2);
                                    let le_target = builder.apps(
                                        builder.c0(order_laws.int_le_subst_left),
                                        &[lhs, target, rhs, eq, le_sub],
                                    );
                                    builder.apps(
                                        builder.c0(order_laws.int_add_one_le_to_lt),
                                        &[sub_m1_b1, rhs, le_target],
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 8. int_sub_lt_monotone_antitone_right :
    //    Π(m1 m2 b1 b2 : Int). int_le m1 m2 -> int_lt b2 b1 -> int_lt (m1 - b1) (m2 - b2)
    let int_sub_lt_monotone_antitone_right = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("m1", int_type, |builder| {
                builder.pi("m2", int_type, |builder| {
                    builder.pi("b1", int_type, |builder| {
                        builder.pi("b2", int_type, |builder| {
                            let m1 = builder.var("m1");
                            let m2 = builder.var("m2");
                            let b1 = builder.var("b1");
                            let b2 = builder.var("b2");
                            let h1 = builder.app2(core.int_le, m1, m2);
                            let h2 = builder.app2(core.int_lt, b2, b1);
                            let lhs = builder.app2(core.int_sub, m1, b1);
                            let rhs = builder.app2(core.int_sub, m2, b2);
                            let concl = builder.app2(core.int_lt, lhs, rhs);
                            builder.arrow(h1, builder.arrow(h2, concl))
                        })
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("m1", int_type, |builder| {
                builder.lam("m2", int_type, |builder| {
                    builder.lam("b1", int_type, |builder| {
                        builder.lam("b2", int_type, |builder| {
                            let h1_ty =
                                builder.app2(core.int_le, builder.var("m1"), builder.var("m2"));
                            builder.lam("h1", h1_ty, |builder| {
                                let h2_ty =
                                    builder.app2(core.int_lt, builder.var("b2"), builder.var("b1"));
                                builder.lam("h2", h2_ty, |builder| {
                                    let m1 = builder.var("m1");
                                    let m2 = builder.var("m2");
                                    let b1 = builder.var("b1");
                                    let b2 = builder.var("b2");
                                    let h1 = builder.var("h1");
                                    let h2 = builder.var("h2");
                                    let b1_refl = builder.app1(order_laws.int_le_refl, b1);
                                    let step1 = builder.apps(
                                        builder.c0(order_laws.int_sub_monotone_antitone),
                                        &[m1, m2, b1, b1, h1, b1_refl],
                                    );
                                    let step2 = builder.apps(
                                        builder.c0(order_laws.int_sub_antitone),
                                        &[m2, b2, b1, h2],
                                    );
                                    let lhs = builder.app2(core.int_sub, m1, b1);
                                    let mid = builder.app2(core.int_sub, m2, b1);
                                    let rhs = builder.app2(core.int_sub, m2, b2);
                                    builder.apps(
                                        builder.c0(order_laws.int_le_lt_trans),
                                        &[lhs, mid, rhs, step1, step2],
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 9. int_lt_to_sub_pos : Π(b m : Int). int_lt b m -> int_lt int_zero (m - b)
    let int_lt_to_sub_pos = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("b", int_type, |builder| {
                builder.pi("m", int_type, |builder| {
                    let bv = builder.var("b");
                    let mv = builder.var("m");
                    let int_zero_term = builder.c0(core.int_zero);
                    let order_prop = builder.app2(core.int_lt, bv, mv);
                    let diff = builder.app2(core.int_sub, mv, bv);
                    builder.arrow(order_prop, builder.app2(core.int_lt, int_zero_term, diff))
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("b", int_type, |builder| {
                builder.lam("m", int_type, |builder| {
                    let bv = builder.var("b");
                    let mv = builder.var("m");
                    let h_ty = builder.app2(core.int_lt, bv, mv);
                    builder.lam("h", h_ty, |builder| {
                        let bv = builder.var("b");
                        let mv = builder.var("m");
                        let hypothesis = builder.var("h");
                        let int_zero_term = builder.c0(core.int_zero);
                        let b_refl = builder.app1(order_laws.int_le_refl, bv);
                        let bb_lt_mb = builder.apps(
                            builder.c0(int_sub_lt_monotone_antitone_left),
                            &[bv, mv, bv, bv, hypothesis, b_refl],
                        );
                        let bb = builder.app2(core.int_sub, bv, bv);
                        let mb = builder.app2(core.int_sub, mv, bv);
                        let bb_eq_z = builder.app1(order_laws.int_sub_self_zero, bv);
                        builder.apps(
                            builder.c0(order_laws.int_lt_subst_left),
                            &[bb, int_zero_term, mb, bb_eq_z, bb_lt_mb],
                        )
                    })
                })
            })
        },
    )?;

    // 10. int_clamp_nonneg_of_le_zero : Π(x : Int). int_le x int_zero -> Id Int (int_clamp_nonneg x) int_zero
    let int_clamp_nonneg_of_le_zero = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                let value_term = builder.var("x");
                let int_zero_term = builder.c0(core.int_zero);
                let cx = builder.app1(int_clamp_nonneg, value_term);
                builder.arrow(
                    builder.app2(core.int_le, value_term, int_zero_term),
                    builder.id(int_type, cx, int_zero_term),
                )
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                let int_zero_term = builder.c0(core.int_zero);
                let h_ty = builder.app2(core.int_le, value_term, int_zero_term);
                builder.lam("h", h_ty, |builder| {
                    let value_term = builder.var("x");
                    let int_zero_term = builder.c0(core.int_zero);
                    let hypothesis = builder.var("h");
                    let cx = builder.app1(int_clamp_nonneg, value_term);
                    let z_le_z = builder.app1(order_laws.int_le_refl, int_zero_term);
                    let cx_le_z = builder.apps(
                        builder.c0(int_clamp_nonneg_le_of_le),
                        &[value_term, int_zero_term, hypothesis, z_le_z],
                    );
                    let z_le_cx = builder.app1(int_clamp_nonneg_nonneg, value_term);
                    builder.apps(
                        builder.c0(order_laws.int_le_antisym),
                        &[cx, int_zero_term, cx_le_z, z_le_cx],
                    )
                })
            })
        },
    )?;

    // 11. int_clamp_nonneg_mono : Π(x y : Int). int_le x y -> int_le (int_clamp_nonneg x) (int_clamp_nonneg y)
    let int_clamp_nonneg_mono = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("x", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let cx = builder.app1(int_clamp_nonneg, value_term);
                    let cy = builder.app1(int_clamp_nonneg, right_term);
                    builder.arrow(
                        builder.app2(core.int_le, value_term, right_term),
                        builder.app2(core.int_le, cx, cy),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("x", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let h_ty = builder.app2(core.int_le, value_term, right_term);
                    builder.lam("h", h_ty, |builder| {
                        let value_term = builder.var("x");
                        let right_term = builder.var("y");
                        let hypothesis = builder.var("h");
                        let cy = builder.app1(int_clamp_nonneg, right_term);
                        let y_le_cy = builder.app1(int_le_clamp_nonneg, right_term);
                        let x_le_cy = builder.apps(
                            builder.c0(order_laws.int_le_trans),
                            &[value_term, right_term, cy, hypothesis, y_le_cy],
                        );
                        let z_le_cy = builder.app1(int_clamp_nonneg_nonneg, right_term);
                        builder.apps(
                            builder.c0(int_clamp_nonneg_le_of_le),
                            &[value_term, cy, x_le_cy, z_le_cy],
                        )
                    })
                })
            })
        },
    )?;

    // 12. int_clamp_range : Int -> Int -> Int -> Int
    //     int_clamp_range lo hi x = hi - int_clamp_nonneg (hi - (lo + int_clamp_nonneg (x - lo)))
    let int_clamp_range = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.arrow(
                int_type,
                builder.arrow(int_type, builder.arrow(int_type, int_type)),
            )
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("lo", int_type, |builder| {
                builder.lam("hi", int_type, |builder| {
                    builder.lam("x", int_type, |builder| {
                        let low_bound = builder.var("lo");
                        let high_bound = builder.var("hi");
                        let value_term = builder.var("x");
                        let x_sub_lo = builder.app2(core.int_sub, value_term, low_bound);
                        let lo_clamped = builder.app2(
                            core.int_add,
                            low_bound,
                            builder.app1(int_clamp_nonneg, x_sub_lo),
                        );
                        let hi_sub = builder.app2(core.int_sub, high_bound, lo_clamped);
                        builder.app2(
                            core.int_sub,
                            high_bound,
                            builder.app1(int_clamp_nonneg, hi_sub),
                        )
                    })
                })
            })
        },
    )?;

    // 12b. int_clamp_range_def_eq : Π(lo hi x : Int). Id Int (int_clamp_range lo hi x) (hi - int_clamp_nonneg (hi - (lo + int_clamp_nonneg (x - lo))))
    let int_clamp_range_def_eq = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("lo", int_type, |builder| {
                builder.pi("hi", int_type, |builder| {
                    builder.pi("x", int_type, |builder| {
                        let low_bound = builder.var("lo");
                        let high_bound = builder.var("hi");
                        let value_term = builder.var("x");
                        let lhs = builder.apps(
                            builder.c0(int_clamp_range),
                            &[low_bound, high_bound, value_term],
                        );
                        let x_sub_lo = builder.app2(core.int_sub, value_term, low_bound);
                        let lo_clamped = builder.app2(
                            core.int_add,
                            low_bound,
                            builder.app1(int_clamp_nonneg, x_sub_lo),
                        );
                        let hi_sub = builder.app2(core.int_sub, high_bound, lo_clamped);
                        let rhs = builder.app2(
                            core.int_sub,
                            high_bound,
                            builder.app1(int_clamp_nonneg, hi_sub),
                        );
                        builder.id(int_type, lhs, rhs)
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("lo", int_type, |builder| {
                builder.lam("hi", int_type, |builder| {
                    builder.lam("x", int_type, |builder| {
                        let low_bound = builder.var("lo");
                        let high_bound = builder.var("hi");
                        let value_term = builder.var("x");
                        let lhs = builder.apps(
                            builder.c0(int_clamp_range),
                            &[low_bound, high_bound, value_term],
                        );
                        builder.refl(int_type, lhs)
                    })
                })
            })
        },
    )?;

    // 13. int_clamp_range_mono : Π(lo hi x y : Int). int_le x y -> int_le (int_clamp_range lo hi x) (int_clamp_range lo hi y)
    let int_clamp_range_mono = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("lo", int_type, |builder| {
                builder.pi("hi", int_type, |builder| {
                    builder.pi("x", int_type, |builder| {
                        builder.pi("y", int_type, |builder| {
                            let low_bound = builder.var("lo");
                            let high_bound = builder.var("hi");
                            let value_term = builder.var("x");
                            let right_term = builder.var("y");
                            let cx = builder.apps(
                                builder.c0(int_clamp_range),
                                &[low_bound, high_bound, value_term],
                            );
                            let cy = builder.apps(
                                builder.c0(int_clamp_range),
                                &[low_bound, high_bound, right_term],
                            );
                            builder.arrow(
                                builder.app2(core.int_le, value_term, right_term),
                                builder.app2(core.int_le, cx, cy),
                            )
                        })
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("lo", int_type, |builder| {
                builder.lam("hi", int_type, |builder| {
                    builder.lam("x", int_type, |builder| {
                        builder.lam("y", int_type, |builder| {
                            let value_term = builder.var("x");
                            let right_term = builder.var("y");
                            let h_ty = builder.app2(core.int_le, value_term, right_term);
                            builder.lam("h", h_ty, |builder| {
                                let low_bound = builder.var("lo");
                                let high_bound = builder.var("hi");
                                let value_term = builder.var("x");
                                let right_term = builder.var("y");
                                let hypothesis = builder.var("h");
                                let lo_refl = builder.app1(order_laws.int_le_refl, low_bound);
                                let hi_refl = builder.app1(order_laws.int_le_refl, high_bound);
                                let x_lo = builder.app2(core.int_sub, value_term, low_bound);
                                let y_lo = builder.app2(core.int_sub, right_term, low_bound);
                                let h1 = builder.apps(
                                    builder.c0(order_laws.int_sub_monotone_antitone),
                                    &[
                                        value_term, right_term, low_bound, low_bound, hypothesis,
                                        lo_refl,
                                    ],
                                );
                                let cx_lo = builder.app1(int_clamp_nonneg, x_lo);
                                let cy_lo = builder.app1(int_clamp_nonneg, y_lo);
                                let h2 = builder
                                    .apps(builder.c0(int_clamp_nonneg_mono), &[x_lo, y_lo, h1]);
                                let ax = builder.app2(core.int_add, low_bound, cx_lo);
                                let ay = builder.app2(core.int_add, low_bound, cy_lo);
                                let h3 = builder.apps(
                                    builder.c0(order_laws.int_add_monotone_both),
                                    &[low_bound, low_bound, cx_lo, cy_lo, lo_refl, h2],
                                );
                                let hy = builder.app2(core.int_sub, high_bound, ay);
                                let hx = builder.app2(core.int_sub, high_bound, ax);
                                let h4 = builder.apps(
                                    builder.c0(order_laws.int_sub_monotone_antitone),
                                    &[high_bound, high_bound, ay, ax, hi_refl, h3],
                                );
                                let chy = builder.app1(int_clamp_nonneg, hy);
                                let chx = builder.app1(int_clamp_nonneg, hx);
                                let h5 =
                                    builder.apps(builder.c0(int_clamp_nonneg_mono), &[hy, hx, h4]);
                                builder.apps(
                                    builder.c0(order_laws.int_sub_monotone_antitone),
                                    &[high_bound, high_bound, chx, chy, hi_refl, h5],
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 14. int_sub_def_eq : Π(a b : Int). Id Int (int_sub a b) (int_add a (int_neg b))
    let int_sub_def_eq = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("a", int_type, |builder| {
                builder.pi("b", int_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b");
                    let lhs = builder.app2(core.int_sub, left_term, bv);
                    let rhs = builder.app2(core.int_add, left_term, builder.app1(core.int_neg, bv));
                    builder.id(int_type, lhs, rhs)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("a", int_type, |builder| {
                builder.lam("b", int_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b");
                    builder.refl(int_type, builder.app2(core.int_sub, left_term, bv))
                })
            })
        },
    )?;

    // 15. int_clamp_range_id : Π(lo hi x : Int). int_le lo x -> int_le x hi -> Id Int (int_clamp_range lo hi x) x
    let int_clamp_range_id = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.pi("lo", int_type, |builder| {
                builder.pi("hi", int_type, |builder| {
                    builder.pi("x", int_type, |builder| {
                        let low_bound = builder.var("lo");
                        let high_bound = builder.var("hi");
                        let value_term = builder.var("x");
                        let clamped = builder.apps(
                            builder.c0(int_clamp_range),
                            &[low_bound, high_bound, value_term],
                        );
                        builder.arrow(
                            builder.app2(core.int_le, low_bound, value_term),
                            builder.arrow(
                                builder.app2(core.int_le, value_term, high_bound),
                                builder.id(int_type, clamped, value_term),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("lo", int_type, |builder| {
                builder.lam("hi", int_type, |builder| {
                    builder.lam("x", int_type, |builder| {
                        let low_bound = builder.var("lo");
                        let value_term = builder.var("x");
                        let h_lo_ty = builder.app2(core.int_le, low_bound, value_term);
                        builder.lam("h_lo", h_lo_ty, |builder| {
                            let high_bound = builder.var("hi");
                            let value_term = builder.var("x");
                            let h_hi_ty = builder.app2(core.int_le, value_term, high_bound);
                            builder.lam("h_hi", h_hi_ty, |builder| {
                                let low_bound = builder.var("lo");
                                let high_bound = builder.var("hi");
                                let value_term = builder.var("x");
                                let h_lo = builder.var("h_lo");
                                let h_hi = builder.var("h_hi");
                                let zero = builder.c0(core.int_zero);

                                // 0 <= x - lo => int_clamp_nonneg (x - lo) = x - lo
                                let lo_refl = builder.app1(order_laws.int_le_refl, low_bound);
                                let lo_sub_lo = builder.app2(core.int_sub, low_bound, low_bound);
                                let x_sub_lo = builder.app2(core.int_sub, value_term, low_bound);
                                let lo_sub_lo_le = builder.apps(
                                    builder.c0(order_laws.int_sub_monotone_antitone),
                                    &[low_bound, value_term, low_bound, low_bound, h_lo, lo_refl],
                                );
                                let lo_sub_lo_eq =
                                    builder.app1(order_laws.int_sub_self_zero, low_bound);
                                let z_le_x_lo = builder.apps(
                                    builder.c0(order_laws.int_le_subst_left),
                                    &[lo_sub_lo, zero, x_sub_lo, lo_sub_lo_eq, lo_sub_lo_le],
                                );
                                let c1 = builder.apps(
                                    builder.c0(int_clamp_nonneg_of_nonneg),
                                    &[x_sub_lo, z_le_x_lo],
                                );

                                // lo + int_clamp_nonneg (x - lo) = lo + (x - lo) = (x - lo) + lo = x
                                let cx_lo = builder.app1(int_clamp_nonneg, x_sub_lo);
                                let lo_plus_cx = builder.app2(core.int_add, low_bound, cx_lo);
                                let lo_plus_xlo = builder.app2(core.int_add, low_bound, x_sub_lo);
                                let xlo_plus_lo = builder.app2(core.int_add, x_sub_lo, low_bound);
                                let add_lo = builder.app1(core.int_add, low_bound);
                                let e_lo_1 =
                                    builder.cong(int_type, int_type, add_lo, cx_lo, x_sub_lo, c1);
                                let e_lo_2 = builder.apps(
                                    builder.c0(order_laws.int_add_comm),
                                    &[low_bound, x_sub_lo],
                                );
                                let e_lo_3 = builder.apps(
                                    builder.c0(order_laws.int_add_cancel_sub),
                                    &[value_term, low_bound],
                                );
                                let e_lo = builder.trans_chain(
                                    int_type,
                                    lo_plus_cx,
                                    &[
                                        (lo_plus_xlo, e_lo_1),
                                        (xlo_plus_lo, e_lo_2),
                                        (value_term, e_lo_3),
                                    ],
                                );

                                // hi - int_clamp_nonneg (hi - lo_plus_cx) = hi - int_clamp_nonneg (hi - x)
                                let full_lhs = builder.apps(
                                    builder.c0(int_clamp_range),
                                    &[low_bound, high_bound, value_term],
                                );
                                let def_eq = builder.apps(
                                    builder.c0(int_clamp_range_def_eq),
                                    &[low_bound, high_bound, value_term],
                                );
                                let expanded_lhs = builder.app2(
                                    core.int_sub,
                                    high_bound,
                                    builder.app1(
                                        int_clamp_nonneg,
                                        builder.app2(core.int_sub, high_bound, lo_plus_cx),
                                    ),
                                );
                                let hi_sub_x = builder.app2(core.int_sub, high_bound, value_term);
                                let c_hi_x = builder.app1(int_clamp_nonneg, hi_sub_x);
                                let mid1 = builder.app2(core.int_sub, high_bound, c_hi_x);
                                let outer_fn = builder.lam("_y", int_type, |builder| {
                                    let high_bound = builder.var("hi");
                                    let right_term = builder.var("_y");
                                    let inner = builder.app1(
                                        int_clamp_nonneg,
                                        builder.app2(core.int_sub, high_bound, right_term),
                                    );
                                    builder.app2(core.int_sub, high_bound, inner)
                                });
                                let e_outer_1 = builder.cong(
                                    int_type, int_type, outer_fn, lo_plus_cx, value_term, e_lo,
                                );

                                // 0 <= hi - x => int_clamp_nonneg (hi - x) = hi - x
                                let x_refl = builder.app1(order_laws.int_le_refl, value_term);
                                let x_sub_x = builder.app2(core.int_sub, value_term, value_term);
                                let x_sub_x_le = builder.apps(
                                    builder.c0(order_laws.int_sub_monotone_antitone),
                                    &[value_term, high_bound, value_term, value_term, h_hi, x_refl],
                                );
                                let x_sub_x_eq =
                                    builder.app1(order_laws.int_sub_self_zero, value_term);
                                let z_le_hi_x = builder.apps(
                                    builder.c0(order_laws.int_le_subst_left),
                                    &[x_sub_x, zero, hi_sub_x, x_sub_x_eq, x_sub_x_le],
                                );
                                let c2 = builder.apps(
                                    builder.c0(int_clamp_nonneg_of_nonneg),
                                    &[hi_sub_x, z_le_hi_x],
                                );
                                let mid2 = builder.app2(core.int_sub, high_bound, hi_sub_x);
                                let sub_hi = builder.app1(core.int_sub, high_bound);
                                let e_outer_2 =
                                    builder.cong(int_type, int_type, sub_hi, c_hi_x, hi_sub_x, c2);

                                // hi - (hi - x) = hi + -(hi + -x) = hi + (-hi + x) = (hi + -hi) + x = 0 + x = x
                                let neg_x = builder.app1(core.int_neg, value_term);
                                let neg_hi = builder.app1(core.int_neg, high_bound);
                                let neg_neg_x = builder.app1(core.int_neg, neg_x);
                                let hi_plus_neg_x = builder.app2(core.int_add, high_bound, neg_x);
                                let neg_hi_sub_x = builder.app1(core.int_neg, hi_plus_neg_x);
                                let neg_hi_plus_nnx = builder.app2(core.int_add, neg_hi, neg_neg_x);
                                let neg_hi_plus_x = builder.app2(core.int_add, neg_hi, value_term);
                                let n1 = builder
                                    .apps(builder.c0(order_laws.int_neg_add), &[high_bound, neg_x]);
                                let add_neg_hi = builder.app1(core.int_add, neg_hi);
                                let n2 = builder.cong(
                                    int_type,
                                    int_type,
                                    add_neg_hi,
                                    neg_neg_x,
                                    value_term,
                                    builder.app1(order_laws.int_neg_neg, value_term),
                                );
                                let n12 = builder.trans(
                                    int_type,
                                    neg_hi_sub_x,
                                    neg_hi_plus_nnx,
                                    neg_hi_plus_x,
                                    n1,
                                    n2,
                                );
                                let s2 = builder.app2(core.int_add, high_bound, neg_hi_plus_x);
                                let s3 = builder.app2(
                                    core.int_add,
                                    builder.app2(core.int_add, high_bound, neg_hi),
                                    value_term,
                                );
                                let s4 = builder.app2(core.int_add, zero, value_term);
                                let add_hi = builder.app1(core.int_add, high_bound);
                                let p1 = builder.cong(
                                    int_type,
                                    int_type,
                                    add_hi,
                                    neg_hi_sub_x,
                                    neg_hi_plus_x,
                                    n12,
                                );
                                let assoc = builder.apps(
                                    builder.c0(order_laws.int_add_assoc),
                                    &[high_bound, neg_hi, value_term],
                                );
                                let p2 = builder.sym(int_type, s3, s2, assoc);
                                let add_x_right = builder.lam("_y", int_type, |builder| {
                                    let value_term = builder.var("x");
                                    let right_term = builder.var("_y");
                                    builder.app2(core.int_add, right_term, value_term)
                                });
                                let p3 = builder.cong(
                                    int_type,
                                    int_type,
                                    add_x_right,
                                    builder.app2(core.int_add, high_bound, neg_hi),
                                    zero,
                                    builder.app1(order_laws.int_add_neg_right, high_bound),
                                );
                                let p4 = builder.app1(order_laws.int_add_zero_left, value_term);
                                let e_outer_3 = builder.trans_chain(
                                    int_type,
                                    mid2,
                                    &[(s2, p1), (s3, p2), (s4, p3), (value_term, p4)],
                                );

                                builder.trans_chain(
                                    int_type,
                                    full_lhs,
                                    &[
                                        (expanded_lhs, def_eq),
                                        (mid1, e_outer_1),
                                        (mid2, e_outer_2),
                                        (value_term, e_outer_3),
                                    ],
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    Some(IntegerClampLaws {
        int_clamp_nonneg,
        int_clamp_nonneg_nonneg,
        int_clamp_nonneg_of_nonneg,
        int_clamp_nonneg_of_le_zero,
        int_le_clamp_nonneg,
        int_clamp_nonneg_le_of_le,
        int_clamp_nonneg_mono,
        int_clamp_nonneg_lt_of_lt,
        int_clamp_range,
        int_clamp_range_def_eq,
        int_clamp_range_id,
        int_clamp_range_mono,
        int_sub_def_eq,
        int_sub_lt_monotone_antitone_left,
        int_sub_lt_monotone_antitone_right,
        int_lt_to_sub_pos,
    })
}
