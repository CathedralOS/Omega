// Emits `Two`-valued integer comparison operators (`IntegerCompareOps`) and their
// soundness/completeness theorems against `int_le` and `int_lt` (`IntegerCompareLaws`).

use super::*;

// @Copypasta: `two_disc` is duplicated across `compare.rs`, `ieee.rs`, and `binary.rs`.
fn two_disc(
    builder: &Builder<'_>,
    left_is_one: bool,
    goal: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let two = builder.two();
    let two_zero_term = builder.two_zero();
    let two_one_term = builder.two_one();
    let left = if left_is_one {
        two_one_term
    } else {
        two_zero_term
    };
    let right = if left_is_one {
        two_zero_term
    } else {
        two_one_term
    };
    let motive = builder.lam("_td_w", two, |builder| {
        let witness = builder.var("_td_w");
        let p_ty = builder.id(two, left, witness);
        builder.lam("_td_p", p_ty, |builder| {
            let witness = builder.var("_td_w");
            let goal2 = builder.shift(goal, 0, 2);
            let self_id = builder.id(two, left, left);
            let dm = builder.lam("_td_b", two, |builder| builder.type_n(0));
            let (zb, ob) = if left_is_one {
                (goal2, self_id)
            } else {
                (self_id, goal2)
            };
            builder.case_two(dm, zb, ob, witness)
        })
    });
    let base = builder.refl(two, left);
    builder.id_elim(motive, base, right, eq)
}

/// Emit `Two`-valued integer comparison operators and structural `int_eq_bool`
/// soundness/completeness directly over [`IntegerCore`] without pulling in
/// [`IntegerOrderLaws`].
pub(super) fn emit_compare_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
) -> Option<IntegerCompareOps> {
    // 1. nat_eq_bool : Nat -> Nat -> Two
    let nat_eq_bool = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nt = builder.arrow(nat_type, builder.two());
            builder.arrow(nat_type, nt)
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nt = builder.arrow(nat_type, two);
            let nrec = builder.c_level(core.nat_rec, 0);
            let outer_motive = builder.lam("_", nat_type, |_| nt);
            let zero_branch = builder.lam("k", nat_type, |builder| {
                let km = builder.lam("_", nat_type, |_| two);
                let kz = builder.two_one();
                let ks = builder.lam("_", nat_type, |builder| {
                    builder.lam("_ih", two, |builder| builder.two_zero())
                });
                builder.apps(nrec, &[km, kz, ks, builder.var("k")])
            });
            let succ_branch = builder.lam("_m", nat_type, |builder| {
                builder.lam("ih", nt, |builder| {
                    builder.lam("k", nat_type, |builder| {
                        let km = builder.lam("_", nat_type, |_| two);
                        let kz = builder.two_zero();
                        let ks = builder.lam("p", nat_type, |builder| {
                            builder.lam("_kih", two, |builder| {
                                builder.apps(builder.var("ih"), &[builder.var("p")])
                            })
                        });
                        builder.apps(nrec, &[km, kz, ks, builder.var("k")])
                    })
                })
            });
            builder.lam("m", nat_type, |builder| {
                builder.apps(
                    nrec,
                    &[outer_motive, zero_branch, succ_branch, builder.var("m")],
                )
            })
        },
    )?;

    // 2. nat_eq_bool_refl : Π(m : Nat). Id Two (nat_eq_bool m m) TwoOne
    let nat_eq_bool_refl = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            builder.pi("m", nat_type, |builder| {
                let magnitude = builder.var("m");
                builder.id(
                    two,
                    builder.app2(nat_eq_bool, magnitude, magnitude),
                    builder.two_one(),
                )
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("m", nat_type, |builder| {
                let magnitude = builder.var("m");
                builder.id(
                    two,
                    builder.app2(nat_eq_bool, magnitude, magnitude),
                    builder.two_one(),
                )
            });
            let zero_case = builder.refl(two, builder.two_one());
            let succ_case = builder.lam("m", nat_type, |builder| {
                let magnitude = builder.var("m");
                let ih_ty = builder.id(
                    two,
                    builder.app2(nat_eq_bool, magnitude, magnitude),
                    builder.two_one(),
                );
                builder.lam("ih", ih_ty, |builder| builder.var("ih"))
            });
            builder.lam("m", nat_type, |builder| {
                builder.apps(nrec, &[motive, zero_case, succ_case, builder.var("m")])
            })
        },
    )?;

    // 3. nat_eq_bool_true_to_eq : Π(m k : Nat). Id Two (nat_eq_bool m k) TwoOne -> Id Nat m k
    let nat_eq_bool_true_to_eq = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            builder.pi("m", nat_type, |builder| {
                builder.pi("k", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let step_nat = builder.var("k");
                    builder.arrow(
                        builder.id(
                            two,
                            builder.app2(nat_eq_bool, magnitude, step_nat),
                            builder.two_one(),
                        ),
                        builder.id(nat_type, magnitude, step_nat),
                    )
                })
            })
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let outer_motive = builder.lam("m", nat_type, |builder| {
                builder.pi("k", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let step_nat = builder.var("k");
                    builder.arrow(
                        builder.id(
                            two,
                            builder.app2(nat_eq_bool, magnitude, step_nat),
                            builder.two_one(),
                        ),
                        builder.id(nat_type, magnitude, step_nat),
                    )
                })
            });
            let z_branch = builder.lam("k", nat_type, |builder| {
                let km = builder.lam("k", nat_type, |builder| {
                    let step_nat = builder.var("k");
                    builder.arrow(
                        builder.id(
                            two,
                            builder.app2(nat_eq_bool, builder.c0(core.nat_zero), step_nat),
                            builder.two_one(),
                        ),
                        builder.id(nat_type, builder.c0(core.nat_zero), step_nat),
                    )
                });
                let kz = builder.lam(
                    "_p",
                    builder.id(two, builder.two_one(), builder.two_one()),
                    |builder| builder.refl(nat_type, builder.c0(core.nat_zero)),
                );
                let ks = builder.lam("p", nat_type, |builder| {
                    let proof_term = builder.var("p");
                    let ih_ty = builder.arrow(
                        builder.id(
                            two,
                            builder.app2(nat_eq_bool, builder.c0(core.nat_zero), proof_term),
                            builder.two_one(),
                        ),
                        builder.id(nat_type, builder.c0(core.nat_zero), proof_term),
                    );
                    builder.lam("_ih", ih_ty, |builder| {
                        builder.lam(
                            "h",
                            builder.id(two, builder.two_zero(), builder.two_one()),
                            |builder| {
                                let sp = builder.app1(core.nat_succ, builder.var("p"));
                                two_disc(
                                    builder,
                                    false,
                                    builder.id(nat_type, builder.c0(core.nat_zero), sp),
                                    builder.var("h"),
                                )
                            },
                        )
                    })
                });
                builder.apps(nrec, &[km, kz, ks, builder.var("k")])
            });
            let s_branch = builder.lam("m", nat_type, |builder| {
                let ih_ty = builder.pi("k", nat_type, |builder| {
                    let magnitude = builder.var("m");
                    let step_nat = builder.var("k");
                    builder.arrow(
                        builder.id(
                            two,
                            builder.app2(nat_eq_bool, magnitude, step_nat),
                            builder.two_one(),
                        ),
                        builder.id(nat_type, magnitude, step_nat),
                    )
                });
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("k", nat_type, |builder| {
                        let km = builder.lam("k", nat_type, |builder| {
                            let sm = builder.app1(core.nat_succ, builder.var("m"));
                            let step_nat = builder.var("k");
                            builder.arrow(
                                builder.id(
                                    two,
                                    builder.app2(nat_eq_bool, sm, step_nat),
                                    builder.two_one(),
                                ),
                                builder.id(nat_type, sm, step_nat),
                            )
                        });
                        let kz = builder.lam(
                            "h",
                            builder.id(two, builder.two_zero(), builder.two_one()),
                            |builder| {
                                let sm = builder.app1(core.nat_succ, builder.var("m"));
                                two_disc(
                                    builder,
                                    false,
                                    builder.id(nat_type, sm, builder.c0(core.nat_zero)),
                                    builder.var("h"),
                                )
                            },
                        );
                        let ks = builder.lam("p", nat_type, |builder| {
                            let sm = builder.app1(core.nat_succ, builder.var("m"));
                            let proof_term = builder.var("p");
                            let kih_ty = builder.arrow(
                                builder.id(
                                    two,
                                    builder.app2(nat_eq_bool, sm, proof_term),
                                    builder.two_one(),
                                ),
                                builder.id(nat_type, sm, proof_term),
                            );
                            builder.lam("_kih", kih_ty, |builder| {
                                let magnitude = builder.var("m");
                                let proof_term = builder.var("p");
                                builder.lam(
                                    "h",
                                    builder.id(
                                        two,
                                        builder.app2(nat_eq_bool, magnitude, proof_term),
                                        builder.two_one(),
                                    ),
                                    |builder| {
                                        let magnitude = builder.var("m");
                                        let proof_term = builder.var("p");
                                        let eq_mp = builder.apps(
                                            builder.var("ih"),
                                            &[proof_term, builder.var("h")],
                                        );
                                        let succ_fn = builder.lam("_w", nat_type, |builder| {
                                            builder.app1(core.nat_succ, builder.var("_w"))
                                        });
                                        builder.cong(
                                            nat_type, nat_type, succ_fn, magnitude, proof_term,
                                            eq_mp,
                                        )
                                    },
                                )
                            })
                        });
                        builder.apps(nrec, &[km, kz, ks, builder.var("k")])
                    })
                })
            });
            builder.lam("m", nat_type, |builder| {
                builder.apps(nrec, &[outer_motive, z_branch, s_branch, builder.var("m")])
            })
        },
    )?;

    // 4. int_is_nonneg : Int -> Two
    let int_is_nonneg = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(core.int), builder.two()),
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let irec = builder.c_level(core.int_rec, 0);
            let motive = builder.lam("_", int_type, |_| two);
            let nonneg = builder.lam("_k", nat_type, |builder| builder.two_one());
            let negsucc = builder.lam("_k", nat_type, |builder| builder.two_zero());
            builder.lam("x", int_type, |builder| {
                builder.apps(irec, &[motive, nonneg, negsucc, builder.var("x")])
            })
        },
    )?;

    // 5. int_is_pos : Int -> Two
    let int_is_pos = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(core.int), builder.two()),
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            let imotive = builder.lam("_", int_type, |_| two);
            let nonneg = builder.lam("k", nat_type, |builder| {
                let nmotive = builder.lam("_", nat_type, |_| two);
                let two_zero_term = builder.two_zero();
                let succ_case = builder.lam("_m", nat_type, |builder| {
                    builder.lam("_ih", two, |builder| builder.two_one())
                });
                builder.apps(nrec, &[nmotive, two_zero_term, succ_case, builder.var("k")])
            });
            let negsucc = builder.lam("_k", nat_type, |builder| builder.two_zero());
            builder.lam("x", int_type, |builder| {
                builder.apps(irec, &[imotive, nonneg, negsucc, builder.var("x")])
            })
        },
    )?;

    // 6-7. int_le_bool, int_lt_bool : Int -> Int -> Two
    let mut def_sub_cmp = |pred: u32| -> Option<u32> {
        push_def(
            arena,
            declarations,
            |builder| {
                let int_type = builder.c0(core.int);
                let it = builder.arrow(int_type, builder.two());
                builder.arrow(int_type, it)
            },
            |builder| {
                let int_type = builder.c0(core.int);
                builder.lam("a", int_type, |builder| {
                    builder.lam("y", int_type, |builder| {
                        let sub = builder.app2(core.int_sub, builder.var("y"), builder.var("a"));
                        builder.app1(pred, sub)
                    })
                })
            },
        )
    };
    let int_le_bool = def_sub_cmp(int_is_nonneg)?;
    let int_lt_bool = def_sub_cmp(int_is_pos)?;

    // 8. int_eq_bool : Int -> Int -> Two (structural on NonNeg/NegSucc via nat_eq_bool)
    let int_eq_bool = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let it = builder.arrow(int_type, builder.two());
            builder.arrow(int_type, it)
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let it = builder.arrow(int_type, two);
            let irec = builder.c_level(core.int_rec, 0);
            let outer_motive = builder.lam("_", int_type, |_| it);
            let nonneg_a = builder.lam("m", nat_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let ym = builder.lam("_", int_type, |_| two);
                    let yn = builder.lam("k", nat_type, |builder| {
                        builder.app2(nat_eq_bool, builder.var("m"), builder.var("k"))
                    });
                    let ys = builder.lam("_k", nat_type, |builder| builder.two_zero());
                    builder.apps(irec, &[ym, yn, ys, builder.var("y")])
                })
            });
            let negsucc_a = builder.lam("m", nat_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let ym = builder.lam("_", int_type, |_| two);
                    let yn = builder.lam("_k", nat_type, |builder| builder.two_zero());
                    let ys = builder.lam("k", nat_type, |builder| {
                        builder.app2(nat_eq_bool, builder.var("m"), builder.var("k"))
                    });
                    builder.apps(irec, &[ym, yn, ys, builder.var("y")])
                })
            });
            builder.lam("a", int_type, |builder| {
                builder.apps(irec, &[outer_motive, nonneg_a, negsucc_a, builder.var("a")])
            })
        },
    )?;

    // 9. int_eq_bool_refl : Π(a : Int). Id Two (int_eq_bool a a) TwoOne
    let int_eq_bool_refl = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    two,
                    builder.app2(int_eq_bool, left_term, left_term),
                    builder.two_one(),
                )
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let irec = builder.c_level(core.int_rec, 0);
            let motive = builder.lam("a", int_type, |builder| {
                let left_term = builder.var("a");
                builder.id(
                    two,
                    builder.app2(int_eq_bool, left_term, left_term),
                    builder.two_one(),
                )
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                builder.app1(nat_eq_bool_refl, builder.var("k"))
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                builder.app1(nat_eq_bool_refl, builder.var("k"))
            });
            builder.lam("a", int_type, |builder| {
                builder.apps(irec, &[motive, nonneg, negsucc, builder.var("a")])
            })
        },
    )?;

    // 10. int_eq_bool_true_to_eq : Π(a y : Int). Id Two (int_eq_bool a y) TwoOne -> Id Int a y
    let int_eq_bool_true_to_eq = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.id(
                            two,
                            builder.app2(int_eq_bool, left_term, right_term),
                            builder.two_one(),
                        ),
                        builder.id(int_type, left_term, right_term),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let irec = builder.c_level(core.int_rec, 0);
            let outer_motive = builder.lam("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.id(
                            two,
                            builder.app2(int_eq_bool, left_term, right_term),
                            builder.two_one(),
                        ),
                        builder.id(int_type, left_term, right_term),
                    )
                })
            });
            let nonneg_a = builder.lam("m", nat_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let ym = builder.lam("y", int_type, |builder| {
                        let nm = builder.app1(core.int_nonneg, builder.var("m"));
                        let right_term = builder.var("y");
                        builder.arrow(
                            builder.id(
                                two,
                                builder.app2(int_eq_bool, nm, right_term),
                                builder.two_one(),
                            ),
                            builder.id(int_type, nm, right_term),
                        )
                    });
                    let yn = builder.lam("k", nat_type, |builder| {
                        let magnitude = builder.var("m");
                        let step_nat = builder.var("k");
                        builder.lam(
                            "h",
                            builder.id(
                                two,
                                builder.app2(nat_eq_bool, magnitude, step_nat),
                                builder.two_one(),
                            ),
                            |builder| {
                                let magnitude = builder.var("m");
                                let step_nat = builder.var("k");
                                let eq_mk = builder.apps(
                                    builder.c0(nat_eq_bool_true_to_eq),
                                    &[magnitude, step_nat, builder.var("h")],
                                );
                                let ctor = builder.lam("_w", nat_type, |builder| {
                                    builder.app1(core.int_nonneg, builder.var("_w"))
                                });
                                builder.cong(nat_type, int_type, ctor, magnitude, step_nat, eq_mk)
                            },
                        )
                    });
                    let ys = builder.lam("k", nat_type, |builder| {
                        builder.lam(
                            "h",
                            builder.id(two, builder.two_zero(), builder.two_one()),
                            |builder| {
                                let nm = builder.app1(core.int_nonneg, builder.var("m"));
                                let nk = builder.app1(core.int_negsucc, builder.var("k"));
                                two_disc(
                                    builder,
                                    false,
                                    builder.id(int_type, nm, nk),
                                    builder.var("h"),
                                )
                            },
                        )
                    });
                    builder.apps(irec, &[ym, yn, ys, builder.var("y")])
                })
            });
            let negsucc_a = builder.lam("m", nat_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let ym = builder.lam("y", int_type, |builder| {
                        let nm = builder.app1(core.int_negsucc, builder.var("m"));
                        let right_term = builder.var("y");
                        builder.arrow(
                            builder.id(
                                two,
                                builder.app2(int_eq_bool, nm, right_term),
                                builder.two_one(),
                            ),
                            builder.id(int_type, nm, right_term),
                        )
                    });
                    let yn = builder.lam("k", nat_type, |builder| {
                        builder.lam(
                            "h",
                            builder.id(two, builder.two_zero(), builder.two_one()),
                            |builder| {
                                let nm = builder.app1(core.int_negsucc, builder.var("m"));
                                let nk = builder.app1(core.int_nonneg, builder.var("k"));
                                two_disc(
                                    builder,
                                    false,
                                    builder.id(int_type, nm, nk),
                                    builder.var("h"),
                                )
                            },
                        )
                    });
                    let ys = builder.lam("k", nat_type, |builder| {
                        let magnitude = builder.var("m");
                        let step_nat = builder.var("k");
                        builder.lam(
                            "h",
                            builder.id(
                                two,
                                builder.app2(nat_eq_bool, magnitude, step_nat),
                                builder.two_one(),
                            ),
                            |builder| {
                                let magnitude = builder.var("m");
                                let step_nat = builder.var("k");
                                let eq_mk = builder.apps(
                                    builder.c0(nat_eq_bool_true_to_eq),
                                    &[magnitude, step_nat, builder.var("h")],
                                );
                                let ctor = builder.lam("_w", nat_type, |builder| {
                                    builder.app1(core.int_negsucc, builder.var("_w"))
                                });
                                builder.cong(nat_type, int_type, ctor, magnitude, step_nat, eq_mk)
                            },
                        )
                    });
                    builder.apps(irec, &[ym, yn, ys, builder.var("y")])
                })
            });
            builder.lam("a", int_type, |builder| {
                builder.apps(irec, &[outer_motive, nonneg_a, negsucc_a, builder.var("a")])
            })
        },
    )?;

    // 11. int_eq_to_eq_bool_true : Π(a y : Int). Id Int a y -> Id Two (int_eq_bool a y) TwoOne
    let int_eq_to_eq_bool_true = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.id(int_type, left_term, right_term),
                        builder.id(
                            two,
                            builder.app2(int_eq_bool, left_term, right_term),
                            builder.two_one(),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.lam(
                        "h",
                        builder.id(int_type, left_term, right_term),
                        |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let pred = builder.lam("_w", int_type, |builder| {
                                let a1 = builder.shift(left_term, 0, 1);
                                builder.id(
                                    two,
                                    builder.app2(int_eq_bool, a1, builder.var("_w")),
                                    builder.two_one(),
                                )
                            });
                            let base = builder.app1(int_eq_bool_refl, left_term);
                            builder.transport(
                                int_type,
                                pred,
                                left_term,
                                right_term,
                                builder.var("h"),
                                base,
                            )
                        },
                    )
                })
            })
        },
    )?;

    Some(IntegerCompareOps {
        nat_eq_bool,
        nat_eq_bool_refl,
        nat_eq_bool_true_to_eq,
        int_is_nonneg,
        int_is_pos,
        int_le_bool,
        int_lt_bool,
        int_eq_bool,
        int_eq_bool_refl,
        int_eq_bool_true_to_eq,
        int_eq_to_eq_bool_true,
    })
}

/// From `h : Id Int (int_sub b a) (NonNeg k)`, prove `Id Int (int_add a (NonNeg k)) b`.
fn add_nonneg_from_sub(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    witness_nat: TermHandle,
    hypothesis: TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let nk = builder.app1(core.int_nonneg, witness_nat);
    let sub = builder.app2(core.int_sub, right_term, left_term);
    let a_plus_nk = builder.app2(core.int_add, left_term, nk);
    let nk_plus_a = builder.app2(core.int_add, nk, left_term);
    let sub_plus_a = builder.app2(core.int_add, sub, left_term);
    let s1 = builder.app2(order_laws.int_add_comm, left_term, nk);
    let h_sym = builder.sym(int_type, sub, nk, hypothesis);
    let add_a_fn = builder.lam("_w", int_type, |builder| {
        let a1 = builder.shift(left_term, 0, 1);
        builder.app2(core.int_add, builder.var("_w"), a1)
    });
    let s2 = builder.cong(int_type, int_type, add_a_fn, nk, sub, h_sym);
    let s3 = builder.app2(order_laws.int_add_cancel_sub, right_term, left_term);
    builder.trans_chain(
        int_type,
        a_plus_nk,
        &[(nk_plus_a, s1), (sub_plus_a, s2), (right_term, s3)],
    )
}

/// Convert `eq : Id Int (int_add a (NonNeg (Succ k))) y` into `int_lt a y`.
fn lt_from_add_succ(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    witness_nat: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let one = builder.c0(core.int_one);
    let nk = builder.app1(core.int_nonneg, witness_nat);
    let nsk = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, witness_nat));
    let lhs = builder.app2(core.int_add, builder.app2(core.int_add, left_term, one), nk);
    let mid1 = builder.app2(core.int_add, left_term, builder.app2(core.int_add, one, nk));
    let mid2 = builder.app2(core.int_add, left_term, nsk);
    let s1 = builder.apps(builder.c0(order_laws.int_add_assoc), &[left_term, one, nk]);
    let one_nat = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
    let one_plus_nk = builder.app2(order_laws.int_add_nonneg_add, one_nat, witness_nat);
    let add_a_fn = builder.lam("_w", int_type, |builder| {
        let a1 = builder.shift(left_term, 0, 1);
        builder.app2(core.int_add, a1, builder.var("_w"))
    });
    let s2 = builder.cong(
        int_type,
        int_type,
        add_a_fn,
        builder.app2(core.int_add, one, nk),
        nsk,
        one_plus_nk,
    );
    let full = builder.trans_chain(int_type, lhs, &[(mid1, s1), (mid2, s2), (right_term, eq)]);
    builder.ascribe(
        builder.app2(core.int_lt, left_term, right_term),
        builder.pair(witness_nat, full),
    )
}

/// Convert `h : int_lt a y` into `Id Int (int_add a (NonNeg (Succ (fst h)))) y`.
fn add_succ_from_lt(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    hypothesis: TermHandle,
) -> (TermHandle, TermHandle) {
    let int_type = builder.c0(core.int);
    let one = builder.c0(core.int_one);
    let witness_nat = builder.fst(hypothesis);
    let nk = builder.app1(core.int_nonneg, witness_nat);
    let nsk = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, witness_nat));
    let start = builder.app2(core.int_add, left_term, nsk);
    let mid1 = builder.app2(core.int_add, left_term, builder.app2(core.int_add, one, nk));
    let mid2 = builder.app2(core.int_add, builder.app2(core.int_add, left_term, one), nk);
    let one_nat = builder.app1(core.nat_succ, builder.c0(core.nat_zero));
    let one_plus_nk = builder.app2(order_laws.int_add_nonneg_add, one_nat, witness_nat);
    let nsk_eq = builder.sym(
        int_type,
        builder.app2(core.int_add, one, nk),
        nsk,
        one_plus_nk,
    );
    let add_a_fn = builder.lam("_w", int_type, |builder| {
        let a1 = builder.shift(left_term, 0, 1);
        builder.app2(core.int_add, a1, builder.var("_w"))
    });
    let s1 = builder.cong(
        int_type,
        int_type,
        add_a_fn,
        nsk,
        builder.app2(core.int_add, one, nk),
        nsk_eq,
    );
    let assoc = builder.apps(builder.c0(order_laws.int_add_assoc), &[left_term, one, nk]);
    let s2 = builder.sym(int_type, mid2, mid1, assoc);
    let eq = builder.trans_chain(
        int_type,
        start,
        &[
            (mid1, s1),
            (mid2, s2),
            (right_term, builder.snd(hypothesis)),
        ],
    );
    (witness_nat, eq)
}

/// From `h : Id Int (int_sub b a) (NegSucc k)`, prove `int_lt b a`.
fn lt_rev_from_sub_negsucc(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    witness_nat: TermHandle,
    hypothesis: TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let neg_k = builder.app1(core.int_negsucc, witness_nat);
    let pos_sk = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, witness_nat));
    let y_eq = builder.apps(
        builder.c0(order_laws.int_sub_right_inv),
        &[right_term, left_term, neg_k, hypothesis],
    );
    let neg_k_plus_a = builder.app2(core.int_add, neg_k, left_term);
    let a_plus_neg_k = builder.app2(core.int_add, left_term, neg_k);
    let lhs = builder.app2(core.int_add, right_term, pos_sk);
    let t1 = builder.app2(core.int_add, neg_k_plus_a, pos_sk);
    let t2 = builder.app2(core.int_add, a_plus_neg_k, pos_sk);
    let t3 = builder.app2(
        core.int_add,
        left_term,
        builder.app2(core.int_add, neg_k, pos_sk),
    );
    let t4 = builder.app2(core.int_add, left_term, builder.c0(core.int_zero));
    let add_pos_fn = builder.lam("_w", int_type, |builder| {
        let pos1 = builder.shift(pos_sk, 0, 1);
        builder.app2(core.int_add, builder.var("_w"), pos1)
    });
    let s1 = builder.cong(
        int_type,
        int_type,
        add_pos_fn,
        right_term,
        neg_k_plus_a,
        y_eq,
    );
    let s2 = builder.cong(
        int_type,
        int_type,
        add_pos_fn,
        neg_k_plus_a,
        a_plus_neg_k,
        builder.app2(order_laws.int_add_comm, neg_k, left_term),
    );
    let s3 = builder.apps(
        builder.c0(order_laws.int_add_assoc),
        &[left_term, neg_k, pos_sk],
    );
    let add_a_fn = builder.lam("_w", int_type, |builder| {
        let a1 = builder.shift(left_term, 0, 1);
        builder.app2(core.int_add, a1, builder.var("_w"))
    });
    let s4 = builder.cong(
        int_type,
        int_type,
        add_a_fn,
        builder.app2(core.int_add, neg_k, pos_sk),
        builder.c0(core.int_zero),
        builder.app1(order_laws.int_add_neg_right, neg_k),
    );
    let s5 = builder.app1(order_laws.int_add_zero_right, left_term);
    let eq = builder.trans_chain(
        int_type,
        lhs,
        &[(t1, s1), (t2, s2), (t3, s3), (t4, s4), (left_term, s5)],
    );
    lt_from_add_succ(
        builder,
        core,
        order_laws,
        right_term,
        left_term,
        witness_nat,
        eq,
    )
}

/// From `eq : Id Int (int_add a (NonNeg k)) b`, prove `Id Int (int_sub b a) (NonNeg k)`.
fn sub_eq_nonneg_from_add(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    nk: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let nk_plus_a = builder.app2(core.int_add, nk, left_term);
    let a_plus_nk = builder.app2(core.int_add, left_term, nk);
    let comm = builder.app2(order_laws.int_add_comm, nk, left_term);
    let nk_plus_a_eq_y = builder.trans(int_type, nk_plus_a, a_plus_nk, right_term, comm, eq);
    let nk_eq_sub = builder.apps(
        builder.c0(order_laws.int_add_right_inv),
        &[nk, left_term, right_term, nk_plus_a_eq_y],
    );
    builder.sym(
        int_type,
        nk,
        builder.app2(core.int_sub, right_term, left_term),
        nk_eq_sub,
    )
}

/// From `eq : Id Int (int_add b (NonNeg (Succ k))) a`, prove `Id Int (int_sub b a) (NegSucc k)`.
fn sub_eq_negsucc_from_lt_rev(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    witness_nat: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let neg_k = builder.app1(core.int_negsucc, witness_nat);
    let pos_sk = builder.app1(core.int_nonneg, builder.app1(core.nat_succ, witness_nat));
    let neg_k_plus_a = builder.app2(core.int_add, neg_k, left_term);
    let a_plus_neg_k = builder.app2(core.int_add, left_term, neg_k);
    let y_plus_pos = builder.app2(core.int_add, right_term, pos_sk);
    let t2 = builder.app2(core.int_add, y_plus_pos, neg_k);
    let t3 = builder.app2(
        core.int_add,
        right_term,
        builder.app2(core.int_add, pos_sk, neg_k),
    );
    let t4 = builder.app2(core.int_add, right_term, builder.c0(core.int_zero));
    let s1 = builder.app2(order_laws.int_add_comm, neg_k, left_term);
    let eq_sym = builder.sym(int_type, y_plus_pos, left_term, eq);
    let add_neg_fn = builder.lam("_w", int_type, |builder| {
        let neg1 = builder.shift(neg_k, 0, 1);
        builder.app2(core.int_add, builder.var("_w"), neg1)
    });
    let s2 = builder.cong(
        int_type, int_type, add_neg_fn, left_term, y_plus_pos, eq_sym,
    );
    let s3 = builder.apps(
        builder.c0(order_laws.int_add_assoc),
        &[right_term, pos_sk, neg_k],
    );
    let add_y_fn = builder.lam("_w", int_type, |builder| {
        let y1 = builder.shift(right_term, 0, 1);
        builder.app2(core.int_add, y1, builder.var("_w"))
    });
    let s4 = builder.cong(
        int_type,
        int_type,
        add_y_fn,
        builder.app2(core.int_add, pos_sk, neg_k),
        builder.c0(core.int_zero),
        builder.app1(order_laws.int_add_neg_left, neg_k),
    );
    let s5 = builder.app1(order_laws.int_add_zero_right, right_term);
    let neg_k_plus_a_eq_y = builder.trans_chain(
        int_type,
        neg_k_plus_a,
        &[
            (a_plus_neg_k, s1),
            (t2, s2),
            (t3, s3),
            (t4, s4),
            (right_term, s5),
        ],
    );
    let neg_k_eq_sub = builder.apps(
        builder.c0(order_laws.int_add_right_inv),
        &[neg_k, left_term, right_term, neg_k_plus_a_eq_y],
    );
    builder.sym(
        int_type,
        neg_k,
        builder.app2(core.int_sub, right_term, left_term),
        neg_k_eq_sub,
    )
}

fn split_sub_pred(
    builder: &Builder<'_>,
    core: IntegerCore,
    pred_decl: u32,
    expected: TermHandle,
    build_goal: impl Fn(&Builder<'_>, TermHandle, TermHandle) -> TermHandle,
    build_nonneg: impl FnOnce(
        &Builder<'_>,
        TermHandle,
        TermHandle,
        TermHandle,
        TermHandle,
    ) -> TermHandle,
    build_negsucc: impl FnOnce(
        &Builder<'_>,
        TermHandle,
        TermHandle,
        TermHandle,
        TermHandle,
    ) -> TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let nat_type = builder.c0(core.nat);
    let two = builder.two();
    let irec = builder.c_level(core.int_rec, 0);
    builder.lam("a", int_type, |builder| {
        builder.lam("y", int_type, |builder| {
            let left_term = builder.var("a");
            let right_term = builder.var("y");
            let sub = builder.app2(core.int_sub, right_term, left_term);
            let motive = builder.lam("d", int_type, |builder| {
                let left_term = builder.var("a");
                let right_term = builder.var("y");
                let divisor = builder.var("d");
                let sub = builder.app2(core.int_sub, right_term, left_term);
                let h_ty = builder.id(int_type, sub, divisor);
                let p_ty = builder.id(two, builder.app1(pred_decl, divisor), expected);
                let goal_type = build_goal(builder, left_term, right_term);
                builder.arrow(h_ty, builder.arrow(p_ty, goal_type))
            });
            let nonneg = builder.lam("k", nat_type, |builder| {
                let left_term = builder.var("a");
                let right_term = builder.var("y");
                let step_nat = builder.var("k");
                let signed_witness = builder.app1(core.int_nonneg, step_nat);
                let sub = builder.app2(core.int_sub, right_term, left_term);
                let h_ty = builder.id(int_type, sub, signed_witness);
                builder.lam("h", h_ty, |builder| {
                    let step_nat = builder.var("k");
                    let signed_witness = builder.app1(core.int_nonneg, step_nat);
                    let p_ty = builder.id(two, builder.app1(pred_decl, signed_witness), expected);
                    builder.lam("p", p_ty, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let step_nat = builder.var("k");
                        let hypothesis = builder.var("h");
                        build_nonneg(builder, left_term, right_term, step_nat, hypothesis)
                    })
                })
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let left_term = builder.var("a");
                let right_term = builder.var("y");
                let step_nat = builder.var("k");
                let signed_witness = builder.app1(core.int_negsucc, step_nat);
                let sub = builder.app2(core.int_sub, right_term, left_term);
                let h_ty = builder.id(int_type, sub, signed_witness);
                builder.lam("h", h_ty, |builder| {
                    let step_nat = builder.var("k");
                    let signed_witness = builder.app1(core.int_negsucc, step_nat);
                    let p_ty = builder.id(two, builder.app1(pred_decl, signed_witness), expected);
                    builder.lam("p", p_ty, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let step_nat = builder.var("k");
                        let hypothesis = builder.var("h");
                        build_negsucc(builder, left_term, right_term, step_nat, hypothesis)
                    })
                })
            });
            let elim = builder.apps(irec, &[motive, nonneg, negsucc, sub]);
            builder.apps(elim, &[builder.refl(int_type, sub)])
        })
    })
}

pub(super) fn emit_compare_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    ops: IntegerCompareOps,
) -> Option<IntegerCompareLaws> {
    // 1. int_le_bool_true_to_le
    let int_le_bool_true_to_le = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let bool_eq_type = builder.id(
                        two,
                        builder.app2(ops.int_le_bool, left_term, right_term),
                        builder.two_one(),
                    );
                    builder.arrow(
                        bool_eq_type,
                        builder.app2(core.int_le, left_term, right_term),
                    )
                })
            })
        },
        |builder| {
            split_sub_pred(
                builder,
                core,
                ops.int_is_nonneg,
                builder.two_one(),
                |builder, left_term, right_term| builder.app2(core.int_le, left_term, right_term),
                |builder, left_term, right_term, witness_nat, hypothesis| {
                    let eq = add_nonneg_from_sub(
                        builder,
                        core,
                        order_laws,
                        left_term,
                        right_term,
                        witness_nat,
                        hypothesis,
                    );
                    builder.ascribe(
                        builder.app2(core.int_le, left_term, right_term),
                        builder.pair(witness_nat, eq),
                    )
                },
                |builder, left_term, right_term, _step_nat, _hypothesis| {
                    two_disc(
                        builder,
                        false,
                        builder.app2(core.int_le, left_term, right_term),
                        builder.var("p"),
                    )
                },
            )
        },
    )?;

    // 2. int_le_to_le_bool_true
    let int_le_to_le_bool_true = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(core.int_le, left_term, right_term),
                        builder.id(
                            two,
                            builder.app2(ops.int_le_bool, left_term, right_term),
                            builder.two_one(),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.lam(
                        "h",
                        builder.app2(core.int_le, left_term, right_term),
                        |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let hypothesis = builder.var("h");
                            let nk = builder.app1(core.int_nonneg, builder.fst(hypothesis));
                            let sub_eq = sub_eq_nonneg_from_add(
                                builder,
                                core,
                                order_laws,
                                left_term,
                                right_term,
                                nk,
                                builder.snd(hypothesis),
                            );
                            let pred = builder.lam("_w", int_type, |builder| {
                                builder.app1(ops.int_is_nonneg, builder.var("_w"))
                            });
                            builder.cong(
                                int_type,
                                two,
                                pred,
                                builder.app2(core.int_sub, right_term, left_term),
                                nk,
                                sub_eq,
                            )
                        },
                    )
                })
            })
        },
    )?;

    // 3. int_le_bool_false_to_lt
    let int_le_bool_false_to_lt = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let bool_eq_type = builder.id(
                        two,
                        builder.app2(ops.int_le_bool, left_term, right_term),
                        builder.two_zero(),
                    );
                    builder.arrow(
                        bool_eq_type,
                        builder.app2(core.int_lt, right_term, left_term),
                    )
                })
            })
        },
        |builder| {
            split_sub_pred(
                builder,
                core,
                ops.int_is_nonneg,
                builder.two_zero(),
                |builder, left_term, right_term| builder.app2(core.int_lt, right_term, left_term),
                |builder, left_term, right_term, _step_nat, _hypothesis| {
                    two_disc(
                        builder,
                        true,
                        builder.app2(core.int_lt, right_term, left_term),
                        builder.var("p"),
                    )
                },
                |builder, left_term, right_term, witness_nat, hypothesis| {
                    lt_rev_from_sub_negsucc(
                        builder,
                        core,
                        order_laws,
                        left_term,
                        right_term,
                        witness_nat,
                        hypothesis,
                    )
                },
            )
        },
    )?;

    // 4. int_lt_to_le_bool_false
    let int_lt_to_le_bool_false = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(core.int_lt, right_term, left_term),
                        builder.id(
                            two,
                            builder.app2(ops.int_le_bool, left_term, right_term),
                            builder.two_zero(),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.lam(
                        "h",
                        builder.app2(core.int_lt, right_term, left_term),
                        |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let hypothesis = builder.var("h");
                            let (step_nat, eq) = add_succ_from_lt(
                                builder, core, order_laws, right_term, left_term, hypothesis,
                            );
                            let sub_eq = sub_eq_negsucc_from_lt_rev(
                                builder, core, order_laws, left_term, right_term, step_nat, eq,
                            );
                            let pred = builder.lam("_w", int_type, |builder| {
                                builder.app1(ops.int_is_nonneg, builder.var("_w"))
                            });
                            builder.cong(
                                int_type,
                                two,
                                pred,
                                builder.app2(core.int_sub, right_term, left_term),
                                builder.app1(core.int_negsucc, step_nat),
                                sub_eq,
                            )
                        },
                    )
                })
            })
        },
    )?;

    // 5. int_lt_bool_true_to_lt
    let int_lt_bool_true_to_lt = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let bool_eq_type = builder.id(
                        two,
                        builder.app2(ops.int_lt_bool, left_term, right_term),
                        builder.two_one(),
                    );
                    builder.arrow(
                        bool_eq_type,
                        builder.app2(core.int_lt, left_term, right_term),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            split_sub_pred(
                builder,
                core,
                ops.int_is_pos,
                builder.two_one(),
                |builder, left_term, right_term| builder.app2(core.int_lt, left_term, right_term),
                |builder, _left_term, _right_term, witness_nat, _hypothesis| {
                    let motive = builder.lam("m", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let magnitude = builder.var("m");
                        let signed_witness = builder.app1(core.int_nonneg, magnitude);
                        let h_ty = builder.id(
                            int_type,
                            builder.app2(core.int_sub, right_term, left_term),
                            signed_witness,
                        );
                        let p_ty = builder.id(
                            two,
                            builder.app1(ops.int_is_pos, signed_witness),
                            builder.two_one(),
                        );
                        builder.arrow(
                            h_ty,
                            builder.arrow(p_ty, builder.app2(core.int_lt, left_term, right_term)),
                        )
                    });
                    let z_case = builder.lam(
                        "_hz",
                        builder.id(
                            int_type,
                            builder.app2(core.int_sub, builder.var("y"), builder.var("a")),
                            builder.c0(core.int_zero),
                        ),
                        |builder| {
                            builder.lam(
                                "pz",
                                builder.id(two, builder.two_zero(), builder.two_one()),
                                |builder| {
                                    two_disc(
                                        builder,
                                        false,
                                        builder.app2(
                                            core.int_lt,
                                            builder.var("a"),
                                            builder.var("y"),
                                        ),
                                        builder.var("pz"),
                                    )
                                },
                            )
                        },
                    );
                    let s_case = builder.lam("m", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let magnitude = builder.var("m");
                        let dm = builder.app1(core.int_nonneg, magnitude);
                        let ih_ty = builder.arrow(
                            builder.id(
                                int_type,
                                builder.app2(core.int_sub, right_term, left_term),
                                dm,
                            ),
                            builder.arrow(
                                builder.id(
                                    two,
                                    builder.app1(ops.int_is_pos, dm),
                                    builder.two_one(),
                                ),
                                builder.app2(core.int_lt, left_term, right_term),
                            ),
                        );
                        builder.lam("_ih", ih_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let sm = builder.app1(core.nat_succ, builder.var("m"));
                            let dsm = builder.app1(core.int_nonneg, sm);
                            builder.lam(
                                "hs",
                                builder.id(
                                    int_type,
                                    builder.app2(core.int_sub, right_term, left_term),
                                    dsm,
                                ),
                                |builder| {
                                    builder.lam(
                                        "_ps",
                                        builder.id(two, builder.two_one(), builder.two_one()),
                                        |builder| {
                                            let left_term = builder.var("a");
                                            let right_term = builder.var("y");
                                            let magnitude = builder.var("m");
                                            let sm = builder.app1(core.nat_succ, magnitude);
                                            let eq = add_nonneg_from_sub(
                                                builder,
                                                core,
                                                order_laws,
                                                left_term,
                                                right_term,
                                                sm,
                                                builder.var("hs"),
                                            );
                                            lt_from_add_succ(
                                                builder, core, order_laws, left_term, right_term,
                                                magnitude, eq,
                                            )
                                        },
                                    )
                                },
                            )
                        })
                    });
                    let elim = builder.apps(nrec, &[motive, z_case, s_case, witness_nat]);
                    builder.apps(elim, &[builder.var("h"), builder.var("p")])
                },
                |builder, left_term, right_term, _step_nat, _hypothesis| {
                    two_disc(
                        builder,
                        false,
                        builder.app2(core.int_lt, left_term, right_term),
                        builder.var("p"),
                    )
                },
            )
        },
    )?;

    // 6. int_lt_to_lt_bool_true
    let int_lt_to_lt_bool_true = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(core.int_lt, left_term, right_term),
                        builder.id(
                            two,
                            builder.app2(ops.int_lt_bool, left_term, right_term),
                            builder.two_one(),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.lam(
                        "h",
                        builder.app2(core.int_lt, left_term, right_term),
                        |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let hypothesis = builder.var("h");
                            let (step_nat, eq) = add_succ_from_lt(
                                builder, core, order_laws, left_term, right_term, hypothesis,
                            );
                            let nsk = builder
                                .app1(core.int_nonneg, builder.app1(core.nat_succ, step_nat));
                            let sub_eq = sub_eq_nonneg_from_add(
                                builder, core, order_laws, left_term, right_term, nsk, eq,
                            );
                            let pred = builder.lam("_w", int_type, |builder| {
                                builder.app1(ops.int_is_pos, builder.var("_w"))
                            });
                            builder.cong(
                                int_type,
                                two,
                                pred,
                                builder.app2(core.int_sub, right_term, left_term),
                                nsk,
                                sub_eq,
                            )
                        },
                    )
                })
            })
        },
    )?;

    // 7. int_lt_bool_false_to_le
    let int_lt_bool_false_to_le = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let bool_eq_type = builder.id(
                        two,
                        builder.app2(ops.int_lt_bool, left_term, right_term),
                        builder.two_zero(),
                    );
                    builder.arrow(
                        bool_eq_type,
                        builder.app2(core.int_le, right_term, left_term),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            split_sub_pred(
                builder,
                core,
                ops.int_is_pos,
                builder.two_zero(),
                |builder, left_term, right_term| builder.app2(core.int_le, right_term, left_term),
                |builder, _left_term, _right_term, witness_nat, _hypothesis| {
                    let motive = builder.lam("m", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let magnitude = builder.var("m");
                        let signed_witness = builder.app1(core.int_nonneg, magnitude);
                        let h_ty = builder.id(
                            int_type,
                            builder.app2(core.int_sub, right_term, left_term),
                            signed_witness,
                        );
                        let p_ty = builder.id(
                            two,
                            builder.app1(ops.int_is_pos, signed_witness),
                            builder.two_zero(),
                        );
                        builder.arrow(
                            h_ty,
                            builder.arrow(p_ty, builder.app2(core.int_le, right_term, left_term)),
                        )
                    });
                    let z_case = builder.lam(
                        "hz",
                        builder.id(
                            int_type,
                            builder.app2(core.int_sub, builder.var("y"), builder.var("a")),
                            builder.c0(core.int_zero),
                        ),
                        |builder| {
                            builder.lam(
                                "_pz",
                                builder.id(two, builder.two_zero(), builder.two_zero()),
                                |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let a_eq_y = add_nonneg_from_sub(
                                        builder,
                                        core,
                                        order_laws,
                                        left_term,
                                        right_term,
                                        builder.c0(core.nat_zero),
                                        builder.var("hz"),
                                    );
                                    let y_eq_a =
                                        builder.sym(int_type, left_term, right_term, a_eq_y);
                                    builder.apps(
                                        builder.c0(order_laws.int_eq_to_le),
                                        &[right_term, left_term, y_eq_a],
                                    )
                                },
                            )
                        },
                    );
                    let s_case = builder.lam("m", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let magnitude = builder.var("m");
                        let dm = builder.app1(core.int_nonneg, magnitude);
                        let ih_ty = builder.arrow(
                            builder.id(
                                int_type,
                                builder.app2(core.int_sub, right_term, left_term),
                                dm,
                            ),
                            builder.arrow(
                                builder.id(
                                    two,
                                    builder.app1(ops.int_is_pos, dm),
                                    builder.two_zero(),
                                ),
                                builder.app2(core.int_le, right_term, left_term),
                            ),
                        );
                        builder.lam("_ih", ih_ty, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let dsm = builder.app1(
                                core.int_nonneg,
                                builder.app1(core.nat_succ, builder.var("m")),
                            );
                            builder.lam(
                                "_hs",
                                builder.id(
                                    int_type,
                                    builder.app2(core.int_sub, right_term, left_term),
                                    dsm,
                                ),
                                |builder| {
                                    builder.lam(
                                        "ps",
                                        builder.id(two, builder.two_one(), builder.two_zero()),
                                        |builder| {
                                            two_disc(
                                                builder,
                                                true,
                                                builder.app2(
                                                    core.int_le,
                                                    builder.var("y"),
                                                    builder.var("a"),
                                                ),
                                                builder.var("ps"),
                                            )
                                        },
                                    )
                                },
                            )
                        })
                    });
                    let elim = builder.apps(nrec, &[motive, z_case, s_case, witness_nat]);
                    builder.apps(elim, &[builder.var("h"), builder.var("p")])
                },
                |builder, left_term, right_term, witness_nat, hypothesis| {
                    let lt = lt_rev_from_sub_negsucc(
                        builder,
                        core,
                        order_laws,
                        left_term,
                        right_term,
                        witness_nat,
                        hypothesis,
                    );
                    builder.apps(
                        builder.c0(order_laws.int_lt_to_le),
                        &[right_term, left_term, lt],
                    )
                },
            )
        },
    )?;

    // 8. int_le_to_lt_bool_false
    let int_le_to_lt_bool_false = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.app2(core.int_le, right_term, left_term),
                        builder.id(
                            two,
                            builder.app2(ops.int_lt_bool, left_term, right_term),
                            builder.two_zero(),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.lam(
                        "h",
                        builder.app2(core.int_le, right_term, left_term),
                        |builder| {
                            let witness_nat = builder.fst(builder.var("h"));
                            let motive = builder.lam("m", nat_type, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let magnitude = builder.var("m");
                                let nm = builder.app1(core.int_nonneg, magnitude);
                                let eq_ty = builder.id(
                                    int_type,
                                    builder.app2(core.int_add, right_term, nm),
                                    left_term,
                                );
                                builder.arrow(
                                    eq_ty,
                                    builder.id(
                                        two,
                                        builder.app2(ops.int_lt_bool, left_term, right_term),
                                        builder.two_zero(),
                                    ),
                                )
                            });
                            let z_case = builder.lam(
                                "eq",
                                builder.id(int_type, builder.var("y"), builder.var("a")),
                                |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let sub_fn = builder.lam("_w", int_type, |builder| {
                                        let a1 = builder.shift(left_term, 0, 1);
                                        builder.app2(core.int_sub, builder.var("_w"), a1)
                                    });
                                    let s1 = builder.cong(
                                        int_type,
                                        int_type,
                                        sub_fn,
                                        right_term,
                                        left_term,
                                        builder.var("eq"),
                                    );
                                    let s2 = builder.app1(order_laws.int_sub_self_zero, left_term);
                                    let sub_eq = builder.trans(
                                        int_type,
                                        builder.app2(core.int_sub, right_term, left_term),
                                        builder.app2(core.int_sub, left_term, left_term),
                                        builder.c0(core.int_zero),
                                        s1,
                                        s2,
                                    );
                                    let pred = builder.lam("_w", int_type, |builder| {
                                        builder.app1(ops.int_is_pos, builder.var("_w"))
                                    });
                                    builder.cong(
                                        int_type,
                                        two,
                                        pred,
                                        builder.app2(core.int_sub, right_term, left_term),
                                        builder.c0(core.int_zero),
                                        sub_eq,
                                    )
                                },
                            );
                            let s_case = builder.lam("m", nat_type, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let magnitude = builder.var("m");
                                let nm = builder.app1(core.int_nonneg, magnitude);
                                let ih_ty = builder.arrow(
                                    builder.id(
                                        int_type,
                                        builder.app2(core.int_add, right_term, nm),
                                        left_term,
                                    ),
                                    builder.id(
                                        two,
                                        builder.app2(ops.int_lt_bool, left_term, right_term),
                                        builder.two_zero(),
                                    ),
                                );
                                builder.lam("_ih", ih_ty, |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let nsm = builder.app1(
                                        core.int_nonneg,
                                        builder.app1(core.nat_succ, builder.var("m")),
                                    );
                                    builder.lam(
                                        "eq",
                                        builder.id(
                                            int_type,
                                            builder.app2(core.int_add, right_term, nsm),
                                            left_term,
                                        ),
                                        |builder| {
                                            let left_term = builder.var("a");
                                            let right_term = builder.var("y");
                                            let magnitude = builder.var("m");
                                            let sub_eq = sub_eq_negsucc_from_lt_rev(
                                                builder,
                                                core,
                                                order_laws,
                                                left_term,
                                                right_term,
                                                magnitude,
                                                builder.var("eq"),
                                            );
                                            let pred = builder.lam("_w", int_type, |builder| {
                                                builder.app1(ops.int_is_pos, builder.var("_w"))
                                            });
                                            builder.cong(
                                                int_type,
                                                two,
                                                pred,
                                                builder.app2(core.int_sub, right_term, left_term),
                                                builder.app1(core.int_negsucc, magnitude),
                                                sub_eq,
                                            )
                                        },
                                    )
                                })
                            });
                            let elim = builder.apps(nrec, &[motive, z_case, s_case, witness_nat]);
                            builder.apps(elim, &[builder.snd(builder.var("h"))])
                        },
                    )
                })
            })
        },
    )?;

    // 9. int_eq_bool_false_to_ne : Π(a y : Int). Id Two (int_eq_bool a y) TwoZero -> (int_lt a y) + (int_lt y a)
    let int_eq_bool_false_to_ne = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let bool_eq_type = builder.id(
                        two,
                        builder.app2(ops.int_eq_bool, left_term, right_term),
                        builder.two_zero(),
                    );
                    let ne = builder.tagged_sum(
                        builder.app2(core.int_lt, left_term, right_term),
                        builder.app2(core.int_lt, right_term, left_term),
                    );
                    builder.arrow(bool_eq_type, ne)
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let irec = builder.c_level(core.int_rec, 0);
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let p_ty = builder.id(
                        two,
                        builder.app2(ops.int_eq_bool, left_term, right_term),
                        builder.two_zero(),
                    );
                    builder.lam("p", p_ty, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let sub = builder.app2(core.int_sub, right_term, left_term);
                        let motive = builder.lam("d", int_type, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let divisor = builder.var("d");
                            let h_ty = builder.id(
                                int_type,
                                builder.app2(core.int_sub, right_term, left_term),
                                divisor,
                            );
                            let ne = builder.tagged_sum(
                                builder.app2(core.int_lt, left_term, right_term),
                                builder.app2(core.int_lt, right_term, left_term),
                            );
                            builder.arrow(h_ty, ne)
                        });
                        let nonneg = builder.lam("k", nat_type, |builder| {
                            let nm = builder.lam("m", nat_type, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let magnitude = builder.var("m");
                                let h_ty = builder.id(
                                    int_type,
                                    builder.app2(core.int_sub, right_term, left_term),
                                    builder.app1(core.int_nonneg, magnitude),
                                );
                                let ne = builder.tagged_sum(
                                    builder.app2(core.int_lt, left_term, right_term),
                                    builder.app2(core.int_lt, right_term, left_term),
                                );
                                builder.arrow(h_ty, ne)
                            });
                            let z_case = builder.lam(
                                "hz",
                                builder.id(
                                    int_type,
                                    builder.app2(core.int_sub, builder.var("y"), builder.var("a")),
                                    builder.c0(core.int_zero),
                                ),
                                |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let a_eq_y = add_nonneg_from_sub(
                                        builder,
                                        core,
                                        order_laws,
                                        left_term,
                                        right_term,
                                        builder.c0(core.nat_zero),
                                        builder.var("hz"),
                                    );
                                    let eq_one = builder.apps(
                                        builder.c0(ops.int_eq_to_eq_bool_true),
                                        &[left_term, right_term, a_eq_y],
                                    );
                                    let one_eq_zero = builder.trans(
                                        two,
                                        builder.two_one(),
                                        builder.app2(ops.int_eq_bool, left_term, right_term),
                                        builder.two_zero(),
                                        builder.sym(
                                            two,
                                            builder.app2(ops.int_eq_bool, left_term, right_term),
                                            builder.two_one(),
                                            eq_one,
                                        ),
                                        builder.var("p"),
                                    );
                                    let ne = builder.tagged_sum(
                                        builder.app2(core.int_lt, left_term, right_term),
                                        builder.app2(core.int_lt, right_term, left_term),
                                    );
                                    two_disc(builder, true, ne, one_eq_zero)
                                },
                            );
                            let s_case = builder.lam("m", nat_type, |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let magnitude = builder.var("m");
                                let ih_ty = builder.arrow(
                                    builder.id(
                                        int_type,
                                        builder.app2(core.int_sub, right_term, left_term),
                                        builder.app1(core.int_nonneg, magnitude),
                                    ),
                                    builder.tagged_sum(
                                        builder.app2(core.int_lt, left_term, right_term),
                                        builder.app2(core.int_lt, right_term, left_term),
                                    ),
                                );
                                builder.lam("_ih", ih_ty, |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let sm = builder.app1(core.nat_succ, builder.var("m"));
                                    builder.lam(
                                        "hs",
                                        builder.id(
                                            int_type,
                                            builder.app2(core.int_sub, right_term, left_term),
                                            builder.app1(core.int_nonneg, sm),
                                        ),
                                        |builder| {
                                            let left_term = builder.var("a");
                                            let right_term = builder.var("y");
                                            let magnitude = builder.var("m");
                                            let sm = builder.app1(core.nat_succ, magnitude);
                                            let eq = add_nonneg_from_sub(
                                                builder,
                                                core,
                                                order_laws,
                                                left_term,
                                                right_term,
                                                sm,
                                                builder.var("hs"),
                                            );
                                            let lt = lt_from_add_succ(
                                                builder, core, order_laws, left_term, right_term,
                                                magnitude, eq,
                                            );
                                            let ne = builder.tagged_sum(
                                                builder.app2(core.int_lt, left_term, right_term),
                                                builder.app2(core.int_lt, right_term, left_term),
                                            );
                                            builder
                                                .ascribe(ne, builder.pair(builder.two_zero(), lt))
                                        },
                                    )
                                })
                            });
                            builder.apps(nrec, &[nm, z_case, s_case, builder.var("k")])
                        });
                        let negsucc = builder.lam("k", nat_type, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let step_nat = builder.var("k");
                            builder.lam(
                                "h",
                                builder.id(
                                    int_type,
                                    builder.app2(core.int_sub, right_term, left_term),
                                    builder.app1(core.int_negsucc, step_nat),
                                ),
                                |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let lt = lt_rev_from_sub_negsucc(
                                        builder,
                                        core,
                                        order_laws,
                                        left_term,
                                        right_term,
                                        builder.var("k"),
                                        builder.var("h"),
                                    );
                                    let ne = builder.tagged_sum(
                                        builder.app2(core.int_lt, left_term, right_term),
                                        builder.app2(core.int_lt, right_term, left_term),
                                    );
                                    builder.ascribe(ne, builder.pair(builder.two_one(), lt))
                                },
                            )
                        });
                        let elim = builder.apps(irec, &[motive, nonneg, negsucc, sub]);
                        builder.apps(elim, &[builder.refl(int_type, sub)])
                    })
                })
            })
        },
    )?;

    // 10. int_ne_to_eq_bool_false : Π(a y : Int). ((int_lt a y) + (int_lt y a)) -> Id Two (int_eq_bool a y) TwoZero
    let int_ne_to_eq_bool_false = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.pi("a", int_type, |builder| {
                builder.pi("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ne = builder.tagged_sum(
                        builder.app2(core.int_lt, left_term, right_term),
                        builder.app2(core.int_lt, right_term, left_term),
                    );
                    builder.arrow(
                        ne,
                        builder.id(
                            two,
                            builder.app2(ops.int_eq_bool, left_term, right_term),
                            builder.two_zero(),
                        ),
                    )
                })
            })
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ne = builder.tagged_sum(
                        builder.app2(core.int_lt, left_term, right_term),
                        builder.app2(core.int_lt, right_term, left_term),
                    );
                    builder.lam("h", ne, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let eq_val = builder.app2(ops.int_eq_bool, left_term, right_term);
                        // Case-split `b = int_eq_bool a y : Two` with `p : Id Two (int_eq_bool a y) b`.
                        let motive = builder.lam("b", two, |builder| {
                            let left_term = builder.var("a");
                            let right_term = builder.var("y");
                            let bv = builder.var("b");
                            let p_ty = builder.id(
                                two,
                                builder.app2(ops.int_eq_bool, left_term, right_term),
                                bv,
                            );
                            builder.arrow(p_ty, builder.id(two, bv, builder.two_zero()))
                        });
                        let zb = builder.lam(
                            "_pz",
                            builder.id(
                                two,
                                builder.app2(ops.int_eq_bool, left_term, right_term),
                                builder.two_zero(),
                            ),
                            |builder| builder.refl(two, builder.two_zero()),
                        );
                        let ob = builder.lam(
                            "po",
                            builder.id(
                                two,
                                builder.app2(ops.int_eq_bool, left_term, right_term),
                                builder.two_one(),
                            ),
                            |builder| {
                                let left_term = builder.var("a");
                                let right_term = builder.var("y");
                                let hypothesis = builder.var("h");
                                let target = builder.id(two, builder.two_one(), builder.two_zero());
                                let fam_motive =
                                    builder.lam("_fm", two, |builder| builder.type_n(0));
                                let cm = builder.lam("tag", two, |builder| {
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let payload = builder.case_two(
                                        fam_motive,
                                        builder.app2(core.int_lt, left_term, right_term),
                                        builder.app2(core.int_lt, right_term, left_term),
                                        builder.var("tag"),
                                    );
                                    builder.arrow(payload, target)
                                });
                                let left_absurd = builder.lam(
                                    "lt",
                                    builder.app2(core.int_lt, left_term, right_term),
                                    |builder| {
                                        let left_term = builder.var("a");
                                        let right_term = builder.var("y");
                                        let a_eq_y = builder.apps(
                                            builder.c0(ops.int_eq_bool_true_to_eq),
                                            &[left_term, right_term, builder.var("po")],
                                        );
                                        let looped = builder.apps(
                                            builder.c0(order_laws.int_lt_subst_left),
                                            &[
                                                left_term,
                                                right_term,
                                                right_term,
                                                a_eq_y,
                                                builder.var("lt"),
                                            ],
                                        );
                                        let absurd = builder.apps(
                                            builder.c0(order_laws.int_lt_irrefl),
                                            &[right_term, looped],
                                        );
                                        builder.empty_elim(target, absurd)
                                    },
                                );
                                let right_absurd = builder.lam(
                                    "gt",
                                    builder.app2(core.int_lt, right_term, left_term),
                                    |builder| {
                                        let left_term = builder.var("a");
                                        let right_term = builder.var("y");
                                        let a_eq_y = builder.apps(
                                            builder.c0(ops.int_eq_bool_true_to_eq),
                                            &[left_term, right_term, builder.var("po")],
                                        );
                                        let looped = builder.apps(
                                            builder.c0(order_laws.int_lt_subst_right),
                                            &[
                                                right_term,
                                                left_term,
                                                right_term,
                                                a_eq_y,
                                                builder.var("gt"),
                                            ],
                                        );
                                        let absurd = builder.apps(
                                            builder.c0(order_laws.int_lt_irrefl),
                                            &[right_term, looped],
                                        );
                                        builder.empty_elim(target, absurd)
                                    },
                                );
                                builder.apps(
                                    builder.case_two(
                                        cm,
                                        left_absurd,
                                        right_absurd,
                                        builder.fst(hypothesis),
                                    ),
                                    &[builder.snd(hypothesis)],
                                )
                            },
                        );
                        let elim = builder.case_two(motive, zb, ob, eq_val);
                        builder.apps(elim, &[builder.refl(two, eq_val)])
                    })
                })
            })
        },
    )?;

    Some(IntegerCompareLaws {
        int_le_bool_true_to_le,
        int_le_to_le_bool_true,
        int_le_bool_false_to_lt,
        int_lt_to_le_bool_false,
        int_lt_bool_true_to_lt,
        int_lt_to_lt_bool_true,
        int_lt_bool_false_to_le,
        int_le_to_lt_bool_false,
        int_eq_bool_false_to_ne,
        int_ne_to_eq_bool_false,
    })
}
