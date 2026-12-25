// Emits reflexivity, symmetry, identity, weakening, and transitivity theorems for
// `BinPos` and `BinInt` comparisons (`BinaryOrderLaws`).

use super::*;

/// Emit checked order and equality theorems for `BinPos` and `BinInt` with zero assumptions.
pub(in crate::arithmetic) fn emit_binary_order_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    ops: BinaryOps,
) -> Option<BinaryOrderLaws> {
    let BinaryOps {
        cmp3,
        cmp_lt,
        cmp_eq,
        cmp_gt,
        cmp3_rec,
        bin_pos,
        pos_one,
        pos_x0,
        pos_x1,
        pos_rec,
        bin_int,
        bin_zero,
        bin_pos_ctor,
        bin_neg_ctor,
        bin_int_rec,
        cmp3_flip,
        cmp3_is_lt,
        cmp3_is_eq,
        pos_cmp_acc,
        pos_eq,
        pos_lt,
        pos_le,
        bin_eq,
        bin_lt,
        bin_le,
        ..
    } = ops;

    // 1. cmp3_is_eq_true : Π(x : Cmp3). Id Two (cmp3_is_eq x) One -> Id Cmp3 x CEq
    let cmp3_is_eq_true = push_def(
        arena,
        declarations,
        |builder| {
            let cmp3_type = builder.c0(cmp3);
            builder.pi("x", cmp3_type, |builder| {
                let value_term = builder.var("x");
                builder.arrow(
                    builder.id(
                        builder.two(),
                        builder.app1(cmp3_is_eq, value_term),
                        builder.two_one(),
                    ),
                    builder.id(cmp3_type, value_term, builder.c0(cmp_eq)),
                )
            })
        },
        |builder| {
            let cmp3_type = builder.c0(cmp3);
            let rec = builder.c_level(cmp3_rec, 0);
            builder.lam("x", cmp3_type, |builder| {
                let motive = builder.lam("x_", cmp3_type, |builder| {
                    let x_ = builder.var("x_");
                    builder.arrow(
                        builder.id(
                            builder.two(),
                            builder.app1(cmp3_is_eq, x_),
                            builder.two_one(),
                        ),
                        builder.id(cmp3_type, x_, builder.c0(cmp_eq)),
                    )
                });
                let blt = builder.lam(
                    "h",
                    builder.id(builder.two(), builder.two_zero(), builder.two_one()),
                    |builder| {
                        two_disc(
                            builder,
                            false,
                            builder.id(cmp3_type, builder.c0(cmp_lt), builder.c0(cmp_eq)),
                            builder.var("h"),
                        )
                    },
                );
                let beq = builder.lam(
                    "_h",
                    builder.id(builder.two(), builder.two_one(), builder.two_one()),
                    |builder| builder.refl(cmp3_type, builder.c0(cmp_eq)),
                );
                let bgt = builder.lam(
                    "h",
                    builder.id(builder.two(), builder.two_zero(), builder.two_one()),
                    |builder| {
                        two_disc(
                            builder,
                            false,
                            builder.id(cmp3_type, builder.c0(cmp_gt), builder.c0(cmp_eq)),
                            builder.var("h"),
                        )
                    },
                );
                builder.apps(rec, &[motive, blt, beq, bgt, builder.var("x")])
            })
        },
    )?;

    // 2. cmp3_is_lt_true : Π(x : Cmp3). Id Two (cmp3_is_lt x) One -> Id Cmp3 x CLt
    let cmp3_is_lt_true = push_def(
        arena,
        declarations,
        |builder| {
            let cmp3_type = builder.c0(cmp3);
            builder.pi("x", cmp3_type, |builder| {
                let value_term = builder.var("x");
                builder.arrow(
                    builder.id(
                        builder.two(),
                        builder.app1(cmp3_is_lt, value_term),
                        builder.two_one(),
                    ),
                    builder.id(cmp3_type, value_term, builder.c0(cmp_lt)),
                )
            })
        },
        |builder| {
            let cmp3_type = builder.c0(cmp3);
            let rec = builder.c_level(cmp3_rec, 0);
            builder.lam("x", cmp3_type, |builder| {
                let motive = builder.lam("x_", cmp3_type, |builder| {
                    let x_ = builder.var("x_");
                    builder.arrow(
                        builder.id(
                            builder.two(),
                            builder.app1(cmp3_is_lt, x_),
                            builder.two_one(),
                        ),
                        builder.id(cmp3_type, x_, builder.c0(cmp_lt)),
                    )
                });
                let blt = builder.lam(
                    "_h",
                    builder.id(builder.two(), builder.two_one(), builder.two_one()),
                    |builder| builder.refl(cmp3_type, builder.c0(cmp_lt)),
                );
                let beq = builder.lam(
                    "h",
                    builder.id(builder.two(), builder.two_zero(), builder.two_one()),
                    |builder| {
                        two_disc(
                            builder,
                            false,
                            builder.id(cmp3_type, builder.c0(cmp_eq), builder.c0(cmp_lt)),
                            builder.var("h"),
                        )
                    },
                );
                let bgt = builder.lam(
                    "h",
                    builder.id(builder.two(), builder.two_zero(), builder.two_one()),
                    |builder| {
                        two_disc(
                            builder,
                            false,
                            builder.id(cmp3_type, builder.c0(cmp_gt), builder.c0(cmp_lt)),
                            builder.var("h"),
                        )
                    },
                );
                builder.apps(rec, &[motive, blt, beq, bgt, builder.var("x")])
            })
        },
    )?;

    // 3. pos_cmp_acc_refl : Π(a : BinPos) (acc : Cmp3). Id Cmp3 (pos_cmp_acc a a acc) acc
    let pos_cmp_acc_refl = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("acc", cmp3_type, |builder| {
                    let left_term = builder.var("a");
                    let accumulator = builder.var("acc");
                    builder.id(
                        cmp3_type,
                        builder.apps(
                            builder.c0(pos_cmp_acc),
                            &[left_term, left_term, accumulator],
                        ),
                        accumulator,
                    )
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            let rec = builder.c_level(pos_rec, 0);
            builder.lam("a", bin_pos_type, |builder| {
                let motive = builder.lam("a_", bin_pos_type, |builder| {
                    builder.pi("acc", cmp3_type, |builder| {
                        let a_ = builder.var("a_");
                        let accumulator = builder.var("acc");
                        builder.id(
                            cmp3_type,
                            builder.apps(builder.c0(pos_cmp_acc), &[a_, a_, accumulator]),
                            accumulator,
                        )
                    })
                });
                let c1 = builder.lam("acc", cmp3_type, |builder| {
                    builder.refl(cmp3_type, builder.var("acc"))
                });
                let c0 = builder.lam("a'", bin_pos_type, |builder| {
                    let ih_ty = builder.pi("acc", cmp3_type, |builder| {
                        let left_term = builder.var("a'");
                        let accumulator = builder.var("acc");
                        builder.id(
                            cmp3_type,
                            builder.apps(
                                builder.c0(pos_cmp_acc),
                                &[left_term, left_term, accumulator],
                            ),
                            accumulator,
                        )
                    });
                    builder.lam("ih", ih_ty, |builder| builder.var("ih"))
                });
                let cx1 = builder.lam("a'", bin_pos_type, |builder| {
                    let ih_ty = builder.pi("acc", cmp3_type, |builder| {
                        let left_term = builder.var("a'");
                        let accumulator = builder.var("acc");
                        builder.id(
                            cmp3_type,
                            builder.apps(
                                builder.c0(pos_cmp_acc),
                                &[left_term, left_term, accumulator],
                            ),
                            accumulator,
                        )
                    });
                    builder.lam("ih", ih_ty, |builder| builder.var("ih"))
                });
                builder.apps(rec, &[motive, c1, c0, cx1, builder.var("a")])
            })
        },
    )?;

    // 4. pos_cmp_acc_eq_spec :
    //    Π(a b : BinPos) (acc : Cmp3). Id Cmp3 (pos_cmp_acc a b acc) CEq -> Σ(_ : Id BinPos a b). Id Cmp3 acc CEq
    #[rustfmt::skip]
    let pos_cmp_acc_eq_spec = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    builder.pi("acc", cmp3_type, |builder| {
                        let left_term = builder.var("a");
                        let bv = builder.var("b");
                        let accumulator = builder.var("acc");
                        let equality_type = builder.id(cmp3_type, builder.apps(builder.c0(pos_cmp_acc), &[left_term, bv, accumulator]), builder.c0(cmp_eq));
                        let result_type = builder.sigma("_e", builder.id(bin_pos_type, left_term, bv), |builder| {
                            builder.id(cmp3_type, builder.var("acc"), builder.c0(cmp_eq))
                        });
                        builder.arrow(equality_type, result_type)
                    })
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            let rec = builder.c_level(pos_rec, 0);
            let goal_of = |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle, accumulator: TermHandle| {
                builder.sigma("_e", builder.id(bin_pos_type, left_term, bv), |builder| {
                    builder.id(cmp3_type, builder.shift(accumulator, 0, 1), builder.c0(cmp_eq))
                })
            };
            let motive_a = builder.lam("a_", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    builder.pi("acc", cmp3_type, |builder| {
                        let a_ = builder.var("a_");
                        let bv = builder.var("b");
                        let accumulator = builder.var("acc");
                        let equality_type = builder.id(cmp3_type, builder.apps(builder.c0(pos_cmp_acc), &[a_, bv, accumulator]), builder.c0(cmp_eq));
                        builder.arrow(equality_type, goal_of(builder, a_, bv, accumulator))
                    })
                })
            });
            // a = POne
            let c1 = builder.lam("b", bin_pos_type, |builder| {
                let mb = builder.lam("b_", bin_pos_type, |builder| {
                    builder.pi("acc", cmp3_type, |builder| {
                        let b_ = builder.var("b_");
                        let accumulator = builder.var("acc");
                        let equality_type = builder.id(
                            cmp3_type,
                            builder.apps(builder.c0(pos_cmp_acc), &[builder.c0(pos_one), b_, accumulator]),
                            builder.c0(cmp_eq),
                        );
                        builder.arrow(equality_type, goal_of(builder, builder.c0(pos_one), b_, accumulator))
                    })
                });
                pos_case(
                    builder,
                    ops,
                    mb,
                    builder.var("b"),
                    |builder| {
                        builder.lam("acc", cmp3_type, |builder| {
                            let accumulator = builder.var("acc");
                            builder.lam("h", builder.id(cmp3_type, accumulator, builder.c0(cmp_eq)), |builder| {
                                let accumulator = builder.var("acc");
                                builder.ascribe(
                                    goal_of(builder, builder.c0(pos_one), builder.c0(pos_one), accumulator),
                                    builder.pair(builder.refl(bin_pos_type, builder.c0(pos_one)), builder.var("h")),
                                )
                            })
                        })
                    },
                    |builder, b0| {
                        builder.lam("acc", cmp3_type, |builder| {
                            builder.lam("h", builder.id(cmp3_type, builder.c0(cmp_lt), builder.c0(cmp_eq)), |builder| {
                                let b0_ = builder.shift(b0, 0, 2);
                                let goal_type =
                                    goal_of(builder, builder.c0(pos_one), builder.app1(pos_x0, b0_), builder.var("acc"));
                                cmp3_disc(builder, ops, 0, 1, goal_type, builder.var("h"))
                            })
                        })
                    },
                    |builder, b1| {
                        builder.lam("acc", cmp3_type, |builder| {
                            builder.lam("h", builder.id(cmp3_type, builder.c0(cmp_lt), builder.c0(cmp_eq)), |builder| {
                                let b1_ = builder.shift(b1, 0, 2);
                                let goal_type =
                                    goal_of(builder, builder.c0(pos_one), builder.app1(pos_x1, b1_), builder.var("acc"));
                                cmp3_disc(builder, ops, 0, 1, goal_type, builder.var("h"))
                            })
                        })
                    },
                )
            });
            // Helper for a = PX0 a' (bit=false) and a = PX1 a' (bit=true)
            let step_branch = |builder: &Builder<'_>, bit: bool| {
                let ctor_a = if bit { pos_x1 } else { pos_x0 };
                builder.lam("a'", bin_pos_type, |builder| {
                    let ih_ty = builder.pi("b", bin_pos_type, |builder| {
                        builder.pi("acc", cmp3_type, |builder| {
                            let left_term = builder.var("a'");
                            let bv = builder.var("b");
                            let accumulator = builder.var("acc");
                            let equality_type = builder.id(cmp3_type, builder.apps(builder.c0(pos_cmp_acc), &[left_term, bv, accumulator]), builder.c0(cmp_eq));
                            builder.arrow(equality_type, goal_of(builder, left_term, bv, accumulator))
                        })
                    });
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("b", bin_pos_type, |builder| {
                            let mb = builder.lam("b_", bin_pos_type, |builder| {
                                builder.pi("acc", cmp3_type, |builder| {
                                    let xa = builder.app1(ctor_a, builder.var("a'"));
                                    let b_ = builder.var("b_");
                                    let accumulator = builder.var("acc");
                                    let equality_type = builder.id(
                                        cmp3_type,
                                        builder.apps(builder.c0(pos_cmp_acc), &[xa, b_, accumulator]),
                                        builder.c0(cmp_eq),
                                    );
                                    builder.arrow(equality_type, goal_of(builder, xa, b_, accumulator))
                                })
                            });
                            pos_case(
                                builder,
                                ops,
                                mb,
                                builder.var("b"),
                                // b = POne => cmp = CGt != CEq
                                |builder| {
                                    builder.lam("acc", cmp3_type, |builder| {
                                        builder.lam("h", builder.id(cmp3_type, builder.c0(cmp_gt), builder.c0(cmp_eq)), |builder| {
                                            let xa = builder.app1(ctor_a, builder.var("a'"));
                                            let goal_type = goal_of(builder, xa, builder.c0(pos_one), builder.var("acc"));
                                            cmp3_disc(builder, ops, 2, 1, goal_type, builder.var("h"))
                                        })
                                    })
                                },
                                // b = PX0 b'
                                |builder, b0| {
                                    builder.lam("acc", cmp3_type, |builder| {
                                        let left_term = builder.var("a'");
                                        let b0_ = builder.shift(b0, 0, 1);
                                        let accumulator = builder.var("acc");
                                        let rec_acc = if bit { builder.c0(cmp_gt) } else { accumulator };
                                        let h_ty = builder.id(
                                            cmp3_type,
                                            builder.apps(builder.c0(pos_cmp_acc), &[left_term, b0_, rec_acc]),
                                            builder.c0(cmp_eq),
                                        );
                                        builder.lam("h", h_ty, |builder| {
                                            let left_term = builder.var("a'");
                                            let b0_ = builder.shift(b0, 0, 2);
                                            let accumulator = builder.var("acc");
                                            let rec_acc = if bit { builder.c0(cmp_gt) } else { accumulator };
                                            let result =
                                                builder.apps(builder.var("ih"), &[b0_, rec_acc, builder.var("h")]);
                                            let xa = builder.app1(ctor_a, left_term);
                                            let xb = builder.app1(pos_x0, b0_);
                                            let goal_type = goal_of(builder, xa, xb, accumulator);
                                            if bit {
                                                // snd res : Id Cmp3 CGt CEq -> absurd!
                                                cmp3_disc(builder, ops, 2, 1, goal_type, builder.snd(result))
                                            } else {
                                                let eq_ab = builder.fst(result);
                                                let branch_fn =
                                                    builder.lam("_z", bin_pos_type, |builder| builder.app1(pos_x0, builder.var("_z")));
                                                let eq_x = builder.cong(bin_pos_type, bin_pos_type, branch_fn, left_term, b0_, eq_ab);
                                                builder.ascribe(goal_type, builder.pair(eq_x, builder.snd(result)))
                                            }
                                        })
                                    })
                                },
                                // b = PX1 b'
                                |builder, b1| {
                                    builder.lam("acc", cmp3_type, |builder| {
                                        let left_term = builder.var("a'");
                                        let b1_ = builder.shift(b1, 0, 1);
                                        let accumulator = builder.var("acc");
                                        let rec_acc = if bit { accumulator } else { builder.c0(cmp_lt) };
                                        let h_ty = builder.id(
                                            cmp3_type,
                                            builder.apps(builder.c0(pos_cmp_acc), &[left_term, b1_, rec_acc]),
                                            builder.c0(cmp_eq),
                                        );
                                        builder.lam("h", h_ty, |builder| {
                                            let left_term = builder.var("a'");
                                            let b1_ = builder.shift(b1, 0, 2);
                                            let accumulator = builder.var("acc");
                                            let rec_acc = if bit { accumulator } else { builder.c0(cmp_lt) };
                                            let result =
                                                builder.apps(builder.var("ih"), &[b1_, rec_acc, builder.var("h")]);
                                            let xa = builder.app1(ctor_a, left_term);
                                            let xb = builder.app1(pos_x1, b1_);
                                            let goal_type = goal_of(builder, xa, xb, accumulator);
                                            if !bit {
                                                // snd res : Id Cmp3 CLt CEq -> absurd!
                                                cmp3_disc(builder, ops, 0, 1, goal_type, builder.snd(result))
                                            } else {
                                                let eq_ab = builder.fst(result);
                                                let branch_fn =
                                                    builder.lam("_z", bin_pos_type, |builder| builder.app1(pos_x1, builder.var("_z")));
                                                let eq_x = builder.cong(bin_pos_type, bin_pos_type, branch_fn, left_term, b1_, eq_ab);
                                                builder.ascribe(goal_type, builder.pair(eq_x, builder.snd(result)))
                                            }
                                        })
                                    })
                                },
                            )
                        })
                    })
                })
            };
            let c0 = step_branch(builder, false);
            let cx1 = step_branch(builder, true);
            builder.lam("a", bin_pos_type, |builder| {
                builder.apps(rec, &[motive_a, c1, c0, cx1, builder.var("a")])
            })
        },
    )?;

    // 5. pos_cmp_acc_flip :
    //    Π(a b : BinPos) (acc : Cmp3).
    //      Id Cmp3 (pos_cmp_acc b a (cmp3_flip acc)) (cmp3_flip (pos_cmp_acc a b acc))
    #[rustfmt::skip]
    let pos_cmp_acc_flip = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    builder.pi("acc", cmp3_type, |builder| {
                        let left_term = builder.var("a");
                        let bv = builder.var("b");
                        let accumulator = builder.var("acc");
                        let lhs = builder.apps(builder.c0(pos_cmp_acc), &[bv, left_term, builder.app1(cmp3_flip, accumulator)]);
                        let rhs = builder.app1(cmp3_flip, builder.apps(builder.c0(pos_cmp_acc), &[left_term, bv, accumulator]));
                        builder.id(cmp3_type, lhs, rhs)
                    })
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            let rec = builder.c_level(pos_rec, 0);
            let motive_a = builder.lam("a_", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    builder.pi("acc", cmp3_type, |builder| {
                        let a_ = builder.var("a_");
                        let bv = builder.var("b");
                        let accumulator = builder.var("acc");
                        let lhs = builder.apps(builder.c0(pos_cmp_acc), &[bv, a_, builder.app1(cmp3_flip, accumulator)]);
                        let rhs = builder.app1(cmp3_flip, builder.apps(builder.c0(pos_cmp_acc), &[a_, bv, accumulator]));
                        builder.id(cmp3_type, lhs, rhs)
                    })
                })
            });
            let c1 = builder.lam("b", bin_pos_type, |builder| {
                let mb = builder.lam("b_", bin_pos_type, |builder| {
                    builder.pi("acc", cmp3_type, |builder| {
                        let b_ = builder.var("b_");
                        let accumulator = builder.var("acc");
                        let lhs = builder.apps(
                            builder.c0(pos_cmp_acc),
                            &[b_, builder.c0(pos_one), builder.app1(cmp3_flip, accumulator)],
                        );
                        let rhs = builder.app1(
                            cmp3_flip,
                            builder.apps(builder.c0(pos_cmp_acc), &[builder.c0(pos_one), b_, accumulator]),
                        );
                        builder.id(cmp3_type, lhs, rhs)
                    })
                });
                pos_case(
                    builder,
                    ops,
                    mb,
                    builder.var("b"),
                    |builder| builder.lam("acc", cmp3_type, |builder| builder.refl(cmp3_type, builder.app1(cmp3_flip, builder.var("acc")))),
                    |builder, _| builder.lam("acc", cmp3_type, |builder| builder.refl(cmp3_type, builder.c0(cmp_gt))),
                    |builder, _| builder.lam("acc", cmp3_type, |builder| builder.refl(cmp3_type, builder.c0(cmp_gt))),
                )
            });
            let step_branch = |builder: &Builder<'_>, bit: bool| {
                let ctor_a = if bit { pos_x1 } else { pos_x0 };
                builder.lam("a'", bin_pos_type, |builder| {
                    let ih_ty = builder.pi("b", bin_pos_type, |builder| {
                        builder.pi("acc", cmp3_type, |builder| {
                            let left_term = builder.var("a'");
                            let bv = builder.var("b");
                            let accumulator = builder.var("acc");
                            let lhs = builder.apps(builder.c0(pos_cmp_acc), &[bv, left_term, builder.app1(cmp3_flip, accumulator)]);
                            let rhs = builder.app1(cmp3_flip, builder.apps(builder.c0(pos_cmp_acc), &[left_term, bv, accumulator]));
                            builder.id(cmp3_type, lhs, rhs)
                        })
                    });
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("b", bin_pos_type, |builder| {
                            let mb = builder.lam("b_", bin_pos_type, |builder| {
                                builder.pi("acc", cmp3_type, |builder| {
                                    let xa = builder.app1(ctor_a, builder.var("a'"));
                                    let b_ = builder.var("b_");
                                    let accumulator = builder.var("acc");
                                    let lhs = builder
                                        .apps(builder.c0(pos_cmp_acc), &[b_, xa, builder.app1(cmp3_flip, accumulator)]);
                                    let rhs = builder
                                        .app1(cmp3_flip, builder.apps(builder.c0(pos_cmp_acc), &[xa, b_, accumulator]));
                                    builder.id(cmp3_type, lhs, rhs)
                                })
                            });
                            pos_case(
                                builder,
                                ops,
                                mb,
                                builder.var("b"),
                                |builder| builder.lam("acc", cmp3_type, |builder| builder.refl(cmp3_type, builder.c0(cmp_lt))),
                                |builder, b0| {
                                    builder.lam("acc", cmp3_type, |builder| {
                                        let b0_ = builder.shift(b0, 0, 1);
                                        let rec_acc = if bit { builder.c0(cmp_gt) } else { builder.var("acc") };
                                        builder.apps(builder.var("ih"), &[b0_, rec_acc])
                                    })
                                },
                                |builder, b1| {
                                    builder.lam("acc", cmp3_type, |builder| {
                                        let b1_ = builder.shift(b1, 0, 1);
                                        let rec_acc = if bit { builder.var("acc") } else { builder.c0(cmp_lt) };
                                        builder.apps(builder.var("ih"), &[b1_, rec_acc])
                                    })
                                },
                            )
                        })
                    })
                })
            };
            let c0 = step_branch(builder, false);
            let cx1 = step_branch(builder, true);
            builder.lam("a", bin_pos_type, |builder| {
                builder.apps(rec, &[motive_a, c1, c0, cx1, builder.var("a")])
            })
        },
    )?;

    // 6. pos_cmp_acc_acc_mono :
    //    Π(a b : BinPos) (acc1 acc2 : Cmp3).
    //      Id Cmp3 (pos_cmp_acc a b acc1) CLt ->
    //      (Id Cmp3 acc1 CLt -> Id Cmp3 acc2 CLt) ->
    //      Id Cmp3 (pos_cmp_acc a b acc2) CLt
    //    Since `pos_cmp_acc a b acc` only returns `acc` when `a == b`, and otherwise ignores `acc`,
    //    this single lemma gives lt->le (`CEq -> CLt`), lt->gt_acc (`CEq -> CGt`), and gt_acc->lt (`CGt -> CEq`)!
    #[rustfmt::skip]
    let pos_cmp_acc_mono = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    builder.pi("acc1", cmp3_type, |builder| {
                        builder.pi("acc2", cmp3_type, |builder| {
                            let left_term = builder.var("a");
                            let bv = builder.var("b");
                            let a1 = builder.var("acc1");
                            let a2 = builder.var("acc2");
                            let equality_type = builder.id(cmp3_type, builder.apps(builder.c0(pos_cmp_acc), &[left_term, bv, a1]), builder.c0(cmp_lt));
                            let imp = builder.arrow(builder.id(cmp3_type, a1, builder.c0(cmp_lt)), builder.id(cmp3_type, a2, builder.c0(cmp_lt)));
                            let concl =
                                builder.id(cmp3_type, builder.apps(builder.c0(pos_cmp_acc), &[left_term, bv, a2]), builder.c0(cmp_lt));
                            builder.arrow(equality_type, builder.arrow(imp, concl))
                        })
                    })
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            let rec = builder.c_level(pos_rec, 0);
            let body_ty = |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle| {
                builder.pi("acc1", cmp3_type, |builder| {
                    builder.pi("acc2", cmp3_type, |builder| {
                        let left_term = builder.shift(left_term, 0, 2);
                        let bv = builder.shift(bv, 0, 2);
                        let a1 = builder.var("acc1");
                        let a2 = builder.var("acc2");
                        let equality_type = builder.id(cmp3_type, builder.apps(builder.c0(pos_cmp_acc), &[left_term, bv, a1]), builder.c0(cmp_lt));
                        let imp = builder.arrow(builder.id(cmp3_type, a1, builder.c0(cmp_lt)), builder.id(cmp3_type, a2, builder.c0(cmp_lt)));
                        let concl = builder.id(cmp3_type, builder.apps(builder.c0(pos_cmp_acc), &[left_term, bv, a2]), builder.c0(cmp_lt));
                        builder.arrow(equality_type, builder.arrow(imp, concl))
                    })
                })
            };
            let motive_a = builder.lam("a_", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| body_ty(builder, builder.var("a_"), builder.var("b")))
            });
            let c1 = builder.lam("b", bin_pos_type, |builder| {
                let mb = builder.lam("b_", bin_pos_type, |builder| body_ty(builder, builder.c0(pos_one), builder.var("b_")));
                pos_case(
                    builder,
                    ops,
                    mb,
                    builder.var("b"),
                    |builder| {
                        builder.lam("acc1", cmp3_type, |builder| {
                            builder.lam("acc2", cmp3_type, |builder| {
                                let a1 = builder.var("acc1");
                                builder.lam("h", builder.id(cmp3_type, a1, builder.c0(cmp_lt)), |builder| {
                                    let imp = builder.arrow(
                                        builder.id(cmp3_type, builder.var("acc1"), builder.c0(cmp_lt)),
                                        builder.id(cmp3_type, builder.var("acc2"), builder.c0(cmp_lt)),
                                    );
                                    builder.lam("imp", imp, |builder| builder.apps(builder.var("imp"), &[builder.var("h")]))
                                })
                            })
                        })
                    },
                    |builder, _| {
                        builder.lam("acc1", cmp3_type, |builder| {
                            builder.lam("acc2", cmp3_type, |builder| {
                                builder.lam("h", builder.id(cmp3_type, builder.c0(cmp_lt), builder.c0(cmp_lt)), |builder| {
                                    let imp = builder.arrow(
                                        builder.id(cmp3_type, builder.var("acc1"), builder.c0(cmp_lt)),
                                        builder.id(cmp3_type, builder.var("acc2"), builder.c0(cmp_lt)),
                                    );
                                    builder.lam("_imp", imp, |builder| builder.refl(cmp3_type, builder.c0(cmp_lt)))
                                })
                            })
                        })
                    },
                    |builder, _| {
                        builder.lam("acc1", cmp3_type, |builder| {
                            builder.lam("acc2", cmp3_type, |builder| {
                                builder.lam("h", builder.id(cmp3_type, builder.c0(cmp_lt), builder.c0(cmp_lt)), |builder| {
                                    let imp = builder.arrow(
                                        builder.id(cmp3_type, builder.var("acc1"), builder.c0(cmp_lt)),
                                        builder.id(cmp3_type, builder.var("acc2"), builder.c0(cmp_lt)),
                                    );
                                    builder.lam("_imp", imp, |builder| builder.refl(cmp3_type, builder.c0(cmp_lt)))
                                })
                            })
                        })
                    },
                )
            });
            let step_branch = |builder: &Builder<'_>, bit: bool| {
                let ctor_a = if bit { pos_x1 } else { pos_x0 };
                builder.lam("a'", bin_pos_type, |builder| {
                    let ih_ty = builder.pi("b", bin_pos_type, |builder| body_ty(builder, builder.var("a'"), builder.var("b")));
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("b", bin_pos_type, |builder| {
                            let mb = builder.lam("b_", bin_pos_type, |builder| {
                                body_ty(builder, builder.app1(ctor_a, builder.var("a'")), builder.var("b_"))
                            });
                            pos_case(
                                builder,
                                ops,
                                mb,
                                builder.var("b"),
                                // b = POne => h : Id Cmp3 CGt CLt
                                |builder| {
                                    builder.lam("acc1", cmp3_type, |builder| {
                                        builder.lam("acc2", cmp3_type, |builder| {
                                            builder.lam("h", builder.id(cmp3_type, builder.c0(cmp_gt), builder.c0(cmp_lt)), |builder| {
                                                let imp = builder.arrow(
                                                    builder.id(cmp3_type, builder.var("acc1"), builder.c0(cmp_lt)),
                                                    builder.id(cmp3_type, builder.var("acc2"), builder.c0(cmp_lt)),
                                                );
                                                builder.lam("_imp", imp, |builder| builder.var("h"))
                                            })
                                        })
                                    })
                                },
                                // b = PX0 b'
                                |builder, b0| {
                                    builder.lam("acc1", cmp3_type, |builder| {
                                        builder.lam("acc2", cmp3_type, |builder| {
                                            let b0_ = builder.shift(b0, 0, 2);
                                            if !bit {
                                                builder.apps(
                                                    builder.var("ih"),
                                                    &[b0_, builder.var("acc1"), builder.var("acc2")],
                                                )
                                            } else {
                                                let left_term = builder.var("a'");
                                                let h_ty = builder.id(
                                                    cmp3_type,
                                                    builder.apps(
                                                        builder.c0(pos_cmp_acc),
                                                        &[left_term, b0_, builder.c0(cmp_gt)],
                                                    ),
                                                    builder.c0(cmp_lt),
                                                );
                                                builder.lam("h", h_ty, |builder| {
                                                    let imp = builder.arrow(
                                                        builder.id(cmp3_type, builder.var("acc1"), builder.c0(cmp_lt)),
                                                        builder.id(cmp3_type, builder.var("acc2"), builder.c0(cmp_lt)),
                                                    );
                                                    builder.lam("_imp", imp, |builder| builder.var("h"))
                                                })
                                            }
                                        })
                                    })
                                },
                                // b = PX1 b'
                                |builder, b1| {
                                    builder.lam("acc1", cmp3_type, |builder| {
                                        builder.lam("acc2", cmp3_type, |builder| {
                                            let b1_ = builder.shift(b1, 0, 2);
                                            if bit {
                                                builder.apps(
                                                    builder.var("ih"),
                                                    &[b1_, builder.var("acc1"), builder.var("acc2")],
                                                )
                                            } else {
                                                let left_term = builder.var("a'");
                                                let h_ty = builder.id(
                                                    cmp3_type,
                                                    builder.apps(
                                                        builder.c0(pos_cmp_acc),
                                                        &[left_term, b1_, builder.c0(cmp_lt)],
                                                    ),
                                                    builder.c0(cmp_lt),
                                                );
                                                builder.lam("h", h_ty, |builder| {
                                                    let imp = builder.arrow(
                                                        builder.id(cmp3_type, builder.var("acc1"), builder.c0(cmp_lt)),
                                                        builder.id(cmp3_type, builder.var("acc2"), builder.c0(cmp_lt)),
                                                    );
                                                    builder.lam("_imp", imp, |builder| builder.var("h"))
                                                })
                                            }
                                        })
                                    })
                                },
                            )
                        })
                    })
                })
            };
            let c0 = step_branch(builder, false);
            let cx1 = step_branch(builder, true);
            builder.lam("a", bin_pos_type, |builder| {
                builder.apps(rec, &[motive_a, c1, c0, cx1, builder.var("a")])
            })
        },
    )?;

    // Helper closures for using `pos_cmp_acc_mono`:
    //   strict_to_any(a, b, acc2, h : pos_cmp_acc a b CEq = CLt) -> pos_cmp_acc a b acc2 = CLt
    //   gt_to_any(a, b, acc2, h : pos_cmp_acc a b CGt = CLt) -> pos_cmp_acc a b acc2 = CLt
    let lift_non_lt_acc = |builder: &Builder<'_>,
                           left_term: TermHandle,
                           bv: TermHandle,
                           src_tag: u8, // 1=CEq, 2=CGt
                           target_acc: TermHandle,
                           hypothesis: TermHandle| {
        let cmp3_type = builder.c0(cmp3);
        let source_acc = if src_tag == 1 {
            builder.c0(cmp_eq)
        } else {
            builder.c0(cmp_gt)
        };
        let imp = builder.lam(
            "_abs",
            builder.id(cmp3_type, source_acc, builder.c0(cmp_lt)),
            |builder| {
                let dst1 = builder.shift(target_acc, 0, 1);
                cmp3_disc(
                    builder,
                    ops,
                    src_tag,
                    0,
                    builder.id(cmp3_type, dst1, builder.c0(cmp_lt)),
                    builder.var("_abs"),
                )
            },
        );
        builder.apps(
            builder.c0(pos_cmp_acc_mono),
            &[left_term, bv, source_acc, target_acc, hypothesis, imp],
        )
    };

    // 7. pos_cmp_acc_trans :
    //    Π(a b c : BinPos) (acc1 acc2 acc3 : Cmp3).
    //      Id Cmp3 (pos_cmp_acc a b acc1) CLt ->
    //      Id Cmp3 (pos_cmp_acc b c acc2) CLt ->
    //      (Id Cmp3 acc1 CLt -> Id Cmp3 acc2 CLt -> Id Cmp3 acc3 CLt) ->
    //      Id Cmp3 (pos_cmp_acc a c acc3) CLt
    //    One single structural induction proves all four transitivity laws (<=&<=, <&<=, <=&<, <&<)!
    #[rustfmt::skip]
    let pos_cmp_acc_trans = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    builder.pi("c", bin_pos_type, |builder| {
                        builder.pi("acc1", cmp3_type, |builder| {
                            builder.pi("acc2", cmp3_type, |builder| {
                                builder.pi("acc3", cmp3_type, |builder| {
                                    let left_term = builder.var("a");
                                    let bv = builder.var("b");
                                    let cv = builder.var("c");
                                    let a1 = builder.var("acc1");
                                    let a2 = builder.var("acc2");
                                    let a3 = builder.var("acc3");
                                    let h1 = builder.id(
                                        cmp3_type,
                                        builder.apps(builder.c0(pos_cmp_acc), &[left_term, bv, a1]),
                                        builder.c0(cmp_lt),
                                    );
                                    let h2 = builder.id(
                                        cmp3_type,
                                        builder.apps(builder.c0(pos_cmp_acc), &[bv, cv, a2]),
                                        builder.c0(cmp_lt),
                                    );
                                    let comb = builder.arrow(
                                        builder.id(cmp3_type, a1, builder.c0(cmp_lt)),
                                        builder.arrow(
                                            builder.id(cmp3_type, a2, builder.c0(cmp_lt)),
                                            builder.id(cmp3_type, a3, builder.c0(cmp_lt)),
                                        ),
                                    );
                                    let concl = builder.id(
                                        cmp3_type,
                                        builder.apps(builder.c0(pos_cmp_acc), &[left_term, cv, a3]),
                                        builder.c0(cmp_lt),
                                    );
                                    builder.arrow(h1, builder.arrow(h2, builder.arrow(comb, concl)))
                                })
                            })
                        })
                    })
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            let rec = builder.c_level(pos_rec, 0);
            let tail_ty = |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle, cv: TermHandle| {
                builder.pi("acc1", cmp3_type, |builder| {
                    builder.pi("acc2", cmp3_type, |builder| {
                        builder.pi("acc3", cmp3_type, |builder| {
                            let left_term = builder.shift(left_term, 0, 3);
                            let bv = builder.shift(bv, 0, 3);
                            let cv = builder.shift(cv, 0, 3);
                            let a1 = builder.var("acc1");
                            let a2 = builder.var("acc2");
                            let a3 = builder.var("acc3");
                            let h1 = builder.id(cmp3_type, builder.apps(builder.c0(pos_cmp_acc), &[left_term, bv, a1]), builder.c0(cmp_lt));
                            let h2 =
                                builder.id(cmp3_type, builder.apps(builder.c0(pos_cmp_acc), &[bv, cv, a2]), builder.c0(cmp_lt));
                            let comb = builder.arrow(
                                builder.id(cmp3_type, a1, builder.c0(cmp_lt)),
                                builder.arrow(builder.id(cmp3_type, a2, builder.c0(cmp_lt)), builder.id(cmp3_type, a3, builder.c0(cmp_lt))),
                            );
                            let concl =
                                builder.id(cmp3_type, builder.apps(builder.c0(pos_cmp_acc), &[left_term, cv, a3]), builder.c0(cmp_lt));
                            builder.arrow(h1, builder.arrow(h2, builder.arrow(comb, concl)))
                        })
                    })
                })
            };
            let abs_lam =
                |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle, cv: TermHandle, which: u8| {
                    // which=0: concl is CLt = CLt (refl); which=1: h1 is CGt = CLt; which=2: h2 is CGt = CLt
                    builder.lam("acc1", cmp3_type, |builder| {
                        builder.lam("acc2", cmp3_type, |builder| {
                            builder.lam("acc3", cmp3_type, |builder| {
                                let left_term = builder.shift(left_term, 0, 3);
                                let bv = builder.shift(bv, 0, 3);
                                let cv = builder.shift(cv, 0, 3);
                                let a1 = builder.var("acc1");
                                let a2 = builder.var("acc2");
                                let a3 = builder.var("acc3");
                                let h1_ty =
                                    builder.id(cmp3_type, builder.apps(builder.c0(pos_cmp_acc), &[left_term, bv, a1]), builder.c0(cmp_lt));
                                let h2_ty =
                                    builder.id(cmp3_type, builder.apps(builder.c0(pos_cmp_acc), &[bv, cv, a2]), builder.c0(cmp_lt));
                                let comb_ty = builder.arrow(
                                    builder.id(cmp3_type, a1, builder.c0(cmp_lt)),
                                    builder.arrow(builder.id(cmp3_type, a2, builder.c0(cmp_lt)), builder.id(cmp3_type, a3, builder.c0(cmp_lt))),
                                );
                                builder.lam("h1", h1_ty, |builder| {
                                    builder.lam("h2", builder.shift(h2_ty, 0, 1), |builder| {
                                        builder.lam("comb", builder.shift(comb_ty, 0, 2), |builder| {
                                            let left_term = builder.shift(left_term, 0, 3);
                                            let cv = builder.shift(cv, 0, 3);
                                            let goal_type = builder.id(
                                                cmp3_type,
                                                builder.apps(builder.c0(pos_cmp_acc), &[left_term, cv, builder.var("acc3")]),
                                                builder.c0(cmp_lt),
                                            );
                                            match which {
                                                0 => builder.refl(cmp3_type, builder.c0(cmp_lt)),
                                                1 => cmp3_disc(builder, ops, 2, 0, goal_type, builder.var("h1")),
                                                _ => cmp3_disc(builder, ops, 2, 0, goal_type, builder.var("h2")),
                                            }
                                        })
                                    })
                                })
                            })
                        })
                    })
                };

            let motive_a = builder.lam("a_", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    builder.pi("c", bin_pos_type, |builder| tail_ty(builder, builder.var("a_"), builder.var("b"), builder.var("c")))
                })
            });

            // a = POne
            let c1 = builder.lam("b", bin_pos_type, |builder| {
                let mb = builder.lam("b_", bin_pos_type, |builder| {
                    builder.pi("c", bin_pos_type, |builder| {
                        tail_ty(builder, builder.c0(pos_one), builder.var("b_"), builder.var("c"))
                    })
                });
                pos_case(
                    builder,
                    ops,
                    mb,
                    builder.var("b"),
                    // a = POne, b = POne
                    |builder| {
                        builder.lam("c", bin_pos_type, |builder| {
                            let mc = builder.lam("c_", bin_pos_type, |builder| {
                                tail_ty(builder, builder.c0(pos_one), builder.c0(pos_one), builder.var("c_"))
                            });
                            pos_case(
                                builder,
                                ops,
                                mc,
                                builder.var("c"),
                                // c = POne: acc1 = CLt, acc2 = CLt -> comb h1 h2
                                |builder| {
                                    builder.lam("acc1", cmp3_type, |builder| {
                                        builder.lam("acc2", cmp3_type, |builder| {
                                            builder.lam("acc3", cmp3_type, |builder| {
                                                let a1 = builder.var("acc1");
                                                let a2 = builder.var("acc2");
                                                let a3 = builder.var("acc3");
                                                let comb_ty = builder.arrow(
                                                    builder.id(cmp3_type, a1, builder.c0(cmp_lt)),
                                                    builder.arrow(
                                                        builder.id(cmp3_type, a2, builder.c0(cmp_lt)),
                                                        builder.id(cmp3_type, a3, builder.c0(cmp_lt)),
                                                    ),
                                                );
                                                builder.lam("h1", builder.id(cmp3_type, a1, builder.c0(cmp_lt)), |builder| {
                                                    builder.lam(
                                                        "h2",
                                                        builder.id(cmp3_type, builder.var("acc2"), builder.c0(cmp_lt)),
                                                        |builder| {
                                                            builder.lam(
                                                                "comb",
                                                                builder.shift(comb_ty, 0, 2),
                                                                |builder| {
                                                                    builder.apps(
                                                                        builder.var("comb"),
                                                                        &[builder.var("h1"), builder.var("h2")],
                                                                    )
                                                                },
                                                            )
                                                        },
                                                    )
                                                })
                                            })
                                        })
                                    })
                                },
                                // c = PX0 c' => CLt = CLt
                                |builder, c0| {
                                    abs_lam(builder, builder.c0(pos_one), builder.c0(pos_one), builder.app1(pos_x0, c0), 0)
                                },
                                // c = PX1 c' => CLt = CLt
                                |builder, c1| {
                                    abs_lam(builder, builder.c0(pos_one), builder.c0(pos_one), builder.app1(pos_x1, c1), 0)
                                },
                            )
                        })
                    },
                    // a = POne, b = PX0 b'
                    |builder, b0| {
                        builder.lam("c", bin_pos_type, |builder| {
                            let xb = builder.app1(pos_x0, builder.shift(b0, 0, 1));
                            let mc = builder.lam("c_", bin_pos_type, |builder| {
                                tail_ty(builder, builder.c0(pos_one), builder.shift(xb, 0, 1), builder.var("c_"))
                            });
                            pos_case(
                                builder,
                                ops,
                                mc,
                                builder.var("c"),
                                |builder| abs_lam(builder, builder.c0(pos_one), xb, builder.c0(pos_one), 2),
                                |builder, c0| {
                                    abs_lam(
                                        builder,
                                        builder.c0(pos_one),
                                        builder.shift(xb, 0, 2),
                                        builder.app1(pos_x0, c0),
                                        0,
                                    )
                                },
                                |builder, c1| {
                                    abs_lam(
                                        builder,
                                        builder.c0(pos_one),
                                        builder.shift(xb, 0, 2),
                                        builder.app1(pos_x1, c1),
                                        0,
                                    )
                                },
                            )
                        })
                    },
                    // a = POne, b = PX1 b'
                    |builder, b1| {
                        builder.lam("c", bin_pos_type, |builder| {
                            let xb = builder.app1(pos_x1, builder.shift(b1, 0, 1));
                            let mc = builder.lam("c_", bin_pos_type, |builder| {
                                tail_ty(builder, builder.c0(pos_one), builder.shift(xb, 0, 1), builder.var("c_"))
                            });
                            pos_case(
                                builder,
                                ops,
                                mc,
                                builder.var("c"),
                                |builder| abs_lam(builder, builder.c0(pos_one), xb, builder.c0(pos_one), 2),
                                |builder, c0| {
                                    abs_lam(
                                        builder,
                                        builder.c0(pos_one),
                                        builder.shift(xb, 0, 2),
                                        builder.app1(pos_x0, c0),
                                        0,
                                    )
                                },
                                |builder, c1| {
                                    abs_lam(
                                        builder,
                                        builder.c0(pos_one),
                                        builder.shift(xb, 0, 2),
                                        builder.app1(pos_x1, c1),
                                        0,
                                    )
                                },
                            )
                        })
                    },
                )
            });

            // Helper for a = PX(bit_a) a'
            let step_a = |builder: &Builder<'_>, bit_a: bool| {
                let ctor_a = if bit_a { pos_x1 } else { pos_x0 };
                builder.lam("a'", bin_pos_type, |builder| {
                    let ih_ty = builder.pi("b", bin_pos_type, |builder| {
                        builder.pi("c", bin_pos_type, |builder| tail_ty(builder, builder.var("a'"), builder.var("b"), builder.var("c")))
                    });
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("b", bin_pos_type, |builder| {
                            let mb = builder.lam("b_", bin_pos_type, |builder| {
                                builder.pi("c", bin_pos_type, |builder| {
                                    tail_ty(builder, builder.app1(ctor_a, builder.var("a'")), builder.var("b_"), builder.var("c"))
                                })
                            });
                            pos_case(
                                builder,
                                ops,
                                mb,
                                builder.var("b"),
                                // b = POne => h1 : CGt = CLt
                                |builder| {
                                    builder.lam("c", bin_pos_type, |builder| {
                                        abs_lam(
                                            builder,
                                            builder.app1(ctor_a, builder.var("a'")),
                                            builder.c0(pos_one),
                                            builder.var("c"),
                                            1,
                                        )
                                    })
                                },
                                // b = PX0 b' (bit_b = false)
                                |builder, b0| {
                                    let bit_b = false;
                                    let ctor_b = pos_x0;
                                    builder.lam("c", bin_pos_type, |builder| {
                                        let b0_ = builder.shift(b0, 0, 1);
                                        let mc = builder.lam("c_", bin_pos_type, |builder| {
                                            tail_ty(
                                                builder,
                                                builder.app1(ctor_a, builder.var("a'")),
                                                builder.app1(ctor_b, builder.shift(b0_, 0, 1)),
                                                builder.var("c_"),
                                            )
                                        });
                                        let make_step_c = |builder: &Builder<'_>, bit_c: bool, csub: TermHandle| {
                                            let ctor_c = if bit_c { pos_x1 } else { pos_x0 };
                                            let b0_c = builder.shift(b0_, 0, 2);
                                            builder.lam("acc1", cmp3_type, |builder| {
                                                builder.lam("acc2", cmp3_type, |builder| {
                                                    builder.lam("acc3", cmp3_type, |builder| {
                                                        let left_term = builder.var("a'");
                                                        let bsub = builder.shift(b0_c, 0, 3);
                                                        let csub = builder.shift(csub, 0, 3);
                                                        let a1 = builder.var("acc1");
                                                        let a2 = builder.var("acc2");
                                                        let a3 = builder.var("acc3");
                                                        let r1 = match (bit_a, bit_b) {
                                                            (false, true) => builder.c0(cmp_lt),
                                                            (true, false) => builder.c0(cmp_gt),
                                                            _ => a1,
                                                        };
                                                        let r2 = match (bit_b, bit_c) {
                                                            (false, true) => builder.c0(cmp_lt),
                                                            (true, false) => builder.c0(cmp_gt),
                                                            _ => a2,
                                                        };
                                                        let r3 = match (bit_a, bit_c) {
                                                            (false, true) => builder.c0(cmp_lt),
                                                            (true, false) => builder.c0(cmp_gt),
                                                            _ => a3,
                                                        };
                                                        let h1_ty = builder.id(
                                                            cmp3_type,
                                                            builder.apps(
                                                                builder.c0(pos_cmp_acc),
                                                                &[left_term, bsub, r1],
                                                            ),
                                                            builder.c0(cmp_lt),
                                                        );
                                                        let h2_ty = builder.id(
                                                            cmp3_type,
                                                            builder.apps(
                                                                builder.c0(pos_cmp_acc),
                                                                &[bsub, csub, r2],
                                                            ),
                                                            builder.c0(cmp_lt),
                                                        );
                                                        let comb_ty = builder.arrow(
                                                            builder.id(cmp3_type, a1, builder.c0(cmp_lt)),
                                                            builder.arrow(
                                                                builder.id(cmp3_type, a2, builder.c0(cmp_lt)),
                                                                builder.id(cmp3_type, a3, builder.c0(cmp_lt)),
                                                            ),
                                                        );
                                                        builder.lam("h1", h1_ty, |builder| {
                                                            builder.lam("h2", builder.shift(h2_ty, 0, 1), |builder| {
                                                                builder.lam(
                                                                    "comb",
                                                                    builder.shift(comb_ty, 0, 2),
                                                                    |builder| {
                                                                        let bsub = builder.shift(bsub, 0, 3);
                                                                        let csub = builder.shift(csub, 0, 3);
                                                                        let r1 = builder.shift(r1, 0, 3);
                                                                        let r2 = builder.shift(r2, 0, 3);
                                                                        let r3 = builder.shift(r3, 0, 3);
                                                                        let _ = ctor_c;
                                                                        let inner_comb = match (bit_a, bit_b, bit_c) {
                                                                            (false, false, false) | (true, true, true) => {
                                                                                builder.var("comb")
                                                                            }
                                                                            (false, false, true) | (false, true, true) => {
                                                                                // r3 = CLt!
                                                                                builder.lam("_p1", builder.id(cmp3_type, r1, builder.c0(cmp_lt)), |builder| {
                                                                                    builder.lam("_p2", builder.id(cmp3_type, builder.shift(r2, 0, 1), builder.c0(cmp_lt)), |builder| {
                                                                                        builder.refl(cmp3_type, builder.c0(cmp_lt))
                                                                                    })
                                                                                })
                                                                            }
                                                                            (true, false, false) | (true, false, true) => {
                                                                                // r1 = CGt -> absurd!
                                                                                builder.lam("p1", builder.id(cmp3_type, builder.c0(cmp_gt), builder.c0(cmp_lt)), |builder| {
                                                                                    builder.lam("_p2", builder.id(cmp3_type, builder.shift(r2, 0, 1), builder.c0(cmp_lt)), |builder| {
                                                                                        cmp3_disc(builder, ops, 2, 0, builder.id(cmp3_type, builder.shift(r3, 0, 2), builder.c0(cmp_lt)), builder.var("p1"))
                                                                                    })
                                                                                })
                                                                            }
                                                                            (false, true, false) | (true, true, false) => {
                                                                                // r2 = CGt -> absurd!
                                                                                builder.lam("_p1", builder.id(cmp3_type, r1, builder.c0(cmp_lt)), |builder| {
                                                                                    builder.lam("p2", builder.id(cmp3_type, builder.c0(cmp_gt), builder.c0(cmp_lt)), |builder| {
                                                                                        cmp3_disc(builder, ops, 2, 0, builder.id(cmp3_type, builder.shift(r3, 0, 2), builder.c0(cmp_lt)), builder.var("p2"))
                                                                                    })
                                                                                })
                                                                            }
                                                                        };
                                                                        builder.apps(
                                                                            builder.var("ih"),
                                                                            &[
                                                                                bsub,
                                                                                csub,
                                                                                r1,
                                                                                r2,
                                                                                r3,
                                                                                builder.var("h1"),
                                                                                builder.var("h2"),
                                                                                inner_comb,
                                                                            ],
                                                                        )
                                                                    },
                                                                )
                                                            })
                                                        })
                                                    })
                                                })
                                            })
                                        };
                                        pos_case(
                                            builder,
                                            ops,
                                            mc,
                                            builder.var("c"),
                                            |builder| {
                                                abs_lam(
                                                    builder,
                                                    builder.app1(ctor_a, builder.var("a'")),
                                                    builder.app1(ctor_b, b0_),
                                                    builder.c0(pos_one),
                                                    2,
                                                )
                                            },
                                            |builder, c0| make_step_c(builder, false, c0),
                                            |builder, c1| make_step_c(builder, true, c1),
                                        )
                                    })
                                },
                                // b = PX1 b' (bit_b = true)
                                |builder, b1| {
                                    let bit_b = true;
                                    let ctor_b = pos_x1;
                                    builder.lam("c", bin_pos_type, |builder| {
                                        let b1_ = builder.shift(b1, 0, 1);
                                        let mc = builder.lam("c_", bin_pos_type, |builder| {
                                            tail_ty(
                                                builder,
                                                builder.app1(ctor_a, builder.var("a'")),
                                                builder.app1(ctor_b, builder.shift(b1_, 0, 1)),
                                                builder.var("c_"),
                                            )
                                        });
                                        let make_step_c = |builder: &Builder<'_>, bit_c: bool, csub: TermHandle| {
                                            let b1_c = builder.shift(b1_, 0, 2);
                                            builder.lam("acc1", cmp3_type, |builder| {
                                                builder.lam("acc2", cmp3_type, |builder| {
                                                    builder.lam("acc3", cmp3_type, |builder| {
                                                        let left_term = builder.var("a'");
                                                        let bsub = builder.shift(b1_c, 0, 3);
                                                        let csub = builder.shift(csub, 0, 3);
                                                        let a1 = builder.var("acc1");
                                                        let a2 = builder.var("acc2");
                                                        let a3 = builder.var("acc3");
                                                        let r1 = match (bit_a, bit_b) {
                                                            (false, true) => builder.c0(cmp_lt),
                                                            (true, false) => builder.c0(cmp_gt),
                                                            _ => a1,
                                                        };
                                                        let r2 = match (bit_b, bit_c) {
                                                            (false, true) => builder.c0(cmp_lt),
                                                            (true, false) => builder.c0(cmp_gt),
                                                            _ => a2,
                                                        };
                                                        let r3 = match (bit_a, bit_c) {
                                                            (false, true) => builder.c0(cmp_lt),
                                                            (true, false) => builder.c0(cmp_gt),
                                                            _ => a3,
                                                        };
                                                        let h1_ty = builder.id(
                                                            cmp3_type,
                                                            builder.apps(
                                                                builder.c0(pos_cmp_acc),
                                                                &[left_term, bsub, r1],
                                                            ),
                                                            builder.c0(cmp_lt),
                                                        );
                                                        let h2_ty = builder.id(
                                                            cmp3_type,
                                                            builder.apps(
                                                                builder.c0(pos_cmp_acc),
                                                                &[bsub, csub, r2],
                                                            ),
                                                            builder.c0(cmp_lt),
                                                        );
                                                        let comb_ty = builder.arrow(
                                                            builder.id(cmp3_type, a1, builder.c0(cmp_lt)),
                                                            builder.arrow(
                                                                builder.id(cmp3_type, a2, builder.c0(cmp_lt)),
                                                                builder.id(cmp3_type, a3, builder.c0(cmp_lt)),
                                                            ),
                                                        );
                                                        builder.lam("h1", h1_ty, |builder| {
                                                            builder.lam("h2", builder.shift(h2_ty, 0, 1), |builder| {
                                                                builder.lam(
                                                                    "comb",
                                                                    builder.shift(comb_ty, 0, 2),
                                                                    |builder| {
                                                                        let bsub = builder.shift(bsub, 0, 3);
                                                                        let csub = builder.shift(csub, 0, 3);
                                                                        let r1 = builder.shift(r1, 0, 3);
                                                                        let r2 = builder.shift(r2, 0, 3);
                                                                        let r3 = builder.shift(r3, 0, 3);
                                                                        let inner_comb = match (bit_a, bit_b, bit_c) {
                                                                            (false, false, false) | (true, true, true) => {
                                                                                builder.var("comb")
                                                                            }
                                                                            (false, false, true) | (false, true, true) => {
                                                                                builder.lam("_p1", builder.id(cmp3_type, r1, builder.c0(cmp_lt)), |builder| {
                                                                                    builder.lam("_p2", builder.id(cmp3_type, builder.shift(r2, 0, 1), builder.c0(cmp_lt)), |builder| {
                                                                                        builder.refl(cmp3_type, builder.c0(cmp_lt))
                                                                                    })
                                                                                })
                                                                            }
                                                                            (true, false, false) | (true, false, true) => {
                                                                                builder.lam("p1", builder.id(cmp3_type, builder.c0(cmp_gt), builder.c0(cmp_lt)), |builder| {
                                                                                    builder.lam("_p2", builder.id(cmp3_type, builder.shift(r2, 0, 1), builder.c0(cmp_lt)), |builder| {
                                                                                        cmp3_disc(builder, ops, 2, 0, builder.id(cmp3_type, builder.shift(r3, 0, 2), builder.c0(cmp_lt)), builder.var("p1"))
                                                                                    })
                                                                                })
                                                                            }
                                                                            (false, true, false) | (true, true, false) => {
                                                                                builder.lam("_p1", builder.id(cmp3_type, r1, builder.c0(cmp_lt)), |builder| {
                                                                                    builder.lam("p2", builder.id(cmp3_type, builder.c0(cmp_gt), builder.c0(cmp_lt)), |builder| {
                                                                                        cmp3_disc(builder, ops, 2, 0, builder.id(cmp3_type, builder.shift(r3, 0, 2), builder.c0(cmp_lt)), builder.var("p2"))
                                                                                    })
                                                                                })
                                                                            }
                                                                        };
                                                                        builder.apps(
                                                                            builder.var("ih"),
                                                                            &[
                                                                                bsub,
                                                                                csub,
                                                                                r1,
                                                                                r2,
                                                                                r3,
                                                                                builder.var("h1"),
                                                                                builder.var("h2"),
                                                                                inner_comb,
                                                                            ],
                                                                        )
                                                                    },
                                                                )
                                                            })
                                                        })
                                                    })
                                                })
                                            })
                                        };
                                        pos_case(
                                            builder,
                                            ops,
                                            mc,
                                            builder.var("c"),
                                            |builder| {
                                                abs_lam(
                                                    builder,
                                                    builder.app1(ctor_a, builder.var("a'")),
                                                    builder.app1(ctor_b, b1_),
                                                    builder.c0(pos_one),
                                                    2,
                                                )
                                            },
                                            |builder, c0| make_step_c(builder, false, c0),
                                            |builder, c1| make_step_c(builder, true, c1),
                                        )
                                    })
                                },
                            )
                        })
                    })
                })
            };
            let c0 = step_a(builder, false);
            let cx1 = step_a(builder, true);
            builder.lam("a", bin_pos_type, |builder| {
                builder.apps(rec, &[motive_a, c1, c0, cx1, builder.var("a")])
            })
        },
    )?;

    // Helper: `pos_eq_sym : Π a b. Id Two (pos_eq a b) (pos_eq b a)`
    let pos_eq_sym = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    builder.id(
                        builder.two(),
                        builder.app2(pos_eq, builder.var("a"), builder.var("b")),
                        builder.app2(pos_eq, builder.var("b"), builder.var("a")),
                    )
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            let two = builder.two();
            let rec = builder.c_level(cmp3_rec, 0);
            // cmp3_is_eq (cmp3_flip x) = cmp3_is_eq x
            let is_eq_flip = |builder: &Builder<'_>, value_term: TermHandle| {
                let motive = builder.lam("c_", cmp3_type, |builder| {
                    let c_ = builder.var("c_");
                    builder.id(
                        two,
                        builder.app1(cmp3_is_eq, builder.app1(cmp3_flip, c_)),
                        builder.app1(cmp3_is_eq, c_),
                    )
                });
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.refl(two, builder.two_zero()),
                        builder.refl(two, builder.two_one()),
                        builder.refl(two, builder.two_zero()),
                        value_term,
                    ],
                )
            };
            builder.lam("a", bin_pos_type, |builder| {
                builder.lam("b", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b");
                    let ab = builder.apps(
                        builder.c0(pos_cmp_acc),
                        &[left_term, bv, builder.c0(cmp_eq)],
                    );
                    let ba = builder.apps(
                        builder.c0(pos_cmp_acc),
                        &[bv, left_term, builder.c0(cmp_eq)],
                    );
                    // flip_eq : Id Cmp3 ba (cmp3_flip ab)
                    let flip_eq = builder.apps(
                        builder.c0(pos_cmp_acc_flip),
                        &[left_term, bv, builder.c0(cmp_eq)],
                    );
                    let branch_fn = builder.lam("_x", cmp3_type, |builder| {
                        builder.app1(cmp3_is_eq, builder.var("_x"))
                    });
                    let step1 = builder.cong(
                        cmp3_type,
                        two,
                        branch_fn,
                        ba,
                        builder.app1(cmp3_flip, ab),
                        flip_eq,
                    );
                    let step2 = is_eq_flip(builder, ab);
                    let ba_eq_ab = builder.trans(
                        two,
                        builder.app1(cmp3_is_eq, ba),
                        builder.app1(cmp3_is_eq, builder.app1(cmp3_flip, ab)),
                        builder.app1(cmp3_is_eq, ab),
                        step1,
                        step2,
                    );
                    builder.sym(
                        two,
                        builder.app1(cmp3_is_eq, ba),
                        builder.app1(cmp3_is_eq, ab),
                        ba_eq_ab,
                    )
                })
            })
        },
    )?;

    // Helper: `pos_eq_true_to_id : Π a b. Id Two (pos_eq a b) One -> Id BinPos a b`
    let pos_eq_true_to_id = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b");
                    builder.arrow(
                        builder.id(
                            builder.two(),
                            builder.app2(pos_eq, left_term, bv),
                            builder.two_one(),
                        ),
                        builder.id(bin_pos_type, left_term, bv),
                    )
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.lam("a", bin_pos_type, |builder| {
                builder.lam("b", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b");
                    builder.lam(
                        "h",
                        builder.id(
                            builder.two(),
                            builder.app2(pos_eq, left_term, bv),
                            builder.two_one(),
                        ),
                        |builder| {
                            let left_term = builder.var("a");
                            let bv = builder.var("b");
                            let ab = builder.apps(
                                builder.c0(pos_cmp_acc),
                                &[left_term, bv, builder.c0(cmp_eq)],
                            );
                            let ab_eq =
                                builder.apps(builder.c0(cmp3_is_eq_true), &[ab, builder.var("h")]);
                            let pair = builder.apps(
                                builder.c0(pos_cmp_acc_eq_spec),
                                &[left_term, bv, builder.c0(cmp_eq), ab_eq],
                            );
                            builder.fst(pair)
                        },
                    )
                })
            })
        },
    )?;

    // Helper: `pos_eq_to_le`, `pos_lt_to_le`, and the 4 `pos_*_trans` lemmas
    let pos_eq_to_le = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b");
                    builder.arrow(
                        builder.id(
                            builder.two(),
                            builder.app2(pos_eq, left_term, bv),
                            builder.two_one(),
                        ),
                        builder.id(
                            builder.two(),
                            builder.app2(pos_le, left_term, bv),
                            builder.two_one(),
                        ),
                    )
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            let two = builder.two();
            builder.lam("a", bin_pos_type, |builder| {
                builder.lam("b", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b");
                    builder.lam(
                        "h",
                        builder.id(two, builder.app2(pos_eq, left_term, bv), builder.two_one()),
                        |builder| {
                            let left_term = builder.var("a");
                            let bv = builder.var("b");
                            let eq_ab = builder.apps(
                                builder.c0(pos_eq_true_to_id),
                                &[left_term, bv, builder.var("h")],
                            );
                            let refl_le = builder.apps(
                                builder.c0(pos_cmp_acc_refl),
                                &[left_term, builder.c0(cmp_lt)],
                            );
                            let branch_fn = builder.lam("_c", cmp3_type, |builder| {
                                builder.app1(cmp3_is_lt, builder.var("_c"))
                            });
                            let aa_le = builder.cong(
                                cmp3_type,
                                two,
                                branch_fn,
                                builder.apps(
                                    builder.c0(pos_cmp_acc),
                                    &[left_term, left_term, builder.c0(cmp_lt)],
                                ),
                                builder.c0(cmp_lt),
                                refl_le,
                            );
                            let pred = builder.lam("w", bin_pos_type, |builder| {
                                builder.id(
                                    two,
                                    builder.app2(pos_le, builder.var("a"), builder.var("w")),
                                    builder.two_one(),
                                )
                            });
                            builder.transport(bin_pos_type, pred, left_term, bv, eq_ab, aa_le)
                        },
                    )
                })
            })
        },
    )?;

    let pos_lt_to_le = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.pi("a", bin_pos_type, |builder| {
                builder.pi("b", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b");
                    builder.arrow(
                        builder.id(
                            builder.two(),
                            builder.app2(pos_lt, left_term, bv),
                            builder.two_one(),
                        ),
                        builder.id(
                            builder.two(),
                            builder.app2(pos_le, left_term, bv),
                            builder.two_one(),
                        ),
                    )
                })
            })
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            let two = builder.two();
            builder.lam("a", bin_pos_type, |builder| {
                builder.lam("b", bin_pos_type, |builder| {
                    let left_term = builder.var("a");
                    let bv = builder.var("b");
                    builder.lam(
                        "h",
                        builder.id(two, builder.app2(pos_lt, left_term, bv), builder.two_one()),
                        |builder| {
                            let left_term = builder.var("a");
                            let bv = builder.var("b");
                            let ab_lt = builder.apps(
                                builder.c0(cmp3_is_lt_true),
                                &[
                                    builder.apps(
                                        builder.c0(pos_cmp_acc),
                                        &[left_term, bv, builder.c0(cmp_eq)],
                                    ),
                                    builder.var("h"),
                                ],
                            );
                            let ab_le = lift_non_lt_acc(
                                builder,
                                left_term,
                                bv,
                                1,
                                builder.c0(cmp_lt),
                                ab_lt,
                            );
                            let branch_fn = builder.lam("_c", cmp3_type, |builder| {
                                builder.app1(cmp3_is_lt, builder.var("_c"))
                            });
                            builder.cong(
                                cmp3_type,
                                two,
                                branch_fn,
                                builder.apps(
                                    builder.c0(pos_cmp_acc),
                                    &[left_term, bv, builder.c0(cmp_lt)],
                                ),
                                builder.c0(cmp_lt),
                                ab_le,
                            )
                        },
                    )
                })
            })
        },
    )?;

    #[rustfmt::skip]
    let emit_pos_trans = |arena: &mut TermArena,
                          declarations: &mut Vec<Declaration>,
                          r1_strict: bool,
                          r2_strict: bool|
     -> Option<u32> {
        let r1 = if r1_strict { pos_lt } else { pos_le };
        let r2 = if r2_strict { pos_lt } else { pos_le };
        let r3_strict = r1_strict || r2_strict;
        let r3 = if r3_strict { pos_lt } else { pos_le };
        push_def(
            arena,
            declarations,
            |builder| {
                let bin_pos_type = builder.c0(bin_pos);
                let two = builder.two();
                builder.pi("a", bin_pos_type, |builder| {
                    builder.pi("b", bin_pos_type, |builder| {
                        builder.pi("c", bin_pos_type, |builder| {
                            let left_term = builder.var("a");
                            let bv = builder.var("b");
                            let cv = builder.var("c");
                            builder.arrow(
                                builder.id(two, builder.app2(r1, left_term, bv), builder.two_one()),
                                builder.arrow(
                                    builder.id(two, builder.app2(r2, bv, cv), builder.two_one()),
                                    builder.id(two, builder.app2(r3, left_term, cv), builder.two_one()),
                                ),
                            )
                        })
                    })
                })
            },
            |builder| {
                let bin_pos_type = builder.c0(bin_pos);
                let cmp3_type = builder.c0(cmp3);
                let two = builder.two();
                builder.lam("a", bin_pos_type, |builder| {
                    builder.lam("b", bin_pos_type, |builder| {
                        builder.lam("c", bin_pos_type, |builder| {
                            let left_term = builder.var("a");
                            let bv = builder.var("b");
                            builder.lam("h1", builder.id(two, builder.app2(r1, left_term, bv), builder.two_one()), |builder| {
                                builder.lam(
                                    "h2",
                                    builder.id(two, builder.app2(r2, builder.var("b"), builder.var("c")), builder.two_one()),
                                    |builder| {
                                        let left_term = builder.var("a");
                                        let bv = builder.var("b");
                                        let cv = builder.var("c");
                                        let acc1 = if r1_strict {
                                            builder.c0(cmp_eq)
                                        } else {
                                            builder.c0(cmp_lt)
                                        };
                                        let acc2 = if r2_strict {
                                            builder.c0(cmp_eq)
                                        } else {
                                            builder.c0(cmp_lt)
                                        };
                                        let acc3 = if r3_strict {
                                            builder.c0(cmp_eq)
                                        } else {
                                            builder.c0(cmp_lt)
                                        };
                                        let c1 = builder.apps(
                                            builder.c0(cmp3_is_lt_true),
                                            &[
                                                builder.apps(builder.c0(pos_cmp_acc), &[left_term, bv, acc1]),
                                                builder.var("h1"),
                                            ],
                                        );
                                        let c2 = builder.apps(
                                            builder.c0(cmp3_is_lt_true),
                                            &[
                                                builder.apps(builder.c0(pos_cmp_acc), &[bv, cv, acc2]),
                                                builder.var("h2"),
                                            ],
                                        );
                                        let comb = builder.lam("p1", builder.id(cmp3_type, acc1, builder.c0(cmp_lt)), |builder| {
                                            builder.lam("p2", builder.id(cmp3_type, acc2, builder.c0(cmp_lt)), |builder| {
                                                if !r3_strict {
                                                    builder.refl(cmp3_type, builder.c0(cmp_lt))
                                                } else if r1_strict {
                                                    cmp3_disc(
                                                        builder,
                                                        ops,
                                                        1,
                                                        0,
                                                        builder.id(cmp3_type, builder.c0(cmp_eq), builder.c0(cmp_lt)),
                                                        builder.var("p1"),
                                                    )
                                                } else {
                                                    cmp3_disc(
                                                        builder,
                                                        ops,
                                                        1,
                                                        0,
                                                        builder.id(cmp3_type, builder.c0(cmp_eq), builder.c0(cmp_lt)),
                                                        builder.var("p2"),
                                                    )
                                                }
                                            })
                                        });
                                        let c3 = builder.apps(
                                            builder.c0(pos_cmp_acc_trans),
                                            &[left_term, bv, cv, acc1, acc2, acc3, c1, c2, comb],
                                        );
                                        let branch_fn = builder.lam("_c", cmp3_type, |builder| builder.app1(cmp3_is_lt, builder.var("_c")));
                                        builder.cong(
                                            cmp3_type,
                                            two,
                                            branch_fn,
                                            builder.apps(builder.c0(pos_cmp_acc), &[left_term, cv, acc3]),
                                            builder.c0(cmp_lt),
                                            c3,
                                        )
                                    },
                                )
                            })
                        })
                    })
                })
            },
        )
    };
    let pos_le_trans = emit_pos_trans(arena, declarations, false, false)?;
    let pos_lt_trans = emit_pos_trans(arena, declarations, true, true)?;
    let pos_lt_le_trans = emit_pos_trans(arena, declarations, true, false)?;
    let pos_le_lt_trans = emit_pos_trans(arena, declarations, false, true)?;

    // Now lift to BinInt (3-constructor case splits, no recursion!)
    let bin_case = |builder: &Builder<'_>,
                    motive: TermHandle,
                    scrutinee: TermHandle,
                    cz: TermHandle,
                    cp: TermHandle,
                    cn: TermHandle| {
        let rec = builder.c_level(bin_int_rec, 0);
        builder.apps(rec, &[motive, cz, cp, cn, scrutinee])
    };

    // 8. bin_eq_sym : Π(a b : BinInt). Id Two (bin_eq a b) (bin_eq b a)
    let bin_eq_sym = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("a", bi, |builder| {
                builder.pi("b", bi, |builder| {
                    builder.id(
                        builder.two(),
                        builder.app2(bin_eq, builder.var("a"), builder.var("b")),
                        builder.app2(bin_eq, builder.var("b"), builder.var("a")),
                    )
                })
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let two = builder.two();
            builder.lam("a", bi, |builder| {
                let ma = builder.lam("a_", bi, |builder| {
                    builder.pi("b", bi, |builder| {
                        builder.id(
                            two,
                            builder.app2(bin_eq, builder.var("a_"), builder.var("b")),
                            builder.app2(bin_eq, builder.var("b"), builder.var("a_")),
                        )
                    })
                });
                let cz = builder.lam("b", bi, |builder| {
                    let mb = builder.lam("b_", bi, |builder| {
                        builder.id(
                            two,
                            builder.app2(bin_eq, builder.c0(bin_zero), builder.var("b_")),
                            builder.app2(bin_eq, builder.var("b_"), builder.c0(bin_zero)),
                        )
                    });
                    bin_case(
                        builder,
                        mb,
                        builder.var("b"),
                        builder.refl(two, builder.two_one()),
                        builder.lam("_", bin_pos_type, |builder| {
                            builder.refl(two, builder.two_zero())
                        }),
                        builder.lam("_", bin_pos_type, |builder| {
                            builder.refl(two, builder.two_zero())
                        }),
                    )
                });
                let cp = builder.lam("pa", bin_pos_type, |builder| {
                    builder.lam("b", bi, |builder| {
                        let mb = builder.lam("b_", bi, |builder| {
                            let xa = builder.app1(bin_pos_ctor, builder.var("pa"));
                            builder.id(
                                two,
                                builder.app2(bin_eq, xa, builder.var("b_")),
                                builder.app2(bin_eq, builder.var("b_"), xa),
                            )
                        });
                        bin_case(
                            builder,
                            mb,
                            builder.var("b"),
                            builder.refl(two, builder.two_zero()),
                            builder.lam("pb", bin_pos_type, |builder| {
                                builder.app2(pos_eq_sym, builder.var("pa"), builder.var("pb"))
                            }),
                            builder.lam("_", bin_pos_type, |builder| {
                                builder.refl(two, builder.two_zero())
                            }),
                        )
                    })
                });
                let cn = builder.lam("pa", bin_pos_type, |builder| {
                    builder.lam("b", bi, |builder| {
                        let mb = builder.lam("b_", bi, |builder| {
                            let xa = builder.app1(bin_neg_ctor, builder.var("pa"));
                            builder.id(
                                two,
                                builder.app2(bin_eq, xa, builder.var("b_")),
                                builder.app2(bin_eq, builder.var("b_"), xa),
                            )
                        });
                        bin_case(
                            builder,
                            mb,
                            builder.var("b"),
                            builder.refl(two, builder.two_zero()),
                            builder.lam("_", bin_pos_type, |builder| {
                                builder.refl(two, builder.two_zero())
                            }),
                            builder.lam("pb", bin_pos_type, |builder| {
                                builder.app2(pos_eq_sym, builder.var("pa"), builder.var("pb"))
                            }),
                        )
                    })
                });
                bin_case(builder, ma, builder.var("a"), cz, cp, cn)
            })
        },
    )?;

    // 9. bin_eq_true_to_id : Π(a b : BinInt). Id Two (bin_eq a b) One -> Id BinInt a b
    #[rustfmt::skip]
    let bin_eq_true_to_id = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("a", bi, |builder| {
                builder.pi("b", bi, |builder| {
                    builder.arrow(
                        builder.id(builder.two(), builder.app2(bin_eq, builder.var("a"), builder.var("b")), builder.two_one()),
                        builder.id(bi, builder.var("a"), builder.var("b")),
                    )
                })
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let two = builder.two();
            let abs = |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle| {
                builder.lam("h", builder.id(two, builder.two_zero(), builder.two_one()), |builder| {
                    two_disc(
                        builder,
                        false,
                        builder.id(bi, builder.shift(left_term, 0, 1), builder.shift(bv, 0, 1)),
                        builder.var("h"),
                    )
                })
            };
            builder.lam("a", bi, |builder| {
                let ma = builder.lam("a_", bi, |builder| {
                    builder.pi("b", bi, |builder| {
                        builder.arrow(
                            builder.id(two, builder.app2(bin_eq, builder.var("a_"), builder.var("b")), builder.two_one()),
                            builder.id(bi, builder.var("a_"), builder.var("b")),
                        )
                    })
                });
                let cz = builder.lam("b", bi, |builder| {
                    let mb = builder.lam("b_", bi, |builder| {
                        builder.arrow(
                            builder.id(
                                two,
                                builder.app2(bin_eq, builder.c0(bin_zero), builder.var("b_")),
                                builder.two_one(),
                            ),
                            builder.id(bi, builder.c0(bin_zero), builder.var("b_")),
                        )
                    });
                    bin_case(
                        builder,
                        mb,
                        builder.var("b"),
                        builder.lam("_h", builder.id(two, builder.two_one(), builder.two_one()), |builder| {
                            builder.refl(bi, builder.c0(bin_zero))
                        }),
                        builder.lam("pb", bin_pos_type, |builder| {
                            abs(builder, builder.c0(bin_zero), builder.app1(bin_pos_ctor, builder.var("pb")))
                        }),
                        builder.lam("pb", bin_pos_type, |builder| {
                            abs(builder, builder.c0(bin_zero), builder.app1(bin_neg_ctor, builder.var("pb")))
                        }),
                    )
                });
                let same_sign = |builder: &Builder<'_>, ctor: u32, is_pos: bool| {
                    builder.lam("pa", bin_pos_type, |builder| {
                        builder.lam("b", bi, |builder| {
                            let xa = builder.app1(ctor, builder.var("pa"));
                            let mb = builder.lam("b_", bi, |builder| {
                                let xa = builder.shift(xa, 0, 1);
                                builder.arrow(
                                    builder.id(two, builder.app2(bin_eq, xa, builder.var("b_")), builder.two_one()),
                                    builder.id(bi, xa, builder.var("b_")),
                                )
                            });
                            let match_branch = builder.lam("pb", bin_pos_type, |builder| {
                                let pa = builder.var("pa");
                                let pb = builder.var("pb");
                                builder.lam("h", builder.id(two, builder.app2(pos_eq, pa, pb), builder.two_one()), |builder| {
                                    let pa = builder.var("pa");
                                    let pb = builder.var("pb");
                                    let eq_p =
                                        builder.apps(builder.c0(pos_eq_true_to_id), &[pa, pb, builder.var("h")]);
                                    let branch_fn = builder.lam("_z", bin_pos_type, |builder| builder.app1(ctor, builder.var("_z")));
                                    builder.cong(bin_pos_type, bi, branch_fn, pa, pb, eq_p)
                                })
                            });
                            let mismatch_p = builder.lam("pb", bin_pos_type, |builder| {
                                abs(
                                    builder,
                                    builder.app1(ctor, builder.var("pa")),
                                    builder.app1(bin_pos_ctor, builder.var("pb")),
                                )
                            });
                            let mismatch_n = builder.lam("pb", bin_pos_type, |builder| {
                                abs(
                                    builder,
                                    builder.app1(ctor, builder.var("pa")),
                                    builder.app1(bin_neg_ctor, builder.var("pb")),
                                )
                            });
                            bin_case(
                                builder,
                                mb,
                                builder.var("b"),
                                abs(builder, xa, builder.c0(bin_zero)),
                                if is_pos { match_branch } else { mismatch_p },
                                if !is_pos { match_branch } else { mismatch_n },
                            )
                        })
                    })
                };
                bin_case(
                    builder,
                    ma,
                    builder.var("a"),
                    cz,
                    same_sign(builder, bin_pos_ctor, true),
                    same_sign(builder, bin_neg_ctor, false),
                )
            })
        },
    )?;

    // 10. bin_eq_to_le & bin_lt_to_le
    let emit_bin_weaken = |arena: &mut TermArena,
                           declarations: &mut Vec<Declaration>,
                           is_lt: bool|
     -> Option<u32> {
        let source_relation = if is_lt { bin_lt } else { bin_eq };
        let pos_w = if is_lt { pos_lt_to_le } else { pos_eq_to_le };
        push_def(
            arena,
            declarations,
            |builder| {
                let bi = builder.c0(bin_int);
                let two = builder.two();
                builder.pi("a", bi, |builder| {
                    builder.pi("b", bi, |builder| {
                        builder.arrow(
                            builder.id(
                                two,
                                builder.app2(source_relation, builder.var("a"), builder.var("b")),
                                builder.two_one(),
                            ),
                            builder.id(
                                two,
                                builder.app2(bin_le, builder.var("a"), builder.var("b")),
                                builder.two_one(),
                            ),
                        )
                    })
                })
            },
            |builder| {
                let bi = builder.c0(bin_int);
                let bin_pos_type = builder.c0(bin_pos);
                let two = builder.two();
                let trivial_one = |builder: &Builder<'_>| {
                    builder.lam(
                        "_h",
                        builder.id(two, builder.two_one(), builder.two_one()),
                        |builder| builder.refl(two, builder.two_one()),
                    )
                };
                let trivial_zero_ok = |builder: &Builder<'_>| {
                    builder.lam(
                        "_h",
                        builder.id(two, builder.two_zero(), builder.two_one()),
                        |builder| builder.refl(two, builder.two_one()),
                    )
                };
                let trivial_absurd = |builder: &Builder<'_>| {
                    builder.lam(
                        "h",
                        builder.id(two, builder.two_zero(), builder.two_one()),
                        |builder| builder.var("h"),
                    )
                };
                builder.lam("a", bi, |builder| {
                    let ma = builder.lam("a_", bi, |builder| {
                        builder.pi("b", bi, |builder| {
                            builder.arrow(
                                builder.id(
                                    two,
                                    builder.app2(
                                        source_relation,
                                        builder.var("a_"),
                                        builder.var("b"),
                                    ),
                                    builder.two_one(),
                                ),
                                builder.id(
                                    two,
                                    builder.app2(bin_le, builder.var("a_"), builder.var("b")),
                                    builder.two_one(),
                                ),
                            )
                        })
                    });
                    let cz = builder.lam("b", bi, |builder| {
                        let mb = builder.lam("b_", bi, |builder| {
                            builder.arrow(
                                builder.id(
                                    two,
                                    builder.app2(
                                        source_relation,
                                        builder.c0(bin_zero),
                                        builder.var("b_"),
                                    ),
                                    builder.two_one(),
                                ),
                                builder.id(
                                    two,
                                    builder.app2(bin_le, builder.c0(bin_zero), builder.var("b_")),
                                    builder.two_one(),
                                ),
                            )
                        });
                        bin_case(
                            builder,
                            mb,
                            builder.var("b"),
                            if is_lt {
                                trivial_zero_ok(builder)
                            } else {
                                trivial_one(builder)
                            },
                            builder.lam("_", bin_pos_type, |builder| {
                                if is_lt {
                                    trivial_one(builder)
                                } else {
                                    trivial_zero_ok(builder)
                                }
                            }),
                            builder.lam("_", bin_pos_type, trivial_absurd),
                        )
                    });
                    let cp = builder.lam("pa", bin_pos_type, |builder| {
                        builder.lam("b", bi, |builder| {
                            let xa = builder.app1(bin_pos_ctor, builder.var("pa"));
                            let mb = builder.lam("b_", bi, |builder| {
                                let xa = builder.shift(xa, 0, 1);
                                builder.arrow(
                                    builder.id(
                                        two,
                                        builder.app2(source_relation, xa, builder.var("b_")),
                                        builder.two_one(),
                                    ),
                                    builder.id(
                                        two,
                                        builder.app2(bin_le, xa, builder.var("b_")),
                                        builder.two_one(),
                                    ),
                                )
                            });
                            bin_case(
                                builder,
                                mb,
                                builder.var("b"),
                                trivial_absurd(builder),
                                builder.lam("pb", bin_pos_type, |builder| {
                                    builder.app2(pos_w, builder.var("pa"), builder.var("pb"))
                                }),
                                builder.lam("_", bin_pos_type, trivial_absurd),
                            )
                        })
                    });
                    let cn = builder.lam("pa", bin_pos_type, |builder| {
                        builder.lam("b", bi, |builder| {
                            let xa = builder.app1(bin_neg_ctor, builder.var("pa"));
                            let mb = builder.lam("b_", bi, |builder| {
                                let xa = builder.shift(xa, 0, 1);
                                builder.arrow(
                                    builder.id(
                                        two,
                                        builder.app2(source_relation, xa, builder.var("b_")),
                                        builder.two_one(),
                                    ),
                                    builder.id(
                                        two,
                                        builder.app2(bin_le, xa, builder.var("b_")),
                                        builder.two_one(),
                                    ),
                                )
                            });
                            bin_case(
                                builder,
                                mb,
                                builder.var("b"),
                                if is_lt {
                                    trivial_one(builder)
                                } else {
                                    trivial_zero_ok(builder)
                                },
                                builder.lam("_", bin_pos_type, |builder| {
                                    if is_lt {
                                        trivial_one(builder)
                                    } else {
                                        trivial_zero_ok(builder)
                                    }
                                }),
                                builder.lam("pb", bin_pos_type, |builder| {
                                    if is_lt {
                                        builder.app2(
                                            pos_lt_to_le,
                                            builder.var("pb"),
                                            builder.var("pa"),
                                        )
                                    } else {
                                        let pa = builder.var("pa");
                                        let pb = builder.var("pb");
                                        builder.lam(
                                            "h",
                                            builder.id(
                                                two,
                                                builder.app2(pos_eq, pa, pb),
                                                builder.two_one(),
                                            ),
                                            |builder| {
                                                let pa = builder.var("pa");
                                                let pb = builder.var("pb");
                                                let sym = builder.app2(pos_eq_sym, pb, pa);
                                                let h_ba = builder.trans(
                                                    two,
                                                    builder.app2(pos_eq, pb, pa),
                                                    builder.app2(pos_eq, pa, pb),
                                                    builder.two_one(),
                                                    sym,
                                                    builder.var("h"),
                                                );
                                                builder
                                                    .apps(builder.c0(pos_eq_to_le), &[pb, pa, h_ba])
                                            },
                                        )
                                    }
                                }),
                            )
                        })
                    });
                    bin_case(builder, ma, builder.var("a"), cz, cp, cn)
                })
            },
        )
    };
    let bin_eq_to_le = emit_bin_weaken(arena, declarations, false)?;
    let bin_lt_to_le = emit_bin_weaken(arena, declarations, true)?;

    // 11. bin_eq_trans : via `bin_eq_true_to_id` + `transport`!
    #[rustfmt::skip]
    let bin_eq_trans = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            let two = builder.two();
            builder.pi("a", bi, |builder| {
                builder.pi("b", bi, |builder| {
                    builder.pi("c", bi, |builder| {
                        let left_term = builder.var("a");
                        let bv = builder.var("b");
                        let cv = builder.var("c");
                        builder.arrow(
                            builder.id(two, builder.app2(bin_eq, left_term, bv), builder.two_one()),
                            builder.arrow(
                                builder.id(two, builder.app2(bin_eq, bv, cv), builder.two_one()),
                                builder.id(two, builder.app2(bin_eq, left_term, cv), builder.two_one()),
                            ),
                        )
                    })
                })
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            let two = builder.two();
            builder.lam("a", bi, |builder| {
                builder.lam("b", bi, |builder| {
                    builder.lam("c", bi, |builder| {
                        let left_term = builder.var("a");
                        let bv = builder.var("b");
                        builder.lam("h1", builder.id(two, builder.app2(bin_eq, left_term, bv), builder.two_one()), |builder| {
                            builder.lam(
                                "h2",
                                builder.id(two, builder.app2(bin_eq, builder.var("b"), builder.var("c")), builder.two_one()),
                                |builder| {
                                    let left_term = builder.var("a");
                                    let bv = builder.var("b");
                                    let eq_ab =
                                        builder.apps(builder.c0(bin_eq_true_to_id), &[left_term, bv, builder.var("h1")]);
                                    let eq_ba = builder.sym(bi, left_term, bv, eq_ab);
                                    let pred = builder.lam("w", bi, |builder| {
                                        builder.id(
                                            two,
                                            builder.app2(bin_eq, builder.var("w"), builder.var("c")),
                                            builder.two_one(),
                                        )
                                    });
                                    builder.transport(bi, pred, bv, left_term, eq_ba, builder.var("h2"))
                                },
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 12. bin_le_trans, bin_lt_trans, bin_lt_le_trans, bin_le_lt_trans
    //     3x3x3 tag case split on (a, b, c) ∈ {BZero, BPos, BNeg}!
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Tag {
        Neg,
        Zero,
        Pos,
    }
    let eval_bin_tag = |strict: bool, left_tag: Tag, right_tag: Tag| -> Option<bool> {
        use Tag::*;
        match (left_tag, right_tag) {
            (Neg, Zero) | (Neg, Pos) | (Zero, Pos) => Some(true),
            (Zero, Neg) | (Pos, Neg) | (Pos, Zero) => Some(false),
            (Zero, Zero) => Some(!strict),
            (Pos, Pos) | (Neg, Neg) => None,
        }
    };
    #[rustfmt::skip]
    let emit_bin_trans = |arena: &mut TermArena,
                          declarations: &mut Vec<Declaration>,
                          r1_strict: bool,
                          r2_strict: bool|
     -> Option<u32> {
        let r1 = if r1_strict { bin_lt } else { bin_le };
        let r2 = if r2_strict { bin_lt } else { bin_le };
        let r3_strict = r1_strict || r2_strict;
        let r3 = if r3_strict { bin_lt } else { bin_le };
        let pos_tr_fwd = match (r1_strict, r2_strict) {
            (false, false) => pos_le_trans,
            (true, true) => pos_lt_trans,
            (true, false) => pos_lt_le_trans,
            (false, true) => pos_le_lt_trans,
        };
        // For (Neg, Neg, Neg), order reverses: (-a R1 -b) is (b R1 a) and (-b R2 -c) is (c R2 b),
        // so we prove (c R3 a) using (c R2 b) and (b R1 a)!
        let pos_tr_rev = match (r2_strict, r1_strict) {
            (false, false) => pos_le_trans,
            (true, true) => pos_lt_trans,
            (true, false) => pos_lt_le_trans,
            (false, true) => pos_le_lt_trans,
        };
        push_def(
            arena,
            declarations,
            |builder| {
                let bi = builder.c0(bin_int);
                let two = builder.two();
                builder.pi("a", bi, |builder| {
                    builder.pi("b", bi, |builder| {
                        builder.pi("c", bi, |builder| {
                            let left_term = builder.var("a");
                            let bv = builder.var("b");
                            let cv = builder.var("c");
                            builder.arrow(
                                builder.id(two, builder.app2(r1, left_term, bv), builder.two_one()),
                                builder.arrow(
                                    builder.id(two, builder.app2(r2, bv, cv), builder.two_one()),
                                    builder.id(two, builder.app2(r3, left_term, cv), builder.two_one()),
                                ),
                            )
                        })
                    })
                })
            },
            |builder| {
                let bi = builder.c0(bin_int);
                let bin_pos_type = builder.c0(bin_pos);
                let two = builder.two();
                let term_of = |builder: &Builder<'_>, tag: Tag, name: &'static str| match tag {
                    Tag::Zero => builder.c0(bin_zero),
                    Tag::Pos => builder.app1(bin_pos_ctor, builder.var(name)),
                    Tag::Neg => builder.app1(bin_neg_ctor, builder.var(name)),
                };
                let leaf = |builder: &Builder<'_>, ta: Tag, tb: Tag, tc: Tag| {
                    let av = term_of(builder, ta, "pa");
                    let bv = term_of(builder, tb, "pb");
                    let cv = term_of(builder, tc, "pc");
                    let h1_ty = builder.id(two, builder.app2(r1, av, bv), builder.two_one());
                    let h2_ty = builder.id(two, builder.app2(r2, bv, cv), builder.two_one());
                    let goal = builder.id(two, builder.app2(r3, av, cv), builder.two_one());
                    builder.lam("h1", h1_ty, |builder| {
                        builder.lam("h2", builder.shift(h2_ty, 0, 1), |builder| {
                            let goal = builder.shift(goal, 0, 2);
                            match (
                                eval_bin_tag(r1_strict, ta, tb),
                                eval_bin_tag(r2_strict, tb, tc),
                                eval_bin_tag(r3_strict, ta, tc),
                            ) {
                                (Some(false), _, _) => two_disc(builder, false, goal, builder.var("h1")),
                                (_, Some(false), _) => two_disc(builder, false, goal, builder.var("h2")),
                                (_, _, Some(true)) => builder.refl(two, builder.two_one()),
                                (None, None, None) if ta == Tag::Pos => builder.apps(
                                    builder.c0(pos_tr_fwd),
                                    &[
                                        builder.var("pa"),
                                        builder.var("pb"),
                                        builder.var("pc"),
                                        builder.var("h1"),
                                        builder.var("h2"),
                                    ],
                                ),
                                (None, None, None) if ta == Tag::Neg => builder.apps(
                                    builder.c0(pos_tr_rev),
                                    &[
                                        builder.var("pc"),
                                        builder.var("pb"),
                                        builder.var("pa"),
                                        builder.var("h2"),
                                        builder.var("h1"),
                                    ],
                                ),
                                _ => unreachable!("bin_int transitivity tag table is complete"),
                            }
                        })
                    })
                };
                builder.lam("a", bi, |builder| {
                    let ma = builder.lam("a_", bi, |builder| {
                        builder.pi("b", bi, |builder| {
                            builder.pi("c", bi, |builder| {
                                let left_term = builder.var("a_");
                                let bv = builder.var("b");
                                let cv = builder.var("c");
                                builder.arrow(
                                    builder.id(two, builder.app2(r1, left_term, bv), builder.two_one()),
                                    builder.arrow(
                                        builder.id(two, builder.app2(r2, bv, cv), builder.two_one()),
                                        builder.id(two, builder.app2(r3, left_term, cv), builder.two_one()),
                                    ),
                                )
                            })
                        })
                    });
                    let for_a = |builder: &Builder<'_>, ta: Tag| {
                        builder.lam("b", bi, |builder| {
                            let mb = builder.lam("b_", bi, |builder| {
                                builder.pi("c", bi, |builder| {
                                    let left_term = term_of(builder, ta, "pa");
                                    let bv = builder.var("b_");
                                    let cv = builder.var("c");
                                    builder.arrow(
                                        builder.id(two, builder.app2(r1, left_term, bv), builder.two_one()),
                                        builder.arrow(
                                            builder.id(two, builder.app2(r2, bv, cv), builder.two_one()),
                                            builder.id(two, builder.app2(r3, left_term, cv), builder.two_one()),
                                        ),
                                    )
                                })
                            });
                            let for_b = |builder: &Builder<'_>, tb: Tag| {
                                builder.lam("c", bi, |builder| {
                                    let mc = builder.lam("c_", bi, |builder| {
                                        let left_term = term_of(builder, ta, "pa");
                                        let bv = term_of(builder, tb, "pb");
                                        let cv = builder.var("c_");
                                        builder.arrow(
                                            builder.id(two, builder.app2(r1, left_term, bv), builder.two_one()),
                                            builder.arrow(
                                                builder.id(two, builder.app2(r2, bv, cv), builder.two_one()),
                                                builder.id(two, builder.app2(r3, left_term, cv), builder.two_one()),
                                            ),
                                        )
                                    });
                                    bin_case(
                                        builder,
                                        mc,
                                        builder.var("c"),
                                        leaf(builder, ta, tb, Tag::Zero),
                                        builder.lam("pc", bin_pos_type, |builder| leaf(builder, ta, tb, Tag::Pos)),
                                        builder.lam("pc", bin_pos_type, |builder| leaf(builder, ta, tb, Tag::Neg)),
                                    )
                                })
                            };
                            bin_case(
                                builder,
                                mb,
                                builder.var("b"),
                                for_b(builder, Tag::Zero),
                                builder.lam("pb", bin_pos_type, |builder| for_b(builder, Tag::Pos)),
                                builder.lam("pb", bin_pos_type, |builder| for_b(builder, Tag::Neg)),
                            )
                        })
                    };
                    bin_case(
                        builder,
                        ma,
                        builder.var("a"),
                        for_a(builder, Tag::Zero),
                        builder.lam("pa", bin_pos_type, |builder| for_a(builder, Tag::Pos)),
                        builder.lam("pa", bin_pos_type, |builder| for_a(builder, Tag::Neg)),
                    )
                })
            },
        )
    };
    let bin_le_trans = emit_bin_trans(arena, declarations, false, false)?;
    let bin_lt_trans = emit_bin_trans(arena, declarations, true, true)?;
    let bin_lt_le_trans = emit_bin_trans(arena, declarations, true, false)?;
    let bin_le_lt_trans = emit_bin_trans(arena, declarations, false, true)?;

    // 13. bin_pos_ne_zero & bin_neg_ne_zero
    let bin_pos_ne_zero = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("p", builder.c0(bin_pos), |builder| {
                builder.arrow(
                    builder.id(
                        bi,
                        builder.app1(bin_pos_ctor, builder.var("p")),
                        builder.c0(bin_zero),
                    ),
                    builder.empty(),
                )
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            builder.lam("p", builder.c0(bin_pos), |builder| {
                let lhs = builder.app1(bin_pos_ctor, builder.var("p"));
                builder.lam("h", builder.id(bi, lhs, builder.c0(bin_zero)), |builder| {
                    bin_nonzero_ne_zero(
                        builder,
                        ops,
                        true,
                        builder.app1(bin_pos_ctor, builder.var("p")),
                        builder.var("h"),
                    )
                })
            })
        },
    )?;
    let bin_neg_ne_zero = push_def(
        arena,
        declarations,
        |builder| {
            let bi = builder.c0(bin_int);
            builder.pi("p", builder.c0(bin_pos), |builder| {
                builder.arrow(
                    builder.id(
                        bi,
                        builder.app1(bin_neg_ctor, builder.var("p")),
                        builder.c0(bin_zero),
                    ),
                    builder.empty(),
                )
            })
        },
        |builder| {
            let bi = builder.c0(bin_int);
            builder.lam("p", builder.c0(bin_pos), |builder| {
                let lhs = builder.app1(bin_neg_ctor, builder.var("p"));
                builder.lam("h", builder.id(bi, lhs, builder.c0(bin_zero)), |builder| {
                    bin_nonzero_ne_zero(
                        builder,
                        ops,
                        false,
                        builder.app1(bin_neg_ctor, builder.var("p")),
                        builder.var("h"),
                    )
                })
            })
        },
    )?;

    Some(BinaryOrderLaws {
        bin_eq_sym,
        bin_eq_true_to_id,
        bin_eq_to_le,
        bin_lt_to_le,
        bin_eq_trans,
        bin_le_trans,
        bin_lt_trans,
        bin_lt_le_trans,
        bin_le_lt_trans,
        bin_pos_ne_zero,
        bin_neg_ne_zero,
    })
}
