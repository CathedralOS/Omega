// Emits the `Cmp3`, `BinPos`, and `BinInt` inductives together with their O(bits)
// negation and comparison operators (`BinaryOps`).

use super::*;

/// Emit `Cmp3`, `BinPos`, `BinInt`, and their O(bits) comparison operators.
pub(in crate::arithmetic) fn emit_binary_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
) -> Option<BinaryOps> {
    // 1. Inductive Cmp3 := CLt | CEq | CGt
    let cmp3 = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![], vec![], vec![]])?,
    )?;
    let (cmp_lt, cmp_eq, cmp_gt, cmp3_rec) = (cmp3 + 1, cmp3 + 2, cmp3 + 3, cmp3 + 4);

    // 2. Inductive BinPos := POne | PX0 BinPos | PX1 BinPos
    let bin_pos = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![
            vec![],
            vec![PlainField::Recursive],
            vec![PlainField::Recursive],
        ])?,
    )?;
    let (pos_one, pos_x0, pos_x1, pos_rec) = (bin_pos + 1, bin_pos + 2, bin_pos + 3, bin_pos + 4);
    let pos_term = arena.insert(Term::Constant {
        declaration: bin_pos,
        levels: Vec::new(),
    });

    // 3. Inductive BinInt := BZero | BPos BinPos | BNeg BinPos
    let bin_int = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![
            vec![],
            vec![PlainField::Payload(pos_term)],
            vec![PlainField::Payload(pos_term)],
        ])?,
    )?;
    let (bin_zero, bin_pos_ctor, bin_neg_ctor, bin_int_rec) =
        (bin_int + 1, bin_int + 2, bin_int + 3, bin_int + 4);

    // 4. cmp3_flip : Cmp3 -> Cmp3
    let cmp3_flip = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(cmp3), builder.c0(cmp3)),
        |builder| {
            let cmp3_type = builder.c0(cmp3);
            let rec = builder.c_level(cmp3_rec, 0);
            builder.lam("x", cmp3_type, |builder| {
                let motive = builder.lam("_", cmp3_type, |_| cmp3_type);
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.c0(cmp_gt),
                        builder.c0(cmp_eq),
                        builder.c0(cmp_lt),
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    // 5. cmp3_is_lt : Cmp3 -> Two
    let cmp3_is_lt = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(cmp3), builder.two()),
        |builder| {
            let cmp3_type = builder.c0(cmp3);
            let rec = builder.c_level(cmp3_rec, 0);
            builder.lam("x", cmp3_type, |builder| {
                let motive = builder.lam("_", cmp3_type, |builder| builder.two());
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.two_one(),
                        builder.two_zero(),
                        builder.two_zero(),
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    // 6. cmp3_is_eq : Cmp3 -> Two
    let cmp3_is_eq = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(cmp3), builder.two()),
        |builder| {
            let cmp3_type = builder.c0(cmp3);
            let rec = builder.c_level(cmp3_rec, 0);
            builder.lam("x", cmp3_type, |builder| {
                let motive = builder.lam("_", cmp3_type, |builder| builder.two());
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.two_zero(),
                        builder.two_one(),
                        builder.two_zero(),
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    // 7. pos_cmp_acc : BinPos -> BinPos -> Cmp3 -> Cmp3
    //    Single-pass structural comparison (LSB to MSB with tie-breaker accumulator).
    let pos_cmp_acc = push_def(
        arena,
        declarations,
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            builder.arrow(
                bin_pos_type,
                builder.arrow(bin_pos_type, builder.arrow(cmp3_type, cmp3_type)),
            )
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            let cmp3_type = builder.c0(cmp3);
            let rec = builder.c_level(pos_rec, 0);
            let res_ty = builder.arrow(bin_pos_type, builder.arrow(cmp3_type, cmp3_type));
            let motive = builder.lam("_", bin_pos_type, |_| res_ty);
            // a = POne
            let c_one = builder.lam("y", bin_pos_type, |builder| {
                let my = builder.lam("_", bin_pos_type, |_| builder.arrow(cmp3_type, cmp3_type));
                let y1 = builder.lam("acc", cmp3_type, |builder| builder.var("acc"));
                let y0 = builder.lam("_b", bin_pos_type, |builder| {
                    builder.lam("_ih", builder.arrow(cmp3_type, cmp3_type), |builder| {
                        builder.lam("_acc", cmp3_type, |builder| builder.c0(cmp_lt))
                    })
                });
                let yx1 = builder.lam("_b", bin_pos_type, |builder| {
                    builder.lam("_ih", builder.arrow(cmp3_type, cmp3_type), |builder| {
                        builder.lam("_acc", cmp3_type, |builder| builder.c0(cmp_lt))
                    })
                });
                builder.apps(rec, &[my, y1, y0, yx1, builder.var("y")])
            });
            // a = PX0 a'
            let c_x0 = builder.lam("_a", bin_pos_type, |builder| {
                builder.lam("ih", res_ty, |builder| {
                    builder.lam("y", bin_pos_type, |builder| {
                        let my =
                            builder.lam("_", bin_pos_type, |_| builder.arrow(cmp3_type, cmp3_type));
                        let y1 = builder.lam("_acc", cmp3_type, |builder| builder.c0(cmp_gt));
                        let y0 = builder.lam("b'", bin_pos_type, |builder| {
                            builder.lam("_ihy", builder.arrow(cmp3_type, cmp3_type), |builder| {
                                builder.lam("acc", cmp3_type, |builder| {
                                    builder.apps(
                                        builder.var("ih"),
                                        &[builder.var("b'"), builder.var("acc")],
                                    )
                                })
                            })
                        });
                        let yx1 = builder.lam("b'", bin_pos_type, |builder| {
                            builder.lam("_ihy", builder.arrow(cmp3_type, cmp3_type), |builder| {
                                builder.lam("_acc", cmp3_type, |builder| {
                                    builder.apps(
                                        builder.var("ih"),
                                        &[builder.var("b'"), builder.c0(cmp_lt)],
                                    )
                                })
                            })
                        });
                        builder.apps(rec, &[my, y1, y0, yx1, builder.var("y")])
                    })
                })
            });
            // a = PX1 a'
            let c_x1 = builder.lam("_a", bin_pos_type, |builder| {
                builder.lam("ih", res_ty, |builder| {
                    builder.lam("y", bin_pos_type, |builder| {
                        let my =
                            builder.lam("_", bin_pos_type, |_| builder.arrow(cmp3_type, cmp3_type));
                        let y1 = builder.lam("_acc", cmp3_type, |builder| builder.c0(cmp_gt));
                        let y0 = builder.lam("b'", bin_pos_type, |builder| {
                            builder.lam("_ihy", builder.arrow(cmp3_type, cmp3_type), |builder| {
                                builder.lam("_acc", cmp3_type, |builder| {
                                    builder.apps(
                                        builder.var("ih"),
                                        &[builder.var("b'"), builder.c0(cmp_gt)],
                                    )
                                })
                            })
                        });
                        let yx1 = builder.lam("b'", bin_pos_type, |builder| {
                            builder.lam("_ihy", builder.arrow(cmp3_type, cmp3_type), |builder| {
                                builder.lam("acc", cmp3_type, |builder| {
                                    builder.apps(
                                        builder.var("ih"),
                                        &[builder.var("b'"), builder.var("acc")],
                                    )
                                })
                            })
                        });
                        builder.apps(rec, &[my, y1, y0, yx1, builder.var("y")])
                    })
                })
            });
            builder.lam("x", bin_pos_type, |builder| {
                builder.apps(rec, &[motive, c_one, c_x0, c_x1, builder.var("x")])
            })
        },
    )?;

    // 8. pos_eq, pos_lt, pos_le : BinPos -> BinPos -> Two
    let pos_eq = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin_pos),
                builder.arrow(builder.c0(bin_pos), builder.two()),
            )
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.lam("x", bin_pos_type, |builder| {
                builder.lam("y", bin_pos_type, |builder| {
                    let cmp_result = builder.apps(
                        builder.c0(pos_cmp_acc),
                        &[builder.var("x"), builder.var("y"), builder.c0(cmp_eq)],
                    );
                    builder.app1(cmp3_is_eq, cmp_result)
                })
            })
        },
    )?;
    let pos_lt = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin_pos),
                builder.arrow(builder.c0(bin_pos), builder.two()),
            )
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.lam("x", bin_pos_type, |builder| {
                builder.lam("y", bin_pos_type, |builder| {
                    let cmp_result = builder.apps(
                        builder.c0(pos_cmp_acc),
                        &[builder.var("x"), builder.var("y"), builder.c0(cmp_eq)],
                    );
                    builder.app1(cmp3_is_lt, cmp_result)
                })
            })
        },
    )?;
    let pos_le = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin_pos),
                builder.arrow(builder.c0(bin_pos), builder.two()),
            )
        },
        |builder| {
            let bin_pos_type = builder.c0(bin_pos);
            builder.lam("x", bin_pos_type, |builder| {
                builder.lam("y", bin_pos_type, |builder| {
                    let cmp_result = builder.apps(
                        builder.c0(pos_cmp_acc),
                        &[builder.var("x"), builder.var("y"), builder.c0(cmp_lt)],
                    );
                    builder.app1(cmp3_is_lt, cmp_result)
                })
            })
        },
    )?;

    // 9. bin_neg : BinInt -> BinInt
    let bin_neg = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin_int), builder.c0(bin_int)),
        |builder| {
            let bi = builder.c0(bin_int);
            let bin_pos_type = builder.c0(bin_pos);
            let rec = builder.c_level(bin_int_rec, 0);
            builder.lam("x", bi, |builder| {
                let motive = builder.lam("_", bi, |_| bi);
                let cz = builder.c0(bin_zero);
                let cp = builder.lam("a", bin_pos_type, |builder| {
                    builder.app1(bin_neg_ctor, builder.var("a"))
                });
                let cn = builder.lam("a", bin_pos_type, |builder| {
                    builder.app1(bin_pos_ctor, builder.var("a"))
                });
                builder.apps(rec, &[motive, cz, cp, cn, builder.var("x")])
            })
        },
    )?;

    // 10. bin_eq, bin_lt, bin_le : BinInt -> BinInt -> Two
    let emit_bin_rel = |arena: &mut TermArena,
                        declarations: &mut Vec<Declaration>,
                        mode: u8| // 0=eq, 1=lt, 2=le
     -> Option<u32> {
        push_def(
            arena,
            declarations,
            |builder| builder.arrow(builder.c0(bin_int), builder.arrow(builder.c0(bin_int), builder.two())),
            |builder| {
                let bi = builder.c0(bin_int);
                let bin_pos_type = builder.c0(bin_pos);
                let two = builder.two();
                let rec = builder.c_level(bin_int_rec, 0);
                let mx = builder.lam("_", bi, |_| builder.arrow(bi, two));
                let my = builder.lam("_", bi, |_| two);
                let cz = builder.lam("y", bi, |builder| {
                    let bz = if mode == 1 { builder.two_zero() } else { builder.two_one() };
                    let bp = builder.lam("_b", bin_pos_type, |builder| {
                        if mode == 0 {
                            builder.two_zero()
                        } else {
                            builder.two_one()
                        }
                    });
                    let bn = builder.lam("_b", bin_pos_type, |builder| builder.two_zero());
                    builder.apps(rec, &[my, bz, bp, bn, builder.var("y")])
                });
                let cp = builder.lam("a", bin_pos_type, |builder| {
                    builder.lam("y", bi, |builder| {
                        let bz = builder.two_zero();
                        let bp = builder.lam("b", bin_pos_type, |builder| {
                            let rel = match mode {
                                0 => pos_eq,
                                1 => pos_lt,
                                _ => pos_le,
                            };
                            builder.app2(rel, builder.var("a"), builder.var("b"))
                        });
                        let bn = builder.lam("_b", bin_pos_type, |builder| builder.two_zero());
                        builder.apps(rec, &[my, bz, bp, bn, builder.var("y")])
                    })
                });
                let cn = builder.lam("a", bin_pos_type, |builder| {
                    builder.lam("y", bi, |builder| {
                        let bz = if mode == 0 { builder.two_zero() } else { builder.two_one() };
                        let bp = builder.lam("_b", bin_pos_type, |builder| {
                            if mode == 0 {
                                builder.two_zero()
                            } else {
                                builder.two_one()
                            }
                        });
                        let bn = builder.lam("b", bin_pos_type, |builder| match mode {
                            0 => builder.app2(pos_eq, builder.var("a"), builder.var("b")),
                            1 => builder.app2(pos_lt, builder.var("b"), builder.var("a")),
                            _ => builder.app2(pos_le, builder.var("b"), builder.var("a")),
                        });
                        builder.apps(rec, &[my, bz, bp, bn, builder.var("y")])
                    })
                });
                builder.lam("x", bi, |builder| builder.apps(rec, &[mx, cz, cp, cn, builder.var("x")]))
            },
        )
    };
    let bin_eq = emit_bin_rel(arena, declarations, 0)?;
    let bin_lt = emit_bin_rel(arena, declarations, 1)?;
    let bin_le = emit_bin_rel(arena, declarations, 2)?;

    Some(BinaryOps {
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
        bin_neg,
        bin_eq,
        bin_lt,
        bin_le,
    })
}
