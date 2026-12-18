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
        |b| b.arrow(b.c0(cmp3), b.c0(cmp3)),
        |b| {
            let c = b.c0(cmp3);
            let rec = b.c_level(cmp3_rec, 0);
            b.lam("x", c, |b| {
                let m = b.lam("_", c, |_| c);
                b.apps(
                    rec,
                    &[m, b.c0(cmp_gt), b.c0(cmp_eq), b.c0(cmp_lt), b.var("x")],
                )
            })
        },
    )?;

    // 5. cmp3_is_lt : Cmp3 -> Two
    let cmp3_is_lt = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(cmp3), b.two()),
        |b| {
            let c = b.c0(cmp3);
            let rec = b.c_level(cmp3_rec, 0);
            b.lam("x", c, |b| {
                let m = b.lam("_", c, |b| b.two());
                b.apps(
                    rec,
                    &[m, b.two_one(), b.two_zero(), b.two_zero(), b.var("x")],
                )
            })
        },
    )?;

    // 6. cmp3_is_eq : Cmp3 -> Two
    let cmp3_is_eq = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(cmp3), b.two()),
        |b| {
            let c = b.c0(cmp3);
            let rec = b.c_level(cmp3_rec, 0);
            b.lam("x", c, |b| {
                let m = b.lam("_", c, |b| b.two());
                b.apps(
                    rec,
                    &[m, b.two_zero(), b.two_one(), b.two_zero(), b.var("x")],
                )
            })
        },
    )?;

    // 7. pos_cmp_acc : BinPos -> BinPos -> Cmp3 -> Cmp3
    //    Single-pass structural comparison (LSB to MSB with tie-breaker accumulator).
    let pos_cmp_acc = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            b.arrow(p, b.arrow(p, b.arrow(c, c)))
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let rec = b.c_level(pos_rec, 0);
            let res_ty = b.arrow(p, b.arrow(c, c));
            let motive = b.lam("_", p, |_| res_ty);
            // a = POne
            let c_one = b.lam("y", p, |b| {
                let my = b.lam("_", p, |_| b.arrow(c, c));
                let y1 = b.lam("acc", c, |b| b.var("acc"));
                let y0 = b.lam("_b", p, |b| {
                    b.lam("_ih", b.arrow(c, c), |b| b.lam("_acc", c, |b| b.c0(cmp_lt)))
                });
                let yx1 = b.lam("_b", p, |b| {
                    b.lam("_ih", b.arrow(c, c), |b| b.lam("_acc", c, |b| b.c0(cmp_lt)))
                });
                b.apps(rec, &[my, y1, y0, yx1, b.var("y")])
            });
            // a = PX0 a'
            let c_x0 = b.lam("_a", p, |b| {
                b.lam("ih", res_ty, |b| {
                    b.lam("y", p, |b| {
                        let my = b.lam("_", p, |_| b.arrow(c, c));
                        let y1 = b.lam("_acc", c, |b| b.c0(cmp_gt));
                        let y0 = b.lam("b'", p, |b| {
                            b.lam("_ihy", b.arrow(c, c), |b| {
                                b.lam("acc", c, |b| {
                                    b.apps(b.var("ih"), &[b.var("b'"), b.var("acc")])
                                })
                            })
                        });
                        let yx1 = b.lam("b'", p, |b| {
                            b.lam("_ihy", b.arrow(c, c), |b| {
                                b.lam("_acc", c, |b| {
                                    b.apps(b.var("ih"), &[b.var("b'"), b.c0(cmp_lt)])
                                })
                            })
                        });
                        b.apps(rec, &[my, y1, y0, yx1, b.var("y")])
                    })
                })
            });
            // a = PX1 a'
            let c_x1 = b.lam("_a", p, |b| {
                b.lam("ih", res_ty, |b| {
                    b.lam("y", p, |b| {
                        let my = b.lam("_", p, |_| b.arrow(c, c));
                        let y1 = b.lam("_acc", c, |b| b.c0(cmp_gt));
                        let y0 = b.lam("b'", p, |b| {
                            b.lam("_ihy", b.arrow(c, c), |b| {
                                b.lam("_acc", c, |b| {
                                    b.apps(b.var("ih"), &[b.var("b'"), b.c0(cmp_gt)])
                                })
                            })
                        });
                        let yx1 = b.lam("b'", p, |b| {
                            b.lam("_ihy", b.arrow(c, c), |b| {
                                b.lam("acc", c, |b| {
                                    b.apps(b.var("ih"), &[b.var("b'"), b.var("acc")])
                                })
                            })
                        });
                        b.apps(rec, &[my, y1, y0, yx1, b.var("y")])
                    })
                })
            });
            b.lam("x", p, |b| {
                b.apps(rec, &[motive, c_one, c_x0, c_x1, b.var("x")])
            })
        },
    )?;

    // 8. pos_eq, pos_lt, pos_le : BinPos -> BinPos -> Two
    let pos_eq = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.two())),
        |b| {
            let p = b.c0(bin_pos);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let r = b.apps(b.c0(pos_cmp_acc), &[b.var("x"), b.var("y"), b.c0(cmp_eq)]);
                    b.app1(cmp3_is_eq, r)
                })
            })
        },
    )?;
    let pos_lt = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.two())),
        |b| {
            let p = b.c0(bin_pos);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let r = b.apps(b.c0(pos_cmp_acc), &[b.var("x"), b.var("y"), b.c0(cmp_eq)]);
                    b.app1(cmp3_is_lt, r)
                })
            })
        },
    )?;
    let pos_le = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.two())),
        |b| {
            let p = b.c0(bin_pos);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let r = b.apps(b.c0(pos_cmp_acc), &[b.var("x"), b.var("y"), b.c0(cmp_lt)]);
                    b.app1(cmp3_is_lt, r)
                })
            })
        },
    )?;

    // 9. bin_neg : BinInt -> BinInt
    let bin_neg = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(bin_int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| bi);
                let cz = b.c0(bin_zero);
                let cp = b.lam("a", p, |b| b.app1(bin_neg_ctor, b.var("a")));
                let cn = b.lam("a", p, |b| b.app1(bin_pos_ctor, b.var("a")));
                b.apps(rec, &[m, cz, cp, cn, b.var("x")])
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
            |b| b.arrow(b.c0(bin_int), b.arrow(b.c0(bin_int), b.two())),
            |b| {
                let bi = b.c0(bin_int);
                let p = b.c0(bin_pos);
                let two = b.two();
                let rec = b.c_level(bin_int_rec, 0);
                let mx = b.lam("_", bi, |_| b.arrow(bi, two));
                let my = b.lam("_", bi, |_| two);
                let cz = b.lam("y", bi, |b| {
                    let bz = if mode == 1 { b.two_zero() } else { b.two_one() };
                    let bp = b.lam("_b", p, |b| {
                        if mode == 0 {
                            b.two_zero()
                        } else {
                            b.two_one()
                        }
                    });
                    let bn = b.lam("_b", p, |b| b.two_zero());
                    b.apps(rec, &[my, bz, bp, bn, b.var("y")])
                });
                let cp = b.lam("a", p, |b| {
                    b.lam("y", bi, |b| {
                        let bz = b.two_zero();
                        let bp = b.lam("b", p, |b| {
                            let rel = match mode {
                                0 => pos_eq,
                                1 => pos_lt,
                                _ => pos_le,
                            };
                            b.app2(rel, b.var("a"), b.var("b"))
                        });
                        let bn = b.lam("_b", p, |b| b.two_zero());
                        b.apps(rec, &[my, bz, bp, bn, b.var("y")])
                    })
                });
                let cn = b.lam("a", p, |b| {
                    b.lam("y", bi, |b| {
                        let bz = if mode == 0 { b.two_zero() } else { b.two_one() };
                        let bp = b.lam("_b", p, |b| {
                            if mode == 0 {
                                b.two_zero()
                            } else {
                                b.two_one()
                            }
                        });
                        let bn = b.lam("b", p, |b| match mode {
                            0 => b.app2(pos_eq, b.var("a"), b.var("b")),
                            1 => b.app2(pos_lt, b.var("b"), b.var("a")),
                            _ => b.app2(pos_le, b.var("b"), b.var("a")),
                        });
                        b.apps(rec, &[my, bz, bp, bn, b.var("y")])
                    })
                });
                b.lam("x", bi, |b| b.apps(rec, &[mx, cz, cp, cn, b.var("x")]))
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
