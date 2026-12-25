// Emits the `BinInt`-backed `IeeeMeaning` carrier, `IeeeOrderVal` projection (collapsing
// `NegZero` into `OFinite BZero`), `Two`-valued IEEE-754 comparisons (`IeeeOps`), and
// symmetry, weakening, transitivity, and nonzero-finite identity laws (`IeeeOrderLaws`).

use super::*;

// @Copypasta: `two_disc` is duplicated across `compare.rs`, `ieee.rs`, and `binary.rs`.
fn two_disc(
    builder: &Builder<'_>,
    left_is_one: bool,
    goal: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let two = builder.two();
    let zero_bit = builder.two_zero();
    let one_bit = builder.two_one();
    let left = if left_is_one { one_bit } else { zero_bit };
    let right = if left_is_one { zero_bit } else { one_bit };
    let motive = builder.lam("_td_w", two, |builder| {
        let witness_term = builder.var("_td_w");
        let p_ty = builder.id(two, left, witness_term);
        builder.lam("_td_p", p_ty, |builder| {
            let witness_term = builder.var("_td_w");
            let goal2 = builder.shift(goal, 0, 2);
            let self_id = builder.id(two, left, left);
            let dm = builder.lam("_td_b", two, |builder| builder.type_n(0));
            let (zb, ob) = if left_is_one {
                (goal2, self_id)
            } else {
                (self_id, goal2)
            };
            builder.case_two(dm, zb, ob, witness_term)
        })
    });
    let base = builder.refl(two, left);
    builder.id_elim(motive, base, right, eq)
}

#[derive(Clone, Copy)]
struct OrdInd {
    ty: u32, // `IeeeOrderVal := ONaN | ONegInf | OPosInf | OFinite BinInt`.
    nan: u32,
    neg_inf: u32,
    pos_inf: u32,
    finite: u32,
    rec: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OrdBranch {
    NaN,
    NegInf,
    PosInf,
    Finite,
}

impl OrdBranch {
    fn term(self, builder: &Builder<'_>, ind: OrdInd, payload_var: &'static str) -> TermHandle {
        match self {
            Self::NaN => builder.c0(ind.nan),
            Self::NegInf => builder.c0(ind.neg_inf),
            Self::PosInf => builder.c0(ind.pos_inf),
            Self::Finite => builder.app1(ind.finite, builder.var(payload_var)),
        }
    }
}

fn ord_case(
    builder: &Builder<'_>,
    ind: OrdInd,
    int_decl: u32,
    var_name: &'static str,
    motive: TermHandle,
    scrutinee: TermHandle,
    mut branch: impl FnMut(&Builder<'_>, OrdBranch) -> TermHandle,
) -> TermHandle {
    let int_type = builder.c0(int_decl);
    let rec = builder.c_level(ind.rec, 0);
    let c_nan = branch(builder, OrdBranch::NaN);
    let c_ninf = branch(builder, OrdBranch::NegInf);
    let c_pinf = branch(builder, OrdBranch::PosInf);
    let c_fin = builder.lam(var_name, int_type, |builder| {
        branch(builder, OrdBranch::Finite)
    });
    builder.apps(rec, &[motive, c_nan, c_ninf, c_pinf, c_fin, scrutinee])
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Rel {
    Eq,
    Lt,
    Le,
}

impl Rel {
    fn decl(self, ord_eq: u32, ord_lt: u32, ord_le: u32) -> u32 {
        match self {
            Self::Eq => ord_eq,
            Self::Lt => ord_lt,
            Self::Le => ord_le,
        }
    }

    /// Evaluates a relation on two branch tags.
    /// Returns `Some(true)` if constantly `One`, `Some(false)` if constantly `Zero`,
    /// or `None` when both operands are `Finite` (delegated to `Int`).
    fn eval_tag(self, left_branch: OrdBranch, right_branch: OrdBranch) -> Option<bool> {
        use OrdBranch::*;
        match (left_branch, right_branch) {
            (NaN, _) | (_, NaN) => Some(false),
            (Finite, Finite) => None,
            (NegInf, NegInf) => Some(matches!(self, Self::Eq | Self::Le)),
            (PosInf, PosInf) => Some(matches!(self, Self::Eq | Self::Le)),
            (NegInf, Finite) | (NegInf, PosInf) | (Finite, PosInf) => {
                Some(matches!(self, Self::Lt | Self::Le))
            }
            _ => Some(false),
        }
    }
}

/// Emit checked IEEE-754 meaning carrier, order-key projection, and
/// `Two`-valued comparison operators over [`BinaryOps`] alone.
pub(super) fn emit_ieee_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    bin: BinaryOps,
) -> Option<IeeeOps> {
    let bin_int_term = arena.insert(Term::Constant {
        declaration: bin.bin_int,
        levels: Vec::new(),
    });

    // 1. Inductive IeeeMeaning := NaN | NegInf | PosInf | NegZero | Finite BinInt
    let meaning_shape = PlainData::new(vec![
        vec![],
        vec![],
        vec![],
        vec![],
        vec![PlainField::Payload(bin_int_term)],
    ])?;
    let ieee_meaning = push_inductive(arena, declarations, meaning_shape)?;
    let (ieee_nan, ieee_neg_inf, ieee_pos_inf, ieee_neg_zero, ieee_finite, ieee_meaning_rec) = (
        ieee_meaning + 1,
        ieee_meaning + 2,
        ieee_meaning + 3,
        ieee_meaning + 4,
        ieee_meaning + 5,
        ieee_meaning + 6,
    );

    // 2. Inductive IeeeOrderVal := ONaN | ONegInf | OPosInf | OFinite BinInt
    let ord_shape = PlainData::new(vec![
        vec![],
        vec![],
        vec![],
        vec![PlainField::Payload(bin_int_term)],
    ])?;
    let ord_val = push_inductive(arena, declarations, ord_shape)?;
    let ind = OrdInd {
        ty: ord_val,
        nan: ord_val + 1,
        neg_inf: ord_val + 2,
        pos_inf: ord_val + 3,
        finite: ord_val + 4,
        rec: ord_val + 5,
    };

    // 3. ieee_to_ord : IeeeMeaning -> IeeeOrderVal
    let ieee_to_ord = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(ieee_meaning), builder.c0(ind.ty)),
        |builder| {
            let meaning_type = builder.c0(ieee_meaning);
            let ov = builder.c0(ind.ty);
            let bi = builder.c0(bin.bin_int);
            let rec = builder.c_level(ieee_meaning_rec, 0);
            let motive = builder.lam("_", meaning_type, |_| ov);
            let c_nan = builder.c0(ind.nan);
            let c_ninf = builder.c0(ind.neg_inf);
            let c_pinf = builder.c0(ind.pos_inf);
            let c_nzero = builder.app1(ind.finite, builder.c0(bin.bin_zero));
            let c_fin = builder.lam("q", bi, |builder| {
                builder.app1(ind.finite, builder.var("q"))
            });
            builder.lam("x", meaning_type, |builder| {
                builder.apps(
                    rec,
                    &[
                        motive,
                        c_nan,
                        c_ninf,
                        c_pinf,
                        c_nzero,
                        c_fin,
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    // 4. ord_eq, ord_lt, ord_le : IeeeOrderVal -> IeeeOrderVal -> Two
    let emit_ord_rel =
        |arena: &mut TermArena, declarations: &mut Vec<Declaration>, rel: Rel, bin_rel: u32| {
            push_def(
                arena,
                declarations,
                |builder| {
                    let ov = builder.c0(ind.ty);
                    let tail = builder.arrow(ov, builder.two());
                    builder.arrow(ov, tail)
                },
                |builder| {
                    let ov = builder.c0(ind.ty);
                    let two = builder.two();
                    builder.lam("x", ov, |builder| {
                        let left_term = builder.var("x");
                        let mx = builder.lam("_", ov, |_| builder.arrow(ov, two));
                        ord_case(
                            builder,
                            ind,
                            bin.bin_int,
                            "a",
                            mx,
                            left_term,
                            |builder, bx| {
                                if bx == OrdBranch::NaN {
                                    return builder.lam("_y", ov, |builder| builder.two_zero());
                                }
                                builder.lam("y", ov, |builder| {
                                    let right_term = builder.var("y");
                                    let my = builder.lam("_", ov, |_| two);
                                    ord_case(
                                        builder,
                                        ind,
                                        bin.bin_int,
                                        "b",
                                        my,
                                        right_term,
                                        |builder, by| match rel.eval_tag(bx, by) {
                                            Some(true) => builder.two_one(),
                                            Some(false) => builder.two_zero(),
                                            None => builder.app2(
                                                bin_rel,
                                                builder.var("a"),
                                                builder.var("b"),
                                            ),
                                        },
                                    )
                                })
                            },
                        )
                    })
                },
            )
        };
    let ord_eq = emit_ord_rel(arena, declarations, Rel::Eq, bin.bin_eq)?;
    let ord_lt = emit_ord_rel(arena, declarations, Rel::Lt, bin.bin_lt)?;
    let ord_le = emit_ord_rel(arena, declarations, Rel::Le, bin.bin_le)?;

    // 5. ieee_eq, ieee_lt, ieee_le : IeeeMeaning -> IeeeMeaning -> Two
    let emit_ieee_rel =
        |arena: &mut TermArena, declarations: &mut Vec<Declaration>, ord_rel: u32| {
            push_def(
                arena,
                declarations,
                |builder| {
                    let meaning_type = builder.c0(ieee_meaning);
                    let tail = builder.arrow(meaning_type, builder.two());
                    builder.arrow(meaning_type, tail)
                },
                |builder| {
                    let meaning_type = builder.c0(ieee_meaning);
                    builder.lam("x", meaning_type, |builder| {
                        builder.lam("y", meaning_type, |builder| {
                            let ox = builder.app1(ieee_to_ord, builder.var("x"));
                            let oy = builder.app1(ieee_to_ord, builder.var("y"));
                            builder.app2(ord_rel, ox, oy)
                        })
                    })
                },
            )
        };
    let ieee_eq = emit_ieee_rel(arena, declarations, ord_eq)?;
    let ieee_lt = emit_ieee_rel(arena, declarations, ord_lt)?;
    let ieee_le = emit_ieee_rel(arena, declarations, ord_le)?;

    Some(IeeeOps {
        ieee_meaning,
        ieee_nan,
        ieee_neg_inf,
        ieee_pos_inf,
        ieee_neg_zero,
        ieee_finite,
        ieee_meaning_rec,
        ord_val,
        ieee_to_ord,
        ord_eq,
        ord_lt,
        ord_le,
        ieee_eq,
        ieee_lt,
        ieee_le,
    })
}

/// Emit checked IEEE-754 symmetry, transitivity, weakening, and finite-nonzero
/// identity theorems over [`IeeeOps`] and [`BinaryOrderLaws`].
pub(super) fn emit_ieee_order_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    bin: BinaryOps,
    bl: BinaryOrderLaws,
    ops: IeeeOps,
) -> Option<IeeeOrderLaws> {
    let IeeeOps {
        ieee_meaning,
        ieee_nan,
        ieee_neg_inf,
        ieee_pos_inf,
        ieee_neg_zero,
        ieee_finite,
        ieee_meaning_rec,
        ord_val,
        ieee_to_ord,
        ord_eq,
        ord_lt,
        ord_le,
        ieee_eq,
        ieee_lt,
        ieee_le,
    } = ops;
    let ind = OrdInd {
        ty: ord_val,
        nan: ord_val + 1,
        neg_inf: ord_val + 2,
        pos_inf: ord_val + 3,
        finite: ord_val + 4,
        rec: ord_val + 5,
    };

    // Helper: two_zero_ne_one : Π(A : Type 0). Id Two Zero One -> A
    // Shared across every absurd IEEE comparison branch instead of inlining
    // `two_disc` per case.
    let two_zero_ne_one = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            builder.pi("A", builder.type_n(0), |builder| {
                builder.arrow(
                    builder.id(two, builder.two_zero(), builder.two_one()),
                    builder.var("A"),
                )
            })
        },
        |builder| {
            let two = builder.two();
            builder.lam("A", builder.type_n(0), |builder| {
                builder.lam(
                    "h",
                    builder.id(two, builder.two_zero(), builder.two_one()),
                    |builder| two_disc(builder, false, builder.var("A"), builder.var("h")),
                )
            })
        },
    )?;
    // 7. ord_eq_sym_eq : Π(x y : IeeeOrderVal). Id Two (ord_eq x y) (ord_eq y x)
    let ord_eq_sym_eq = push_def(
        arena,
        declarations,
        |builder| {
            let ov = builder.c0(ind.ty);
            let two = builder.two();
            builder.pi("x", ov, |builder| {
                builder.pi("y", ov, |builder| {
                    let left_term = builder.var("x");
                    let right_term = builder.var("y");
                    builder.id(
                        two,
                        builder.app2(ord_eq, left_term, right_term),
                        builder.app2(ord_eq, right_term, left_term),
                    )
                })
            })
        },
        |builder| {
            let ov = builder.c0(ind.ty);
            let two = builder.two();
            builder.lam("x", ov, |builder| {
                let left_term = builder.var("x");
                let mx = builder.lam("x_", ov, |builder| {
                    builder.pi("y", ov, |builder| {
                        let x_ = builder.var("x_");
                        let right_term = builder.var("y");
                        builder.id(
                            two,
                            builder.app2(ord_eq, x_, right_term),
                            builder.app2(ord_eq, right_term, x_),
                        )
                    })
                });
                ord_case(
                    builder,
                    ind,
                    bin.bin_int,
                    "a",
                    mx,
                    left_term,
                    |builder, bx| {
                        builder.lam("y", ov, |builder| {
                            let right_term = builder.var("y");
                            let my = builder.lam("y_", ov, |builder| {
                                let y_ = builder.var("y_");
                                let x_val = bx.term(builder, ind, "a");
                                builder.id(
                                    two,
                                    builder.app2(ord_eq, x_val, y_),
                                    builder.app2(ord_eq, y_, x_val),
                                )
                            });
                            ord_case(
                                builder,
                                ind,
                                bin.bin_int,
                                "b",
                                my,
                                right_term,
                                |builder, by| match Rel::Eq.eval_tag(bx, by) {
                                    Some(true) => builder.refl(two, builder.two_one()),
                                    Some(false) => builder.refl(two, builder.two_zero()),
                                    None => builder.apps(
                                        builder.c0(bl.bin_eq_sym),
                                        &[builder.var("a"), builder.var("b")],
                                    ),
                                },
                            )
                        })
                    },
                )
            })
        },
    )?;

    // 8. ieee_eq_sym_eq : Π(x y : IeeeMeaning). Id Two (ieee_eq x y) (ieee_eq y x)
    let ieee_eq_sym_eq = push_def(
        arena,
        declarations,
        |builder| {
            let meaning_type = builder.c0(ieee_meaning);
            let two = builder.two();
            builder.pi("x", meaning_type, |builder| {
                builder.pi("y", meaning_type, |builder| {
                    let left_term = builder.var("x");
                    let right_term = builder.var("y");
                    builder.id(
                        two,
                        builder.app2(ieee_eq, left_term, right_term),
                        builder.app2(ieee_eq, right_term, left_term),
                    )
                })
            })
        },
        |builder| {
            let meaning_type = builder.c0(ieee_meaning);
            builder.lam("x", meaning_type, |builder| {
                builder.lam("y", meaning_type, |builder| {
                    let ox = builder.app1(ieee_to_ord, builder.var("x"));
                    let oy = builder.app1(ieee_to_ord, builder.var("y"));
                    builder.apps(builder.c0(ord_eq_sym_eq), &[ox, oy])
                })
            })
        },
    )?;

    // 9. ieee_eq_sym : Π(x y : IeeeMeaning). Id Two (ieee_eq x y) One -> Id Two (ieee_eq y x) One
    let ieee_eq_sym = push_def(
        arena,
        declarations,
        |builder| {
            let meaning_type = builder.c0(ieee_meaning);
            let two = builder.two();
            builder.pi("x", meaning_type, |builder| {
                builder.pi("y", meaning_type, |builder| {
                    let left_term = builder.var("x");
                    let right_term = builder.var("y");
                    builder.arrow(
                        builder.id(
                            two,
                            builder.app2(ieee_eq, left_term, right_term),
                            builder.two_one(),
                        ),
                        builder.id(
                            two,
                            builder.app2(ieee_eq, right_term, left_term),
                            builder.two_one(),
                        ),
                    )
                })
            })
        },
        |builder| {
            let meaning_type = builder.c0(ieee_meaning);
            let two = builder.two();
            builder.lam("x", meaning_type, |builder| {
                builder.lam("y", meaning_type, |builder| {
                    let xy = builder.app2(ieee_eq, builder.var("x"), builder.var("y"));
                    builder.lam("h", builder.id(two, xy, builder.two_one()), |builder| {
                        let left_term = builder.var("x");
                        let right_term = builder.var("y");
                        let xy = builder.app2(ieee_eq, left_term, right_term);
                        let yx = builder.app2(ieee_eq, right_term, left_term);
                        let eq = builder.sym(
                            two,
                            xy,
                            yx,
                            builder.apps(builder.c0(ieee_eq_sym_eq), &[left_term, right_term]),
                        );
                        builder.trans(two, yx, xy, builder.two_one(), eq, builder.var("h"))
                    })
                })
            })
        },
    )?;

    // Helper for unary weakening:
    // `Π(x y : IeeeMeaning). Id Two (from x y) One -> Id Two (to x y) One`
    let emit_unary_weakening = |arena: &mut TermArena,
                                declarations: &mut Vec<Declaration>,
                                from_rel: Rel,
                                to_rel: Rel,
                                bin_step: u32| {
        let from_d = from_rel.decl(ord_eq, ord_lt, ord_le);
        let to_d = to_rel.decl(ord_eq, ord_lt, ord_le);
        let ord_thm = push_def(
            arena,
            declarations,
            |builder| {
                let ov = builder.c0(ind.ty);
                let two = builder.two();
                builder.pi("x", ov, |builder| {
                    builder.pi("y", ov, |builder| {
                        let left_term = builder.var("x");
                        let right_term = builder.var("y");
                        builder.arrow(
                            builder.id(
                                two,
                                builder.app2(from_d, left_term, right_term),
                                builder.two_one(),
                            ),
                            builder.id(
                                two,
                                builder.app2(to_d, left_term, right_term),
                                builder.two_one(),
                            ),
                        )
                    })
                })
            },
            |builder| {
                let ov = builder.c0(ind.ty);
                let two = builder.two();
                builder.lam("x", ov, |builder| {
                    let left_term = builder.var("x");
                    let mx = builder.lam("x_", ov, |builder| {
                        builder.pi("y", ov, |builder| {
                            let x_ = builder.var("x_");
                            let right_term = builder.var("y");
                            builder.arrow(
                                builder.id(
                                    two,
                                    builder.app2(from_d, x_, right_term),
                                    builder.two_one(),
                                ),
                                builder.id(
                                    two,
                                    builder.app2(to_d, x_, right_term),
                                    builder.two_one(),
                                ),
                            )
                        })
                    });
                    ord_case(
                        builder,
                        ind,
                        bin.bin_int,
                        "a",
                        mx,
                        left_term,
                        |builder, bx| {
                            if bx == OrdBranch::NaN {
                                return builder.lam("_y", ov, |builder| {
                                    builder.lam(
                                        "h",
                                        builder.id(two, builder.two_zero(), builder.two_one()),
                                        |builder| {
                                            let goal = builder.id(
                                                two,
                                                builder.two_zero(),
                                                builder.two_one(),
                                            );
                                            builder.apps(
                                                builder.c0(two_zero_ne_one),
                                                &[goal, builder.var("h")],
                                            )
                                        },
                                    )
                                });
                            }
                            builder.lam("y", ov, |builder| {
                                let right_term = builder.var("y");
                                let my = builder.lam("y_", ov, |builder| {
                                    let y_ = builder.var("y_");
                                    let x_val = bx.term(builder, ind, "a");
                                    builder.arrow(
                                        builder.id(
                                            two,
                                            builder.app2(from_d, x_val, y_),
                                            builder.two_one(),
                                        ),
                                        builder.id(
                                            two,
                                            builder.app2(to_d, x_val, y_),
                                            builder.two_one(),
                                        ),
                                    )
                                });
                                ord_case(
                                    builder,
                                    ind,
                                    bin.bin_int,
                                    "b",
                                    my,
                                    right_term,
                                    |builder, by| match from_rel.eval_tag(bx, by) {
                                        Some(false) => {
                                            let goal = match to_rel.eval_tag(bx, by) {
                                                Some(true) => builder.id(
                                                    two,
                                                    builder.two_one(),
                                                    builder.two_one(),
                                                ),
                                                Some(false) => builder.id(
                                                    two,
                                                    builder.two_zero(),
                                                    builder.two_one(),
                                                ),
                                                None => unreachable!(),
                                            };
                                            builder.lam(
                                                "h",
                                                builder.id(
                                                    two,
                                                    builder.two_zero(),
                                                    builder.two_one(),
                                                ),
                                                |builder| {
                                                    builder.apps(
                                                        builder.c0(two_zero_ne_one),
                                                        &[
                                                            builder.shift(goal, 0, 1),
                                                            builder.var("h"),
                                                        ],
                                                    )
                                                },
                                            )
                                        }
                                        Some(true) => builder.lam(
                                            "_h",
                                            builder.id(two, builder.two_one(), builder.two_one()),
                                            |builder| builder.refl(two, builder.two_one()),
                                        ),
                                        None => {
                                            let from_bin = match from_rel {
                                                Rel::Eq => bin.bin_eq,
                                                Rel::Lt => bin.bin_lt,
                                                Rel::Le => bin.bin_le,
                                            };
                                            let p_ty = builder.id(
                                                two,
                                                builder.app2(
                                                    from_bin,
                                                    builder.var("a"),
                                                    builder.var("b"),
                                                ),
                                                builder.two_one(),
                                            );
                                            builder.lam("h", p_ty, |builder| {
                                                builder.apps(
                                                    builder.c0(bin_step),
                                                    &[
                                                        builder.var("a"),
                                                        builder.var("b"),
                                                        builder.var("h"),
                                                    ],
                                                )
                                            })
                                        }
                                    },
                                )
                            })
                        },
                    )
                })
            },
        )?;
        let from_im = from_rel.decl(ieee_eq, ieee_lt, ieee_le);
        let to_im = to_rel.decl(ieee_eq, ieee_lt, ieee_le);
        push_def(
            arena,
            declarations,
            |builder| {
                let meaning_type = builder.c0(ieee_meaning);
                let two = builder.two();
                builder.pi("x", meaning_type, |builder| {
                    builder.pi("y", meaning_type, |builder| {
                        let left_term = builder.var("x");
                        let right_term = builder.var("y");
                        builder.arrow(
                            builder.id(
                                two,
                                builder.app2(from_im, left_term, right_term),
                                builder.two_one(),
                            ),
                            builder.id(
                                two,
                                builder.app2(to_im, left_term, right_term),
                                builder.two_one(),
                            ),
                        )
                    })
                })
            },
            |builder| {
                let meaning_type = builder.c0(ieee_meaning);
                builder.lam("x", meaning_type, |builder| {
                    builder.lam("y", meaning_type, |builder| {
                        let ox = builder.app1(ieee_to_ord, builder.var("x"));
                        let oy = builder.app1(ieee_to_ord, builder.var("y"));
                        builder.apps(builder.c0(ord_thm), &[ox, oy])
                    })
                })
            },
        )
    };

    // 10. ieee_eq_to_le
    let ieee_eq_to_le =
        emit_unary_weakening(arena, declarations, Rel::Eq, Rel::Le, bl.bin_eq_to_le)?;

    // 11. ieee_lt_to_le
    let ieee_lt_to_le =
        emit_unary_weakening(arena, declarations, Rel::Lt, Rel::Le, bl.bin_lt_to_le)?;

    // Helper for binary transitivity:
    // `Π(x y z : IeeeMeaning). Id Two (r1 x y) One -> Id Two (r2 y z) One -> Id Two (r3 x z) One`
    let emit_trans = |arena: &mut TermArena,
                      declarations: &mut Vec<Declaration>,
                      r1: Rel,
                      r2: Rel,
                      r3: Rel,
                      bin_trans: u32| {
        let d1 = r1.decl(ord_eq, ord_lt, ord_le);
        let d2 = r2.decl(ord_eq, ord_lt, ord_le);
        let d3 = r3.decl(ord_eq, ord_lt, ord_le);
        let bin_d = |relation: Rel| match relation {
            Rel::Eq => bin.bin_eq,
            Rel::Lt => bin.bin_lt,
            Rel::Le => bin.bin_le,
        };
        let ord_thm = push_def(
            arena,
            declarations,
            |builder| {
                let ov = builder.c0(ind.ty);
                let two = builder.two();
                builder.pi("x", ov, |builder| {
                    builder.pi("y", ov, |builder| {
                        builder.pi("z", ov, |builder| {
                            let first_term = builder.var("x");
                            let second_term = builder.var("y");
                            let third_term = builder.var("z");
                            let p1 = builder.id(
                                two,
                                builder.app2(d1, first_term, second_term),
                                builder.two_one(),
                            );
                            let p2 = builder.id(
                                two,
                                builder.app2(d2, second_term, third_term),
                                builder.two_one(),
                            );
                            let p3 = builder.id(
                                two,
                                builder.app2(d3, first_term, third_term),
                                builder.two_one(),
                            );
                            builder.arrow(p1, builder.arrow(p2, p3))
                        })
                    })
                })
            },
            |builder| {
                let ov = builder.c0(ind.ty);
                let two = builder.two();
                builder.lam("x", ov, |builder| {
                    let first_term = builder.var("x");
                    let mx = builder.lam("x_", ov, |builder| {
                        builder.pi("y", ov, |builder| {
                            builder.pi("z", ov, |builder| {
                                let x_ = builder.var("x_");
                                let second_term = builder.var("y");
                                let third_term = builder.var("z");
                                let p1 = builder.id(two, builder.app2(d1, x_, second_term), builder.two_one());
                                let p2 = builder.id(two, builder.app2(d2, second_term, third_term), builder.two_one());
                                let p3 = builder.id(two, builder.app2(d3, x_, third_term), builder.two_one());
                                builder.arrow(p1, builder.arrow(p2, p3))
                            })
                        })
                    });
                    ord_case(builder, ind, bin.bin_int, "a", mx, first_term, |builder, bx| {
                        if bx == OrdBranch::NaN {
                            return builder.lam("y", ov, |builder| {
                                builder.lam("z", ov, |builder| {
                                    builder.lam("h1", builder.id(two, builder.two_zero(), builder.two_one()), |builder| {
                                        let p2 = builder.id(
                                            two,
                                            builder.app2(d2, builder.var("y"), builder.var("z")),
                                            builder.two_one(),
                                        );
                                        builder.lam("_h2", p2, |builder| {
                                            let p3 = builder.id(two, builder.two_zero(), builder.two_one());
                                            builder.apps(builder.c0(two_zero_ne_one), &[p3, builder.var("h1")])
                                        })
                                    })
                                })
                            });
                        }
                        builder.lam("y", ov, |builder| {
                            let second_term = builder.var("y");
                            let my = builder.lam("y_", ov, |builder| {
                                builder.pi("z", ov, |builder| {
                                    let x_v = bx.term(builder, ind, "a");
                                    let y_ = builder.var("y_");
                                    let third_term = builder.var("z");
                                    let p1 = builder.id(two, builder.app2(d1, x_v, y_), builder.two_one());
                                    let p2 = builder.id(two, builder.app2(d2, y_, third_term), builder.two_one());
                                    let p3 = builder.id(two, builder.app2(d3, x_v, third_term), builder.two_one());
                                    builder.arrow(p1, builder.arrow(p2, p3))
                                })
                            });
                            ord_case(builder, ind, bin.bin_int, "b", my, second_term, |builder, by| {
                                if r1.eval_tag(bx, by) == Some(false) {
                                    return builder.lam("z", ov, |builder| {
                                        builder.lam("h1", builder.id(two, builder.two_zero(), builder.two_one()), |builder| {
                                            let y_v = by.term(builder, ind, "b");
                                            let p2 =
                                                builder.id(two, builder.app2(d2, y_v, builder.var("z")), builder.two_one());
                                            builder.lam("_h2", p2, |builder| {
                                                let x_v = bx.term(builder, ind, "a");
                                                let p3 = builder.id(
                                                    two,
                                                    builder.app2(d3, x_v, builder.var("z")),
                                                    builder.two_one(),
                                                );
                                                builder.apps(builder.c0(two_zero_ne_one), &[p3, builder.var("h1")])
                                            })
                                        })
                                    });
                                }
                                builder.lam("z", ov, |builder| {
                                    let third_term = builder.var("z");
                                    let mz = builder.lam("z_", ov, |builder| {
                                        let x_v = bx.term(builder, ind, "a");
                                        let y_v = by.term(builder, ind, "b");
                                        let z_ = builder.var("z_");
                                        let p1 = builder.id(two, builder.app2(d1, x_v, y_v), builder.two_one());
                                        let p2 = builder.id(two, builder.app2(d2, y_v, z_), builder.two_one());
                                        let p3 = builder.id(two, builder.app2(d3, x_v, z_), builder.two_one());
                                        builder.arrow(p1, builder.arrow(p2, p3))
                                    });
                                    ord_case(builder, ind, bin.bin_int, "c", mz, third_term, |builder, bz| {
                                        let rel_ty = |builder: &Builder<'_>,
                                                      relation: Rel,
                                                      b_l: OrdBranch,
                                                      v_l: &'static str,
                                                      b_r: OrdBranch,
                                                      v_r: &'static str| {
                                            let lhs = match relation.eval_tag(b_l, b_r) {
                                                Some(true) => builder.two_one(),
                                                Some(false) => builder.two_zero(),
                                                None => {
                                                    builder.app2(bin_d(relation), builder.var(v_l), builder.var(v_r))
                                                }
                                            };
                                            builder.id(two, lhs, builder.two_one())
                                        };
                                        let p1 = rel_ty(builder, r1, bx, "a", by, "b");
                                        builder.lam("h1", p1, |builder| {
                                            let p2 = rel_ty(builder, r2, by, "b", bz, "c");
                                            builder.lam("h2", p2, |builder| {
                                                let p3 = rel_ty(builder, r3, bx, "a", bz, "c");
                                                let h1 = builder.var("h1");
                                                let h2 = builder.var("h2");
                                                if r2.eval_tag(by, bz) == Some(false) {
                                                    builder.apps(builder.c0(two_zero_ne_one), &[p3, h2])
                                                } else if r3.eval_tag(bx, bz) == Some(true) {
                                                    builder.refl(two, builder.two_one())
                                                } else {
                                                    builder.apps(
                                                        builder.c0(bin_trans),
                                                        &[
                                                            builder.var("a"),
                                                            builder.var("b"),
                                                            builder.var("c"),
                                                            h1,
                                                            h2,
                                                        ],
                                                    )
                                                }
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
        let m1 = r1.decl(ieee_eq, ieee_lt, ieee_le);
        let m2 = r2.decl(ieee_eq, ieee_lt, ieee_le);
        let m3 = r3.decl(ieee_eq, ieee_lt, ieee_le);
        push_def(
            arena,
            declarations,
            |builder| {
                let meaning_type = builder.c0(ieee_meaning);
                let two = builder.two();
                builder.pi("x", meaning_type, |builder| {
                    builder.pi("y", meaning_type, |builder| {
                        builder.pi("z", meaning_type, |builder| {
                            let first_term = builder.var("x");
                            let second_term = builder.var("y");
                            let third_term = builder.var("z");
                            let p1 = builder.id(
                                two,
                                builder.app2(m1, first_term, second_term),
                                builder.two_one(),
                            );
                            let p2 = builder.id(
                                two,
                                builder.app2(m2, second_term, third_term),
                                builder.two_one(),
                            );
                            let p3 = builder.id(
                                two,
                                builder.app2(m3, first_term, third_term),
                                builder.two_one(),
                            );
                            builder.arrow(p1, builder.arrow(p2, p3))
                        })
                    })
                })
            },
            |builder| {
                let meaning_type = builder.c0(ieee_meaning);
                builder.lam("x", meaning_type, |builder| {
                    builder.lam("y", meaning_type, |builder| {
                        builder.lam("z", meaning_type, |builder| {
                            let ox = builder.app1(ieee_to_ord, builder.var("x"));
                            let oy = builder.app1(ieee_to_ord, builder.var("y"));
                            let oz = builder.app1(ieee_to_ord, builder.var("z"));
                            builder.apps(builder.c0(ord_thm), &[ox, oy, oz])
                        })
                    })
                })
            },
        )
    };

    // 12..16. ieee_*_trans
    let ieee_eq_trans = emit_trans(
        arena,
        declarations,
        Rel::Eq,
        Rel::Eq,
        Rel::Eq,
        bl.bin_eq_trans,
    )?;
    let ieee_le_trans = emit_trans(
        arena,
        declarations,
        Rel::Le,
        Rel::Le,
        Rel::Le,
        bl.bin_le_trans,
    )?;
    let ieee_lt_trans = emit_trans(
        arena,
        declarations,
        Rel::Lt,
        Rel::Lt,
        Rel::Lt,
        bl.bin_lt_trans,
    )?;
    let ieee_lt_le_trans = emit_trans(
        arena,
        declarations,
        Rel::Lt,
        Rel::Le,
        Rel::Lt,
        bl.bin_lt_le_trans,
    )?;
    let ieee_le_lt_trans = emit_trans(
        arena,
        declarations,
        Rel::Le,
        Rel::Lt,
        Rel::Lt,
        bl.bin_le_lt_trans,
    )?;

    // 17. ieee_eq_nonzero_finite_to_id :
    //     Π(x : IeeeMeaning) (q : BinInt). (Id BinInt q BZero -> Empty) ->
    //       Id Two (ieee_eq x (IeeeFinite q)) One -> Id IeeeMeaning x (IeeeFinite q)
    let ieee_eq_nonzero_finite_to_id = push_def(
        arena,
        declarations,
        |builder| {
            let meaning_type = builder.c0(ieee_meaning);
            let bi = builder.c0(bin.bin_int);
            let two = builder.two();
            builder.pi("x", meaning_type, |builder| {
                builder.pi("q", bi, |builder| {
                    let first_term = builder.var("x");
                    let quotient_term = builder.var("q");
                    let fq = builder.app1(ieee_finite, quotient_term);
                    let nz = builder.arrow(
                        builder.id(bi, quotient_term, builder.c0(bin.bin_zero)),
                        builder.empty(),
                    );
                    let eq = builder.id(
                        two,
                        builder.app2(ieee_eq, first_term, fq),
                        builder.two_one(),
                    );
                    builder.arrow(
                        nz,
                        builder.arrow(eq, builder.id(meaning_type, first_term, fq)),
                    )
                })
            })
        },
        |builder| {
            let meaning_type = builder.c0(ieee_meaning);
            let bi = builder.c0(bin.bin_int);
            let two = builder.two();
            let rec = builder.c_level(ieee_meaning_rec, 0);
            builder.lam("x", meaning_type, |builder| {
                let first_term = builder.var("x");
                let motive = builder.lam("x_", meaning_type, |builder| {
                    builder.pi("q", bi, |builder| {
                        let x_ = builder.var("x_");
                        let quotient_term = builder.var("q");
                        let fq = builder.app1(ieee_finite, quotient_term);
                        let nz = builder.arrow(
                            builder.id(bi, quotient_term, builder.c0(bin.bin_zero)),
                            builder.empty(),
                        );
                        let eq = builder.id(two, builder.app2(ieee_eq, x_, fq), builder.two_one());
                        builder.arrow(nz, builder.arrow(eq, builder.id(meaning_type, x_, fq)))
                    })
                });
                let absurd_branch = |builder: &Builder<'_>, ctor: u32| {
                    builder.lam("q", bi, |builder| {
                        let quotient_term = builder.var("q");
                        let nz = builder.arrow(
                            builder.id(bi, quotient_term, builder.c0(bin.bin_zero)),
                            builder.empty(),
                        );
                        builder.lam("_nz", nz, |builder| {
                            builder.lam(
                                "h",
                                builder.id(two, builder.two_zero(), builder.two_one()),
                                |builder| {
                                    let quotient_term = builder.var("q");
                                    let goal = builder.id(
                                        meaning_type,
                                        builder.c0(ctor),
                                        builder.app1(ieee_finite, quotient_term),
                                    );
                                    builder.apps(
                                        builder.c0(two_zero_ne_one),
                                        &[goal, builder.var("h")],
                                    )
                                },
                            )
                        })
                    })
                };
                let c_nan = absurd_branch(builder, ieee_nan);
                let c_ninf = absurd_branch(builder, ieee_neg_inf);
                let c_pinf = absurd_branch(builder, ieee_pos_inf);
                let c_nzero = builder.lam("q", bi, |builder| {
                    let quotient_term = builder.var("q");
                    let nz = builder.arrow(
                        builder.id(bi, quotient_term, builder.c0(bin.bin_zero)),
                        builder.empty(),
                    );
                    builder.lam("nz", nz, |builder| {
                        let quotient_term = builder.var("q");
                        let eq = builder.id(
                            two,
                            builder.app2(bin.bin_eq, builder.c0(bin.bin_zero), quotient_term),
                            builder.two_one(),
                        );
                        builder.lam("h", eq, |builder| {
                            let quotient_term = builder.var("q");
                            let zero_term = builder.c0(bin.bin_zero);
                            let z_eq_q = builder.apps(
                                builder.c0(bl.bin_eq_true_to_id),
                                &[zero_term, quotient_term, builder.var("h")],
                            );
                            let q_eq_z = builder.sym(bi, zero_term, quotient_term, z_eq_q);
                            let bot = builder.apps(builder.var("nz"), &[q_eq_z]);
                            let goal = builder.id(
                                meaning_type,
                                builder.c0(ieee_neg_zero),
                                builder.app1(ieee_finite, quotient_term),
                            );
                            builder.empty_elim(goal, bot)
                        })
                    })
                });
                let c_fin = builder.lam("a", bi, |builder| {
                    builder.lam("q", bi, |builder| {
                        let quotient_term = builder.var("q");
                        let nz = builder.arrow(
                            builder.id(bi, quotient_term, builder.c0(bin.bin_zero)),
                            builder.empty(),
                        );
                        builder.lam("_nz", nz, |builder| {
                            let arg_term = builder.var("a");
                            let quotient_term = builder.var("q");
                            let eq = builder.id(
                                two,
                                builder.app2(bin.bin_eq, arg_term, quotient_term),
                                builder.two_one(),
                            );
                            builder.lam("h", eq, |builder| {
                                let arg_term = builder.var("a");
                                let quotient_term = builder.var("q");
                                let a_eq_q = builder.apps(
                                    builder.c0(bl.bin_eq_true_to_id),
                                    &[arg_term, quotient_term, builder.var("h")],
                                );
                                let cm = builder.lam("w", bi, |builder| {
                                    let arg_term = builder.var("a");
                                    let witness_term = builder.var("w");
                                    builder.lam(
                                        "_p",
                                        builder.id(bi, arg_term, witness_term),
                                        |builder| {
                                            let arg_term = builder.var("a");
                                            let witness_term = builder.var("w");
                                            builder.id(
                                                meaning_type,
                                                builder.app1(ieee_finite, arg_term),
                                                builder.app1(ieee_finite, witness_term),
                                            )
                                        },
                                    )
                                });
                                let base =
                                    builder.refl(meaning_type, builder.app1(ieee_finite, arg_term));
                                builder.id_elim(cm, base, quotient_term, a_eq_q)
                            })
                        })
                    })
                });
                builder.apps(
                    rec,
                    &[motive, c_nan, c_ninf, c_pinf, c_nzero, c_fin, first_term],
                )
            })
        },
    )?;

    Some(IeeeOrderLaws {
        ieee_meaning,
        ieee_nan,
        ieee_neg_inf,
        ieee_pos_inf,
        ieee_neg_zero,
        ieee_finite,
        ieee_meaning_rec,
        ieee_eq,
        ieee_lt,
        ieee_le,
        ieee_eq_sym_eq,
        ieee_eq_sym,
        ieee_eq_trans,
        ieee_eq_to_le,
        ieee_lt_to_le,
        ieee_le_trans,
        ieee_lt_trans,
        ieee_lt_le_trans,
        ieee_le_lt_trans,
        ieee_eq_nonzero_finite_to_id,
    })
}
