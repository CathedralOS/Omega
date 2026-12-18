// Emits the `BinInt`-backed `IeeeMeaning` carrier, `IeeeOrderVal` projection (collapsing
// `NegZero` into `OFinite BZero`), `Two`-valued IEEE-754 comparisons (`IeeeOps`), and
// symmetry, weakening, transitivity, and nonzero-finite identity laws (`IeeeOrderLaws`).

use super::*;

// @Copypasta: `two_disc` is duplicated across `compare.rs`, `ieee.rs`, and `binary.rs`.
fn two_disc(b: &Builder<'_>, left_is_one: bool, goal: TermHandle, eq: TermHandle) -> TermHandle {
    let two = b.two();
    let z = b.two_zero();
    let o = b.two_one();
    let left = if left_is_one { o } else { z };
    let right = if left_is_one { z } else { o };
    let motive = b.lam("_td_w", two, |b| {
        let w = b.var("_td_w");
        let p_ty = b.id(two, left, w);
        b.lam("_td_p", p_ty, |b| {
            let w = b.var("_td_w");
            let goal2 = b.shift(goal, 0, 2);
            let self_id = b.id(two, left, left);
            let dm = b.lam("_td_b", two, |b| b.type_n(0));
            let (zb, ob) = if left_is_one {
                (goal2, self_id)
            } else {
                (self_id, goal2)
            };
            b.case_two(dm, zb, ob, w)
        })
    });
    let base = b.refl(two, left);
    b.id_elim(motive, base, right, eq)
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
    fn term(self, b: &Builder<'_>, ind: OrdInd, payload_var: &'static str) -> TermHandle {
        match self {
            Self::NaN => b.c0(ind.nan),
            Self::NegInf => b.c0(ind.neg_inf),
            Self::PosInf => b.c0(ind.pos_inf),
            Self::Finite => b.app1(ind.finite, b.var(payload_var)),
        }
    }
}

fn ord_case(
    b: &Builder<'_>,
    ind: OrdInd,
    int_decl: u32,
    var_name: &'static str,
    motive: TermHandle,
    scrutinee: TermHandle,
    mut branch: impl FnMut(&Builder<'_>, OrdBranch) -> TermHandle,
) -> TermHandle {
    let i = b.c0(int_decl);
    let rec = b.c_level(ind.rec, 0);
    let c_nan = branch(b, OrdBranch::NaN);
    let c_ninf = branch(b, OrdBranch::NegInf);
    let c_pinf = branch(b, OrdBranch::PosInf);
    let c_fin = b.lam(var_name, i, |b| branch(b, OrdBranch::Finite));
    b.apps(rec, &[motive, c_nan, c_ninf, c_pinf, c_fin, scrutinee])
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
    fn eval_tag(self, a: OrdBranch, b: OrdBranch) -> Option<bool> {
        use OrdBranch::*;
        match (a, b) {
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
        |b| b.arrow(b.c0(ieee_meaning), b.c0(ind.ty)),
        |b| {
            let m = b.c0(ieee_meaning);
            let ov = b.c0(ind.ty);
            let bi = b.c0(bin.bin_int);
            let rec = b.c_level(ieee_meaning_rec, 0);
            let motive = b.lam("_", m, |_| ov);
            let c_nan = b.c0(ind.nan);
            let c_ninf = b.c0(ind.neg_inf);
            let c_pinf = b.c0(ind.pos_inf);
            let c_nzero = b.app1(ind.finite, b.c0(bin.bin_zero));
            let c_fin = b.lam("q", bi, |b| b.app1(ind.finite, b.var("q")));
            b.lam("x", m, |b| {
                b.apps(
                    rec,
                    &[motive, c_nan, c_ninf, c_pinf, c_nzero, c_fin, b.var("x")],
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
                |b| {
                    let ov = b.c0(ind.ty);
                    let tail = b.arrow(ov, b.two());
                    b.arrow(ov, tail)
                },
                |b| {
                    let ov = b.c0(ind.ty);
                    let two = b.two();
                    b.lam("x", ov, |b| {
                        let x = b.var("x");
                        let mx = b.lam("_", ov, |_| b.arrow(ov, two));
                        ord_case(b, ind, bin.bin_int, "a", mx, x, |b, bx| {
                            if bx == OrdBranch::NaN {
                                return b.lam("_y", ov, |b| b.two_zero());
                            }
                            b.lam("y", ov, |b| {
                                let y = b.var("y");
                                let my = b.lam("_", ov, |_| two);
                                ord_case(b, ind, bin.bin_int, "b", my, y, |b, by| {
                                    match rel.eval_tag(bx, by) {
                                        Some(true) => b.two_one(),
                                        Some(false) => b.two_zero(),
                                        None => b.app2(bin_rel, b.var("a"), b.var("b")),
                                    }
                                })
                            })
                        })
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
                |b| {
                    let m = b.c0(ieee_meaning);
                    let tail = b.arrow(m, b.two());
                    b.arrow(m, tail)
                },
                |b| {
                    let m = b.c0(ieee_meaning);
                    b.lam("x", m, |b| {
                        b.lam("y", m, |b| {
                            let ox = b.app1(ieee_to_ord, b.var("x"));
                            let oy = b.app1(ieee_to_ord, b.var("y"));
                            b.app2(ord_rel, ox, oy)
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
        |b| {
            let two = b.two();
            b.pi("A", b.type_n(0), |b| {
                b.arrow(b.id(two, b.two_zero(), b.two_one()), b.var("A"))
            })
        },
        |b| {
            let two = b.two();
            b.lam("A", b.type_n(0), |b| {
                b.lam("h", b.id(two, b.two_zero(), b.two_one()), |b| {
                    two_disc(b, false, b.var("A"), b.var("h"))
                })
            })
        },
    )?;
    // 7. ord_eq_sym_eq : Π(x y : IeeeOrderVal). Id Two (ord_eq x y) (ord_eq y x)
    let ord_eq_sym_eq = push_def(
        arena,
        declarations,
        |b| {
            let ov = b.c0(ind.ty);
            let two = b.two();
            b.pi("x", ov, |b| {
                b.pi("y", ov, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.id(two, b.app2(ord_eq, x, y), b.app2(ord_eq, y, x))
                })
            })
        },
        |b| {
            let ov = b.c0(ind.ty);
            let two = b.two();
            b.lam("x", ov, |b| {
                let x = b.var("x");
                let mx = b.lam("x_", ov, |b| {
                    b.pi("y", ov, |b| {
                        let x_ = b.var("x_");
                        let y = b.var("y");
                        b.id(two, b.app2(ord_eq, x_, y), b.app2(ord_eq, y, x_))
                    })
                });
                ord_case(b, ind, bin.bin_int, "a", mx, x, |b, bx| {
                    b.lam("y", ov, |b| {
                        let y = b.var("y");
                        let my = b.lam("y_", ov, |b| {
                            let y_ = b.var("y_");
                            let x_val = bx.term(b, ind, "a");
                            b.id(two, b.app2(ord_eq, x_val, y_), b.app2(ord_eq, y_, x_val))
                        });
                        ord_case(b, ind, bin.bin_int, "b", my, y, |b, by| {
                            match Rel::Eq.eval_tag(bx, by) {
                                Some(true) => b.refl(two, b.two_one()),
                                Some(false) => b.refl(two, b.two_zero()),
                                None => b.apps(b.c0(bl.bin_eq_sym), &[b.var("a"), b.var("b")]),
                            }
                        })
                    })
                })
            })
        },
    )?;

    // 8. ieee_eq_sym_eq : Π(x y : IeeeMeaning). Id Two (ieee_eq x y) (ieee_eq y x)
    let ieee_eq_sym_eq = push_def(
        arena,
        declarations,
        |b| {
            let m = b.c0(ieee_meaning);
            let two = b.two();
            b.pi("x", m, |b| {
                b.pi("y", m, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.id(two, b.app2(ieee_eq, x, y), b.app2(ieee_eq, y, x))
                })
            })
        },
        |b| {
            let m = b.c0(ieee_meaning);
            b.lam("x", m, |b| {
                b.lam("y", m, |b| {
                    let ox = b.app1(ieee_to_ord, b.var("x"));
                    let oy = b.app1(ieee_to_ord, b.var("y"));
                    b.apps(b.c0(ord_eq_sym_eq), &[ox, oy])
                })
            })
        },
    )?;

    // 9. ieee_eq_sym : Π(x y : IeeeMeaning). Id Two (ieee_eq x y) One -> Id Two (ieee_eq y x) One
    let ieee_eq_sym = push_def(
        arena,
        declarations,
        |b| {
            let m = b.c0(ieee_meaning);
            let two = b.two();
            b.pi("x", m, |b| {
                b.pi("y", m, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.arrow(
                        b.id(two, b.app2(ieee_eq, x, y), b.two_one()),
                        b.id(two, b.app2(ieee_eq, y, x), b.two_one()),
                    )
                })
            })
        },
        |b| {
            let m = b.c0(ieee_meaning);
            let two = b.two();
            b.lam("x", m, |b| {
                b.lam("y", m, |b| {
                    let xy = b.app2(ieee_eq, b.var("x"), b.var("y"));
                    b.lam("h", b.id(two, xy, b.two_one()), |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let xy = b.app2(ieee_eq, x, y);
                        let yx = b.app2(ieee_eq, y, x);
                        let eq = b.sym(two, xy, yx, b.apps(b.c0(ieee_eq_sym_eq), &[x, y]));
                        b.trans(two, yx, xy, b.two_one(), eq, b.var("h"))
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
                                int_step: &dyn Fn(
        &Builder<'_>,
        TermHandle,
        TermHandle,
        TermHandle,
    ) -> TermHandle| {
        let from_d = from_rel.decl(ord_eq, ord_lt, ord_le);
        let to_d = to_rel.decl(ord_eq, ord_lt, ord_le);
        let ord_thm = push_def(
            arena,
            declarations,
            |b| {
                let ov = b.c0(ind.ty);
                let two = b.two();
                b.pi("x", ov, |b| {
                    b.pi("y", ov, |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        b.arrow(
                            b.id(two, b.app2(from_d, x, y), b.two_one()),
                            b.id(two, b.app2(to_d, x, y), b.two_one()),
                        )
                    })
                })
            },
            |b| {
                let ov = b.c0(ind.ty);
                let two = b.two();
                b.lam("x", ov, |b| {
                    let x = b.var("x");
                    let mx = b.lam("x_", ov, |b| {
                        b.pi("y", ov, |b| {
                            let x_ = b.var("x_");
                            let y = b.var("y");
                            b.arrow(
                                b.id(two, b.app2(from_d, x_, y), b.two_one()),
                                b.id(two, b.app2(to_d, x_, y), b.two_one()),
                            )
                        })
                    });
                    ord_case(b, ind, bin.bin_int, "a", mx, x, |b, bx| {
                        if bx == OrdBranch::NaN {
                            return b.lam("_y", ov, |b| {
                                b.lam("h", b.id(two, b.two_zero(), b.two_one()), |b| {
                                    let goal = b.id(two, b.two_zero(), b.two_one());
                                    b.apps(b.c0(two_zero_ne_one), &[goal, b.var("h")])
                                })
                            });
                        }
                        b.lam("y", ov, |b| {
                            let y = b.var("y");
                            let my = b.lam("y_", ov, |b| {
                                let y_ = b.var("y_");
                                let x_val = bx.term(b, ind, "a");
                                b.arrow(
                                    b.id(two, b.app2(from_d, x_val, y_), b.two_one()),
                                    b.id(two, b.app2(to_d, x_val, y_), b.two_one()),
                                )
                            });
                            ord_case(b, ind, bin.bin_int, "b", my, y, |b, by| {
                                match from_rel.eval_tag(bx, by) {
                                    Some(false) => {
                                        let goal = match to_rel.eval_tag(bx, by) {
                                            Some(true) => b.id(two, b.two_one(), b.two_one()),
                                            Some(false) => b.id(two, b.two_zero(), b.two_one()),
                                            None => unreachable!(),
                                        };
                                        b.lam("h", b.id(two, b.two_zero(), b.two_one()), |b| {
                                            b.apps(
                                                b.c0(two_zero_ne_one),
                                                &[b.shift(goal, 0, 1), b.var("h")],
                                            )
                                        })
                                    }
                                    Some(true) => {
                                        b.lam("_h", b.id(two, b.two_one(), b.two_one()), |b| {
                                            b.refl(two, b.two_one())
                                        })
                                    }
                                    None => {
                                        let from_bin = match from_rel {
                                            Rel::Eq => bin.bin_eq,
                                            Rel::Lt => bin.bin_lt,
                                            Rel::Le => bin.bin_le,
                                        };
                                        let p_ty = b.id(
                                            two,
                                            b.app2(from_bin, b.var("a"), b.var("b")),
                                            b.two_one(),
                                        );
                                        b.lam("h", p_ty, |b| {
                                            int_step(b, b.var("a"), b.var("b"), b.var("h"))
                                        })
                                    }
                                }
                            })
                        })
                    })
                })
            },
        )?;
        let from_im = from_rel.decl(ieee_eq, ieee_lt, ieee_le);
        let to_im = to_rel.decl(ieee_eq, ieee_lt, ieee_le);
        push_def(
            arena,
            declarations,
            |b| {
                let m = b.c0(ieee_meaning);
                let two = b.two();
                b.pi("x", m, |b| {
                    b.pi("y", m, |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        b.arrow(
                            b.id(two, b.app2(from_im, x, y), b.two_one()),
                            b.id(two, b.app2(to_im, x, y), b.two_one()),
                        )
                    })
                })
            },
            |b| {
                let m = b.c0(ieee_meaning);
                b.lam("x", m, |b| {
                    b.lam("y", m, |b| {
                        let ox = b.app1(ieee_to_ord, b.var("x"));
                        let oy = b.app1(ieee_to_ord, b.var("y"));
                        b.apps(b.c0(ord_thm), &[ox, oy])
                    })
                })
            },
        )
    };

    // 10. ieee_eq_to_le
    let ieee_eq_to_le =
        emit_unary_weakening(arena, declarations, Rel::Eq, Rel::Le, &|b, a, q, h| {
            b.apps(b.c0(bl.bin_eq_to_le), &[a, q, h])
        })?;

    // 11. ieee_lt_to_le
    let ieee_lt_to_le =
        emit_unary_weakening(arena, declarations, Rel::Lt, Rel::Le, &|b, a, q, h| {
            b.apps(b.c0(bl.bin_lt_to_le), &[a, q, h])
        })?;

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
        let bin_d = |r: Rel| match r {
            Rel::Eq => bin.bin_eq,
            Rel::Lt => bin.bin_lt,
            Rel::Le => bin.bin_le,
        };
        let ord_thm = push_def(
            arena,
            declarations,
            |b| {
                let ov = b.c0(ind.ty);
                let two = b.two();
                b.pi("x", ov, |b| {
                    b.pi("y", ov, |b| {
                        b.pi("z", ov, |b| {
                            let x = b.var("x");
                            let y = b.var("y");
                            let z = b.var("z");
                            let p1 = b.id(two, b.app2(d1, x, y), b.two_one());
                            let p2 = b.id(two, b.app2(d2, y, z), b.two_one());
                            let p3 = b.id(two, b.app2(d3, x, z), b.two_one());
                            b.arrow(p1, b.arrow(p2, p3))
                        })
                    })
                })
            },
            |b| {
                let ov = b.c0(ind.ty);
                let two = b.two();
                b.lam("x", ov, |b| {
                    let x = b.var("x");
                    let mx = b.lam("x_", ov, |b| {
                        b.pi("y", ov, |b| {
                            b.pi("z", ov, |b| {
                                let x_ = b.var("x_");
                                let y = b.var("y");
                                let z = b.var("z");
                                let p1 = b.id(two, b.app2(d1, x_, y), b.two_one());
                                let p2 = b.id(two, b.app2(d2, y, z), b.two_one());
                                let p3 = b.id(two, b.app2(d3, x_, z), b.two_one());
                                b.arrow(p1, b.arrow(p2, p3))
                            })
                        })
                    });
                    ord_case(b, ind, bin.bin_int, "a", mx, x, |b, bx| {
                        if bx == OrdBranch::NaN {
                            return b.lam("y", ov, |b| {
                                b.lam("z", ov, |b| {
                                    b.lam("h1", b.id(two, b.two_zero(), b.two_one()), |b| {
                                        let p2 = b.id(
                                            two,
                                            b.app2(d2, b.var("y"), b.var("z")),
                                            b.two_one(),
                                        );
                                        b.lam("_h2", p2, |b| {
                                            let p3 = b.id(two, b.two_zero(), b.two_one());
                                            b.apps(b.c0(two_zero_ne_one), &[p3, b.var("h1")])
                                        })
                                    })
                                })
                            });
                        }
                        b.lam("y", ov, |b| {
                            let y = b.var("y");
                            let my = b.lam("y_", ov, |b| {
                                b.pi("z", ov, |b| {
                                    let x_v = bx.term(b, ind, "a");
                                    let y_ = b.var("y_");
                                    let z = b.var("z");
                                    let p1 = b.id(two, b.app2(d1, x_v, y_), b.two_one());
                                    let p2 = b.id(two, b.app2(d2, y_, z), b.two_one());
                                    let p3 = b.id(two, b.app2(d3, x_v, z), b.two_one());
                                    b.arrow(p1, b.arrow(p2, p3))
                                })
                            });
                            ord_case(b, ind, bin.bin_int, "b", my, y, |b, by| {
                                if r1.eval_tag(bx, by) == Some(false) {
                                    return b.lam("z", ov, |b| {
                                        b.lam("h1", b.id(two, b.two_zero(), b.two_one()), |b| {
                                            let y_v = by.term(b, ind, "b");
                                            let p2 =
                                                b.id(two, b.app2(d2, y_v, b.var("z")), b.two_one());
                                            b.lam("_h2", p2, |b| {
                                                let x_v = bx.term(b, ind, "a");
                                                let p3 = b.id(
                                                    two,
                                                    b.app2(d3, x_v, b.var("z")),
                                                    b.two_one(),
                                                );
                                                b.apps(b.c0(two_zero_ne_one), &[p3, b.var("h1")])
                                            })
                                        })
                                    });
                                }
                                b.lam("z", ov, |b| {
                                    let z = b.var("z");
                                    let mz = b.lam("z_", ov, |b| {
                                        let x_v = bx.term(b, ind, "a");
                                        let y_v = by.term(b, ind, "b");
                                        let z_ = b.var("z_");
                                        let p1 = b.id(two, b.app2(d1, x_v, y_v), b.two_one());
                                        let p2 = b.id(two, b.app2(d2, y_v, z_), b.two_one());
                                        let p3 = b.id(two, b.app2(d3, x_v, z_), b.two_one());
                                        b.arrow(p1, b.arrow(p2, p3))
                                    });
                                    ord_case(b, ind, bin.bin_int, "c", mz, z, |b, bz| {
                                        let rel_ty = |b: &Builder<'_>,
                                                      r: Rel,
                                                      b_l: OrdBranch,
                                                      v_l: &'static str,
                                                      b_r: OrdBranch,
                                                      v_r: &'static str| {
                                            let lhs = match r.eval_tag(b_l, b_r) {
                                                Some(true) => b.two_one(),
                                                Some(false) => b.two_zero(),
                                                None => {
                                                    b.app2(bin_d(r), b.var(v_l), b.var(v_r))
                                                }
                                            };
                                            b.id(two, lhs, b.two_one())
                                        };
                                        let p1 = rel_ty(b, r1, bx, "a", by, "b");
                                        b.lam("h1", p1, |b| {
                                            let p2 = rel_ty(b, r2, by, "b", bz, "c");
                                            b.lam("h2", p2, |b| {
                                                let p3 = rel_ty(b, r3, bx, "a", bz, "c");
                                                let h1 = b.var("h1");
                                                let h2 = b.var("h2");
                                                if r2.eval_tag(by, bz) == Some(false) {
                                                    b.apps(b.c0(two_zero_ne_one), &[p3, h2])
                                                } else if r3.eval_tag(bx, bz) == Some(true) {
                                                    b.refl(two, b.two_one())
                                                } else {
                                                    b.apps(
                                                        b.c0(bin_trans),
                                                        &[
                                                            b.var("a"),
                                                            b.var("b"),
                                                            b.var("c"),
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
            |b| {
                let m = b.c0(ieee_meaning);
                let two = b.two();
                b.pi("x", m, |b| {
                    b.pi("y", m, |b| {
                        b.pi("z", m, |b| {
                            let x = b.var("x");
                            let y = b.var("y");
                            let z = b.var("z");
                            let p1 = b.id(two, b.app2(m1, x, y), b.two_one());
                            let p2 = b.id(two, b.app2(m2, y, z), b.two_one());
                            let p3 = b.id(two, b.app2(m3, x, z), b.two_one());
                            b.arrow(p1, b.arrow(p2, p3))
                        })
                    })
                })
            },
            |b| {
                let m = b.c0(ieee_meaning);
                b.lam("x", m, |b| {
                    b.lam("y", m, |b| {
                        b.lam("z", m, |b| {
                            let ox = b.app1(ieee_to_ord, b.var("x"));
                            let oy = b.app1(ieee_to_ord, b.var("y"));
                            let oz = b.app1(ieee_to_ord, b.var("z"));
                            b.apps(b.c0(ord_thm), &[ox, oy, oz])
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
        |b| {
            let m = b.c0(ieee_meaning);
            let bi = b.c0(bin.bin_int);
            let two = b.two();
            b.pi("x", m, |b| {
                b.pi("q", bi, |b| {
                    let x = b.var("x");
                    let q = b.var("q");
                    let fq = b.app1(ieee_finite, q);
                    let nz = b.arrow(b.id(bi, q, b.c0(bin.bin_zero)), b.empty());
                    let eq = b.id(two, b.app2(ieee_eq, x, fq), b.two_one());
                    b.arrow(nz, b.arrow(eq, b.id(m, x, fq)))
                })
            })
        },
        |b| {
            let m = b.c0(ieee_meaning);
            let bi = b.c0(bin.bin_int);
            let two = b.two();
            let rec = b.c_level(ieee_meaning_rec, 0);
            b.lam("x", m, |b| {
                let x = b.var("x");
                let motive = b.lam("x_", m, |b| {
                    b.pi("q", bi, |b| {
                        let x_ = b.var("x_");
                        let q = b.var("q");
                        let fq = b.app1(ieee_finite, q);
                        let nz = b.arrow(b.id(bi, q, b.c0(bin.bin_zero)), b.empty());
                        let eq = b.id(two, b.app2(ieee_eq, x_, fq), b.two_one());
                        b.arrow(nz, b.arrow(eq, b.id(m, x_, fq)))
                    })
                });
                let absurd_branch = |b: &Builder<'_>, ctor: u32| {
                    b.lam("q", bi, |b| {
                        let q = b.var("q");
                        let nz = b.arrow(b.id(bi, q, b.c0(bin.bin_zero)), b.empty());
                        b.lam("_nz", nz, |b| {
                            b.lam("h", b.id(two, b.two_zero(), b.two_one()), |b| {
                                let q = b.var("q");
                                let goal = b.id(m, b.c0(ctor), b.app1(ieee_finite, q));
                                b.apps(b.c0(two_zero_ne_one), &[goal, b.var("h")])
                            })
                        })
                    })
                };
                let c_nan = absurd_branch(b, ieee_nan);
                let c_ninf = absurd_branch(b, ieee_neg_inf);
                let c_pinf = absurd_branch(b, ieee_pos_inf);
                let c_nzero = b.lam("q", bi, |b| {
                    let q = b.var("q");
                    let nz = b.arrow(b.id(bi, q, b.c0(bin.bin_zero)), b.empty());
                    b.lam("nz", nz, |b| {
                        let q = b.var("q");
                        let eq = b.id(two, b.app2(bin.bin_eq, b.c0(bin.bin_zero), q), b.two_one());
                        b.lam("h", eq, |b| {
                            let q = b.var("q");
                            let z = b.c0(bin.bin_zero);
                            let z_eq_q = b.apps(b.c0(bl.bin_eq_true_to_id), &[z, q, b.var("h")]);
                            let q_eq_z = b.sym(bi, z, q, z_eq_q);
                            let bot = b.apps(b.var("nz"), &[q_eq_z]);
                            let goal = b.id(m, b.c0(ieee_neg_zero), b.app1(ieee_finite, q));
                            b.empty_elim(goal, bot)
                        })
                    })
                });
                let c_fin = b.lam("a", bi, |b| {
                    b.lam("q", bi, |b| {
                        let q = b.var("q");
                        let nz = b.arrow(b.id(bi, q, b.c0(bin.bin_zero)), b.empty());
                        b.lam("_nz", nz, |b| {
                            let a = b.var("a");
                            let q = b.var("q");
                            let eq = b.id(two, b.app2(bin.bin_eq, a, q), b.two_one());
                            b.lam("h", eq, |b| {
                                let a = b.var("a");
                                let q = b.var("q");
                                let a_eq_q =
                                    b.apps(b.c0(bl.bin_eq_true_to_id), &[a, q, b.var("h")]);
                                let cm = b.lam("w", bi, |b| {
                                    let a = b.var("a");
                                    let w = b.var("w");
                                    b.lam("_p", b.id(bi, a, w), |b| {
                                        let a = b.var("a");
                                        let w = b.var("w");
                                        b.id(m, b.app1(ieee_finite, a), b.app1(ieee_finite, w))
                                    })
                                });
                                let base = b.refl(m, b.app1(ieee_finite, a));
                                b.id_elim(cm, base, q, a_eq_q)
                            })
                        })
                    })
                });
                b.apps(rec, &[motive, c_nan, c_ninf, c_pinf, c_nzero, c_fin, x])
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
