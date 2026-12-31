// Emits the `BinInt`-backed `IeeeMeaning` carrier, `IeeeOrderVal` projection (collapsing
// `NegZero` into `OFinite BZero`), `Two`-valued IEEE-754 comparisons (`IeeeOps`), and
// symmetry, weakening, transitivity, and nonzero-finite identity laws (`IeeeOrderLaws`).

use super::*;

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
    int_declaration: u32,
    var_name: &'static str,
    motive: TermHandle,
    scrutinee: TermHandle,
    mut branch: impl FnMut(&Builder<'_>, OrdBranch) -> TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let int_type = (decl int_declaration);
        let c_nan = (expr branch(builder, OrdBranch::NaN));
        let c_ninf = (expr branch(builder, OrdBranch::NegInf));
        let c_pinf = (expr branch(builder, OrdBranch::PosInf));
        let c_fin = (expr builder.lam(var_name, int_type, |builder| {
        branch(builder, OrdBranch::Finite)
    }));
        (apply (decl_level ind.rec, 0), motive, c_nan, c_ninf, c_pinf, c_fin, scrutinee)
    })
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
    let ieee_to_ord = define_term! { arena, declarations,
        let ov = (decl ind.ty);
        let rec = (decl_level ieee_meaning_rec, 0);
        (arrow (decl ieee_meaning), (decl ind.ty))
        := {
            let motive = (lam [_: (decl ieee_meaning)] ov);
            let c_nan = (decl ind.nan);
            let c_ninf = (decl ind.neg_inf);
            let c_pinf = (decl ind.pos_inf);
            let c_nzero = (call ind.finite, (decl bin.bin_zero));
            let c_fin = (lam [q: (decl bin.bin_int)] (call ind.finite, (var q)));
            (lam [x: (decl ieee_meaning)] (apply rec, motive, c_nan, c_ninf, c_pinf, c_nzero, c_fin, (var x)))
        }
    }?;

    // 4. ord_eq, ord_lt, ord_le : IeeeOrderVal -> IeeeOrderVal -> Two
    let emit_ord_rel = |arena: &mut TermArena,
                        declarations: &mut Vec<Declaration>,
                        rel: Rel,
                        bin_rel: u32| {
        define_term! { arena, declarations, |builder|
                        let ov = (decl ind.ty);
                        let two = (two);
                        (arrow (decl ind.ty), (decl ind.ty), (two))
                        := (lam [x: ov] {
                            let left_term = (var x);
                            let mx = (lam [_: ov] (arrow ov, two));
                            (expr ord_case(
                                    builder,
                                    ind,
                                    bin.bin_int,
                                    "a",
                                    mx,
                                    left_term,
                                    |builder, bx| {
                                        if bx == OrdBranch::NaN {
                                            return kernel_term!(builder, (lam [_y: ov] (two_zero)));
                                        }
                                        kernel_term!(builder, (lam [y: ov] {
            let right_term = (var y);
            let my = (lam [_: ov] two);
            (expr ord_case(
                                                builder,
                                                ind,
                                                bin.bin_int,
                                                "b",
                                                my,
                                                right_term,
                                                |builder, by| match rel.eval_tag(bx, by) {
                                                    Some(true) => kernel_term!(builder, (two_one)),
                                                    Some(false) => kernel_term!(builder, (two_zero)),
                                                    None => kernel_term!(builder, (call bin_rel, (var a), (var b))),
                                                },
                                            ))
        }))
                                    },
                                ))
                        })
                    }
    };
    let ord_eq = emit_ord_rel(arena, declarations, Rel::Eq, bin.bin_eq)?;
    let ord_lt = emit_ord_rel(arena, declarations, Rel::Lt, bin.bin_lt)?;
    let ord_le = emit_ord_rel(arena, declarations, Rel::Le, bin.bin_le)?;

    // 5. ieee_eq, ieee_lt, ieee_le : IeeeMeaning -> IeeeMeaning -> Two
    let emit_ieee_rel =
        |arena: &mut TermArena, declarations: &mut Vec<Declaration>, ord_rel: u32| {
            define_term! { arena, declarations,
                let meaning_type = (decl ieee_meaning);
                (arrow (decl ieee_meaning), (decl ieee_meaning), (two))
                := (lam [x: meaning_type, y: meaning_type]
                    (call ord_rel, (call ieee_to_ord, (var x)), (call ieee_to_ord, (var y))))
            }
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
    let two_zero_ne_one = define_theorem! { arena, declarations,
        let two = (two);
        [A: (type_sort 0), h: (id two, (two_zero), (two_one))]
        => (var A)
        := (two_disc false, (var A), (var h))
    }?;
    // 7. ord_eq_sym_eq : Π(x y : IeeeOrderVal). Id Two (ord_eq x y) (ord_eq y x)
    let ord_eq_sym_eq = define_theorem! { arena, declarations, |builder|
            let ov = (decl ind.ty);
            let two = (two);
            [x: ov]
            => (pi [y: ov] (id two, (call ord_eq, (var x), (var y)), (call ord_eq, (var y), (var x))))
            := {
                let left_term = (var x);
                let mx = (lam [x_: ov]
                    (pi [y: ov] (id two, (call ord_eq, (var x_), (var y)), (call ord_eq, (var y), (var x_)))));
                (expr ord_case(
                        builder,
                        ind,
                        bin.bin_int,
                        "a",
                        mx,
                        left_term,
                        |builder, bx| {
                            kernel_term!(builder, (lam [y: ov] {
        let right_term = (var y);
        let my = (lam [y_: ov] {
            let x_val = (expr bx.term(builder, ind, "a"));
            (id two, (call ord_eq, x_val, (var y_)), (call ord_eq, (var y_), x_val))
        });
        (expr ord_case(
                                    builder,
                                    ind,
                                    bin.bin_int,
                                    "b",
                                    my,
                                    right_term,
                                    |builder, by| match Rel::Eq.eval_tag(bx, by) {
                                        Some(true) => kernel_term!(builder, (refl two, (two_one))),
                                        Some(false) => kernel_term!(builder, (refl two, (two_zero))),
                                        None => kernel_term!(builder, (call bl.bin_eq_sym, (var a), (var b))),
                                    },
                                ))
    }))
                        },
                    ))
            }
        }?;

    // 8. ieee_eq_sym_eq : Π(x y : IeeeMeaning). Id Two (ieee_eq x y) (ieee_eq y x)
    let ieee_eq_sym_eq = define_theorem! { arena, declarations,
        let meaning_type = (decl ieee_meaning);
        let two = (two);
        [x: meaning_type, y: meaning_type]
        => (id two, (call ieee_eq, (var x), (var y)), (call ieee_eq, (var y), (var x)))
        := (call ord_eq_sym_eq, (call ieee_to_ord, (var x)), (call ieee_to_ord, (var y)))
    }?;

    // 9. ieee_eq_sym : Π(x y : IeeeMeaning). Id Two (ieee_eq x y) One -> Id Two (ieee_eq y x) One
    let ieee_eq_sym = define_theorem! { arena, declarations,
        let meaning_type = (decl ieee_meaning);
        let two = (two);
        [x: meaning_type, y: meaning_type, h: (id two, (call ieee_eq, (var x), (var y)), (two_one))]
        => (id two, (call ieee_eq, (var y), (var x)), (two_one))
        := {
            let xy = (call ieee_eq, (var x), (var y));
            let yx = (call ieee_eq, (var y), (var x));
            (trans two, yx, xy, (two_one), (sym two, xy, yx, (call ieee_eq_sym_eq, (var x), (var y))), (var h))
        }
    }?;

    // Helper for unary weakening:
    // `Π(x y : IeeeMeaning). Id Two (from x y) One -> Id Two (to x y) One`
    let emit_unary_weakening = |arena: &mut TermArena,
                                declarations: &mut Vec<Declaration>,
                                from_rel: Rel,
                                to_rel: Rel,
                                bin_step: u32| {
        let from_d = from_rel.decl(ord_eq, ord_lt, ord_le);
        let to_d = to_rel.decl(ord_eq, ord_lt, ord_le);
        let ord_thm = define_theorem! { arena, declarations, |builder|
                    let ov = (decl ind.ty);
                    let two = (two);
                    [x: ov]
                    => (pi [y: ov]
                        (arrow (id two, (call from_d, (var x), (var y)), (two_one)), (id two, (call to_d, (var x), (var y)), (two_one))))
                    := {
                        let left_term = (var x);
                        let mx = (lam [x_: ov]
                            (pi [y: ov]
                                (arrow (id two, (call from_d, (var x_), (var y)), (two_one)),
                                    (id two, (call to_d, (var x_), (var y)), (two_one)))));
                        (expr ord_case(
                                builder,
                                ind,
                                bin.bin_int,
                                "a",
                                mx,
                                left_term,
                                |builder, bx| {
                                    if bx == OrdBranch::NaN {
                                        return kernel_term!(builder, (lam [_y: ov, h: (id two, (two_zero), (two_one))]
            (call two_zero_ne_one, (id two, (two_zero), (two_one)), (var h))));
                                    }
                                    kernel_term!(builder, (lam [y: ov] {
            let right_term = (var y);
            let my = (lam [y_: ov] {
                let x_val = (expr bx.term(builder, ind, "a"));
                (arrow (id two, (call from_d, x_val, (var y_)), (two_one)), (id two, (call to_d, x_val, (var y_)), (two_one)))
            });
            (expr ord_case(
                                            builder,
                                            ind,
                                            bin.bin_int,
                                            "b",
                                            my,
                                            right_term,
                                            |builder, by| match from_rel.eval_tag(bx, by) {
                                                Some(false) => {
                                                    let goal = match to_rel.eval_tag(bx, by) {
                                                        Some(true) => kernel_term!(builder, (id two, (two_one), (two_one))),
                                                        Some(false) => kernel_term!(builder, (id two, (two_zero), (two_one))),
                                                        None => unreachable!(),
                                                    };
                                                    kernel_term!(builder, (lam [h: (id two, (two_zero), (two_one))] (call two_zero_ne_one, (shift goal, 0, 1), (var h))))
                                                }
                                                Some(true) => kernel_term!(builder, (lam [_h: (id two, (two_one), (two_one))] (refl two, (two_one)))),
                                                None => {
                                                    let from_bin = match from_rel {
                                                        Rel::Eq => bin.bin_eq,
                                                        Rel::Lt => bin.bin_lt,
                                                        Rel::Le => bin.bin_le,
                                                    };
                                                    let p_ty = kernel_term!(builder, (id two, (call from_bin, (var a), (var b)), (two_one)));
                                                    kernel_term!(builder, (lam [h: p_ty] (call bin_step, (var a), (var b), (var h))))
                                                }
                                            },
                                        ))
        }))
                                },
                            ))
                    }
                }?;
        let from_im = from_rel.decl(ieee_eq, ieee_lt, ieee_le);
        let to_im = to_rel.decl(ieee_eq, ieee_lt, ieee_le);
        define_theorem! { arena, declarations,
            let meaning_type = (decl ieee_meaning);
            let two = (two);
            [x: meaning_type, y: meaning_type]
            => (arrow (id two, (call from_im, (var x), (var y)), (two_one)),
                (id two, (call to_im, (var x), (var y)), (two_one)))
            := (call ord_thm, (call ieee_to_ord, (var x)), (call ieee_to_ord, (var y)))
        }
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
        let ord_thm = define_theorem! { arena, declarations, |builder|
                    let ov = (decl ind.ty);
                    let two = (two);
                    [x: ov]
                    => (pi [y: ov, z: ov]
                        (arrow (id two, (call d1, (var x), (var y)), (two_one)), (id two, (call d2, (var y), (var z)), (two_one)),
                            (id two, (call d3, (var x), (var z)), (two_one))))
                    := {
                        let first_term = (var x);
                        let mx = (lam [x_: ov]
                            (pi [y: ov, z: ov]
                                (arrow (id two, (call d1, (var x_), (var y)), (two_one)), (id two, (call d2, (var y), (var z)), (two_one)),
                                    (id two, (call d3, (var x_), (var z)), (two_one)))));
                        (expr ord_case(builder, ind, bin.bin_int, "a", mx, first_term, |builder, bx| {
                                if bx == OrdBranch::NaN {
                                    return kernel_term!(builder, (lam [y: ov, z: ov, h1: (id two, (two_zero), (two_one)), _h2: (id two, (call d2, (var y), (var z)), (two_one))]
            (call two_zero_ne_one, (id two, (two_zero), (two_one)), (var h1))));
                                }
                                kernel_term!(builder, (lam [y: ov] {
            let second_term = (var y);
            let my = (lam [y_: ov]
                (pi [z: ov] {
                    let x_v = (expr bx.term(builder, ind, "a"));
                    (arrow (id two, (call d1, x_v, (var y_)), (two_one)), (id two, (call d2, (var y_), (var z)), (two_one)),
                        (id two, (call d3, x_v, (var z)), (two_one)))
                }));
            (expr ord_case(builder, ind, bin.bin_int, "b", my, second_term, |builder, by| {
                                        if r1.eval_tag(bx, by) == Some(false) {
                                            return kernel_term!(builder, (lam [z: ov, h1: (id two, (two_zero), (two_one))] {
            let y_v = (expr by.term(builder, ind, "b"));
            (lam [_h2: (id two, (call d2, y_v, (var z)), (two_one))] {
                let x_v = (expr bx.term(builder, ind, "a"));
                (call two_zero_ne_one, (id two, (call d3, x_v, (var z)), (two_one)), (var h1))
            })
        }));
                                        }
                                        kernel_term!(builder, (lam [z: ov] {
            let third_term = (var z);
            let mz = (lam [z_: ov] {
                let x_v = (expr bx.term(builder, ind, "a"));
                let y_v = (expr by.term(builder, ind, "b"));
                (arrow (id two, (call d1, x_v, y_v), (two_one)), (id two, (call d2, y_v, (var z_)), (two_one)),
                    (id two, (call d3, x_v, (var z_)), (two_one)))
            });
            (expr ord_case(builder, ind, bin.bin_int, "c", mz, third_term, |builder, bz| {
                                                let rel_ty = |builder: &Builder<'_>,
                                                              relation: Rel,
                                                              b_l: OrdBranch,
                                                              v_l: &'static str,
                                                              b_r: OrdBranch,
                                                              v_r: &'static str| {
                                                    let lhs = match relation.eval_tag(b_l, b_r) {
                                                        Some(true) => kernel_term!(builder, (two_one)),
                                                        Some(false) => kernel_term!(builder, (two_zero)),
                                                        None => {
                                                            kernel_term!(builder, (apply (expr builder.c0(bin_d(relation))), (expr builder.var(v_l)), (expr builder.var(v_r))))
                                                        }
                                                    };
                                                    kernel_term!(builder, (id two, lhs, (two_one)))
                                                };
                                                let p1 = rel_ty(builder, r1, bx, "a", by, "b");
                                                kernel_term!(builder, (lam [h1: p1] {
            let p2 = (expr rel_ty(builder, r2, by, "b", bz, "c"));
            (lam [h2: p2] {
                let p3 = (expr rel_ty(builder, r3, bx, "a", bz, "c"));
                let bound_h_1_term = (var h1);
                let bound_h_2_term = (var h2);
                (expr if r2.eval_tag(by, bz) == Some(false) {
                                                            kernel_term!(builder, (call two_zero_ne_one, p3, bound_h_2_term))
                                                        } else if r3.eval_tag(bx, bz) == Some(true) {
                                                            kernel_term!(builder, (refl two, (two_one)))
                                                        } else {
                                                            kernel_term!(builder, (call bin_trans, (var a), (var b), (var c), bound_h_1_term, bound_h_2_term))
                                                        })
            })
        }))
                                            }))
        }))
                                    }))
        }))
                            }))
                    }
                }?;
        let m1 = r1.decl(ieee_eq, ieee_lt, ieee_le);
        let m2 = r2.decl(ieee_eq, ieee_lt, ieee_le);
        let m3 = r3.decl(ieee_eq, ieee_lt, ieee_le);
        define_theorem! { arena, declarations,
            let meaning_type = (decl ieee_meaning);
            let two = (two);
            [x: meaning_type, y: meaning_type, z: meaning_type]
            => (arrow (id two, (call m1, (var x), (var y)), (two_one)), (id two, (call m2, (var y), (var z)), (two_one)),
                (id two, (call m3, (var x), (var z)), (two_one)))
            := (call ord_thm, (call ieee_to_ord, (var x)), (call ieee_to_ord, (var y)), (call ieee_to_ord, (var z)))
        }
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
    let ieee_eq_nonzero_finite_to_id = define_theorem! { arena, declarations, |builder|
        let meaning_type = (decl ieee_meaning);
        let bi = (decl bin.bin_int);
        let two = (two);
        let rec = (decl_level ieee_meaning_rec, 0);
        [x: meaning_type]
        => (pi [q: bi] {
            let fq = (call ieee_finite, (var q));
            (arrow (arrow (id bi, (var q), (decl bin.bin_zero)), (empty)), (id two, (call ieee_eq, (var x), fq), (two_one)),
                (id meaning_type, (var x), fq))
        })
        := {
            let motive = (lam [x_: meaning_type]
                (pi [q: bi] {
                    let fq = (call ieee_finite, (var q));
                    (arrow (arrow (id bi, (var q), (decl bin.bin_zero)), (empty)), (id two, (call ieee_eq, (var x_), fq), (two_one)),
                        (id meaning_type, (var x_), fq))
                }));
            let absurd_branch = (expr |builder: &Builder<'_>, ctor: u32| kernel_term!(builder, (lam [q: bi, _nz: (arrow (id bi, (var q), (decl bin.bin_zero)), (empty)), h: (id two, (two_zero), (two_one))]
    (call two_zero_ne_one, (id meaning_type, (decl ctor), (call ieee_finite, (var q))), (var h)))));
            let c_nan = (expr absurd_branch(builder, ieee_nan));
            let c_ninf = (expr absurd_branch(builder, ieee_neg_inf));
            let c_pinf = (expr absurd_branch(builder, ieee_pos_inf));
            let c_nzero = (lam [
                q: bi,
                nz: (arrow (id bi, (var q), (decl bin.bin_zero)), (empty)),
                h: (id two, (call bin.bin_eq, (decl bin.bin_zero), (var q)), (two_one)),
            ] {
                let bot = (apply (var nz),
                    (sym bi, (decl bin.bin_zero), (var q), (call bl.bin_eq_true_to_id, (decl bin.bin_zero), (var q), (var h))));
                (empty_eliminate (id meaning_type, (decl ieee_neg_zero), (call ieee_finite, (var q))), bot)
            });
            let c_fin = (lam [
                a: bi,
                q: bi,
                _nz: (arrow (id bi, (var q), (decl bin.bin_zero)), (empty)),
                h: (id two, (call bin.bin_eq, (var a), (var q)), (two_one)),
            ] {
                let cm = (lam [w: bi, _p: (id bi, (var a), (var w))]
                    (id meaning_type, (call ieee_finite, (var a)), (call ieee_finite, (var w))));
                (id_eliminate cm, (refl meaning_type, (call ieee_finite, (var a))), (var q),
                    (call bl.bin_eq_true_to_id, (var a), (var q), (var h)))
            });
            (apply rec, motive, c_nan, c_ninf, c_pinf, c_nzero, c_fin, (var x))
        }
    }?;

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
