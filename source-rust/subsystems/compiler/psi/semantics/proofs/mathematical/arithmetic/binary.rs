//! Checked binary positive/signed integer arithmetic and order theory inside the
//! mathematical kernel.
//!
//! `BinPos` (`POne | PX0 BinPos | PX1 BinPos`) and `BinInt` (`BZero | BPos BinPos | BNeg BinPos`)
//! represent arbitrary integers in O(log |n|) constructors so comparisons, bit shifts,
//! addition, subtraction, multiplication, division, and integer square root compute directly
//! inside WHNF without unfolding unary `Nat`.

use super::*;

/// Declaration indices for `Cmp3`, `BinPos`, `BinInt`, and their O(bits) comparison operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinaryOps {
    pub cmp3: u32,
    pub cmp_lt: u32,
    pub cmp_eq: u32,
    pub cmp_gt: u32,
    pub cmp3_rec: u32,
    pub bin_pos: u32,
    pub pos_one: u32,
    pub pos_x0: u32,
    pub pos_x1: u32,
    pub pos_rec: u32,
    pub bin_int: u32,
    pub bin_zero: u32,
    pub bin_pos_ctor: u32,
    pub bin_neg_ctor: u32,
    pub bin_int_rec: u32,
    pub cmp3_flip: u32,
    pub cmp3_is_lt: u32,
    pub cmp3_is_eq: u32,
    pub pos_cmp_acc: u32,
    pub pos_eq: u32,
    pub pos_lt: u32,
    pub pos_le: u32,
    pub bin_neg: u32,
    pub bin_eq: u32,
    pub bin_lt: u32,
    pub bin_le: u32,
}

/// Checked symmetry, identity, weakening, and transitivity theorems for `BinInt` comparisons.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinaryOrderLaws {
    pub bin_eq_sym: u32,
    pub bin_eq_true_to_id: u32,
    pub bin_eq_to_le: u32,
    pub bin_lt_to_le: u32,
    pub bin_eq_trans: u32,
    pub bin_le_trans: u32,
    pub bin_lt_trans: u32,
    pub bin_lt_le_trans: u32,
    pub bin_le_lt_trans: u32,
    pub bin_pos_ne_zero: u32,
    pub bin_neg_ne_zero: u32,
}

/// Checked O(bits) binary arithmetic operations on `BinPos` and `BinInt`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinaryArithOps {
    pub pos_succ: u32,
    pub pos_pred_double: u32,
    pub pos_pred_int: u32,
    pub pos_add_pair: u32,
    pub pos_add: u32,
    pub pos_add_carry: u32,
    pub pos_sub_pair: u32,
    pub pos_sub_int: u32,
    pub pos_sub_pos: u32,
    pub pos_mul: u32,
    pub bin_double: u32,
    pub bin_odd: u32,
    pub bin_succ: u32,
    pub bin_pred: u32,
    pub bin_add: u32,
    pub bin_sub: u32,
    pub bin_mul: u32,
    pub pos_sub_add_cancel: u32,
}

/// Checked bridge from unary `Int` (`IntegerCore`) to `BinInt` with binary-numeral step lemmas
/// plus witness-checked division (`pos_div_rem`) and integer square root (`pos_isqrt`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinaryIntBridge {
    pub pos_to_int: u32,
    pub bin_to_int: u32,
    pub int_to_bin: u32,
    pub int_to_bin_zero: u32,
    pub int_to_bin_one: u32,
    pub int_to_bin_double: u32,
    pub int_to_bin_odd: u32,
    pub int_to_bin_neg: u32,
    pub int_to_bin_bin_to_int: u32,
}

/// Checked witness-verified Euclidean division (`pos_div_rem`) and integer square root
/// (`pos_isqrt_rem`) on `BinPos`, with uniqueness theorems whose hypotheses are pure binary
/// equalities and comparisons (zero unary evaluation at proof-check time).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinaryDivSqrtOps {
    pub bin_div_rem_ty: u32,
    pub bin_div_rem_mk: u32,
    pub bin_div_rem_rec: u32,
    pub pos_div_rem: u32,
    pub pos_div_rem_unique: u32,
    pub pos_isqrt_rem: u32,
    pub pos_isqrt_rem_unique: u32,
}

/// Discriminate `Id Cmp3 a b` when `a != b` (`tag_a != tag_b`, with 0=CLt, 1=CEq, 2=CGt).
pub(super) fn cmp3_disc(
    b: &Builder<'_>,
    ops: BinaryOps,
    left_tag: u8,
    right_tag: u8,
    goal: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let cmp3 = b.c0(ops.cmp3);
    let rec = b.c_level(ops.cmp3_rec, 1);
    let ctors = [ops.cmp_lt, ops.cmp_eq, ops.cmp_gt];
    let left = b.c0(ctors[left_tag as usize]);
    let right = b.c0(ctors[right_tag as usize]);
    let motive = b.lam("_cd_w", cmp3, |b| {
        let w = b.var("_cd_w");
        b.lam("_cd_p", b.id(cmp3, left, w), |b| {
            let w = b.var("_cd_w");
            let goal2 = b.shift(goal, 0, 2);
            let self_id = b.id(cmp3, left, left);
            let dm = b.lam("_cd_c", cmp3, |b| b.type_n(0));
            let b0 = if left_tag == 0 { self_id } else { goal2 };
            let b1 = if left_tag == 1 { self_id } else { goal2 };
            let b2 = if left_tag == 2 { self_id } else { goal2 };
            b.apps(rec, &[dm, b0, b1, b2, w])
        })
    });
    b.id_elim(motive, b.refl(cmp3, left), right, eq)
}

/// Discriminate `Id BinInt (BPos/BNeg p) BZero -> Empty` via `Box Empty`.
fn bin_nonzero_ne_zero(
    b: &Builder<'_>,
    ops: BinaryOps,
    is_pos: bool,
    left: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let bi = b.c0(ops.bin_int);
    let pos = b.c0(ops.bin_pos);
    let two = b.two();
    let empty = b.empty();
    let box_empty = b.boxed(empty);
    let t0 = b.type_n(0);
    let rec1 = b.c_level(ops.bin_int_rec, 1);
    let disc = b.lam("_bn_x", bi, |b| {
        let m = b.lam("_bn_m", bi, |_| t0);
        let cz = box_empty;
        let cp = b.lam("_bn_p", pos, |_| if is_pos { two } else { box_empty });
        let cn = b.lam("_bn_n", pos, |_| if is_pos { box_empty } else { two });
        b.apps(rec1, &[m, cz, cp, cn, b.var("_bn_x")])
    });
    let boxed_e = b.transport(bi, disc, left, b.c0(ops.bin_zero), eq, b.two_zero());
    let unbox_m = b.lam("_bn_b", box_empty, |_| empty);
    let unbox_body = b.lam("_bn_e", empty, |b| b.var("_bn_e"));
    b.box_elim(unbox_m, unbox_body, boxed_e)
}

fn two_disc(b: &Builder<'_>, left_is_one: bool, goal: TermHandle, eq: TermHandle) -> TermHandle {
    let two = b.two();
    let z = b.two_zero();
    let o = b.two_one();
    let left = if left_is_one { o } else { z };
    let right = if left_is_one { z } else { o };
    let motive = b.lam("_btd_w", two, |b| {
        let w = b.var("_btd_w");
        b.lam("_btd_p", b.id(two, left, w), |b| {
            let w = b.var("_btd_w");
            let goal2 = b.shift(goal, 0, 2);
            let self_id = b.id(two, left, left);
            let dm = b.lam("_btd_b", two, |b| b.type_n(0));
            let (zb, ob) = if left_is_one {
                (goal2, self_id)
            } else {
                (self_id, goal2)
            };
            b.case_two(dm, zb, ob, w)
        })
    });
    b.id_elim(motive, b.refl(two, left), right, eq)
}

/// Build a closed `BinPos` literal term for `n >= 1`.
pub fn bin_pos_literal(arena: &mut TermArena, ops: BinaryOps, n: u128) -> TermHandle {
    assert!(n >= 1, "BinPos requires n >= 1");
    let mut bits = Vec::new();
    let mut cur = n;
    while cur > 1 {
        bits.push((cur & 1) == 1);
        cur >>= 1;
    }
    let mut term = arena.insert(Term::Constant {
        declaration: ops.pos_one,
        levels: Vec::new(),
    });
    for bit in bits.into_iter().rev() {
        let ctor = arena.insert(Term::Constant {
            declaration: if bit { ops.pos_x1 } else { ops.pos_x0 },
            levels: Vec::new(),
        });
        term = arena.insert(Term::Apply {
            function: ctor,
            argument: term,
        });
    }
    term
}

/// Build a closed `BinInt` literal term for any signed `i128` (`neg`, `mag`).
pub fn bin_int_literal(arena: &mut TermArena, ops: BinaryOps, neg: bool, mag: u128) -> TermHandle {
    if mag == 0 {
        return arena.insert(Term::Constant {
            declaration: ops.bin_zero,
            levels: Vec::new(),
        });
    }
    let p = bin_pos_literal(arena, ops, mag);
    let ctor = arena.insert(Term::Constant {
        declaration: if neg {
            ops.bin_neg_ctor
        } else {
            ops.bin_pos_ctor
        },
        levels: Vec::new(),
    });
    arena.insert(Term::Apply {
        function: ctor,
        argument: p,
    })
}

/// Emit `Cmp3`, `BinPos`, `BinInt`, and their O(bits) comparison operators.
pub(super) fn emit_binary_ops(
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

/// Helper: pattern-match on `y : BinPos` without using the recursive IH.
fn pos_case(
    b: &Builder<'_>,
    ops: BinaryOps,
    motive: TermHandle,
    scrutinee: TermHandle,
    c_one: impl FnOnce(&Builder<'_>) -> TermHandle,
    c_x0: impl FnOnce(&Builder<'_>, TermHandle) -> TermHandle,
    c_x1: impl FnOnce(&Builder<'_>, TermHandle) -> TermHandle,
) -> TermHandle {
    let p = b.c0(ops.bin_pos);
    let rec = b.c_level(ops.pos_rec, 0);
    let b1 = c_one(b);
    let b0 = b.lam("_pc_y0", p, |b| {
        let y0 = b.var("_pc_y0");
        let ih_ty = b.apps(b.shift(motive, 0, 1), &[y0]);
        b.lam("_pc_ih0", ih_ty, |b| c_x0(b, b.var("_pc_y0")))
    });
    let bx1 = b.lam("_pc_y1", p, |b| {
        let y1 = b.var("_pc_y1");
        let ih_ty = b.apps(b.shift(motive, 0, 1), &[y1]);
        b.lam("_pc_ih1", ih_ty, |b| c_x1(b, b.var("_pc_y1")))
    });
    b.apps(rec, &[motive, b1, b0, bx1, scrutinee])
}

/// Emit checked order and equality theorems for `BinPos` and `BinInt` with zero assumptions.
pub(super) fn emit_binary_order_laws(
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
        |b| {
            let c = b.c0(cmp3);
            b.pi("x", c, |b| {
                let x = b.var("x");
                b.arrow(
                    b.id(b.two(), b.app1(cmp3_is_eq, x), b.two_one()),
                    b.id(c, x, b.c0(cmp_eq)),
                )
            })
        },
        |b| {
            let c = b.c0(cmp3);
            let rec = b.c_level(cmp3_rec, 0);
            b.lam("x", c, |b| {
                let m = b.lam("x_", c, |b| {
                    let x_ = b.var("x_");
                    b.arrow(
                        b.id(b.two(), b.app1(cmp3_is_eq, x_), b.two_one()),
                        b.id(c, x_, b.c0(cmp_eq)),
                    )
                });
                let blt = b.lam("h", b.id(b.two(), b.two_zero(), b.two_one()), |b| {
                    two_disc(b, false, b.id(c, b.c0(cmp_lt), b.c0(cmp_eq)), b.var("h"))
                });
                let beq = b.lam("_h", b.id(b.two(), b.two_one(), b.two_one()), |b| {
                    b.refl(c, b.c0(cmp_eq))
                });
                let bgt = b.lam("h", b.id(b.two(), b.two_zero(), b.two_one()), |b| {
                    two_disc(b, false, b.id(c, b.c0(cmp_gt), b.c0(cmp_eq)), b.var("h"))
                });
                b.apps(rec, &[m, blt, beq, bgt, b.var("x")])
            })
        },
    )?;

    // 2. cmp3_is_lt_true : Π(x : Cmp3). Id Two (cmp3_is_lt x) One -> Id Cmp3 x CLt
    let cmp3_is_lt_true = push_def(
        arena,
        declarations,
        |b| {
            let c = b.c0(cmp3);
            b.pi("x", c, |b| {
                let x = b.var("x");
                b.arrow(
                    b.id(b.two(), b.app1(cmp3_is_lt, x), b.two_one()),
                    b.id(c, x, b.c0(cmp_lt)),
                )
            })
        },
        |b| {
            let c = b.c0(cmp3);
            let rec = b.c_level(cmp3_rec, 0);
            b.lam("x", c, |b| {
                let m = b.lam("x_", c, |b| {
                    let x_ = b.var("x_");
                    b.arrow(
                        b.id(b.two(), b.app1(cmp3_is_lt, x_), b.two_one()),
                        b.id(c, x_, b.c0(cmp_lt)),
                    )
                });
                let blt = b.lam("_h", b.id(b.two(), b.two_one(), b.two_one()), |b| {
                    b.refl(c, b.c0(cmp_lt))
                });
                let beq = b.lam("h", b.id(b.two(), b.two_zero(), b.two_one()), |b| {
                    two_disc(b, false, b.id(c, b.c0(cmp_eq), b.c0(cmp_lt)), b.var("h"))
                });
                let bgt = b.lam("h", b.id(b.two(), b.two_zero(), b.two_one()), |b| {
                    two_disc(b, false, b.id(c, b.c0(cmp_gt), b.c0(cmp_lt)), b.var("h"))
                });
                b.apps(rec, &[m, blt, beq, bgt, b.var("x")])
            })
        },
    )?;

    // 3. pos_cmp_acc_refl : Π(a : BinPos) (acc : Cmp3). Id Cmp3 (pos_cmp_acc a a acc) acc
    let pos_cmp_acc_refl = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            b.pi("a", p, |b| {
                b.pi("acc", c, |b| {
                    let a = b.var("a");
                    let acc = b.var("acc");
                    b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, a, acc]), acc)
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let rec = b.c_level(pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("a_", p, |b| {
                    b.pi("acc", c, |b| {
                        let a_ = b.var("a_");
                        let acc = b.var("acc");
                        b.id(c, b.apps(b.c0(pos_cmp_acc), &[a_, a_, acc]), acc)
                    })
                });
                let c1 = b.lam("acc", c, |b| b.refl(c, b.var("acc")));
                let c0 = b.lam("a'", p, |b| {
                    let ih_ty = b.pi("acc", c, |b| {
                        let a = b.var("a'");
                        let acc = b.var("acc");
                        b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, a, acc]), acc)
                    });
                    b.lam("ih", ih_ty, |b| b.var("ih"))
                });
                let cx1 = b.lam("a'", p, |b| {
                    let ih_ty = b.pi("acc", c, |b| {
                        let a = b.var("a'");
                        let acc = b.var("acc");
                        b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, a, acc]), acc)
                    });
                    b.lam("ih", ih_ty, |b| b.var("ih"))
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // 4. pos_cmp_acc_eq_spec :
    //    Π(a b : BinPos) (acc : Cmp3). Id Cmp3 (pos_cmp_acc a b acc) CEq -> Σ(_ : Id BinPos a b). Id Cmp3 acc CEq
    let pos_cmp_acc_eq_spec = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("acc", c, |b| {
                        let a = b.var("a");
                        let bv = b.var("b");
                        let acc = b.var("acc");
                        let h = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, acc]), b.c0(cmp_eq));
                        let res = b.sigma("_e", b.id(p, a, bv), |b| {
                            b.id(c, b.var("acc"), b.c0(cmp_eq))
                        });
                        b.arrow(h, res)
                    })
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let rec = b.c_level(pos_rec, 0);
            let goal_of = |b: &Builder<'_>, a: TermHandle, bv: TermHandle, acc: TermHandle| {
                b.sigma("_e", b.id(p, a, bv), |b| {
                    b.id(c, b.shift(acc, 0, 1), b.c0(cmp_eq))
                })
            };
            let motive_a = b.lam("a_", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("acc", c, |b| {
                        let a_ = b.var("a_");
                        let bv = b.var("b");
                        let acc = b.var("acc");
                        let h = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a_, bv, acc]), b.c0(cmp_eq));
                        b.arrow(h, goal_of(b, a_, bv, acc))
                    })
                })
            });
            // a = POne
            let c1 = b.lam("b", p, |b| {
                let mb = b.lam("b_", p, |b| {
                    b.pi("acc", c, |b| {
                        let b_ = b.var("b_");
                        let acc = b.var("acc");
                        let h = b.id(
                            c,
                            b.apps(b.c0(pos_cmp_acc), &[b.c0(pos_one), b_, acc]),
                            b.c0(cmp_eq),
                        );
                        b.arrow(h, goal_of(b, b.c0(pos_one), b_, acc))
                    })
                });
                pos_case(
                    b,
                    ops,
                    mb,
                    b.var("b"),
                    |b| {
                        b.lam("acc", c, |b| {
                            let acc = b.var("acc");
                            b.lam("h", b.id(c, acc, b.c0(cmp_eq)), |b| {
                                let acc = b.var("acc");
                                b.ascribe(
                                    goal_of(b, b.c0(pos_one), b.c0(pos_one), acc),
                                    b.pair(b.refl(p, b.c0(pos_one)), b.var("h")),
                                )
                            })
                        })
                    },
                    |b, b0| {
                        b.lam("acc", c, |b| {
                            b.lam("h", b.id(c, b.c0(cmp_lt), b.c0(cmp_eq)), |b| {
                                let b0_ = b.shift(b0, 0, 2);
                                let g =
                                    goal_of(b, b.c0(pos_one), b.app1(pos_x0, b0_), b.var("acc"));
                                cmp3_disc(b, ops, 0, 1, g, b.var("h"))
                            })
                        })
                    },
                    |b, b1| {
                        b.lam("acc", c, |b| {
                            b.lam("h", b.id(c, b.c0(cmp_lt), b.c0(cmp_eq)), |b| {
                                let b1_ = b.shift(b1, 0, 2);
                                let g =
                                    goal_of(b, b.c0(pos_one), b.app1(pos_x1, b1_), b.var("acc"));
                                cmp3_disc(b, ops, 0, 1, g, b.var("h"))
                            })
                        })
                    },
                )
            });
            // Helper for a = PX0 a' (bit=false) and a = PX1 a' (bit=true)
            let step_branch = |b: &Builder<'_>, bit: bool| {
                let ctor_a = if bit { pos_x1 } else { pos_x0 };
                b.lam("a'", p, |b| {
                    let ih_ty = b.pi("b", p, |b| {
                        b.pi("acc", c, |b| {
                            let a = b.var("a'");
                            let bv = b.var("b");
                            let acc = b.var("acc");
                            let h = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, acc]), b.c0(cmp_eq));
                            b.arrow(h, goal_of(b, a, bv, acc))
                        })
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("b", p, |b| {
                            let mb = b.lam("b_", p, |b| {
                                b.pi("acc", c, |b| {
                                    let xa = b.app1(ctor_a, b.var("a'"));
                                    let b_ = b.var("b_");
                                    let acc = b.var("acc");
                                    let h = b.id(
                                        c,
                                        b.apps(b.c0(pos_cmp_acc), &[xa, b_, acc]),
                                        b.c0(cmp_eq),
                                    );
                                    b.arrow(h, goal_of(b, xa, b_, acc))
                                })
                            });
                            pos_case(
                                b,
                                ops,
                                mb,
                                b.var("b"),
                                // b = POne => cmp = CGt != CEq
                                |b| {
                                    b.lam("acc", c, |b| {
                                        b.lam("h", b.id(c, b.c0(cmp_gt), b.c0(cmp_eq)), |b| {
                                            let xa = b.app1(ctor_a, b.var("a'"));
                                            let g = goal_of(b, xa, b.c0(pos_one), b.var("acc"));
                                            cmp3_disc(b, ops, 2, 1, g, b.var("h"))
                                        })
                                    })
                                },
                                // b = PX0 b'
                                |b, b0| {
                                    b.lam("acc", c, |b| {
                                        let a = b.var("a'");
                                        let b0_ = b.shift(b0, 0, 1);
                                        let acc = b.var("acc");
                                        let rec_acc = if bit { b.c0(cmp_gt) } else { acc };
                                        let h_ty = b.id(
                                            c,
                                            b.apps(b.c0(pos_cmp_acc), &[a, b0_, rec_acc]),
                                            b.c0(cmp_eq),
                                        );
                                        b.lam("h", h_ty, |b| {
                                            let a = b.var("a'");
                                            let b0_ = b.shift(b0, 0, 2);
                                            let acc = b.var("acc");
                                            let rec_acc = if bit { b.c0(cmp_gt) } else { acc };
                                            let res =
                                                b.apps(b.var("ih"), &[b0_, rec_acc, b.var("h")]);
                                            let xa = b.app1(ctor_a, a);
                                            let xb = b.app1(pos_x0, b0_);
                                            let g = goal_of(b, xa, xb, acc);
                                            if bit {
                                                // snd res : Id Cmp3 CGt CEq -> absurd!
                                                cmp3_disc(b, ops, 2, 1, g, b.snd(res))
                                            } else {
                                                let eq_ab = b.fst(res);
                                                let f =
                                                    b.lam("_z", p, |b| b.app1(pos_x0, b.var("_z")));
                                                let eq_x = b.cong(p, p, f, a, b0_, eq_ab);
                                                b.ascribe(g, b.pair(eq_x, b.snd(res)))
                                            }
                                        })
                                    })
                                },
                                // b = PX1 b'
                                |b, b1| {
                                    b.lam("acc", c, |b| {
                                        let a = b.var("a'");
                                        let b1_ = b.shift(b1, 0, 1);
                                        let acc = b.var("acc");
                                        let rec_acc = if bit { acc } else { b.c0(cmp_lt) };
                                        let h_ty = b.id(
                                            c,
                                            b.apps(b.c0(pos_cmp_acc), &[a, b1_, rec_acc]),
                                            b.c0(cmp_eq),
                                        );
                                        b.lam("h", h_ty, |b| {
                                            let a = b.var("a'");
                                            let b1_ = b.shift(b1, 0, 2);
                                            let acc = b.var("acc");
                                            let rec_acc = if bit { acc } else { b.c0(cmp_lt) };
                                            let res =
                                                b.apps(b.var("ih"), &[b1_, rec_acc, b.var("h")]);
                                            let xa = b.app1(ctor_a, a);
                                            let xb = b.app1(pos_x1, b1_);
                                            let g = goal_of(b, xa, xb, acc);
                                            if !bit {
                                                // snd res : Id Cmp3 CLt CEq -> absurd!
                                                cmp3_disc(b, ops, 0, 1, g, b.snd(res))
                                            } else {
                                                let eq_ab = b.fst(res);
                                                let f =
                                                    b.lam("_z", p, |b| b.app1(pos_x1, b.var("_z")));
                                                let eq_x = b.cong(p, p, f, a, b1_, eq_ab);
                                                b.ascribe(g, b.pair(eq_x, b.snd(res)))
                                            }
                                        })
                                    })
                                },
                            )
                        })
                    })
                })
            };
            let c0 = step_branch(b, false);
            let cx1 = step_branch(b, true);
            b.lam("a", p, |b| {
                b.apps(rec, &[motive_a, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // 5. pos_cmp_acc_flip :
    //    Π(a b : BinPos) (acc : Cmp3).
    //      Id Cmp3 (pos_cmp_acc b a (cmp3_flip acc)) (cmp3_flip (pos_cmp_acc a b acc))
    let pos_cmp_acc_flip = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("acc", c, |b| {
                        let a = b.var("a");
                        let bv = b.var("b");
                        let acc = b.var("acc");
                        let lhs = b.apps(b.c0(pos_cmp_acc), &[bv, a, b.app1(cmp3_flip, acc)]);
                        let rhs = b.app1(cmp3_flip, b.apps(b.c0(pos_cmp_acc), &[a, bv, acc]));
                        b.id(c, lhs, rhs)
                    })
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let rec = b.c_level(pos_rec, 0);
            let motive_a = b.lam("a_", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("acc", c, |b| {
                        let a_ = b.var("a_");
                        let bv = b.var("b");
                        let acc = b.var("acc");
                        let lhs = b.apps(b.c0(pos_cmp_acc), &[bv, a_, b.app1(cmp3_flip, acc)]);
                        let rhs = b.app1(cmp3_flip, b.apps(b.c0(pos_cmp_acc), &[a_, bv, acc]));
                        b.id(c, lhs, rhs)
                    })
                })
            });
            let c1 = b.lam("b", p, |b| {
                let mb = b.lam("b_", p, |b| {
                    b.pi("acc", c, |b| {
                        let b_ = b.var("b_");
                        let acc = b.var("acc");
                        let lhs = b.apps(
                            b.c0(pos_cmp_acc),
                            &[b_, b.c0(pos_one), b.app1(cmp3_flip, acc)],
                        );
                        let rhs = b.app1(
                            cmp3_flip,
                            b.apps(b.c0(pos_cmp_acc), &[b.c0(pos_one), b_, acc]),
                        );
                        b.id(c, lhs, rhs)
                    })
                });
                pos_case(
                    b,
                    ops,
                    mb,
                    b.var("b"),
                    |b| b.lam("acc", c, |b| b.refl(c, b.app1(cmp3_flip, b.var("acc")))),
                    |b, _| b.lam("acc", c, |b| b.refl(c, b.c0(cmp_gt))),
                    |b, _| b.lam("acc", c, |b| b.refl(c, b.c0(cmp_gt))),
                )
            });
            let step_branch = |b: &Builder<'_>, bit: bool| {
                let ctor_a = if bit { pos_x1 } else { pos_x0 };
                b.lam("a'", p, |b| {
                    let ih_ty = b.pi("b", p, |b| {
                        b.pi("acc", c, |b| {
                            let a = b.var("a'");
                            let bv = b.var("b");
                            let acc = b.var("acc");
                            let lhs = b.apps(b.c0(pos_cmp_acc), &[bv, a, b.app1(cmp3_flip, acc)]);
                            let rhs = b.app1(cmp3_flip, b.apps(b.c0(pos_cmp_acc), &[a, bv, acc]));
                            b.id(c, lhs, rhs)
                        })
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("b", p, |b| {
                            let mb = b.lam("b_", p, |b| {
                                b.pi("acc", c, |b| {
                                    let xa = b.app1(ctor_a, b.var("a'"));
                                    let b_ = b.var("b_");
                                    let acc = b.var("acc");
                                    let lhs = b
                                        .apps(b.c0(pos_cmp_acc), &[b_, xa, b.app1(cmp3_flip, acc)]);
                                    let rhs = b
                                        .app1(cmp3_flip, b.apps(b.c0(pos_cmp_acc), &[xa, b_, acc]));
                                    b.id(c, lhs, rhs)
                                })
                            });
                            pos_case(
                                b,
                                ops,
                                mb,
                                b.var("b"),
                                |b| b.lam("acc", c, |b| b.refl(c, b.c0(cmp_lt))),
                                |b, b0| {
                                    b.lam("acc", c, |b| {
                                        let b0_ = b.shift(b0, 0, 1);
                                        let rec_acc = if bit { b.c0(cmp_gt) } else { b.var("acc") };
                                        b.apps(b.var("ih"), &[b0_, rec_acc])
                                    })
                                },
                                |b, b1| {
                                    b.lam("acc", c, |b| {
                                        let b1_ = b.shift(b1, 0, 1);
                                        let rec_acc = if bit { b.var("acc") } else { b.c0(cmp_lt) };
                                        b.apps(b.var("ih"), &[b1_, rec_acc])
                                    })
                                },
                            )
                        })
                    })
                })
            };
            let c0 = step_branch(b, false);
            let cx1 = step_branch(b, true);
            b.lam("a", p, |b| {
                b.apps(rec, &[motive_a, c1, c0, cx1, b.var("a")])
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
    let pos_cmp_acc_mono = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("acc1", c, |b| {
                        b.pi("acc2", c, |b| {
                            let a = b.var("a");
                            let bv = b.var("b");
                            let a1 = b.var("acc1");
                            let a2 = b.var("acc2");
                            let h = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, a1]), b.c0(cmp_lt));
                            let imp = b.arrow(b.id(c, a1, b.c0(cmp_lt)), b.id(c, a2, b.c0(cmp_lt)));
                            let concl =
                                b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, a2]), b.c0(cmp_lt));
                            b.arrow(h, b.arrow(imp, concl))
                        })
                    })
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let rec = b.c_level(pos_rec, 0);
            let body_ty = |b: &Builder<'_>, a: TermHandle, bv: TermHandle| {
                b.pi("acc1", c, |b| {
                    b.pi("acc2", c, |b| {
                        let a = b.shift(a, 0, 2);
                        let bv = b.shift(bv, 0, 2);
                        let a1 = b.var("acc1");
                        let a2 = b.var("acc2");
                        let h = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, a1]), b.c0(cmp_lt));
                        let imp = b.arrow(b.id(c, a1, b.c0(cmp_lt)), b.id(c, a2, b.c0(cmp_lt)));
                        let concl = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, a2]), b.c0(cmp_lt));
                        b.arrow(h, b.arrow(imp, concl))
                    })
                })
            };
            let motive_a = b.lam("a_", p, |b| {
                b.pi("b", p, |b| body_ty(b, b.var("a_"), b.var("b")))
            });
            let c1 = b.lam("b", p, |b| {
                let mb = b.lam("b_", p, |b| body_ty(b, b.c0(pos_one), b.var("b_")));
                pos_case(
                    b,
                    ops,
                    mb,
                    b.var("b"),
                    |b| {
                        b.lam("acc1", c, |b| {
                            b.lam("acc2", c, |b| {
                                let a1 = b.var("acc1");
                                b.lam("h", b.id(c, a1, b.c0(cmp_lt)), |b| {
                                    let imp = b.arrow(
                                        b.id(c, b.var("acc1"), b.c0(cmp_lt)),
                                        b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                    );
                                    b.lam("imp", imp, |b| b.apps(b.var("imp"), &[b.var("h")]))
                                })
                            })
                        })
                    },
                    |b, _| {
                        b.lam("acc1", c, |b| {
                            b.lam("acc2", c, |b| {
                                b.lam("h", b.id(c, b.c0(cmp_lt), b.c0(cmp_lt)), |b| {
                                    let imp = b.arrow(
                                        b.id(c, b.var("acc1"), b.c0(cmp_lt)),
                                        b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                    );
                                    b.lam("_imp", imp, |b| b.refl(c, b.c0(cmp_lt)))
                                })
                            })
                        })
                    },
                    |b, _| {
                        b.lam("acc1", c, |b| {
                            b.lam("acc2", c, |b| {
                                b.lam("h", b.id(c, b.c0(cmp_lt), b.c0(cmp_lt)), |b| {
                                    let imp = b.arrow(
                                        b.id(c, b.var("acc1"), b.c0(cmp_lt)),
                                        b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                    );
                                    b.lam("_imp", imp, |b| b.refl(c, b.c0(cmp_lt)))
                                })
                            })
                        })
                    },
                )
            });
            let step_branch = |b: &Builder<'_>, bit: bool| {
                let ctor_a = if bit { pos_x1 } else { pos_x0 };
                b.lam("a'", p, |b| {
                    let ih_ty = b.pi("b", p, |b| body_ty(b, b.var("a'"), b.var("b")));
                    b.lam("ih", ih_ty, |b| {
                        b.lam("b", p, |b| {
                            let mb = b.lam("b_", p, |b| {
                                body_ty(b, b.app1(ctor_a, b.var("a'")), b.var("b_"))
                            });
                            pos_case(
                                b,
                                ops,
                                mb,
                                b.var("b"),
                                // b = POne => h : Id Cmp3 CGt CLt
                                |b| {
                                    b.lam("acc1", c, |b| {
                                        b.lam("acc2", c, |b| {
                                            b.lam("h", b.id(c, b.c0(cmp_gt), b.c0(cmp_lt)), |b| {
                                                let imp = b.arrow(
                                                    b.id(c, b.var("acc1"), b.c0(cmp_lt)),
                                                    b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                                );
                                                b.lam("_imp", imp, |b| b.var("h"))
                                            })
                                        })
                                    })
                                },
                                // b = PX0 b'
                                |b, b0| {
                                    b.lam("acc1", c, |b| {
                                        b.lam("acc2", c, |b| {
                                            let b0_ = b.shift(b0, 0, 2);
                                            if !bit {
                                                b.apps(
                                                    b.var("ih"),
                                                    &[b0_, b.var("acc1"), b.var("acc2")],
                                                )
                                            } else {
                                                let a = b.var("a'");
                                                let h_ty = b.id(
                                                    c,
                                                    b.apps(
                                                        b.c0(pos_cmp_acc),
                                                        &[a, b0_, b.c0(cmp_gt)],
                                                    ),
                                                    b.c0(cmp_lt),
                                                );
                                                b.lam("h", h_ty, |b| {
                                                    let imp = b.arrow(
                                                        b.id(c, b.var("acc1"), b.c0(cmp_lt)),
                                                        b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                                    );
                                                    b.lam("_imp", imp, |b| b.var("h"))
                                                })
                                            }
                                        })
                                    })
                                },
                                // b = PX1 b'
                                |b, b1| {
                                    b.lam("acc1", c, |b| {
                                        b.lam("acc2", c, |b| {
                                            let b1_ = b.shift(b1, 0, 2);
                                            if bit {
                                                b.apps(
                                                    b.var("ih"),
                                                    &[b1_, b.var("acc1"), b.var("acc2")],
                                                )
                                            } else {
                                                let a = b.var("a'");
                                                let h_ty = b.id(
                                                    c,
                                                    b.apps(
                                                        b.c0(pos_cmp_acc),
                                                        &[a, b1_, b.c0(cmp_lt)],
                                                    ),
                                                    b.c0(cmp_lt),
                                                );
                                                b.lam("h", h_ty, |b| {
                                                    let imp = b.arrow(
                                                        b.id(c, b.var("acc1"), b.c0(cmp_lt)),
                                                        b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                                    );
                                                    b.lam("_imp", imp, |b| b.var("h"))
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
            let c0 = step_branch(b, false);
            let cx1 = step_branch(b, true);
            b.lam("a", p, |b| {
                b.apps(rec, &[motive_a, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // Helper closures for using `pos_cmp_acc_mono`:
    //   strict_to_any(a, b, acc2, h : pos_cmp_acc a b CEq = CLt) -> pos_cmp_acc a b acc2 = CLt
    //   gt_to_any(a, b, acc2, h : pos_cmp_acc a b CGt = CLt) -> pos_cmp_acc a b acc2 = CLt
    let lift_non_lt_acc = |b: &Builder<'_>,
                           a: TermHandle,
                           bv: TermHandle,
                           src_tag: u8, // 1=CEq, 2=CGt
                           dst: TermHandle,
                           h: TermHandle| {
        let c = b.c0(cmp3);
        let src = if src_tag == 1 {
            b.c0(cmp_eq)
        } else {
            b.c0(cmp_gt)
        };
        let imp = b.lam("_abs", b.id(c, src, b.c0(cmp_lt)), |b| {
            let dst1 = b.shift(dst, 0, 1);
            cmp3_disc(
                b,
                ops,
                src_tag,
                0,
                b.id(c, dst1, b.c0(cmp_lt)),
                b.var("_abs"),
            )
        });
        b.apps(b.c0(pos_cmp_acc_mono), &[a, bv, src, dst, h, imp])
    };

    // 7. pos_cmp_acc_trans :
    //    Π(a b c : BinPos) (acc1 acc2 acc3 : Cmp3).
    //      Id Cmp3 (pos_cmp_acc a b acc1) CLt ->
    //      Id Cmp3 (pos_cmp_acc b c acc2) CLt ->
    //      (Id Cmp3 acc1 CLt -> Id Cmp3 acc2 CLt -> Id Cmp3 acc3 CLt) ->
    //      Id Cmp3 (pos_cmp_acc a c acc3) CLt
    //    One single structural induction proves all four transitivity laws (<=&<=, <&<=, <=&<, <&<)!
    let pos_cmp_acc_trans = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("c", p, |b| {
                        b.pi("acc1", c, |b| {
                            b.pi("acc2", c, |b| {
                                b.pi("acc3", c, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b");
                                    let cv = b.var("c");
                                    let a1 = b.var("acc1");
                                    let a2 = b.var("acc2");
                                    let a3 = b.var("acc3");
                                    let h1 = b.id(
                                        c,
                                        b.apps(b.c0(pos_cmp_acc), &[a, bv, a1]),
                                        b.c0(cmp_lt),
                                    );
                                    let h2 = b.id(
                                        c,
                                        b.apps(b.c0(pos_cmp_acc), &[bv, cv, a2]),
                                        b.c0(cmp_lt),
                                    );
                                    let comb = b.arrow(
                                        b.id(c, a1, b.c0(cmp_lt)),
                                        b.arrow(
                                            b.id(c, a2, b.c0(cmp_lt)),
                                            b.id(c, a3, b.c0(cmp_lt)),
                                        ),
                                    );
                                    let concl = b.id(
                                        c,
                                        b.apps(b.c0(pos_cmp_acc), &[a, cv, a3]),
                                        b.c0(cmp_lt),
                                    );
                                    b.arrow(h1, b.arrow(h2, b.arrow(comb, concl)))
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let rec = b.c_level(pos_rec, 0);
            let tail_ty = |b: &Builder<'_>, a: TermHandle, bv: TermHandle, cv: TermHandle| {
                b.pi("acc1", c, |b| {
                    b.pi("acc2", c, |b| {
                        b.pi("acc3", c, |b| {
                            let a = b.shift(a, 0, 3);
                            let bv = b.shift(bv, 0, 3);
                            let cv = b.shift(cv, 0, 3);
                            let a1 = b.var("acc1");
                            let a2 = b.var("acc2");
                            let a3 = b.var("acc3");
                            let h1 = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, a1]), b.c0(cmp_lt));
                            let h2 =
                                b.id(c, b.apps(b.c0(pos_cmp_acc), &[bv, cv, a2]), b.c0(cmp_lt));
                            let comb = b.arrow(
                                b.id(c, a1, b.c0(cmp_lt)),
                                b.arrow(b.id(c, a2, b.c0(cmp_lt)), b.id(c, a3, b.c0(cmp_lt))),
                            );
                            let concl =
                                b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, cv, a3]), b.c0(cmp_lt));
                            b.arrow(h1, b.arrow(h2, b.arrow(comb, concl)))
                        })
                    })
                })
            };
            let abs_lam =
                |b: &Builder<'_>, a: TermHandle, bv: TermHandle, cv: TermHandle, which: u8| {
                    // which=0: concl is CLt = CLt (refl); which=1: h1 is CGt = CLt; which=2: h2 is CGt = CLt
                    b.lam("acc1", c, |b| {
                        b.lam("acc2", c, |b| {
                            b.lam("acc3", c, |b| {
                                let a = b.shift(a, 0, 3);
                                let bv = b.shift(bv, 0, 3);
                                let cv = b.shift(cv, 0, 3);
                                let a1 = b.var("acc1");
                                let a2 = b.var("acc2");
                                let a3 = b.var("acc3");
                                let h1_ty =
                                    b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, a1]), b.c0(cmp_lt));
                                let h2_ty =
                                    b.id(c, b.apps(b.c0(pos_cmp_acc), &[bv, cv, a2]), b.c0(cmp_lt));
                                let comb_ty = b.arrow(
                                    b.id(c, a1, b.c0(cmp_lt)),
                                    b.arrow(b.id(c, a2, b.c0(cmp_lt)), b.id(c, a3, b.c0(cmp_lt))),
                                );
                                b.lam("h1", h1_ty, |b| {
                                    b.lam("h2", b.shift(h2_ty, 0, 1), |b| {
                                        b.lam("comb", b.shift(comb_ty, 0, 2), |b| {
                                            let a = b.shift(a, 0, 3);
                                            let cv = b.shift(cv, 0, 3);
                                            let g = b.id(
                                                c,
                                                b.apps(b.c0(pos_cmp_acc), &[a, cv, b.var("acc3")]),
                                                b.c0(cmp_lt),
                                            );
                                            match which {
                                                0 => b.refl(c, b.c0(cmp_lt)),
                                                1 => cmp3_disc(b, ops, 2, 0, g, b.var("h1")),
                                                _ => cmp3_disc(b, ops, 2, 0, g, b.var("h2")),
                                            }
                                        })
                                    })
                                })
                            })
                        })
                    })
                };

            let motive_a = b.lam("a_", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("c", p, |b| tail_ty(b, b.var("a_"), b.var("b"), b.var("c")))
                })
            });

            // a = POne
            let c1 = b.lam("b", p, |b| {
                let mb = b.lam("b_", p, |b| {
                    b.pi("c", p, |b| {
                        tail_ty(b, b.c0(pos_one), b.var("b_"), b.var("c"))
                    })
                });
                pos_case(
                    b,
                    ops,
                    mb,
                    b.var("b"),
                    // a = POne, b = POne
                    |b| {
                        b.lam("c", p, |b| {
                            let mc = b.lam("c_", p, |b| {
                                tail_ty(b, b.c0(pos_one), b.c0(pos_one), b.var("c_"))
                            });
                            pos_case(
                                b,
                                ops,
                                mc,
                                b.var("c"),
                                // c = POne: acc1 = CLt, acc2 = CLt -> comb h1 h2
                                |b| {
                                    b.lam("acc1", c, |b| {
                                        b.lam("acc2", c, |b| {
                                            b.lam("acc3", c, |b| {
                                                let a1 = b.var("acc1");
                                                let a2 = b.var("acc2");
                                                let a3 = b.var("acc3");
                                                let comb_ty = b.arrow(
                                                    b.id(c, a1, b.c0(cmp_lt)),
                                                    b.arrow(
                                                        b.id(c, a2, b.c0(cmp_lt)),
                                                        b.id(c, a3, b.c0(cmp_lt)),
                                                    ),
                                                );
                                                b.lam("h1", b.id(c, a1, b.c0(cmp_lt)), |b| {
                                                    b.lam(
                                                        "h2",
                                                        b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                                        |b| {
                                                            b.lam(
                                                                "comb",
                                                                b.shift(comb_ty, 0, 2),
                                                                |b| {
                                                                    b.apps(
                                                                        b.var("comb"),
                                                                        &[b.var("h1"), b.var("h2")],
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
                                |b, c0| {
                                    abs_lam(b, b.c0(pos_one), b.c0(pos_one), b.app1(pos_x0, c0), 0)
                                },
                                // c = PX1 c' => CLt = CLt
                                |b, c1| {
                                    abs_lam(b, b.c0(pos_one), b.c0(pos_one), b.app1(pos_x1, c1), 0)
                                },
                            )
                        })
                    },
                    // a = POne, b = PX0 b'
                    |b, b0| {
                        b.lam("c", p, |b| {
                            let xb = b.app1(pos_x0, b.shift(b0, 0, 1));
                            let mc = b.lam("c_", p, |b| {
                                tail_ty(b, b.c0(pos_one), b.shift(xb, 0, 1), b.var("c_"))
                            });
                            pos_case(
                                b,
                                ops,
                                mc,
                                b.var("c"),
                                |b| abs_lam(b, b.c0(pos_one), xb, b.c0(pos_one), 2),
                                |b, c0| {
                                    abs_lam(
                                        b,
                                        b.c0(pos_one),
                                        b.shift(xb, 0, 2),
                                        b.app1(pos_x0, c0),
                                        0,
                                    )
                                },
                                |b, c1| {
                                    abs_lam(
                                        b,
                                        b.c0(pos_one),
                                        b.shift(xb, 0, 2),
                                        b.app1(pos_x1, c1),
                                        0,
                                    )
                                },
                            )
                        })
                    },
                    // a = POne, b = PX1 b'
                    |b, b1| {
                        b.lam("c", p, |b| {
                            let xb = b.app1(pos_x1, b.shift(b1, 0, 1));
                            let mc = b.lam("c_", p, |b| {
                                tail_ty(b, b.c0(pos_one), b.shift(xb, 0, 1), b.var("c_"))
                            });
                            pos_case(
                                b,
                                ops,
                                mc,
                                b.var("c"),
                                |b| abs_lam(b, b.c0(pos_one), xb, b.c0(pos_one), 2),
                                |b, c0| {
                                    abs_lam(
                                        b,
                                        b.c0(pos_one),
                                        b.shift(xb, 0, 2),
                                        b.app1(pos_x0, c0),
                                        0,
                                    )
                                },
                                |b, c1| {
                                    abs_lam(
                                        b,
                                        b.c0(pos_one),
                                        b.shift(xb, 0, 2),
                                        b.app1(pos_x1, c1),
                                        0,
                                    )
                                },
                            )
                        })
                    },
                )
            });

            // Helper for a = PX(bit_a) a'
            let step_a = |b: &Builder<'_>, bit_a: bool| {
                let ctor_a = if bit_a { pos_x1 } else { pos_x0 };
                b.lam("a'", p, |b| {
                    let ih_ty = b.pi("b", p, |b| {
                        b.pi("c", p, |b| tail_ty(b, b.var("a'"), b.var("b"), b.var("c")))
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("b", p, |b| {
                            let mb = b.lam("b_", p, |b| {
                                b.pi("c", p, |b| {
                                    tail_ty(b, b.app1(ctor_a, b.var("a'")), b.var("b_"), b.var("c"))
                                })
                            });
                            pos_case(
                                b,
                                ops,
                                mb,
                                b.var("b"),
                                // b = POne => h1 : CGt = CLt
                                |b| {
                                    b.lam("c", p, |b| {
                                        abs_lam(
                                            b,
                                            b.app1(ctor_a, b.var("a'")),
                                            b.c0(pos_one),
                                            b.var("c"),
                                            1,
                                        )
                                    })
                                },
                                // b = PX0 b' (bit_b = false)
                                |b, b0| {
                                    let bit_b = false;
                                    let ctor_b = pos_x0;
                                    b.lam("c", p, |b| {
                                        let b0_ = b.shift(b0, 0, 1);
                                        let mc = b.lam("c_", p, |b| {
                                            tail_ty(
                                                b,
                                                b.app1(ctor_a, b.var("a'")),
                                                b.app1(ctor_b, b.shift(b0_, 0, 1)),
                                                b.var("c_"),
                                            )
                                        });
                                        let make_step_c = |b: &Builder<'_>, bit_c: bool, csub: TermHandle| {
                                            let ctor_c = if bit_c { pos_x1 } else { pos_x0 };
                                            let b0_c = b.shift(b0_, 0, 2);
                                            b.lam("acc1", c, |b| {
                                                b.lam("acc2", c, |b| {
                                                    b.lam("acc3", c, |b| {
                                                        let a = b.var("a'");
                                                        let bsub = b.shift(b0_c, 0, 3);
                                                        let csub = b.shift(csub, 0, 3);
                                                        let a1 = b.var("acc1");
                                                        let a2 = b.var("acc2");
                                                        let a3 = b.var("acc3");
                                                        let r1 = match (bit_a, bit_b) {
                                                            (false, true) => b.c0(cmp_lt),
                                                            (true, false) => b.c0(cmp_gt),
                                                            _ => a1,
                                                        };
                                                        let r2 = match (bit_b, bit_c) {
                                                            (false, true) => b.c0(cmp_lt),
                                                            (true, false) => b.c0(cmp_gt),
                                                            _ => a2,
                                                        };
                                                        let r3 = match (bit_a, bit_c) {
                                                            (false, true) => b.c0(cmp_lt),
                                                            (true, false) => b.c0(cmp_gt),
                                                            _ => a3,
                                                        };
                                                        let h1_ty = b.id(
                                                            c,
                                                            b.apps(
                                                                b.c0(pos_cmp_acc),
                                                                &[a, bsub, r1],
                                                            ),
                                                            b.c0(cmp_lt),
                                                        );
                                                        let h2_ty = b.id(
                                                            c,
                                                            b.apps(
                                                                b.c0(pos_cmp_acc),
                                                                &[bsub, csub, r2],
                                                            ),
                                                            b.c0(cmp_lt),
                                                        );
                                                        let comb_ty = b.arrow(
                                                            b.id(c, a1, b.c0(cmp_lt)),
                                                            b.arrow(
                                                                b.id(c, a2, b.c0(cmp_lt)),
                                                                b.id(c, a3, b.c0(cmp_lt)),
                                                            ),
                                                        );
                                                        b.lam("h1", h1_ty, |b| {
                                                            b.lam("h2", b.shift(h2_ty, 0, 1), |b| {
                                                                b.lam(
                                                                    "comb",
                                                                    b.shift(comb_ty, 0, 2),
                                                                    |b| {
                                                                        let bsub = b.shift(bsub, 0, 3);
                                                                        let csub = b.shift(csub, 0, 3);
                                                                        let r1 = b.shift(r1, 0, 3);
                                                                        let r2 = b.shift(r2, 0, 3);
                                                                        let r3 = b.shift(r3, 0, 3);
                                                                        let _ = ctor_c;
                                                                        let inner_comb = match (bit_a, bit_b, bit_c) {
                                                                            (false, false, false) | (true, true, true) => {
                                                                                b.var("comb")
                                                                            }
                                                                            (false, false, true) | (false, true, true) => {
                                                                                // r3 = CLt!
                                                                                b.lam("_p1", b.id(c, r1, b.c0(cmp_lt)), |b| {
                                                                                    b.lam("_p2", b.id(c, b.shift(r2, 0, 1), b.c0(cmp_lt)), |b| {
                                                                                        b.refl(c, b.c0(cmp_lt))
                                                                                    })
                                                                                })
                                                                            }
                                                                            (true, false, false) | (true, false, true) => {
                                                                                // r1 = CGt -> absurd!
                                                                                b.lam("p1", b.id(c, b.c0(cmp_gt), b.c0(cmp_lt)), |b| {
                                                                                    b.lam("_p2", b.id(c, b.shift(r2, 0, 1), b.c0(cmp_lt)), |b| {
                                                                                        cmp3_disc(b, ops, 2, 0, b.id(c, b.shift(r3, 0, 2), b.c0(cmp_lt)), b.var("p1"))
                                                                                    })
                                                                                })
                                                                            }
                                                                            (false, true, false) | (true, true, false) => {
                                                                                // r2 = CGt -> absurd!
                                                                                b.lam("_p1", b.id(c, r1, b.c0(cmp_lt)), |b| {
                                                                                    b.lam("p2", b.id(c, b.c0(cmp_gt), b.c0(cmp_lt)), |b| {
                                                                                        cmp3_disc(b, ops, 2, 0, b.id(c, b.shift(r3, 0, 2), b.c0(cmp_lt)), b.var("p2"))
                                                                                    })
                                                                                })
                                                                            }
                                                                        };
                                                                        b.apps(
                                                                            b.var("ih"),
                                                                            &[
                                                                                bsub,
                                                                                csub,
                                                                                r1,
                                                                                r2,
                                                                                r3,
                                                                                b.var("h1"),
                                                                                b.var("h2"),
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
                                            b,
                                            ops,
                                            mc,
                                            b.var("c"),
                                            |b| {
                                                abs_lam(
                                                    b,
                                                    b.app1(ctor_a, b.var("a'")),
                                                    b.app1(ctor_b, b0_),
                                                    b.c0(pos_one),
                                                    2,
                                                )
                                            },
                                            |b, c0| make_step_c(b, false, c0),
                                            |b, c1| make_step_c(b, true, c1),
                                        )
                                    })
                                },
                                // b = PX1 b' (bit_b = true)
                                |b, b1| {
                                    let bit_b = true;
                                    let ctor_b = pos_x1;
                                    b.lam("c", p, |b| {
                                        let b1_ = b.shift(b1, 0, 1);
                                        let mc = b.lam("c_", p, |b| {
                                            tail_ty(
                                                b,
                                                b.app1(ctor_a, b.var("a'")),
                                                b.app1(ctor_b, b.shift(b1_, 0, 1)),
                                                b.var("c_"),
                                            )
                                        });
                                        let make_step_c = |b: &Builder<'_>, bit_c: bool, csub: TermHandle| {
                                            let b1_c = b.shift(b1_, 0, 2);
                                            b.lam("acc1", c, |b| {
                                                b.lam("acc2", c, |b| {
                                                    b.lam("acc3", c, |b| {
                                                        let a = b.var("a'");
                                                        let bsub = b.shift(b1_c, 0, 3);
                                                        let csub = b.shift(csub, 0, 3);
                                                        let a1 = b.var("acc1");
                                                        let a2 = b.var("acc2");
                                                        let a3 = b.var("acc3");
                                                        let r1 = match (bit_a, bit_b) {
                                                            (false, true) => b.c0(cmp_lt),
                                                            (true, false) => b.c0(cmp_gt),
                                                            _ => a1,
                                                        };
                                                        let r2 = match (bit_b, bit_c) {
                                                            (false, true) => b.c0(cmp_lt),
                                                            (true, false) => b.c0(cmp_gt),
                                                            _ => a2,
                                                        };
                                                        let r3 = match (bit_a, bit_c) {
                                                            (false, true) => b.c0(cmp_lt),
                                                            (true, false) => b.c0(cmp_gt),
                                                            _ => a3,
                                                        };
                                                        let h1_ty = b.id(
                                                            c,
                                                            b.apps(
                                                                b.c0(pos_cmp_acc),
                                                                &[a, bsub, r1],
                                                            ),
                                                            b.c0(cmp_lt),
                                                        );
                                                        let h2_ty = b.id(
                                                            c,
                                                            b.apps(
                                                                b.c0(pos_cmp_acc),
                                                                &[bsub, csub, r2],
                                                            ),
                                                            b.c0(cmp_lt),
                                                        );
                                                        let comb_ty = b.arrow(
                                                            b.id(c, a1, b.c0(cmp_lt)),
                                                            b.arrow(
                                                                b.id(c, a2, b.c0(cmp_lt)),
                                                                b.id(c, a3, b.c0(cmp_lt)),
                                                            ),
                                                        );
                                                        b.lam("h1", h1_ty, |b| {
                                                            b.lam("h2", b.shift(h2_ty, 0, 1), |b| {
                                                                b.lam(
                                                                    "comb",
                                                                    b.shift(comb_ty, 0, 2),
                                                                    |b| {
                                                                        let bsub = b.shift(bsub, 0, 3);
                                                                        let csub = b.shift(csub, 0, 3);
                                                                        let r1 = b.shift(r1, 0, 3);
                                                                        let r2 = b.shift(r2, 0, 3);
                                                                        let r3 = b.shift(r3, 0, 3);
                                                                        let inner_comb = match (bit_a, bit_b, bit_c) {
                                                                            (false, false, false) | (true, true, true) => {
                                                                                b.var("comb")
                                                                            }
                                                                            (false, false, true) | (false, true, true) => {
                                                                                b.lam("_p1", b.id(c, r1, b.c0(cmp_lt)), |b| {
                                                                                    b.lam("_p2", b.id(c, b.shift(r2, 0, 1), b.c0(cmp_lt)), |b| {
                                                                                        b.refl(c, b.c0(cmp_lt))
                                                                                    })
                                                                                })
                                                                            }
                                                                            (true, false, false) | (true, false, true) => {
                                                                                b.lam("p1", b.id(c, b.c0(cmp_gt), b.c0(cmp_lt)), |b| {
                                                                                    b.lam("_p2", b.id(c, b.shift(r2, 0, 1), b.c0(cmp_lt)), |b| {
                                                                                        cmp3_disc(b, ops, 2, 0, b.id(c, b.shift(r3, 0, 2), b.c0(cmp_lt)), b.var("p1"))
                                                                                    })
                                                                                })
                                                                            }
                                                                            (false, true, false) | (true, true, false) => {
                                                                                b.lam("_p1", b.id(c, r1, b.c0(cmp_lt)), |b| {
                                                                                    b.lam("p2", b.id(c, b.c0(cmp_gt), b.c0(cmp_lt)), |b| {
                                                                                        cmp3_disc(b, ops, 2, 0, b.id(c, b.shift(r3, 0, 2), b.c0(cmp_lt)), b.var("p2"))
                                                                                    })
                                                                                })
                                                                            }
                                                                        };
                                                                        b.apps(
                                                                            b.var("ih"),
                                                                            &[
                                                                                bsub,
                                                                                csub,
                                                                                r1,
                                                                                r2,
                                                                                r3,
                                                                                b.var("h1"),
                                                                                b.var("h2"),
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
                                            b,
                                            ops,
                                            mc,
                                            b.var("c"),
                                            |b| {
                                                abs_lam(
                                                    b,
                                                    b.app1(ctor_a, b.var("a'")),
                                                    b.app1(ctor_b, b1_),
                                                    b.c0(pos_one),
                                                    2,
                                                )
                                            },
                                            |b, c0| make_step_c(b, false, c0),
                                            |b, c1| make_step_c(b, true, c1),
                                        )
                                    })
                                },
                            )
                        })
                    })
                })
            };
            let c0 = step_a(b, false);
            let cx1 = step_a(b, true);
            b.lam("a", p, |b| {
                b.apps(rec, &[motive_a, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // Helper: `pos_eq_sym : Π a b. Id Two (pos_eq a b) (pos_eq b a)`
    let pos_eq_sym = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    b.id(
                        b.two(),
                        b.app2(pos_eq, b.var("a"), b.var("b")),
                        b.app2(pos_eq, b.var("b"), b.var("a")),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let two = b.two();
            let rec = b.c_level(cmp3_rec, 0);
            // cmp3_is_eq (cmp3_flip x) = cmp3_is_eq x
            let is_eq_flip = |b: &Builder<'_>, x: TermHandle| {
                let m = b.lam("c_", c, |b| {
                    let c_ = b.var("c_");
                    b.id(
                        two,
                        b.app1(cmp3_is_eq, b.app1(cmp3_flip, c_)),
                        b.app1(cmp3_is_eq, c_),
                    )
                });
                b.apps(
                    rec,
                    &[
                        m,
                        b.refl(two, b.two_zero()),
                        b.refl(two, b.two_one()),
                        b.refl(two, b.two_zero()),
                        x,
                    ],
                )
            };
            b.lam("a", p, |b| {
                b.lam("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    let ab = b.apps(b.c0(pos_cmp_acc), &[a, bv, b.c0(cmp_eq)]);
                    let ba = b.apps(b.c0(pos_cmp_acc), &[bv, a, b.c0(cmp_eq)]);
                    // flip_eq : Id Cmp3 ba (cmp3_flip ab)
                    let flip_eq = b.apps(b.c0(pos_cmp_acc_flip), &[a, bv, b.c0(cmp_eq)]);
                    let f = b.lam("_x", c, |b| b.app1(cmp3_is_eq, b.var("_x")));
                    let step1 = b.cong(c, two, f, ba, b.app1(cmp3_flip, ab), flip_eq);
                    let step2 = is_eq_flip(b, ab);
                    let ba_eq_ab = b.trans(
                        two,
                        b.app1(cmp3_is_eq, ba),
                        b.app1(cmp3_is_eq, b.app1(cmp3_flip, ab)),
                        b.app1(cmp3_is_eq, ab),
                        step1,
                        step2,
                    );
                    b.sym(
                        two,
                        b.app1(cmp3_is_eq, ba),
                        b.app1(cmp3_is_eq, ab),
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
        |b| {
            let p = b.c0(bin_pos);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.arrow(
                        b.id(b.two(), b.app2(pos_eq, a, bv), b.two_one()),
                        b.id(p, a, bv),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            b.lam("a", p, |b| {
                b.lam("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.lam(
                        "h",
                        b.id(b.two(), b.app2(pos_eq, a, bv), b.two_one()),
                        |b| {
                            let a = b.var("a");
                            let bv = b.var("b");
                            let ab = b.apps(b.c0(pos_cmp_acc), &[a, bv, b.c0(cmp_eq)]);
                            let ab_eq = b.apps(b.c0(cmp3_is_eq_true), &[ab, b.var("h")]);
                            let pair =
                                b.apps(b.c0(pos_cmp_acc_eq_spec), &[a, bv, b.c0(cmp_eq), ab_eq]);
                            b.fst(pair)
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
        |b| {
            let p = b.c0(bin_pos);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.arrow(
                        b.id(b.two(), b.app2(pos_eq, a, bv), b.two_one()),
                        b.id(b.two(), b.app2(pos_le, a, bv), b.two_one()),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let two = b.two();
            b.lam("a", p, |b| {
                b.lam("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.lam("h", b.id(two, b.app2(pos_eq, a, bv), b.two_one()), |b| {
                        let a = b.var("a");
                        let bv = b.var("b");
                        let eq_ab = b.apps(b.c0(pos_eq_true_to_id), &[a, bv, b.var("h")]);
                        let refl_le = b.apps(b.c0(pos_cmp_acc_refl), &[a, b.c0(cmp_lt)]);
                        let f = b.lam("_c", c, |b| b.app1(cmp3_is_lt, b.var("_c")));
                        let aa_le = b.cong(
                            c,
                            two,
                            f,
                            b.apps(b.c0(pos_cmp_acc), &[a, a, b.c0(cmp_lt)]),
                            b.c0(cmp_lt),
                            refl_le,
                        );
                        let pred = b.lam("w", p, |b| {
                            b.id(two, b.app2(pos_le, b.var("a"), b.var("w")), b.two_one())
                        });
                        b.transport(p, pred, a, bv, eq_ab, aa_le)
                    })
                })
            })
        },
    )?;

    let pos_lt_to_le = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.arrow(
                        b.id(b.two(), b.app2(pos_lt, a, bv), b.two_one()),
                        b.id(b.two(), b.app2(pos_le, a, bv), b.two_one()),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let two = b.two();
            b.lam("a", p, |b| {
                b.lam("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.lam("h", b.id(two, b.app2(pos_lt, a, bv), b.two_one()), |b| {
                        let a = b.var("a");
                        let bv = b.var("b");
                        let ab_lt = b.apps(
                            b.c0(cmp3_is_lt_true),
                            &[
                                b.apps(b.c0(pos_cmp_acc), &[a, bv, b.c0(cmp_eq)]),
                                b.var("h"),
                            ],
                        );
                        let ab_le = lift_non_lt_acc(b, a, bv, 1, b.c0(cmp_lt), ab_lt);
                        let f = b.lam("_c", c, |b| b.app1(cmp3_is_lt, b.var("_c")));
                        b.cong(
                            c,
                            two,
                            f,
                            b.apps(b.c0(pos_cmp_acc), &[a, bv, b.c0(cmp_lt)]),
                            b.c0(cmp_lt),
                            ab_le,
                        )
                    })
                })
            })
        },
    )?;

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
            |b| {
                let p = b.c0(bin_pos);
                let two = b.two();
                b.pi("a", p, |b| {
                    b.pi("b", p, |b| {
                        b.pi("c", p, |b| {
                            let a = b.var("a");
                            let bv = b.var("b");
                            let cv = b.var("c");
                            b.arrow(
                                b.id(two, b.app2(r1, a, bv), b.two_one()),
                                b.arrow(
                                    b.id(two, b.app2(r2, bv, cv), b.two_one()),
                                    b.id(two, b.app2(r3, a, cv), b.two_one()),
                                ),
                            )
                        })
                    })
                })
            },
            |b| {
                let p = b.c0(bin_pos);
                let c = b.c0(cmp3);
                let two = b.two();
                b.lam("a", p, |b| {
                    b.lam("b", p, |b| {
                        b.lam("c", p, |b| {
                            let a = b.var("a");
                            let bv = b.var("b");
                            b.lam("h1", b.id(two, b.app2(r1, a, bv), b.two_one()), |b| {
                                b.lam(
                                    "h2",
                                    b.id(two, b.app2(r2, b.var("b"), b.var("c")), b.two_one()),
                                    |b| {
                                        let a = b.var("a");
                                        let bv = b.var("b");
                                        let cv = b.var("c");
                                        let acc1 = if r1_strict {
                                            b.c0(cmp_eq)
                                        } else {
                                            b.c0(cmp_lt)
                                        };
                                        let acc2 = if r2_strict {
                                            b.c0(cmp_eq)
                                        } else {
                                            b.c0(cmp_lt)
                                        };
                                        let acc3 = if r3_strict {
                                            b.c0(cmp_eq)
                                        } else {
                                            b.c0(cmp_lt)
                                        };
                                        let c1 = b.apps(
                                            b.c0(cmp3_is_lt_true),
                                            &[
                                                b.apps(b.c0(pos_cmp_acc), &[a, bv, acc1]),
                                                b.var("h1"),
                                            ],
                                        );
                                        let c2 = b.apps(
                                            b.c0(cmp3_is_lt_true),
                                            &[
                                                b.apps(b.c0(pos_cmp_acc), &[bv, cv, acc2]),
                                                b.var("h2"),
                                            ],
                                        );
                                        let comb = b.lam("p1", b.id(c, acc1, b.c0(cmp_lt)), |b| {
                                            b.lam("p2", b.id(c, acc2, b.c0(cmp_lt)), |b| {
                                                if !r3_strict {
                                                    b.refl(c, b.c0(cmp_lt))
                                                } else if r1_strict {
                                                    cmp3_disc(
                                                        b,
                                                        ops,
                                                        1,
                                                        0,
                                                        b.id(c, b.c0(cmp_eq), b.c0(cmp_lt)),
                                                        b.var("p1"),
                                                    )
                                                } else {
                                                    cmp3_disc(
                                                        b,
                                                        ops,
                                                        1,
                                                        0,
                                                        b.id(c, b.c0(cmp_eq), b.c0(cmp_lt)),
                                                        b.var("p2"),
                                                    )
                                                }
                                            })
                                        });
                                        let c3 = b.apps(
                                            b.c0(pos_cmp_acc_trans),
                                            &[a, bv, cv, acc1, acc2, acc3, c1, c2, comb],
                                        );
                                        let f = b.lam("_c", c, |b| b.app1(cmp3_is_lt, b.var("_c")));
                                        b.cong(
                                            c,
                                            two,
                                            f,
                                            b.apps(b.c0(pos_cmp_acc), &[a, cv, acc3]),
                                            b.c0(cmp_lt),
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
    let bin_case = |b: &Builder<'_>,
                    motive: TermHandle,
                    scrutinee: TermHandle,
                    cz: TermHandle,
                    cp: TermHandle,
                    cn: TermHandle| {
        let rec = b.c_level(bin_int_rec, 0);
        b.apps(rec, &[motive, cz, cp, cn, scrutinee])
    };

    // 8. bin_eq_sym : Π(a b : BinInt). Id Two (bin_eq a b) (bin_eq b a)
    let bin_eq_sym = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("a", bi, |b| {
                b.pi("b", bi, |b| {
                    b.id(
                        b.two(),
                        b.app2(bin_eq, b.var("a"), b.var("b")),
                        b.app2(bin_eq, b.var("b"), b.var("a")),
                    )
                })
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let two = b.two();
            b.lam("a", bi, |b| {
                let ma = b.lam("a_", bi, |b| {
                    b.pi("b", bi, |b| {
                        b.id(
                            two,
                            b.app2(bin_eq, b.var("a_"), b.var("b")),
                            b.app2(bin_eq, b.var("b"), b.var("a_")),
                        )
                    })
                });
                let cz = b.lam("b", bi, |b| {
                    let mb = b.lam("b_", bi, |b| {
                        b.id(
                            two,
                            b.app2(bin_eq, b.c0(bin_zero), b.var("b_")),
                            b.app2(bin_eq, b.var("b_"), b.c0(bin_zero)),
                        )
                    });
                    bin_case(
                        b,
                        mb,
                        b.var("b"),
                        b.refl(two, b.two_one()),
                        b.lam("_", p, |b| b.refl(two, b.two_zero())),
                        b.lam("_", p, |b| b.refl(two, b.two_zero())),
                    )
                });
                let cp = b.lam("pa", p, |b| {
                    b.lam("b", bi, |b| {
                        let mb = b.lam("b_", bi, |b| {
                            let xa = b.app1(bin_pos_ctor, b.var("pa"));
                            b.id(
                                two,
                                b.app2(bin_eq, xa, b.var("b_")),
                                b.app2(bin_eq, b.var("b_"), xa),
                            )
                        });
                        bin_case(
                            b,
                            mb,
                            b.var("b"),
                            b.refl(two, b.two_zero()),
                            b.lam("pb", p, |b| b.app2(pos_eq_sym, b.var("pa"), b.var("pb"))),
                            b.lam("_", p, |b| b.refl(two, b.two_zero())),
                        )
                    })
                });
                let cn = b.lam("pa", p, |b| {
                    b.lam("b", bi, |b| {
                        let mb = b.lam("b_", bi, |b| {
                            let xa = b.app1(bin_neg_ctor, b.var("pa"));
                            b.id(
                                two,
                                b.app2(bin_eq, xa, b.var("b_")),
                                b.app2(bin_eq, b.var("b_"), xa),
                            )
                        });
                        bin_case(
                            b,
                            mb,
                            b.var("b"),
                            b.refl(two, b.two_zero()),
                            b.lam("_", p, |b| b.refl(two, b.two_zero())),
                            b.lam("pb", p, |b| b.app2(pos_eq_sym, b.var("pa"), b.var("pb"))),
                        )
                    })
                });
                bin_case(b, ma, b.var("a"), cz, cp, cn)
            })
        },
    )?;

    // 9. bin_eq_true_to_id : Π(a b : BinInt). Id Two (bin_eq a b) One -> Id BinInt a b
    let bin_eq_true_to_id = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("a", bi, |b| {
                b.pi("b", bi, |b| {
                    b.arrow(
                        b.id(b.two(), b.app2(bin_eq, b.var("a"), b.var("b")), b.two_one()),
                        b.id(bi, b.var("a"), b.var("b")),
                    )
                })
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let two = b.two();
            let abs = |b: &Builder<'_>, a: TermHandle, bv: TermHandle| {
                b.lam("h", b.id(two, b.two_zero(), b.two_one()), |b| {
                    two_disc(
                        b,
                        false,
                        b.id(bi, b.shift(a, 0, 1), b.shift(bv, 0, 1)),
                        b.var("h"),
                    )
                })
            };
            b.lam("a", bi, |b| {
                let ma = b.lam("a_", bi, |b| {
                    b.pi("b", bi, |b| {
                        b.arrow(
                            b.id(two, b.app2(bin_eq, b.var("a_"), b.var("b")), b.two_one()),
                            b.id(bi, b.var("a_"), b.var("b")),
                        )
                    })
                });
                let cz = b.lam("b", bi, |b| {
                    let mb = b.lam("b_", bi, |b| {
                        b.arrow(
                            b.id(
                                two,
                                b.app2(bin_eq, b.c0(bin_zero), b.var("b_")),
                                b.two_one(),
                            ),
                            b.id(bi, b.c0(bin_zero), b.var("b_")),
                        )
                    });
                    bin_case(
                        b,
                        mb,
                        b.var("b"),
                        b.lam("_h", b.id(two, b.two_one(), b.two_one()), |b| {
                            b.refl(bi, b.c0(bin_zero))
                        }),
                        b.lam("pb", p, |b| {
                            abs(b, b.c0(bin_zero), b.app1(bin_pos_ctor, b.var("pb")))
                        }),
                        b.lam("pb", p, |b| {
                            abs(b, b.c0(bin_zero), b.app1(bin_neg_ctor, b.var("pb")))
                        }),
                    )
                });
                let same_sign = |b: &Builder<'_>, ctor: u32, is_pos: bool| {
                    b.lam("pa", p, |b| {
                        b.lam("b", bi, |b| {
                            let xa = b.app1(ctor, b.var("pa"));
                            let mb = b.lam("b_", bi, |b| {
                                let xa = b.shift(xa, 0, 1);
                                b.arrow(
                                    b.id(two, b.app2(bin_eq, xa, b.var("b_")), b.two_one()),
                                    b.id(bi, xa, b.var("b_")),
                                )
                            });
                            let match_branch = b.lam("pb", p, |b| {
                                let pa = b.var("pa");
                                let pb = b.var("pb");
                                b.lam("h", b.id(two, b.app2(pos_eq, pa, pb), b.two_one()), |b| {
                                    let pa = b.var("pa");
                                    let pb = b.var("pb");
                                    let eq_p =
                                        b.apps(b.c0(pos_eq_true_to_id), &[pa, pb, b.var("h")]);
                                    let f = b.lam("_z", p, |b| b.app1(ctor, b.var("_z")));
                                    b.cong(p, bi, f, pa, pb, eq_p)
                                })
                            });
                            let mismatch_p = b.lam("pb", p, |b| {
                                abs(
                                    b,
                                    b.app1(ctor, b.var("pa")),
                                    b.app1(bin_pos_ctor, b.var("pb")),
                                )
                            });
                            let mismatch_n = b.lam("pb", p, |b| {
                                abs(
                                    b,
                                    b.app1(ctor, b.var("pa")),
                                    b.app1(bin_neg_ctor, b.var("pb")),
                                )
                            });
                            bin_case(
                                b,
                                mb,
                                b.var("b"),
                                abs(b, xa, b.c0(bin_zero)),
                                if is_pos { match_branch } else { mismatch_p },
                                if !is_pos { match_branch } else { mismatch_n },
                            )
                        })
                    })
                };
                bin_case(
                    b,
                    ma,
                    b.var("a"),
                    cz,
                    same_sign(b, bin_pos_ctor, true),
                    same_sign(b, bin_neg_ctor, false),
                )
            })
        },
    )?;

    // 10. bin_eq_to_le & bin_lt_to_le
    let emit_bin_weaken = |arena: &mut TermArena,
                           declarations: &mut Vec<Declaration>,
                           is_lt: bool|
     -> Option<u32> {
        let src = if is_lt { bin_lt } else { bin_eq };
        let pos_w = if is_lt { pos_lt_to_le } else { pos_eq_to_le };
        push_def(
            arena,
            declarations,
            |b| {
                let bi = b.c0(bin_int);
                let two = b.two();
                b.pi("a", bi, |b| {
                    b.pi("b", bi, |b| {
                        b.arrow(
                            b.id(two, b.app2(src, b.var("a"), b.var("b")), b.two_one()),
                            b.id(two, b.app2(bin_le, b.var("a"), b.var("b")), b.two_one()),
                        )
                    })
                })
            },
            |b| {
                let bi = b.c0(bin_int);
                let p = b.c0(bin_pos);
                let two = b.two();
                let trivial_one = |b: &Builder<'_>| {
                    b.lam("_h", b.id(two, b.two_one(), b.two_one()), |b| {
                        b.refl(two, b.two_one())
                    })
                };
                let trivial_zero_ok = |b: &Builder<'_>| {
                    b.lam("_h", b.id(two, b.two_zero(), b.two_one()), |b| {
                        b.refl(two, b.two_one())
                    })
                };
                let trivial_absurd = |b: &Builder<'_>| {
                    b.lam("h", b.id(two, b.two_zero(), b.two_one()), |b| b.var("h"))
                };
                b.lam("a", bi, |b| {
                    let ma = b.lam("a_", bi, |b| {
                        b.pi("b", bi, |b| {
                            b.arrow(
                                b.id(two, b.app2(src, b.var("a_"), b.var("b")), b.two_one()),
                                b.id(two, b.app2(bin_le, b.var("a_"), b.var("b")), b.two_one()),
                            )
                        })
                    });
                    let cz = b.lam("b", bi, |b| {
                        let mb = b.lam("b_", bi, |b| {
                            b.arrow(
                                b.id(two, b.app2(src, b.c0(bin_zero), b.var("b_")), b.two_one()),
                                b.id(
                                    two,
                                    b.app2(bin_le, b.c0(bin_zero), b.var("b_")),
                                    b.two_one(),
                                ),
                            )
                        });
                        bin_case(
                            b,
                            mb,
                            b.var("b"),
                            if is_lt {
                                trivial_zero_ok(b)
                            } else {
                                trivial_one(b)
                            },
                            b.lam("_", p, |b| {
                                if is_lt {
                                    trivial_one(b)
                                } else {
                                    trivial_zero_ok(b)
                                }
                            }),
                            b.lam("_", p, trivial_absurd),
                        )
                    });
                    let cp = b.lam("pa", p, |b| {
                        b.lam("b", bi, |b| {
                            let xa = b.app1(bin_pos_ctor, b.var("pa"));
                            let mb = b.lam("b_", bi, |b| {
                                let xa = b.shift(xa, 0, 1);
                                b.arrow(
                                    b.id(two, b.app2(src, xa, b.var("b_")), b.two_one()),
                                    b.id(two, b.app2(bin_le, xa, b.var("b_")), b.two_one()),
                                )
                            });
                            bin_case(
                                b,
                                mb,
                                b.var("b"),
                                trivial_absurd(b),
                                b.lam("pb", p, |b| b.app2(pos_w, b.var("pa"), b.var("pb"))),
                                b.lam("_", p, trivial_absurd),
                            )
                        })
                    });
                    let cn = b.lam("pa", p, |b| {
                        b.lam("b", bi, |b| {
                            let xa = b.app1(bin_neg_ctor, b.var("pa"));
                            let mb = b.lam("b_", bi, |b| {
                                let xa = b.shift(xa, 0, 1);
                                b.arrow(
                                    b.id(two, b.app2(src, xa, b.var("b_")), b.two_one()),
                                    b.id(two, b.app2(bin_le, xa, b.var("b_")), b.two_one()),
                                )
                            });
                            bin_case(
                                b,
                                mb,
                                b.var("b"),
                                if is_lt {
                                    trivial_one(b)
                                } else {
                                    trivial_zero_ok(b)
                                },
                                b.lam("_", p, |b| {
                                    if is_lt {
                                        trivial_one(b)
                                    } else {
                                        trivial_zero_ok(b)
                                    }
                                }),
                                b.lam("pb", p, |b| {
                                    if is_lt {
                                        b.app2(pos_lt_to_le, b.var("pb"), b.var("pa"))
                                    } else {
                                        let pa = b.var("pa");
                                        let pb = b.var("pb");
                                        b.lam(
                                            "h",
                                            b.id(two, b.app2(pos_eq, pa, pb), b.two_one()),
                                            |b| {
                                                let pa = b.var("pa");
                                                let pb = b.var("pb");
                                                let sym = b.app2(pos_eq_sym, pb, pa);
                                                let h_ba = b.trans(
                                                    two,
                                                    b.app2(pos_eq, pb, pa),
                                                    b.app2(pos_eq, pa, pb),
                                                    b.two_one(),
                                                    sym,
                                                    b.var("h"),
                                                );
                                                b.apps(b.c0(pos_eq_to_le), &[pb, pa, h_ba])
                                            },
                                        )
                                    }
                                }),
                            )
                        })
                    });
                    bin_case(b, ma, b.var("a"), cz, cp, cn)
                })
            },
        )
    };
    let bin_eq_to_le = emit_bin_weaken(arena, declarations, false)?;
    let bin_lt_to_le = emit_bin_weaken(arena, declarations, true)?;

    // 11. bin_eq_trans : via `bin_eq_true_to_id` + `transport`!
    let bin_eq_trans = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            let two = b.two();
            b.pi("a", bi, |b| {
                b.pi("b", bi, |b| {
                    b.pi("c", bi, |b| {
                        let a = b.var("a");
                        let bv = b.var("b");
                        let cv = b.var("c");
                        b.arrow(
                            b.id(two, b.app2(bin_eq, a, bv), b.two_one()),
                            b.arrow(
                                b.id(two, b.app2(bin_eq, bv, cv), b.two_one()),
                                b.id(two, b.app2(bin_eq, a, cv), b.two_one()),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let two = b.two();
            b.lam("a", bi, |b| {
                b.lam("b", bi, |b| {
                    b.lam("c", bi, |b| {
                        let a = b.var("a");
                        let bv = b.var("b");
                        b.lam("h1", b.id(two, b.app2(bin_eq, a, bv), b.two_one()), |b| {
                            b.lam(
                                "h2",
                                b.id(two, b.app2(bin_eq, b.var("b"), b.var("c")), b.two_one()),
                                |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b");
                                    let eq_ab =
                                        b.apps(b.c0(bin_eq_true_to_id), &[a, bv, b.var("h1")]);
                                    let eq_ba = b.sym(bi, a, bv, eq_ab);
                                    let pred = b.lam("w", bi, |b| {
                                        b.id(
                                            two,
                                            b.app2(bin_eq, b.var("w"), b.var("c")),
                                            b.two_one(),
                                        )
                                    });
                                    b.transport(bi, pred, bv, a, eq_ba, b.var("h2"))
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
    let eval_bin_tag = |strict: bool, x: Tag, y: Tag| -> Option<bool> {
        use Tag::*;
        match (x, y) {
            (Neg, Zero) | (Neg, Pos) | (Zero, Pos) => Some(true),
            (Zero, Neg) | (Pos, Neg) | (Pos, Zero) => Some(false),
            (Zero, Zero) => Some(!strict),
            (Pos, Pos) | (Neg, Neg) => None,
        }
    };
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
            |b| {
                let bi = b.c0(bin_int);
                let two = b.two();
                b.pi("a", bi, |b| {
                    b.pi("b", bi, |b| {
                        b.pi("c", bi, |b| {
                            let a = b.var("a");
                            let bv = b.var("b");
                            let cv = b.var("c");
                            b.arrow(
                                b.id(two, b.app2(r1, a, bv), b.two_one()),
                                b.arrow(
                                    b.id(two, b.app2(r2, bv, cv), b.two_one()),
                                    b.id(two, b.app2(r3, a, cv), b.two_one()),
                                ),
                            )
                        })
                    })
                })
            },
            |b| {
                let bi = b.c0(bin_int);
                let p = b.c0(bin_pos);
                let two = b.two();
                let term_of = |b: &Builder<'_>, t: Tag, name: &'static str| match t {
                    Tag::Zero => b.c0(bin_zero),
                    Tag::Pos => b.app1(bin_pos_ctor, b.var(name)),
                    Tag::Neg => b.app1(bin_neg_ctor, b.var(name)),
                };
                let leaf = |b: &Builder<'_>, ta: Tag, tb: Tag, tc: Tag| {
                    let av = term_of(b, ta, "pa");
                    let bv = term_of(b, tb, "pb");
                    let cv = term_of(b, tc, "pc");
                    let h1_ty = b.id(two, b.app2(r1, av, bv), b.two_one());
                    let h2_ty = b.id(two, b.app2(r2, bv, cv), b.two_one());
                    let goal = b.id(two, b.app2(r3, av, cv), b.two_one());
                    b.lam("h1", h1_ty, |b| {
                        b.lam("h2", b.shift(h2_ty, 0, 1), |b| {
                            let goal = b.shift(goal, 0, 2);
                            match (
                                eval_bin_tag(r1_strict, ta, tb),
                                eval_bin_tag(r2_strict, tb, tc),
                                eval_bin_tag(r3_strict, ta, tc),
                            ) {
                                (Some(false), _, _) => two_disc(b, false, goal, b.var("h1")),
                                (_, Some(false), _) => two_disc(b, false, goal, b.var("h2")),
                                (_, _, Some(true)) => b.refl(two, b.two_one()),
                                (None, None, None) if ta == Tag::Pos => b.apps(
                                    b.c0(pos_tr_fwd),
                                    &[
                                        b.var("pa"),
                                        b.var("pb"),
                                        b.var("pc"),
                                        b.var("h1"),
                                        b.var("h2"),
                                    ],
                                ),
                                (None, None, None) if ta == Tag::Neg => b.apps(
                                    b.c0(pos_tr_rev),
                                    &[
                                        b.var("pc"),
                                        b.var("pb"),
                                        b.var("pa"),
                                        b.var("h2"),
                                        b.var("h1"),
                                    ],
                                ),
                                _ => unreachable!("bin_int transitivity tag table is complete"),
                            }
                        })
                    })
                };
                b.lam("a", bi, |b| {
                    let ma = b.lam("a_", bi, |b| {
                        b.pi("b", bi, |b| {
                            b.pi("c", bi, |b| {
                                let a = b.var("a_");
                                let bv = b.var("b");
                                let cv = b.var("c");
                                b.arrow(
                                    b.id(two, b.app2(r1, a, bv), b.two_one()),
                                    b.arrow(
                                        b.id(two, b.app2(r2, bv, cv), b.two_one()),
                                        b.id(two, b.app2(r3, a, cv), b.two_one()),
                                    ),
                                )
                            })
                        })
                    });
                    let for_a = |b: &Builder<'_>, ta: Tag| {
                        b.lam("b", bi, |b| {
                            let mb = b.lam("b_", bi, |b| {
                                b.pi("c", bi, |b| {
                                    let a = term_of(b, ta, "pa");
                                    let bv = b.var("b_");
                                    let cv = b.var("c");
                                    b.arrow(
                                        b.id(two, b.app2(r1, a, bv), b.two_one()),
                                        b.arrow(
                                            b.id(two, b.app2(r2, bv, cv), b.two_one()),
                                            b.id(two, b.app2(r3, a, cv), b.two_one()),
                                        ),
                                    )
                                })
                            });
                            let for_b = |b: &Builder<'_>, tb: Tag| {
                                b.lam("c", bi, |b| {
                                    let mc = b.lam("c_", bi, |b| {
                                        let a = term_of(b, ta, "pa");
                                        let bv = term_of(b, tb, "pb");
                                        let cv = b.var("c_");
                                        b.arrow(
                                            b.id(two, b.app2(r1, a, bv), b.two_one()),
                                            b.arrow(
                                                b.id(two, b.app2(r2, bv, cv), b.two_one()),
                                                b.id(two, b.app2(r3, a, cv), b.two_one()),
                                            ),
                                        )
                                    });
                                    bin_case(
                                        b,
                                        mc,
                                        b.var("c"),
                                        leaf(b, ta, tb, Tag::Zero),
                                        b.lam("pc", p, |b| leaf(b, ta, tb, Tag::Pos)),
                                        b.lam("pc", p, |b| leaf(b, ta, tb, Tag::Neg)),
                                    )
                                })
                            };
                            bin_case(
                                b,
                                mb,
                                b.var("b"),
                                for_b(b, Tag::Zero),
                                b.lam("pb", p, |b| for_b(b, Tag::Pos)),
                                b.lam("pb", p, |b| for_b(b, Tag::Neg)),
                            )
                        })
                    };
                    bin_case(
                        b,
                        ma,
                        b.var("a"),
                        for_a(b, Tag::Zero),
                        b.lam("pa", p, |b| for_a(b, Tag::Pos)),
                        b.lam("pa", p, |b| for_a(b, Tag::Neg)),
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
        |b| {
            let bi = b.c0(bin_int);
            b.pi("p", b.c0(bin_pos), |b| {
                b.arrow(
                    b.id(bi, b.app1(bin_pos_ctor, b.var("p")), b.c0(bin_zero)),
                    b.empty(),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            b.lam("p", b.c0(bin_pos), |b| {
                let lhs = b.app1(bin_pos_ctor, b.var("p"));
                b.lam("h", b.id(bi, lhs, b.c0(bin_zero)), |b| {
                    bin_nonzero_ne_zero(b, ops, true, b.app1(bin_pos_ctor, b.var("p")), b.var("h"))
                })
            })
        },
    )?;
    let bin_neg_ne_zero = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("p", b.c0(bin_pos), |b| {
                b.arrow(
                    b.id(bi, b.app1(bin_neg_ctor, b.var("p")), b.c0(bin_zero)),
                    b.empty(),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            b.lam("p", b.c0(bin_pos), |b| {
                let lhs = b.app1(bin_neg_ctor, b.var("p"));
                b.lam("h", b.id(bi, lhs, b.c0(bin_zero)), |b| {
                    bin_nonzero_ne_zero(b, ops, false, b.app1(bin_neg_ctor, b.var("p")), b.var("h"))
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

/// Emit O(bits) binary arithmetic operations (`succ`, `pred`, `add`, `sub`, `mul`, `div_rem`, `isqrt`).
pub(super) fn emit_binary_arith_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    ops: BinaryOps,
) -> Option<BinaryArithOps> {
    let BinaryOps {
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
        ..
    } = ops;

    // 1. pos_succ : BinPos -> BinPos
    //    succ POne = PX0 POne; succ (PX0 p) = PX1 p; succ (PX1 p) = PX0 (succ p)
    let pos_succ = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.c0(bin_pos)),
        |b| {
            let p = b.c0(bin_pos);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("_", p, |_| p);
                let c1 = b.app1(pos_x0, b.c0(pos_one));
                let c0 = b.lam("a", p, |b| b.lam("_ih", p, |b| b.app1(pos_x1, b.var("a"))));
                let cx1 = b.lam("_a", p, |b| b.lam("ih", p, |b| b.app1(pos_x0, b.var("ih"))));
                b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    // 2. pos_pred_double : BinPos -> BinPos  (computes 2*x - 1)
    //    pred_double POne = POne
    //    pred_double (PX0 a) = PX1 (pred_double a)
    //    pred_double (PX1 a) = PX1 (PX0 a)
    let pos_pred_double = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.c0(bin_pos)),
        |b| {
            let p = b.c0(bin_pos);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("_", p, |_| p);
                let c1 = b.c0(pos_one);
                let c0 = b.lam("_a", p, |b| b.lam("ih", p, |b| b.app1(pos_x1, b.var("ih"))));
                let cx1 = b.lam("a", p, |b| {
                    b.lam("_ih", p, |b| b.app1(pos_x1, b.app1(pos_x0, b.var("a"))))
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    // 3. pos_pred_int : BinPos -> BinInt  (computes x - 1)
    let pos_pred_int = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.c0(bin_int)),
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("_", p, |_| bi);
                let c1 = b.c0(bin_zero);
                let c0 = b.lam("a", p, |b| {
                    b.lam("_ih", bi, |b| {
                        b.app1(bin_pos_ctor, b.app1(pos_pred_double, b.var("a")))
                    })
                });
                let cx1 = b.lam("a", p, |b| {
                    b.lam("_ih", bi, |b| {
                        b.app1(bin_pos_ctor, b.app1(pos_x0, b.var("a")))
                    })
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    // 4. pos_add_pair : BinPos -> Σ(_ : BinPos -> BinPos). (BinPos -> BinPos)
    //    Single structural pass returning `(λy. x + y, λy. x + y + 1)` — strictly O(bits)!
    let pos_add_pair = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let f = b.arrow(p, p);
            let pair_ty = b.sigma("_", f, |_| f);
            b.arrow(p, pair_ty)
        },
        |b| {
            let p = b.c0(bin_pos);
            let f = b.arrow(p, p);
            let pair_ty = b.sigma("_", f, |_| f);
            let rec = b.c_level(pos_rec, 0);
            let m = b.lam("_", p, |_| pair_ty);
            let my = b.lam("_", p, |_| p);

            // x = POne: (pos_succ, λy. pos_succ (pos_succ y))
            let c1_add = b.lam("y", p, |b| b.app1(pos_succ, b.var("y")));
            let c1_carry = b.lam("y", p, |b| {
                b.apps(
                    rec,
                    &[
                        my,
                        b.app1(pos_x1, b.c0(pos_one)), // 1 + 1 + 1 = 3
                        b.lam("b", p, |b| {
                            b.lam("_ih", p, |b| b.app1(pos_x0, b.app1(pos_succ, b.var("b"))))
                        }),
                        b.lam("b", p, |b| {
                            b.lam("_ih", p, |b| b.app1(pos_x1, b.app1(pos_succ, b.var("b"))))
                        }),
                        b.var("y"),
                    ],
                )
            });
            let c1 = b.ascribe(pair_ty, b.pair(c1_add, c1_carry));

            // x = PX0 a:
            //   add:   y=1 => PX1 a; y=X0 b => X0 (add a b);   y=X1 b => X1 (add a b)
            //   carry: y=1 => X0 (succ a); y=X0 b => X1 (add a b); y=X1 b => X0 (carry a b)
            let c0 = b.lam("a", p, |b| {
                b.lam("ih", pair_ty, |b| {
                    let add_a = b.lam("y", p, |b| {
                        let add_ih = b.fst(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(pos_x1, b.var("a")),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x0, b.apps(b.shift(add_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x1, b.apps(b.shift(add_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    let carry_a = b.lam("y", p, |b| {
                        let add_ih = b.fst(b.var("ih"));
                        let car_ih = b.snd(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(pos_x0, b.app1(pos_succ, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x1, b.apps(b.shift(add_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x0, b.apps(b.shift(car_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    b.ascribe(pair_ty, b.pair(add_a, carry_a))
                })
            });

            // x = PX1 a:
            //   add:   y=1 => X0 (succ a); y=X0 b => X1 (add a b); y=X1 b => X0 (carry a b)
            //   carry: y=1 => X1 (succ a); y=X0 b => X0 (carry a b); y=X1 b => X1 (carry a b)
            let cx1 = b.lam("a", p, |b| {
                b.lam("ih", pair_ty, |b| {
                    let add_a = b.lam("y", p, |b| {
                        let add_ih = b.fst(b.var("ih"));
                        let car_ih = b.snd(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(pos_x0, b.app1(pos_succ, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x1, b.apps(b.shift(add_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x0, b.apps(b.shift(car_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    let carry_a = b.lam("y", p, |b| {
                        let car_ih = b.snd(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(pos_x1, b.app1(pos_succ, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x0, b.apps(b.shift(car_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", p, |b| {
                                        b.app1(pos_x1, b.apps(b.shift(car_ih, 0, 2), &[b.var("b")]))
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    b.ascribe(pair_ty, b.pair(add_a, carry_a))
                })
            });

            b.lam("x", p, |b| b.apps(rec, &[m, c1, c0, cx1, b.var("x")]))
        },
    )?;

    let pos_add = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.c0(bin_pos))),
        |b| {
            let p = b.c0(bin_pos);
            b.lam("x", p, |b| b.fst(b.app1(pos_add_pair, b.var("x"))))
        },
    )?;
    let pos_add_carry = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.c0(bin_pos))),
        |b| {
            let p = b.c0(bin_pos);
            b.lam("x", p, |b| b.snd(b.app1(pos_add_pair, b.var("x"))))
        },
    )?;

    // 5. bin_double, bin_odd, bin_succ, bin_pred
    let bin_double = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(bin_int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| bi);
                b.apps(
                    rec,
                    &[
                        m,
                        b.c0(bin_zero),
                        b.lam("a", p, |b| b.app1(bin_pos_ctor, b.app1(pos_x0, b.var("a")))),
                        b.lam("a", p, |b| b.app1(bin_neg_ctor, b.app1(pos_x0, b.var("a")))),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    // bin_odd x = 2*x + 1:
    //   BZero => BPos POne
    //   BPos a => BPos (PX1 a)
    //   BNeg a => BNeg (pos_pred_double a)  (since 2*(-a) + 1 = -(2*a - 1)!)
    let bin_odd = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(bin_int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| bi);
                b.apps(
                    rec,
                    &[
                        m,
                        b.app1(bin_pos_ctor, b.c0(pos_one)),
                        b.lam("a", p, |b| b.app1(bin_pos_ctor, b.app1(pos_x1, b.var("a")))),
                        b.lam("a", p, |b| {
                            b.app1(bin_neg_ctor, b.app1(pos_pred_double, b.var("a")))
                        }),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    // bin_odd_minus1 x = 2*x - 1:
    //   BZero => BNeg POne
    //   BPos a => BPos (pos_pred_double a)
    //   BNeg a => BNeg (PX1 a)
    let bin_odd_minus1 = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(bin_int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| bi);
                b.apps(
                    rec,
                    &[
                        m,
                        b.app1(bin_neg_ctor, b.c0(pos_one)),
                        b.lam("a", p, |b| {
                            b.app1(bin_pos_ctor, b.app1(pos_pred_double, b.var("a")))
                        }),
                        b.lam("a", p, |b| b.app1(bin_neg_ctor, b.app1(pos_x1, b.var("a")))),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    let bin_succ = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(bin_int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| bi);
                b.apps(
                    rec,
                    &[
                        m,
                        b.app1(bin_pos_ctor, b.c0(pos_one)),
                        b.lam("a", p, |b| {
                            b.app1(bin_pos_ctor, b.app1(pos_succ, b.var("a")))
                        }),
                        b.lam("a", p, |b| {
                            b.app1(ops.bin_neg, b.app1(pos_pred_int, b.var("a")))
                        }),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    let bin_pred = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(bin_int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| bi);
                b.apps(
                    rec,
                    &[
                        m,
                        b.app1(bin_neg_ctor, b.c0(pos_one)),
                        b.lam("a", p, |b| b.app1(pos_pred_int, b.var("a"))),
                        b.lam("a", p, |b| {
                            b.app1(bin_neg_ctor, b.app1(pos_succ, b.var("a")))
                        }),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    // 6. pos_sub_pair : BinPos -> Σ(_ : BinPos -> BinInt). (BinPos -> BinInt)
    //    Single structural pass returning `(λy. x - y, λy. x - y - 1)` — strictly O(bits)!
    let pos_sub_pair = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let f = b.arrow(p, bi);
            let pair_ty = b.sigma("_", f, |_| f);
            b.arrow(p, pair_ty)
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let f = b.arrow(p, bi);
            let pair_ty = b.sigma("_", f, |_| f);
            let rec = b.c_level(pos_rec, 0);
            let m = b.lam("_", p, |_| pair_ty);
            let my = b.lam("_", p, |_| bi);

            // x = POne:
            //   sub 1 y   = -(y - 1)
            //   subm1 1 y = -y
            let c1_sub = b.lam("y", p, |b| {
                b.app1(ops.bin_neg, b.app1(pos_pred_int, b.var("y")))
            });
            let c1_subm1 = b.lam("y", p, |b| b.app1(bin_neg_ctor, b.var("y")));
            let c1 = b.ascribe(pair_ty, b.pair(c1_sub, c1_subm1));

            // x = PX0 a (2*a):
            //   sub:   y=1 => BPos (pred_double a); y=X0 b => double (sub a b);  y=X1 b => odd_m1 (sub a b)
            //   subm1: y=1 => BPos (pred_double a) - 1 = double(a - 1);
            //          y=X0 b => odd_m1 (sub a b);  y=X1 b => double (subm1 a b)
            let c0 = b.lam("a", p, |b| {
                b.lam("ih", pair_ty, |b| {
                    let sub_a = b.lam("y", p, |b| {
                        let sub_ih = b.fst(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(bin_pos_ctor, b.app1(pos_pred_double, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_double,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_odd_minus1,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    let subm1_a = b.lam("y", p, |b| {
                        let sub_ih = b.fst(b.var("ih"));
                        let subm1_ih = b.snd(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(bin_double, b.app1(pos_pred_int, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_odd_minus1,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_double,
                                            b.apps(b.shift(subm1_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    b.ascribe(pair_ty, b.pair(sub_a, subm1_a))
                })
            });

            // x = PX1 a (2*a + 1):
            //   sub:   y=1 => BPos (X0 a); y=X0 b => odd (sub a b); y=X1 b => double (sub a b)
            //   subm1: y=1 => BPos (pred_double a); y=X0 b => double (sub a b); y=X1 b => odd_m1 (sub a b)
            let cx1 = b.lam("a", p, |b| {
                b.lam("ih", pair_ty, |b| {
                    let sub_a = b.lam("y", p, |b| {
                        let sub_ih = b.fst(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(bin_pos_ctor, b.app1(pos_x0, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_odd,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_double,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    let subm1_a = b.lam("y", p, |b| {
                        let sub_ih = b.fst(b.var("ih"));
                        b.apps(
                            rec,
                            &[
                                my,
                                b.app1(bin_pos_ctor, b.app1(pos_pred_double, b.var("a"))),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_double,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.lam("b", p, |b| {
                                    b.lam("_", bi, |b| {
                                        b.app1(
                                            bin_odd_minus1,
                                            b.apps(b.shift(sub_ih, 0, 2), &[b.var("b")]),
                                        )
                                    })
                                }),
                                b.var("y"),
                            ],
                        )
                    });
                    b.ascribe(pair_ty, b.pair(sub_a, subm1_a))
                })
            });

            b.lam("x", p, |b| b.apps(rec, &[m, c1, c0, cx1, b.var("x")]))
        },
    )?;

    let pos_sub_int = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.c0(bin_int))),
        |b| {
            let p = b.c0(bin_pos);
            b.lam("x", p, |b| b.fst(b.app1(pos_sub_pair, b.var("x"))))
        },
    )?;

    let pos_sub_pos = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.c0(bin_pos))),
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let m = b.lam("_", bi, |_| p);
                    b.apps(
                        rec,
                        &[
                            m,
                            b.c0(pos_one),
                            b.lam("d", p, |b| b.var("d")),
                            b.lam("_", p, |b| b.c0(pos_one)),
                            b.app2(pos_sub_int, b.var("x"), b.var("y")),
                        ],
                    )
                })
            })
        },
    )?;

    // 7. bin_add, bin_sub : BinInt -> BinInt -> BinInt
    let bin_add = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.arrow(b.c0(bin_int), b.c0(bin_int))),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            let mx = b.lam("_", bi, |_| b.arrow(bi, bi));
            let my = b.lam("_", bi, |_| bi);
            let cz = b.lam("y", bi, |b| b.var("y"));
            let cp = b.lam("a", p, |b| {
                b.lam("y", bi, |b| {
                    b.apps(
                        rec,
                        &[
                            my,
                            b.app1(bin_pos_ctor, b.var("a")),
                            b.lam("b", p, |b| {
                                b.app1(bin_pos_ctor, b.app2(pos_add, b.var("a"), b.var("b")))
                            }),
                            b.lam("b", p, |b| b.app2(pos_sub_int, b.var("a"), b.var("b"))),
                            b.var("y"),
                        ],
                    )
                })
            });
            let cn = b.lam("a", p, |b| {
                b.lam("y", bi, |b| {
                    b.apps(
                        rec,
                        &[
                            my,
                            b.app1(bin_neg_ctor, b.var("a")),
                            b.lam("b", p, |b| b.app2(pos_sub_int, b.var("b"), b.var("a"))),
                            b.lam("b", p, |b| {
                                b.app1(bin_neg_ctor, b.app2(pos_add, b.var("a"), b.var("b")))
                            }),
                            b.var("y"),
                        ],
                    )
                })
            });
            b.lam("x", bi, |b| b.apps(rec, &[mx, cz, cp, cn, b.var("x")]))
        },
    )?;

    let bin_sub = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.arrow(b.c0(bin_int), b.c0(bin_int))),
        |b| {
            let bi = b.c0(bin_int);
            b.lam("x", bi, |b| {
                b.lam("y", bi, |b| {
                    b.app2(bin_add, b.var("x"), b.app1(ops.bin_neg, b.var("y")))
                })
            })
        },
    )?;

    // 8. pos_mul : BinPos -> BinPos -> BinPos
    let pos_mul = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.c0(bin_pos))),
        |b| {
            let p = b.c0(bin_pos);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let m = b.lam("_", p, |_| p);
                    let c1 = b.var("y");
                    let c0 = b.lam("_a", p, |b| b.lam("ih", p, |b| b.app1(pos_x0, b.var("ih"))));
                    let cx1 = b.lam("_a", p, |b| {
                        b.lam("ih", p, |b| {
                            b.app2(pos_add, b.var("y"), b.app1(pos_x0, b.var("ih")))
                        })
                    });
                    b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
                })
            })
        },
    )?;

    // 9. bin_mul : BinInt -> BinInt -> BinInt
    let bin_mul = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.arrow(b.c0(bin_int), b.c0(bin_int))),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            let mx = b.lam("_", bi, |_| b.arrow(bi, bi));
            let my = b.lam("_", bi, |_| bi);
            let cz = b.lam("_y", bi, |b| b.c0(bin_zero));
            let cp = b.lam("a", p, |b| {
                b.lam("y", bi, |b| {
                    b.apps(
                        rec,
                        &[
                            my,
                            b.c0(bin_zero),
                            b.lam("b", p, |b| {
                                b.app1(bin_pos_ctor, b.app2(pos_mul, b.var("a"), b.var("b")))
                            }),
                            b.lam("b", p, |b| {
                                b.app1(bin_neg_ctor, b.app2(pos_mul, b.var("a"), b.var("b")))
                            }),
                            b.var("y"),
                        ],
                    )
                })
            });
            let cn = b.lam("a", p, |b| {
                b.lam("y", bi, |b| {
                    b.apps(
                        rec,
                        &[
                            my,
                            b.c0(bin_zero),
                            b.lam("b", p, |b| {
                                b.app1(bin_neg_ctor, b.app2(pos_mul, b.var("a"), b.var("b")))
                            }),
                            b.lam("b", p, |b| {
                                b.app1(bin_pos_ctor, b.app2(pos_mul, b.var("a"), b.var("b")))
                            }),
                            b.var("y"),
                        ],
                    )
                })
            });
            b.lam("x", bi, |b| b.apps(rec, &[mx, cz, cp, cn, b.var("x")]))
        },
    )?;

    // 10. pos_subm1 : BinPos -> BinPos -> BinInt  (projection of pos_sub_pair)
    let pos_subm1 = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.arrow(b.c0(bin_pos), b.c0(bin_int))),
        |b| {
            let p = b.c0(bin_pos);
            b.lam("x", p, |b| b.snd(b.app1(pos_sub_pair, b.var("x"))))
        },
    )?;

    // 11. pos_pred_double_succ : Π(x : BinPos). Id BinPos (pos_pred_double (pos_succ x)) (PX1 x)
    let pos_pred_double_succ = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            b.pi("x", p, |b| {
                let x = b.var("x");
                b.id(
                    p,
                    b.app1(pos_pred_double, b.app1(pos_succ, x)),
                    b.app1(pos_x1, x),
                )
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("x_", p, |b| {
                    let x = b.var("x_");
                    b.id(
                        p,
                        b.app1(pos_pred_double, b.app1(pos_succ, x)),
                        b.app1(pos_x1, x),
                    )
                });
                let c1 = b.refl(p, b.app1(pos_x1, b.c0(pos_one)));
                let c0 = b.lam("a", p, |b| {
                    let xa = b.app1(pos_x0, b.var("a"));
                    let ih_ty = b.id(
                        p,
                        b.app1(pos_pred_double, b.app1(pos_succ, b.var("a"))),
                        b.app1(pos_x1, b.var("a")),
                    );
                    b.lam("_ih", ih_ty, |b| {
                        b.refl(p, b.app1(pos_x1, b.shift(xa, 0, 1)))
                    })
                });
                let cx1 = b.lam("a", p, |b| {
                    let a = b.var("a");
                    let ih_ty = b.id(
                        p,
                        b.app1(pos_pred_double, b.app1(pos_succ, a)),
                        b.app1(pos_x1, a),
                    );
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let f = b.lam("_z", p, |b| b.app1(pos_x1, b.var("_z")));
                        b.cong(
                            p,
                            p,
                            f,
                            b.app1(pos_pred_double, b.app1(pos_succ, a)),
                            b.app1(pos_x1, a),
                            b.var("ih"),
                        )
                    })
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    // 12. pos_pred_int_succ : Π(x : BinPos). Id BinInt (pos_pred_int (pos_succ x)) (BPos x)
    let pos_pred_int_succ = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            b.pi("x", p, |b| {
                let x = b.var("x");
                b.id(
                    bi,
                    b.app1(pos_pred_int, b.app1(pos_succ, x)),
                    b.app1(bin_pos_ctor, x),
                )
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            b.lam("x", p, |b| {
                let m = b.lam("x_", p, |b| {
                    let x = b.var("x_");
                    b.id(
                        bi,
                        b.app1(pos_pred_int, b.app1(pos_succ, x)),
                        b.app1(bin_pos_ctor, x),
                    )
                });
                pos_case(
                    b,
                    ops,
                    m,
                    b.var("x"),
                    |b| b.refl(bi, b.app1(bin_pos_ctor, b.c0(pos_one))),
                    |b, a| b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x0, a))),
                    |b, a| {
                        let f = b.lam("_z", p, |b| b.app1(bin_pos_ctor, b.var("_z")));
                        b.cong(
                            p,
                            bi,
                            f,
                            b.app1(pos_pred_double, b.app1(pos_succ, a)),
                            b.app1(pos_x1, a),
                            b.app1(pos_pred_double_succ, a),
                        )
                    },
                )
            })
        },
    )?;

    // 13. pos_sub_self : Π(x : BinPos). Id BinInt (pos_sub_int x x) BZero
    let pos_sub_self = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            b.pi("x", p, |b| {
                b.id(
                    bi,
                    b.app2(pos_sub_int, b.var("x"), b.var("x")),
                    b.c0(bin_zero),
                )
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("x_", p, |b| {
                    b.id(
                        bi,
                        b.app2(pos_sub_int, b.var("x_"), b.var("x_")),
                        b.c0(bin_zero),
                    )
                });
                let c1 = b.refl(bi, b.c0(bin_zero));
                let step = |b: &Builder<'_>| {
                    b.lam("a", p, |b| {
                        let a = b.var("a");
                        let ih_ty = b.id(bi, b.app2(pos_sub_int, a, a), b.c0(bin_zero));
                        b.lam("ih", ih_ty, |b| {
                            let a = b.var("a");
                            let f = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                            b.cong(
                                bi,
                                bi,
                                f,
                                b.app2(pos_sub_int, a, a),
                                b.c0(bin_zero),
                                b.var("ih"),
                            )
                        })
                    })
                };
                b.apps(rec, &[m, c1, step(b), step(b), b.var("x")])
            })
        },
    )?;

    // 14. pos_sub_succ_self : Π(x : BinPos). Id BinInt (pos_sub_int (pos_succ x) x) (BPos POne)
    let pos_sub_succ_self = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            b.pi("x", p, |b| {
                b.id(
                    bi,
                    b.app2(pos_sub_int, b.app1(pos_succ, b.var("x")), b.var("x")),
                    b.app1(bin_pos_ctor, b.c0(pos_one)),
                )
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let rec = b.c_level(pos_rec, 0);
            let one = b.app1(bin_pos_ctor, b.c0(pos_one));
            b.lam("x", p, |b| {
                let m = b.lam("x_", p, |b| {
                    b.id(
                        bi,
                        b.app2(pos_sub_int, b.app1(pos_succ, b.var("x_")), b.var("x_")),
                        one,
                    )
                });
                let c1 = b.refl(bi, one);
                let c0 = b.lam("a", p, |b| {
                    let a = b.var("a");
                    let ih_ty = b.id(bi, b.app2(pos_sub_int, b.app1(pos_succ, a), a), one);
                    b.lam("_ih", ih_ty, |b| {
                        let a = b.var("a");
                        let f = b.lam("_z", bi, |b| b.app1(bin_odd, b.var("_z")));
                        b.cong(
                            bi,
                            bi,
                            f,
                            b.app2(pos_sub_int, a, a),
                            b.c0(bin_zero),
                            b.app1(pos_sub_self, a),
                        )
                    })
                });
                let cx1 = b.lam("a", p, |b| {
                    let a = b.var("a");
                    let ih_ty = b.id(bi, b.app2(pos_sub_int, b.app1(pos_succ, a), a), one);
                    b.lam("ih", ih_ty, |b| {
                        let a = b.var("a");
                        let f = b.lam("_z", bi, |b| b.app1(bin_odd_minus1, b.var("_z")));
                        b.cong(
                            bi,
                            bi,
                            f,
                            b.app2(pos_sub_int, b.app1(pos_succ, a), a),
                            one,
                            b.var("ih"),
                        )
                    })
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    // 15. pos_sub_add_triple :
    //     Π(a b : BinPos).
    //       Σ(_ : Id BinInt (pos_sub_int (pos_add a b) b) (BPos a)).
    //       Σ(_ : Id BinInt (pos_sub_int (pos_add_carry a b) b) (BPos (pos_succ a))).
    //         Id BinInt (pos_subm1 (pos_add_carry a b) b) (BPos a)
    let pos_sub_add_triple = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    let e1 = b.id(
                        bi,
                        b.app2(pos_sub_int, b.app2(pos_add, a, bv), bv),
                        b.app1(bin_pos_ctor, a),
                    );
                    let e2 = b.id(
                        bi,
                        b.app2(pos_sub_int, b.app2(pos_add_carry, a, bv), bv),
                        b.app1(bin_pos_ctor, b.app1(pos_succ, a)),
                    );
                    let e3 = b.id(
                        bi,
                        b.app2(pos_subm1, b.app2(pos_add_carry, a, bv), bv),
                        b.app1(bin_pos_ctor, a),
                    );
                    b.sigma("_1", e1, |b| {
                        b.sigma("_2", b.shift(e2, 0, 1), |b| b.shift(e3, 0, 2))
                    })
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let rec = b.c_level(pos_rec, 0);
            let triple_ty = |b: &Builder<'_>, a: TermHandle, bv: TermHandle| {
                let e1 = b.id(
                    bi,
                    b.app2(pos_sub_int, b.app2(pos_add, a, bv), bv),
                    b.app1(bin_pos_ctor, a),
                );
                let e2 = b.id(
                    bi,
                    b.app2(pos_sub_int, b.app2(pos_add_carry, a, bv), bv),
                    b.app1(bin_pos_ctor, b.app1(pos_succ, a)),
                );
                let e3 = b.id(
                    bi,
                    b.app2(pos_subm1, b.app2(pos_add_carry, a, bv), bv),
                    b.app1(bin_pos_ctor, a),
                );
                b.sigma("_1", e1, |b| {
                    b.sigma("_2", b.shift(e2, 0, 1), |b| b.shift(e3, 0, 2))
                })
            };
            let pack = |b: &Builder<'_>,
                        a: TermHandle,
                        bv: TermHandle,
                        p1: TermHandle,
                        p2: TermHandle,
                        p3: TermHandle| {
                let t = triple_ty(b, a, bv);
                let e2 = b.id(
                    bi,
                    b.app2(pos_sub_int, b.app2(pos_add_carry, a, bv), bv),
                    b.app1(bin_pos_ctor, b.app1(pos_succ, a)),
                );
                let e3 = b.id(
                    bi,
                    b.app2(pos_subm1, b.app2(pos_add_carry, a, bv), bv),
                    b.app1(bin_pos_ctor, a),
                );
                let inner_ty = b.sigma("_2", e2, |b| b.shift(e3, 0, 1));
                b.ascribe(t, b.pair(p1, b.ascribe(inner_ty, b.pair(p2, p3))))
            };
            let odd_m1_from = |b: &Builder<'_>, lhs: TermHandle, a: TermHandle, eq: TermHandle| {
                let f = b.lam("_z", bi, |b| b.app1(bin_odd_minus1, b.var("_z")));
                let s1 = b.cong(
                    bi,
                    bi,
                    f,
                    lhs,
                    b.app1(bin_pos_ctor, b.app1(pos_succ, a)),
                    eq,
                );
                let g = b.lam("_z", p, |b| b.app1(bin_pos_ctor, b.var("_z")));
                let s2 = b.cong(
                    p,
                    bi,
                    g,
                    b.app1(pos_pred_double, b.app1(pos_succ, a)),
                    b.app1(pos_x1, a),
                    b.app1(pos_pred_double_succ, a),
                );
                b.trans(
                    bi,
                    b.app1(bin_odd_minus1, lhs),
                    b.app1(bin_pos_ctor, b.app1(pos_pred_double, b.app1(pos_succ, a))),
                    b.app1(bin_pos_ctor, b.app1(pos_x1, a)),
                    s1,
                    s2,
                )
            };

            let motive_a = b.lam("a_", p, |b| {
                b.pi("b", p, |b| triple_ty(b, b.var("a_"), b.var("b")))
            });

            // Base case a = POne:
            let c1 = b.lam("b", p, |b| {
                let mb = b.lam("b_", p, |b| triple_ty(b, b.c0(pos_one), b.var("b_")));
                let one = b.c0(pos_one);
                pos_case(
                    b,
                    ops,
                    mb,
                    b.var("b"),
                    // b = POne: all 3 are Refl!
                    |b| {
                        pack(
                            b,
                            one,
                            one,
                            b.refl(bi, b.app1(bin_pos_ctor, one)),
                            b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x0, one))),
                            b.refl(bi, b.app1(bin_pos_ctor, one)),
                        )
                    },
                    // b = PX0 b':
                    //   e1: sub (succ (X0 b')) (X0 b') = BPos 1  (pos_sub_succ_self)
                    //   e2: sub (X0 (succ b')) (X0 b') = double (sub (succ b') b') = double (BPos 1) = BPos (X0 1)
                    //   e3: subm1 (X0 (succ b')) (X0 b') = odd_m1 (sub (succ b') b') = odd_m1 (BPos 1) = BPos 1
                    |b, b0| {
                        let xb = b.app1(pos_x0, b0);
                        let p1 = b.app1(pos_sub_succ_self, xb);
                        let h = b.app1(pos_sub_succ_self, b0);
                        let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                        let p2 = b.cong(
                            bi,
                            bi,
                            fd,
                            b.app2(pos_sub_int, b.app1(pos_succ, b0), b0),
                            b.app1(bin_pos_ctor, one),
                            h,
                        );
                        let fm = b.lam("_z", bi, |b| b.app1(bin_odd_minus1, b.var("_z")));
                        let p3 = b.cong(
                            bi,
                            bi,
                            fm,
                            b.app2(pos_sub_int, b.app1(pos_succ, b0), b0),
                            b.app1(bin_pos_ctor, one),
                            h,
                        );
                        pack(b, one, xb, p1, p2, p3)
                    },
                    // b = PX1 b':
                    //   e1: sub (succ (X1 b')) (X1 b') = BPos 1
                    //   e2: sub (X1 (succ b')) (X1 b') = double (sub (succ b') b') = BPos (X0 1)
                    //   e3: subm1 (X1 (succ b')) (X1 b') = odd_m1 (sub (succ b') b') = BPos 1
                    |b, b1| {
                        let xb = b.app1(pos_x1, b1);
                        let p1 = b.app1(pos_sub_succ_self, xb);
                        let h = b.app1(pos_sub_succ_self, b1);
                        let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                        let p2 = b.cong(
                            bi,
                            bi,
                            fd,
                            b.app2(pos_sub_int, b.app1(pos_succ, b1), b1),
                            b.app1(bin_pos_ctor, one),
                            h,
                        );
                        let fm = b.lam("_z", bi, |b| b.app1(bin_odd_minus1, b.var("_z")));
                        let p3 = b.cong(
                            bi,
                            bi,
                            fm,
                            b.app2(pos_sub_int, b.app1(pos_succ, b1), b1),
                            b.app1(bin_pos_ctor, one),
                            h,
                        );
                        pack(b, one, xb, p1, p2, p3)
                    },
                )
            });

            // Step a = PX0 a'
            let c0 = b.lam("a'", p, |b| {
                let ih_ty = b.pi("b", p, |b| triple_ty(b, b.var("a'"), b.var("b")));
                b.lam("ih", ih_ty, |b| {
                    b.lam("b", p, |b| {
                        let xa = b.app1(pos_x0, b.var("a'"));
                        let mb = b.lam("b_", p, |b| triple_ty(b, b.shift(xa, 0, 1), b.var("b_")));
                        pos_case(
                            b,
                            ops,
                            mb,
                            b.var("b"),
                            // b = POne
                            |b| {
                                let a = b.var("a'");
                                let xa = b.app1(pos_x0, a);
                                let p1 = b.refl(bi, b.app1(bin_pos_ctor, xa));
                                let g = b.lam("_z", p, |b| b.app1(bin_pos_ctor, b.var("_z")));
                                let p2 = b.cong(
                                    p,
                                    bi,
                                    g,
                                    b.app1(pos_pred_double, b.app1(pos_succ, a)),
                                    b.app1(pos_x1, a),
                                    b.app1(pos_pred_double_succ, a),
                                );
                                let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                                let p3 = b.cong(
                                    bi,
                                    bi,
                                    fd,
                                    b.app1(pos_pred_int, b.app1(pos_succ, a)),
                                    b.app1(bin_pos_ctor, a),
                                    b.app1(pos_pred_int_succ, a),
                                );
                                pack(b, xa, b.c0(pos_one), p1, p2, p3)
                            },
                            // b = PX0 b'
                            |b, b0| {
                                let a = b.var("a'");
                                let xa = b.app1(pos_x0, a);
                                let xb = b.app1(pos_x0, b0);
                                let ih_b = b.apps(b.var("ih"), &[b0]);
                                let e1 = b.fst(ih_b);
                                let lhs1 = b.app2(pos_sub_int, b.app2(pos_add, a, b0), b0);
                                let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                                let fo = b.lam("_z", bi, |b| b.app1(bin_odd, b.var("_z")));
                                let p1 = b.cong(bi, bi, fd, lhs1, b.app1(bin_pos_ctor, a), e1);
                                let p2 = b.cong(bi, bi, fo, lhs1, b.app1(bin_pos_ctor, a), e1);
                                pack(b, xa, xb, p1, p2, p1)
                            },
                            // b = PX1 b'
                            |b, b1| {
                                let a = b.var("a'");
                                let xa = b.app1(pos_x0, a);
                                let xb = b.app1(pos_x1, b1);
                                let ih_b = b.apps(b.var("ih"), &[b1]);
                                let e1 = b.fst(ih_b);
                                let e2 = b.fst(b.snd(ih_b));
                                let e3 = b.snd(b.snd(ih_b));
                                let lhs1 = b.app2(pos_sub_int, b.app2(pos_add, a, b1), b1);
                                let lhs2 = b.app2(pos_sub_int, b.app2(pos_add_carry, a, b1), b1);
                                let lhs3 = b.app2(pos_subm1, b.app2(pos_add_carry, a, b1), b1);
                                let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                                let p1 = b.cong(bi, bi, fd, lhs1, b.app1(bin_pos_ctor, a), e1);
                                let p2 = odd_m1_from(b, lhs2, a, e2);
                                let p3 = b.cong(bi, bi, fd, lhs3, b.app1(bin_pos_ctor, a), e3);
                                pack(b, xa, xb, p1, p2, p3)
                            },
                        )
                    })
                })
            });

            // Step a = PX1 a'
            let cx1 = b.lam("a'", p, |b| {
                let ih_ty = b.pi("b", p, |b| triple_ty(b, b.var("a'"), b.var("b")));
                b.lam("ih", ih_ty, |b| {
                    b.lam("b", p, |b| {
                        let xa = b.app1(pos_x1, b.var("a'"));
                        let mb = b.lam("b_", p, |b| triple_ty(b, b.shift(xa, 0, 1), b.var("b_")));
                        pos_case(
                            b,
                            ops,
                            mb,
                            b.var("b"),
                            // b = POne
                            |b| {
                                let a = b.var("a'");
                                let xa = b.app1(pos_x1, a);
                                let g = b.lam("_z", p, |b| b.app1(bin_pos_ctor, b.var("_z")));
                                let p1 = b.cong(
                                    p,
                                    bi,
                                    g,
                                    b.app1(pos_pred_double, b.app1(pos_succ, a)),
                                    xa,
                                    b.app1(pos_pred_double_succ, a),
                                );
                                let p2 = b.refl(
                                    bi,
                                    b.app1(bin_pos_ctor, b.app1(pos_x0, b.app1(pos_succ, a))),
                                );
                                pack(b, xa, b.c0(pos_one), p1, p2, p1)
                            },
                            // b = PX0 b'
                            |b, b0| {
                                let a = b.var("a'");
                                let xa = b.app1(pos_x1, a);
                                let xb = b.app1(pos_x0, b0);
                                let ih_b = b.apps(b.var("ih"), &[b0]);
                                let e1 = b.fst(ih_b);
                                let e2 = b.fst(b.snd(ih_b));
                                let lhs1 = b.app2(pos_sub_int, b.app2(pos_add, a, b0), b0);
                                let lhs2 = b.app2(pos_sub_int, b.app2(pos_add_carry, a, b0), b0);
                                let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                                let fo = b.lam("_z", bi, |b| b.app1(bin_odd, b.var("_z")));
                                let p1 = b.cong(bi, bi, fo, lhs1, b.app1(bin_pos_ctor, a), e1);
                                let p2 = b.cong(
                                    bi,
                                    bi,
                                    fd,
                                    lhs2,
                                    b.app1(bin_pos_ctor, b.app1(pos_succ, a)),
                                    e2,
                                );
                                let p3 = odd_m1_from(b, lhs2, a, e2);
                                pack(b, xa, xb, p1, p2, p3)
                            },
                            // b = PX1 b'
                            |b, b1| {
                                let a = b.var("a'");
                                let xa = b.app1(pos_x1, a);
                                let xb = b.app1(pos_x1, b1);
                                let ih_b = b.apps(b.var("ih"), &[b1]);
                                let e2 = b.fst(b.snd(ih_b));
                                let lhs2 = b.app2(pos_sub_int, b.app2(pos_add_carry, a, b1), b1);
                                let fd = b.lam("_z", bi, |b| b.app1(bin_double, b.var("_z")));
                                let p1 = odd_m1_from(b, lhs2, a, e2);
                                let p2 = b.cong(
                                    bi,
                                    bi,
                                    fd,
                                    lhs2,
                                    b.app1(bin_pos_ctor, b.app1(pos_succ, a)),
                                    e2,
                                );
                                pack(b, xa, xb, p1, p2, p1)
                            },
                        )
                    })
                })
            });

            b.lam("a", p, |b| {
                b.apps(rec, &[motive_a, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // 16. pos_sub_add_cancel : Π(a b : BinPos). Id BinPos (pos_sub_pos (pos_add a b) b) a
    let pos_sub_add_cancel = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.id(p, b.app2(pos_sub_pos, b.app2(pos_add, a, bv), bv), a)
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let bi_rec = b.c_level(bin_int_rec, 0);
            b.lam("a", p, |b| {
                b.lam("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    let e1 = b.fst(b.app2(pos_sub_add_triple, a, bv));
                    let f = b.lam("_z", bi, |b| {
                        let m = b.lam("_", bi, |_| p);
                        b.apps(
                            bi_rec,
                            &[
                                m,
                                b.c0(pos_one),
                                b.lam("d", p, |b| b.var("d")),
                                b.lam("_", p, |b| b.c0(pos_one)),
                                b.var("_z"),
                            ],
                        )
                    });
                    b.cong(
                        bi,
                        p,
                        f,
                        b.app2(pos_sub_int, b.app2(pos_add, a, bv), bv),
                        b.app1(bin_pos_ctor, a),
                        e1,
                    )
                })
            })
        },
    )?;

    Some(BinaryArithOps {
        pos_succ,
        pos_pred_double,
        pos_pred_int,
        pos_add_pair,
        pos_add,
        pos_add_carry,
        pos_sub_pair,
        pos_sub_int,
        pos_sub_pos,
        pos_mul,
        bin_double,
        bin_odd,
        bin_succ,
        bin_pred,
        bin_add,
        bin_sub,
        bin_mul,
        pos_sub_add_cancel,
    })
}

/// Emit checked conversions `pos_to_int`, `bin_to_int`, `int_to_bin` and binary-numeral
/// step lemmas (`zero`, `one`, `double`, `odd`, `neg`, `int_to_bin_bin_to_int`) using only
/// [`IntegerCore`] and [`BinaryArithOps`] (zero assumptions).
pub(super) fn emit_binary_int_bridge(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    ops: BinaryOps,
    arith: BinaryArithOps,
) -> Option<BinaryIntBridge> {
    let BinaryOps {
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
        bin_neg,
        ..
    } = ops;
    let BinaryArithOps {
        pos_succ,
        pos_pred_double,
        pos_pred_int,
        bin_double,
        bin_odd,
        bin_succ,
        bin_pred,
        ..
    } = arith;

    // 1. pos_to_int : BinPos -> Int
    let pos_to_int = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_pos), b.c0(c.int)),
        |b| {
            let p = b.c0(bin_pos);
            let i = b.c0(c.int);
            let rec = b.c_level(pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("_", p, |_| i);
                let c1 = b.c0(c.int_one);
                let c0 = b.lam("_a", p, |b| {
                    b.lam("ih", i, |b| b.app1(c.int_double, b.var("ih")))
                });
                let cx1 = b.lam("_a", p, |b| {
                    b.lam("ih", i, |b| b.app1(c.int_odd, b.var("ih")))
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    // 2. bin_to_int : BinInt -> Int
    let bin_to_int = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin_int), b.c0(c.int)),
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let i = b.c0(c.int);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("x", bi, |b| {
                let m = b.lam("_", bi, |_| i);
                b.apps(
                    rec,
                    &[
                        m,
                        b.c0(c.int_zero),
                        b.lam("a", p, |b| b.app1(pos_to_int, b.var("a"))),
                        b.lam("a", p, |b| {
                            b.app1(c.int_neg, b.app1(pos_to_int, b.var("a")))
                        }),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    // 3. nat_to_bin : Nat -> BinInt
    let nat_to_bin = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(c.nat), b.c0(bin_int)),
        |b| {
            let n = b.c0(c.nat);
            let bi = b.c0(bin_int);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("k", n, |b| {
                let m = b.lam("_", n, |_| bi);
                let s = b.lam("_m", n, |b| {
                    b.lam("ih", bi, |b| b.app1(bin_succ, b.var("ih")))
                });
                b.apps(nrec, &[m, b.c0(bin_zero), s, b.var("k")])
            })
        },
    )?;

    // 4. int_to_bin : Int -> BinInt
    let int_to_bin = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(c.int), b.c0(bin_int)),
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("x", i, |b| {
                let m = b.lam("_", i, |_| bi);
                let nn = b.lam("k", n, |b| b.app1(nat_to_bin, b.var("k")));
                let ns = b.lam("k", n, |b| {
                    b.app1(bin_pred, b.app1(bin_neg, b.app1(nat_to_bin, b.var("k"))))
                });
                b.apps(irec, &[m, nn, ns, b.var("x")])
            })
        },
    )?;

    // Helper lemmas on BinPos / BinInt for the binary-step equations:
    // 5a. pos_succ_pred_double : Π(a : BinPos). Id BinPos (pos_succ (pos_pred_double a)) (PX0 a)
    let pos_succ_pred_double = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            b.pi("a", p, |b| {
                let a = b.var("a");
                b.id(
                    p,
                    b.app1(pos_succ, b.app1(pos_pred_double, a)),
                    b.app1(pos_x0, a),
                )
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let rec = b.c_level(pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("a_", p, |b| {
                    let a = b.var("a_");
                    b.id(
                        p,
                        b.app1(pos_succ, b.app1(pos_pred_double, a)),
                        b.app1(pos_x0, a),
                    )
                });
                let c1 = b.refl(p, b.app1(pos_x0, b.c0(pos_one)));
                let c0 = b.lam("x", p, |b| {
                    let x = b.var("x");
                    let ih_ty = b.id(
                        p,
                        b.app1(pos_succ, b.app1(pos_pred_double, x)),
                        b.app1(pos_x0, x),
                    );
                    b.lam("ih", ih_ty, |b| {
                        let x = b.var("x");
                        let f = b.lam("_z", p, |b| b.app1(pos_x0, b.var("_z")));
                        b.cong(
                            p,
                            p,
                            f,
                            b.app1(pos_succ, b.app1(pos_pred_double, x)),
                            b.app1(pos_x0, x),
                            b.var("ih"),
                        )
                    })
                });
                let cx1 = b.lam("x", p, |b| {
                    let x = b.var("x");
                    let ih_ty = b.id(
                        p,
                        b.app1(pos_succ, b.app1(pos_pred_double, x)),
                        b.app1(pos_x0, x),
                    );
                    b.lam("_ih", ih_ty, |b| {
                        let x = b.var("x");
                        b.refl(p, b.app1(pos_x0, b.app1(pos_x1, x)))
                    })
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // 5b. bin_neg_neg : Π(z : BinInt). Id BinInt (bin_neg (bin_neg z)) z
    let bin_neg_neg = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                b.id(bi, b.app1(bin_neg, b.app1(bin_neg, b.var("z"))), b.var("z"))
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    b.id(
                        bi,
                        b.app1(bin_neg, b.app1(bin_neg, b.var("z_"))),
                        b.var("z_"),
                    )
                });
                b.apps(
                    rec,
                    &[
                        m,
                        b.refl(bi, b.c0(bin_zero)),
                        b.lam("a", p, |b| b.refl(bi, b.app1(bin_pos_ctor, b.var("a")))),
                        b.lam("a", p, |b| b.refl(bi, b.app1(bin_neg_ctor, b.var("a")))),
                        b.var("z"),
                    ],
                )
            })
        },
    )?;

    // 5c. bin_neg_succ : Π(z : BinInt). Id BinInt (bin_neg (bin_succ z)) (bin_pred (bin_neg z))
    let bin_neg_succ = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_neg, b.app1(bin_succ, z)),
                    b.app1(bin_pred, b.app1(bin_neg, z)),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_neg, b.app1(bin_succ, z)),
                        b.app1(bin_pred, b.app1(bin_neg, z)),
                    )
                });
                let cz = b.refl(bi, b.app1(bin_neg_ctor, b.c0(pos_one)));
                let cp = b.lam("a", p, |b| {
                    b.refl(bi, b.app1(bin_neg_ctor, b.app1(pos_succ, b.var("a"))))
                });
                let cn = b.lam("a", p, |b| {
                    b.app1(bin_neg_neg, b.app1(pos_pred_int, b.var("a")))
                });
                b.apps(rec, &[m, cz, cp, cn, b.var("z")])
            })
        },
    )?;

    // 5d. bin_neg_pred : Π(z : BinInt). Id BinInt (bin_neg (bin_pred z)) (bin_succ (bin_neg z))
    let bin_neg_pred = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_neg, b.app1(bin_pred, z)),
                    b.app1(bin_succ, b.app1(bin_neg, z)),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_neg, b.app1(bin_pred, z)),
                        b.app1(bin_succ, b.app1(bin_neg, z)),
                    )
                });
                let cz = b.refl(bi, b.app1(bin_pos_ctor, b.c0(pos_one)));
                let cp = b.lam("a", p, |b| {
                    b.refl(bi, b.app1(bin_neg, b.app1(pos_pred_int, b.var("a"))))
                });
                let cn = b.lam("a", p, |b| {
                    b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_succ, b.var("a"))))
                });
                b.apps(rec, &[m, cz, cp, cn, b.var("z")])
            })
        },
    )?;

    // 5e. bin_succ_succ_double : Π(z : BinInt). Id BinInt (bin_succ (bin_succ (bin_double z))) (bin_double (bin_succ z))
    let bin_succ_succ_double = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_succ, b.app1(bin_succ, b.app1(bin_double, z))),
                    b.app1(bin_double, b.app1(bin_succ, z)),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_succ, b.app1(bin_succ, b.app1(bin_double, z))),
                        b.app1(bin_double, b.app1(bin_succ, z)),
                    )
                });
                let cz = b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x0, b.c0(pos_one))));
                let cp = b.lam("a", p, |b| {
                    b.refl(
                        bi,
                        b.app1(bin_pos_ctor, b.app1(pos_x0, b.app1(pos_succ, b.var("a")))),
                    )
                });
                let cn = b.lam("a", p, |b| {
                    let ma = b.lam("a_", p, |b| {
                        let z = b.app1(bin_neg_ctor, b.var("a_"));
                        b.id(
                            bi,
                            b.app1(bin_succ, b.app1(bin_succ, b.app1(bin_double, z))),
                            b.app1(bin_double, b.app1(bin_succ, z)),
                        )
                    });
                    pos_case(
                        b,
                        ops,
                        ma,
                        b.var("a"),
                        |b| b.refl(bi, b.c0(bin_zero)),
                        |b, x| {
                            // a = X0 x:
                            //   double (BNeg (X0 x)) = BNeg (X0 (X0 x))
                            //   succ^2 (BNeg (X0 (X0 x))) = BNeg (X0 (pred_double x))  (Refl!)
                            //   double (succ (BNeg (X0 x))) = double (BNeg (pred_double x)) = BNeg (X0 (pred_double x))
                            b.refl(
                                bi,
                                b.app1(bin_neg_ctor, b.app1(pos_x0, b.app1(pos_pred_double, x))),
                            )
                        },
                        |b, x| {
                            // a = X1 x:
                            //   double (BNeg (X1 x)) = BNeg (X0 (X1 x))
                            //   succ (BNeg (X0 (X1 x))) = BNeg (X1 (X0 x))
                            //   succ (BNeg (X1 (X0 x))) = BNeg (X0 (X0 x))
                            //   double (succ (BNeg (X1 x))) = double (BNeg (X0 x)) = BNeg (X0 (X0 x))
                            b.refl(bi, b.app1(bin_neg_ctor, b.app1(pos_x0, b.app1(pos_x0, x))))
                        },
                    )
                });
                b.apps(rec, &[m, cz, cp, cn, b.var("z")])
            })
        },
    )?;

    // 5f. nat_to_bin_double : Π(k : Nat). Id BinInt (nat_to_bin (nat_double k)) (bin_double (nat_to_bin k))
    let nat_to_bin_double = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let bi = b.c0(bin_int);
            b.pi("k", n, |b| {
                let k = b.var("k");
                b.id(
                    bi,
                    b.app1(nat_to_bin, b.app1(c.nat_double, k)),
                    b.app1(bin_double, b.app1(nat_to_bin, k)),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let bi = b.c0(bin_int);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("k", n, |b| {
                let m = b.lam("k_", n, |b| {
                    let k = b.var("k_");
                    b.id(
                        bi,
                        b.app1(nat_to_bin, b.app1(c.nat_double, k)),
                        b.app1(bin_double, b.app1(nat_to_bin, k)),
                    )
                });
                let cz = b.refl(bi, b.c0(bin_zero));
                let cs = b.lam("j", n, |b| {
                    let j = b.var("j");
                    let ih_ty = b.id(
                        bi,
                        b.app1(nat_to_bin, b.app1(c.nat_double, j)),
                        b.app1(bin_double, b.app1(nat_to_bin, j)),
                    );
                    b.lam("ih", ih_ty, |b| {
                        let j = b.var("j");
                        let ntj = b.app1(nat_to_bin, j);
                        let lhs = b.app1(nat_to_bin, b.app1(c.nat_double, j));
                        let mid = b.app1(bin_double, ntj);
                        let f = b.lam("_z", bi, |b| {
                            b.app1(bin_succ, b.app1(bin_succ, b.var("_z")))
                        });
                        let s1 = b.cong(bi, bi, f, lhs, mid, b.var("ih"));
                        let s2 = b.app1(bin_succ_succ_double, ntj);
                        b.trans(
                            bi,
                            b.app1(bin_succ, b.app1(bin_succ, lhs)),
                            b.app1(bin_succ, b.app1(bin_succ, mid)),
                            b.app1(bin_double, b.app1(bin_succ, ntj)),
                            s1,
                            s2,
                        )
                    })
                });
                b.apps(nrec, &[m, cz, cs, b.var("k")])
            })
        },
    )?;

    // 5g. bin_neg_double : Π(z : BinInt). Id BinInt (bin_neg (bin_double z)) (bin_double (bin_neg z))
    let bin_neg_double = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_neg, b.app1(bin_double, z)),
                    b.app1(bin_double, b.app1(bin_neg, z)),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_neg, b.app1(bin_double, z)),
                        b.app1(bin_double, b.app1(bin_neg, z)),
                    )
                });
                b.apps(
                    rec,
                    &[
                        m,
                        b.refl(bi, b.c0(bin_zero)),
                        b.lam("a", p, |b| {
                            b.refl(bi, b.app1(bin_neg_ctor, b.app1(pos_x0, b.var("a"))))
                        }),
                        b.lam("a", p, |b| {
                            b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x0, b.var("a"))))
                        }),
                        b.var("z"),
                    ],
                )
            })
        },
    )?;

    // 5h. bin_pred_pred_double : Π(z : BinInt). Id BinInt (bin_pred (bin_pred (bin_double z))) (bin_double (bin_pred z))
    let bin_pred_pred_double = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_pred, b.app1(bin_pred, b.app1(bin_double, z))),
                    b.app1(bin_double, b.app1(bin_pred, z)),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_pred, b.app1(bin_pred, b.app1(bin_double, z))),
                        b.app1(bin_double, b.app1(bin_pred, z)),
                    )
                });
                let cz = b.refl(bi, b.app1(bin_neg_ctor, b.app1(pos_x0, b.c0(pos_one))));
                let cn = b.lam("a", p, |b| {
                    b.refl(
                        bi,
                        b.app1(bin_neg_ctor, b.app1(pos_x0, b.app1(pos_succ, b.var("a")))),
                    )
                });
                let cp = b.lam("a", p, |b| {
                    let ma = b.lam("a_", p, |b| {
                        let z = b.app1(bin_pos_ctor, b.var("a_"));
                        b.id(
                            bi,
                            b.app1(bin_pred, b.app1(bin_pred, b.app1(bin_double, z))),
                            b.app1(bin_double, b.app1(bin_pred, z)),
                        )
                    });
                    pos_case(
                        b,
                        ops,
                        ma,
                        b.var("a"),
                        |b| b.refl(bi, b.c0(bin_zero)),
                        |b, x| {
                            b.refl(
                                bi,
                                b.app1(bin_pos_ctor, b.app1(pos_x0, b.app1(pos_pred_double, x))),
                            )
                        },
                        |b, x| b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x0, b.app1(pos_x0, x)))),
                    )
                });
                b.apps(rec, &[m, cz, cp, cn, b.var("z")])
            })
        },
    )?;

    // 5i. bin_succ_double_eq_odd : Π(z : BinInt). Id BinInt (bin_succ (bin_double z)) (bin_odd z)
    let bin_succ_double_eq_odd = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_succ, b.app1(bin_double, z)),
                    b.app1(bin_odd, z),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_succ, b.app1(bin_double, z)),
                        b.app1(bin_odd, z),
                    )
                });
                b.apps(
                    rec,
                    &[
                        m,
                        b.refl(bi, b.app1(bin_pos_ctor, b.c0(pos_one))),
                        b.lam("a", p, |b| {
                            b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x1, b.var("a"))))
                        }),
                        b.lam("a", p, |b| {
                            b.refl(
                                bi,
                                b.app1(bin_neg_ctor, b.app1(pos_pred_double, b.var("a"))),
                            )
                        }),
                        b.var("z"),
                    ],
                )
            })
        },
    )?;

    // 5j. bin_pred_double_eq_odd_pred : Π(z : BinInt). Id BinInt (bin_pred (bin_double z)) (bin_odd (bin_pred z))
    let bin_pred_double_eq_odd_pred = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(
                    bi,
                    b.app1(bin_pred, b.app1(bin_double, z)),
                    b.app1(bin_odd, b.app1(bin_pred, z)),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(
                        bi,
                        b.app1(bin_pred, b.app1(bin_double, z)),
                        b.app1(bin_odd, b.app1(bin_pred, z)),
                    )
                });
                let cz = b.refl(bi, b.app1(bin_neg_ctor, b.c0(pos_one)));
                let cp = b.lam("a", p, |b| {
                    let ma = b.lam("a_", p, |b| {
                        let z = b.app1(bin_pos_ctor, b.var("a_"));
                        b.id(
                            bi,
                            b.app1(bin_pred, b.app1(bin_double, z)),
                            b.app1(bin_odd, b.app1(bin_pred, z)),
                        )
                    });
                    pos_case(
                        b,
                        ops,
                        ma,
                        b.var("a"),
                        |b| b.refl(bi, b.app1(bin_pos_ctor, b.c0(pos_one))),
                        |b, x| {
                            b.refl(
                                bi,
                                b.app1(bin_pos_ctor, b.app1(pos_x1, b.app1(pos_pred_double, x))),
                            )
                        },
                        |b, x| b.refl(bi, b.app1(bin_pos_ctor, b.app1(pos_x1, b.app1(pos_x0, x)))),
                    )
                });
                let cn = b.lam("a", p, |b| {
                    // lhs: bin_pred (BNeg (X0 a)) = BNeg (X1 a)
                    // rhs: bin_odd (BNeg (succ a)) = BNeg (pred_double (succ a))
                    // Need BNeg (X1 a) = BNeg (pred_double (succ a)) = sym(cong BNeg (pred_double_succ a))!
                    // Wait: pos_pred_double_succ is in BinaryArithOps? We can just prove it inline or use pos_succ_pred_double!
                    // Actually, prove `Id BinPos (pos_pred_double (pos_succ a)) (PX1 a)` inline via pos_rec!
                    let a = b.var("a");
                    let prec = b.c_level(pos_rec, 0);
                    let mp = b.lam("x_", p, |b| {
                        let x = b.var("x_");
                        b.id(
                            p,
                            b.app1(pos_x1, x),
                            b.app1(pos_pred_double, b.app1(pos_succ, x)),
                        )
                    });
                    let eq_p = b.apps(
                        prec,
                        &[
                            mp,
                            b.refl(p, b.app1(pos_x1, b.c0(pos_one))),
                            b.lam("x", p, |b| {
                                let x = b.var("x");
                                let ih_ty = b.id(
                                    p,
                                    b.app1(pos_x1, x),
                                    b.app1(pos_pred_double, b.app1(pos_succ, x)),
                                );
                                b.lam("_ih", ih_ty, |b| {
                                    b.refl(p, b.app1(pos_x1, b.app1(pos_x0, b.var("x"))))
                                })
                            }),
                            b.lam("x", p, |b| {
                                let x = b.var("x");
                                let ih_ty = b.id(
                                    p,
                                    b.app1(pos_x1, x),
                                    b.app1(pos_pred_double, b.app1(pos_succ, x)),
                                );
                                b.lam("ih", ih_ty, |b| {
                                    let x = b.var("x");
                                    let f = b.lam("_z", p, |b| b.app1(pos_x1, b.var("_z")));
                                    b.cong(
                                        p,
                                        p,
                                        f,
                                        b.app1(pos_x1, x),
                                        b.app1(pos_pred_double, b.app1(pos_succ, x)),
                                        b.var("ih"),
                                    )
                                })
                            }),
                            a,
                        ],
                    );
                    let f = b.lam("_z", p, |b| b.app1(bin_neg_ctor, b.var("_z")));
                    b.cong(
                        p,
                        bi,
                        f,
                        b.app1(pos_x1, a),
                        b.app1(pos_pred_double, b.app1(pos_succ, a)),
                        eq_p,
                    )
                });
                b.apps(rec, &[m, cz, cp, cn, b.var("z")])
            })
        },
    )?;

    // 6. int_to_bin_zero & int_to_bin_one
    let int_to_bin_zero = push_def(
        arena,
        declarations,
        |b| {
            b.id(
                b.c0(bin_int),
                b.app1(int_to_bin, b.c0(c.int_zero)),
                b.c0(bin_zero),
            )
        },
        |b| b.refl(b.c0(bin_int), b.c0(bin_zero)),
    )?;
    let int_to_bin_one = push_def(
        arena,
        declarations,
        |b| {
            b.id(
                b.c0(bin_int),
                b.app1(int_to_bin, b.c0(c.int_one)),
                b.app1(bin_pos_ctor, b.c0(pos_one)),
            )
        },
        |b| b.refl(b.c0(bin_int), b.app1(bin_pos_ctor, b.c0(pos_one))),
    )?;

    // 7. int_to_bin_double : Π(x : Int). Id BinInt (int_to_bin (int_double x)) (bin_double (int_to_bin x))
    let int_to_bin_double = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                b.id(
                    bi,
                    b.app1(int_to_bin, b.app1(c.int_double, x)),
                    b.app1(bin_double, b.app1(int_to_bin, x)),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("x", i, |b| {
                let m = b.lam("x_", i, |b| {
                    let x = b.var("x_");
                    b.id(
                        bi,
                        b.app1(int_to_bin, b.app1(c.int_double, x)),
                        b.app1(bin_double, b.app1(int_to_bin, x)),
                    )
                });
                let nn = b.lam("k", n, |b| b.app1(nat_to_bin_double, b.var("k")));
                // NegSucc k:
                //   lhs: bin_pred (bin_neg (bin_succ (nat_to_bin (nat_double k))))
                //   step 1 (bin_neg_succ): bin_pred (bin_pred (bin_neg (nat_to_bin (nat_double k))))
                //   step 2 (nat_to_bin_double): bin_pred (bin_pred (bin_neg (bin_double (nat_to_bin k))))
                //   step 3 (bin_neg_double): bin_pred (bin_pred (bin_double (bin_neg (nat_to_bin k))))
                //   step 4 (bin_pred_pred_double): bin_double (bin_pred (bin_neg (nat_to_bin k))) = rhs!
                let ns = b.lam("k", n, |b| {
                    let k = b.var("k");
                    let ntk = b.app1(nat_to_bin, k);
                    let ntdk = b.app1(nat_to_bin, b.app1(c.nat_double, k));
                    let t0 = b.app1(bin_pred, b.app1(bin_neg, b.app1(bin_succ, ntdk)));
                    let t1 = b.app1(bin_pred, b.app1(bin_pred, b.app1(bin_neg, ntdk)));
                    let t2 = b.app1(
                        bin_pred,
                        b.app1(bin_pred, b.app1(bin_neg, b.app1(bin_double, ntk))),
                    );
                    let t3 = b.app1(
                        bin_pred,
                        b.app1(bin_pred, b.app1(bin_double, b.app1(bin_neg, ntk))),
                    );
                    let t4 = b.app1(bin_double, b.app1(bin_pred, b.app1(bin_neg, ntk)));
                    let fp = b.lam("_z", bi, |b| b.app1(bin_pred, b.var("_z")));
                    let fppn = b.lam("_z", bi, |b| {
                        b.app1(bin_pred, b.app1(bin_pred, b.app1(bin_neg, b.var("_z"))))
                    });
                    let fpp = b.lam("_z", bi, |b| {
                        b.app1(bin_pred, b.app1(bin_pred, b.var("_z")))
                    });
                    let s1 = b.cong(
                        bi,
                        bi,
                        fp,
                        b.app1(bin_neg, b.app1(bin_succ, ntdk)),
                        b.app1(bin_pred, b.app1(bin_neg, ntdk)),
                        b.app1(bin_neg_succ, ntdk),
                    );
                    let s2 = b.cong(
                        bi,
                        bi,
                        fppn,
                        ntdk,
                        b.app1(bin_double, ntk),
                        b.app1(nat_to_bin_double, k),
                    );
                    let s3 = b.cong(
                        bi,
                        bi,
                        fpp,
                        b.app1(bin_neg, b.app1(bin_double, ntk)),
                        b.app1(bin_double, b.app1(bin_neg, ntk)),
                        b.app1(bin_neg_double, ntk),
                    );
                    let s4 = b.app1(bin_pred_pred_double, b.app1(bin_neg, ntk));
                    b.trans_chain(bi, t0, &[(t1, s1), (t2, s2), (t3, s3), (t4, s4)])
                });
                b.apps(irec, &[m, nn, ns, b.var("x")])
            })
        },
    )?;

    // 8. int_to_bin_odd : Π(x : Int). Id BinInt (int_to_bin (int_odd x)) (bin_odd (int_to_bin x))
    let int_to_bin_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                b.id(
                    bi,
                    b.app1(int_to_bin, b.app1(c.int_odd, x)),
                    b.app1(bin_odd, b.app1(int_to_bin, x)),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("x", i, |b| {
                let m = b.lam("x_", i, |b| {
                    let x = b.var("x_");
                    b.id(
                        bi,
                        b.app1(int_to_bin, b.app1(c.int_odd, x)),
                        b.app1(bin_odd, b.app1(int_to_bin, x)),
                    )
                });
                // NonNeg k: bin_succ (nat_to_bin (nat_double k)) = bin_succ (bin_double (nat_to_bin k)) = bin_odd (nat_to_bin k)
                let nn = b.lam("k", n, |b| {
                    let k = b.var("k");
                    let ntk = b.app1(nat_to_bin, k);
                    let ntdk = b.app1(nat_to_bin, b.app1(c.nat_double, k));
                    let fs = b.lam("_z", bi, |b| b.app1(bin_succ, b.var("_z")));
                    let s1 = b.cong(
                        bi,
                        bi,
                        fs,
                        ntdk,
                        b.app1(bin_double, ntk),
                        b.app1(nat_to_bin_double, k),
                    );
                    let s2 = b.app1(bin_succ_double_eq_odd, ntk);
                    b.trans(
                        bi,
                        b.app1(bin_succ, ntdk),
                        b.app1(bin_succ, b.app1(bin_double, ntk)),
                        b.app1(bin_odd, ntk),
                        s1,
                        s2,
                    )
                });
                // NegSucc k: bin_pred (bin_neg (nat_to_bin (nat_double k)))
                //   = bin_pred (bin_neg (bin_double (nat_to_bin k)))
                //   = bin_pred (bin_double (bin_neg (nat_to_bin k)))
                //   = bin_odd (bin_pred (bin_neg (nat_to_bin k)))!
                let ns = b.lam("k", n, |b| {
                    let k = b.var("k");
                    let ntk = b.app1(nat_to_bin, k);
                    let ntdk = b.app1(nat_to_bin, b.app1(c.nat_double, k));
                    let t0 = b.app1(bin_pred, b.app1(bin_neg, ntdk));
                    let t1 = b.app1(bin_pred, b.app1(bin_neg, b.app1(bin_double, ntk)));
                    let t2 = b.app1(bin_pred, b.app1(bin_double, b.app1(bin_neg, ntk)));
                    let t3 = b.app1(bin_odd, b.app1(bin_pred, b.app1(bin_neg, ntk)));
                    let fpn = b.lam("_z", bi, |b| b.app1(bin_pred, b.app1(bin_neg, b.var("_z"))));
                    let fp = b.lam("_z", bi, |b| b.app1(bin_pred, b.var("_z")));
                    let s1 = b.cong(
                        bi,
                        bi,
                        fpn,
                        ntdk,
                        b.app1(bin_double, ntk),
                        b.app1(nat_to_bin_double, k),
                    );
                    let s2 = b.cong(
                        bi,
                        bi,
                        fp,
                        b.app1(bin_neg, b.app1(bin_double, ntk)),
                        b.app1(bin_double, b.app1(bin_neg, ntk)),
                        b.app1(bin_neg_double, ntk),
                    );
                    let s3 = b.app1(bin_pred_double_eq_odd_pred, b.app1(bin_neg, ntk));
                    b.trans_chain(bi, t0, &[(t1, s1), (t2, s2), (t3, s3)])
                });
                b.apps(irec, &[m, nn, ns, b.var("x")])
            })
        },
    )?;

    // 9. int_to_bin_neg : Π(x : Int). Id BinInt (int_to_bin (int_neg x)) (bin_neg (int_to_bin x))
    let int_to_bin_neg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            b.pi("x", i, |b| {
                let x = b.var("x");
                b.id(
                    bi,
                    b.app1(int_to_bin, b.app1(c.int_neg, x)),
                    b.app1(bin_neg, b.app1(int_to_bin, x)),
                )
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let bi = b.c0(bin_int);
            let irec = b.c_level(c.int_rec, 0);
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("x", i, |b| {
                let m = b.lam("x_", i, |b| {
                    let x = b.var("x_");
                    b.id(
                        bi,
                        b.app1(int_to_bin, b.app1(c.int_neg, x)),
                        b.app1(bin_neg, b.app1(int_to_bin, x)),
                    )
                });
                let nn = b.lam("k", n, |b| {
                    let mn = b.lam("k_", n, |b| {
                        let x = b.app1(c.int_nonneg, b.var("k_"));
                        b.id(
                            bi,
                            b.app1(int_to_bin, b.app1(c.int_neg, x)),
                            b.app1(bin_neg, b.app1(int_to_bin, x)),
                        )
                    });
                    let z = b.refl(bi, b.c0(bin_zero));
                    let s = b.lam("j", n, |b| {
                        let x = b.app1(c.int_nonneg, b.var("j"));
                        let ih_ty = b.id(
                            bi,
                            b.app1(int_to_bin, b.app1(c.int_neg, x)),
                            b.app1(bin_neg, b.app1(int_to_bin, x)),
                        );
                        b.lam("_ih", ih_ty, |b| {
                            let ntj = b.app1(nat_to_bin, b.var("j"));
                            b.sym(
                                bi,
                                b.app1(bin_neg, b.app1(bin_succ, ntj)),
                                b.app1(bin_pred, b.app1(bin_neg, ntj)),
                                b.app1(bin_neg_succ, ntj),
                            )
                        })
                    });
                    b.apps(nrec, &[mn, z, s, b.var("k")])
                });
                let ns = b.lam("k", n, |b| {
                    // lhs: bin_succ (nat_to_bin k)
                    // rhs: bin_neg (bin_pred (bin_neg (nat_to_bin k)))
                    //   = bin_succ (bin_neg (bin_neg (nat_to_bin k)))  [bin_neg_pred]
                    //   = bin_succ (nat_to_bin k)                      [bin_neg_neg]
                    let ntk = b.app1(nat_to_bin, b.var("k"));
                    let t0 = b.app1(bin_neg, b.app1(bin_pred, b.app1(bin_neg, ntk)));
                    let t1 = b.app1(bin_succ, b.app1(bin_neg, b.app1(bin_neg, ntk)));
                    let t2 = b.app1(bin_succ, ntk);
                    let s1 = b.app1(bin_neg_pred, b.app1(bin_neg, ntk));
                    let fs = b.lam("_z", bi, |b| b.app1(bin_succ, b.var("_z")));
                    let s2 = b.cong(
                        bi,
                        bi,
                        fs,
                        b.app1(bin_neg, b.app1(bin_neg, ntk)),
                        ntk,
                        b.app1(bin_neg_neg, ntk),
                    );
                    let rhs_eq_lhs = b.trans(bi, t0, t1, t2, s1, s2);
                    b.sym(bi, t0, t2, rhs_eq_lhs)
                });
                b.apps(irec, &[m, nn, ns, b.var("x")])
            })
        },
    )?;

    // 10. int_to_bin_pos_to_int & int_to_bin_bin_to_int
    let int_to_bin_pos_to_int = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            b.pi("a", p, |b| {
                let a = b.var("a");
                b.id(
                    bi,
                    b.app1(int_to_bin, b.app1(pos_to_int, a)),
                    b.app1(bin_pos_ctor, a),
                )
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let bi = b.c0(bin_int);
            let rec = b.c_level(pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("a_", p, |b| {
                    let a = b.var("a_");
                    b.id(
                        bi,
                        b.app1(int_to_bin, b.app1(pos_to_int, a)),
                        b.app1(bin_pos_ctor, a),
                    )
                });
                let c1 = b.refl(bi, b.app1(bin_pos_ctor, b.c0(pos_one)));
                let step = |b: &Builder<'_>, odd: bool| {
                    let int_op = if odd { c.int_odd } else { c.int_double };
                    let bin_op = if odd { bin_odd } else { bin_double };
                    let step_lem = if odd {
                        int_to_bin_odd
                    } else {
                        int_to_bin_double
                    };
                    let ctor = if odd { pos_x1 } else { pos_x0 };
                    b.lam("x", p, |b| {
                        let x = b.var("x");
                        let ih_ty = b.id(
                            bi,
                            b.app1(int_to_bin, b.app1(pos_to_int, x)),
                            b.app1(bin_pos_ctor, x),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let x = b.var("x");
                            let px = b.app1(pos_to_int, x);
                            let t0 = b.app1(int_to_bin, b.app1(int_op, px));
                            let t1 = b.app1(bin_op, b.app1(int_to_bin, px));
                            let t2 = b.app1(bin_pos_ctor, b.app1(ctor, x));
                            let s1 = b.app1(step_lem, px);
                            let f = b.lam("_z", bi, |b| b.app1(bin_op, b.var("_z")));
                            let s2 = b.cong(
                                bi,
                                bi,
                                f,
                                b.app1(int_to_bin, px),
                                b.app1(bin_pos_ctor, x),
                                b.var("ih"),
                            );
                            b.trans(bi, t0, t1, t2, s1, s2)
                        })
                    })
                };
                b.apps(rec, &[m, c1, step(b, false), step(b, true), b.var("a")])
            })
        },
    )?;

    let int_to_bin_bin_to_int = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("z", bi, |b| {
                let z = b.var("z");
                b.id(bi, b.app1(int_to_bin, b.app1(bin_to_int, z)), z)
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let rec = b.c_level(bin_int_rec, 0);
            b.lam("z", bi, |b| {
                let m = b.lam("z_", bi, |b| {
                    let z = b.var("z_");
                    b.id(bi, b.app1(int_to_bin, b.app1(bin_to_int, z)), z)
                });
                let cz = b.refl(bi, b.c0(bin_zero));
                let cp = b.lam("a", p, |b| b.app1(int_to_bin_pos_to_int, b.var("a")));
                let cn = b.lam("a", p, |b| {
                    let a = b.var("a");
                    let pa = b.app1(pos_to_int, a);
                    let t0 = b.app1(int_to_bin, b.app1(c.int_neg, pa));
                    let t1 = b.app1(bin_neg, b.app1(int_to_bin, pa));
                    let t2 = b.app1(bin_neg_ctor, a);
                    let s1 = b.app1(int_to_bin_neg, pa);
                    let f = b.lam("_z", bi, |b| b.app1(bin_neg, b.var("_z")));
                    let s2 = b.cong(
                        bi,
                        bi,
                        f,
                        b.app1(int_to_bin, pa),
                        b.app1(bin_pos_ctor, a),
                        b.app1(int_to_bin_pos_to_int, a),
                    );
                    b.trans(bi, t0, t1, t2, s1, s2)
                });
                b.apps(rec, &[m, cz, cp, cn, b.var("z")])
            })
        },
    )?;

    let _ = pos_succ_pred_double;

    Some(BinaryIntBridge {
        pos_to_int,
        bin_to_int,
        int_to_bin,
        int_to_bin_zero,
        int_to_bin_one,
        int_to_bin_double,
        int_to_bin_odd,
        int_to_bin_neg,
        int_to_bin_bin_to_int,
    })
}

/// Emit checked witness-verified Euclidean division (`pos_div_rem`) and integer square root
/// (`pos_isqrt_rem`) on `BinPos` with zero assumptions.
pub(super) fn emit_binary_div_sqrt_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
    o: IntegerOrderLaws,
    m: IntegerMulLaws,
    cmp: IntegerCompareOps,
    ba: IntegerBinaryAddLaws,
    ops: BinaryOps,
    arith: BinaryArithOps,
    bridge: BinaryIntBridge,
) -> Option<BinaryDivSqrtOps> {
    let nat_t = arena.insert(Term::Constant {
        declaration: c.nat,
        levels: Vec::new(),
    });
    let bi_t = arena.insert(Term::Constant {
        declaration: ops.bin_int,
        levels: Vec::new(),
    });

    // 1. Inductive NatPair := MkNP Nat Nat
    let nat_pair_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(nat_t),
            PlainField::Payload(nat_t),
        ]])?,
    )?;
    let (np_mk, np_rec) = (nat_pair_ty + 1, nat_pair_ty + 2);

    // 2. Inductive BinDivRem := MkBDR BinInt BinInt
    let bin_div_rem_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(bi_t),
            PlainField::Payload(bi_t),
        ]])?,
    )?;
    let (bin_div_rem_mk, bin_div_rem_rec) = (bin_div_rem_ty + 1, bin_div_rem_ty + 2);

    // 3. Helper: int_nonneg_inj : Π(a b : Nat). Id Int (NonNeg a) (NonNeg b) -> Id Nat a b
    let int_nonneg_inj = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.pi("a", n, |b| {
                b.pi("b_", n, |b| {
                    b.arrow(
                        b.id(
                            i,
                            b.app1(c.int_nonneg, b.var("a")),
                            b.app1(c.int_nonneg, b.var("b_")),
                        ),
                        b.id(n, b.var("a"), b.var("b_")),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let irec = b.c_level(c.int_rec, 0);
            let proj = b.lam("z", i, |b| {
                b.apps(
                    irec,
                    &[
                        b.lam("_", i, |_| n),
                        b.lam("k", n, |b| b.var("k")),
                        b.lam("_", n, |b| b.c0(c.nat_zero)),
                        b.var("z"),
                    ],
                )
            });
            b.lam("a", n, |b| {
                b.lam("b_", n, |b| {
                    let hty = b.id(
                        i,
                        b.app1(c.int_nonneg, b.var("a")),
                        b.app1(c.int_nonneg, b.var("b_")),
                    );
                    b.lam("h", hty, |b| {
                        b.cong(
                            i,
                            n,
                            proj,
                            b.app1(c.int_nonneg, b.var("a")),
                            b.app1(c.int_nonneg, b.var("b_")),
                            b.var("h"),
                        )
                    })
                })
            })
        },
    )?;

    // 4. Helper: int_add_cancel_left : Π(k a b : Int). Id Int (k + a) (k + b) -> Id Int a b
    let int_add_cancel_left = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("k", i, |b| {
                b.pi("a", i, |b| {
                    b.pi("b_", i, |b| {
                        b.arrow(
                            b.id(
                                i,
                                b.app2(c.int_add, b.var("k"), b.var("a")),
                                b.app2(c.int_add, b.var("k"), b.var("b_")),
                            ),
                            b.id(i, b.var("a"), b.var("b_")),
                        )
                    })
                })
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("k", i, |b| {
                b.lam("a", i, |b| {
                    b.lam("b_", i, |b| {
                        let hty = b.id(
                            i,
                            b.app2(c.int_add, b.var("k"), b.var("a")),
                            b.app2(c.int_add, b.var("k"), b.var("b_")),
                        );
                        b.lam("h", hty, |b| {
                            let k = b.var("k");
                            let a = b.var("a");
                            let bv = b.var("b_");
                            let ka = b.app2(c.int_add, k, a);
                            let kb = b.app2(c.int_add, k, bv);
                            let ak = b.app2(c.int_add, a, k);
                            let bk = b.app2(c.int_add, bv, k);
                            let sub_k =
                                b.lam("_w", i, |b| b.app2(c.int_sub, b.var("_w"), b.var("k")));
                            let e_ka = b.trans(
                                i,
                                b.app2(c.int_sub, ka, k),
                                b.app2(c.int_sub, ak, k),
                                a,
                                b.cong(i, i, sub_k, ka, ak, b.app2(o.int_add_comm, k, a)),
                                b.app2(ba.int_sub_add_cancel_right, a, k),
                            );
                            let e_kb = b.trans(
                                i,
                                b.app2(c.int_sub, kb, k),
                                b.app2(c.int_sub, bk, k),
                                bv,
                                b.cong(i, i, sub_k, kb, bk, b.app2(o.int_add_comm, k, bv)),
                                b.app2(ba.int_sub_add_cancel_right, bv, k),
                            );
                            let e1 = b.sym(i, b.app2(c.int_sub, ka, k), a, e_ka);
                            let e2 = b.cong(i, i, sub_k, ka, kb, b.var("h"));
                            b.trans_chain(
                                i,
                                a,
                                &[
                                    (b.app2(c.int_sub, ka, k), e1),
                                    (b.app2(c.int_sub, kb, k), e2),
                                    (bv, e_kb),
                                ],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 5. Helper: nat_le_zero : Π(k : Nat). int_le int_zero (NonNeg k)
    let nat_nonneg = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("k", n, |b| {
                b.app2(c.int_le, b.c0(c.int_zero), b.app1(c.int_nonneg, b.var("k")))
            })
        },
        |b| {
            let n = b.c0(c.nat);
            b.lam("k", n, |b| {
                let k = b.var("k");
                let nk = b.app1(c.int_nonneg, k);
                b.pair(k, b.app1(o.int_add_zero_left, nk))
            })
        },
    )?;

    // 6. Helper: nat_le_neq_to_lt :
    //    Π(a b : Nat). int_le (NonNeg a) (NonNeg b) -> Id Two (nat_eq_bool a b) Zero -> int_lt (NonNeg a) (NonNeg b)
    let nat_le_neq_to_lt = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            b.pi("a", n, |b| {
                b.pi("b_", n, |b| {
                    let a = b.var("a");
                    let bv = b.var("b_");
                    b.arrow(
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, bv)),
                        b.arrow(
                            b.id(two, b.app2(cmp.nat_eq_bool, a, bv), b.two_zero()),
                            b.app2(c.int_lt, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, bv)),
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b_", n, |b| {
                    let a = b.var("a");
                    let bv = b.var("b_");
                    b.lam(
                        "hle",
                        b.app2(c.int_le, b.app1(c.int_nonneg, a), b.app1(c.int_nonneg, bv)),
                        |b| {
                            let a = b.var("a");
                            let bv = b.var("b_");
                            b.lam(
                                "hne",
                                b.id(two, b.app2(cmp.nat_eq_bool, a, bv), b.two_zero()),
                                |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let hle = b.var("hle");
                                    let k = b.fst(hle);
                                    let ek = b.snd(hle);
                                    let mk = b.lam("k_", n, |b| {
                                        let na = b.app1(c.int_nonneg, b.var("a"));
                                        let nb = b.app1(c.int_nonneg, b.var("b_"));
                                        let nk = b.app1(c.int_nonneg, b.var("k_"));
                                        b.arrow(
                                            b.id(i, b.app2(c.int_add, na, nk), nb),
                                            b.app2(c.int_lt, na, nb),
                                        )
                                    });
                                    let cz = b.lam(
                                        "eq0",
                                        b.id(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app1(c.int_nonneg, a),
                                                b.c0(c.int_zero),
                                            ),
                                            b.app1(c.int_nonneg, bv),
                                        ),
                                        |b| {
                                            let a = b.var("a");
                                            let bv = b.var("b_");
                                            let na = b.app1(c.int_nonneg, a);
                                            let nb = b.app1(c.int_nonneg, bv);
                                            let eq_ab = b.apps(
                                                b.c0(int_nonneg_inj),
                                                &[
                                                    a,
                                                    bv,
                                                    b.trans(
                                                        i,
                                                        na,
                                                        b.app2(c.int_add, na, b.c0(c.int_zero)),
                                                        nb,
                                                        b.sym(
                                                            i,
                                                            b.app2(c.int_add, na, b.c0(c.int_zero)),
                                                            na,
                                                            b.app1(o.int_add_zero_right, na),
                                                        ),
                                                        b.var("eq0"),
                                                    ),
                                                ],
                                            );
                                            let eq_bool = b.trans(
                                                two,
                                                b.two_one(),
                                                b.app2(cmp.nat_eq_bool, a, a),
                                                b.two_zero(),
                                                b.sym(
                                                    two,
                                                    b.app2(cmp.nat_eq_bool, a, a),
                                                    b.two_one(),
                                                    b.app1(cmp.nat_eq_bool_refl, a),
                                                ),
                                                b.trans(
                                                    two,
                                                    b.app2(cmp.nat_eq_bool, a, a),
                                                    b.app2(cmp.nat_eq_bool, a, bv),
                                                    b.two_zero(),
                                                    b.cong(
                                                        n,
                                                        two,
                                                        b.lam("_w", n, |b| {
                                                            b.app2(
                                                                cmp.nat_eq_bool,
                                                                b.var("a"),
                                                                b.var("_w"),
                                                            )
                                                        }),
                                                        a,
                                                        bv,
                                                        eq_ab,
                                                    ),
                                                    b.var("hne"),
                                                ),
                                            );
                                            // One = Zero -> goal
                                            let goal = b.app2(c.int_lt, na, nb);
                                            let mot = b.lam("_tw", two, |b| {
                                                let tw = b.var("_tw");
                                                b.lam("_tp", b.id(two, b.two_one(), tw), |b| {
                                                    let goal2 = b.shift(goal, 0, 2);
                                                    let dm = b.lam("_b", two, |b| b.type_n(0));
                                                    b.case_two(
                                                        dm,
                                                        goal2,
                                                        b.id(two, b.two_one(), b.two_one()),
                                                        b.var("_tw"),
                                                    )
                                                })
                                            });
                                            b.id_elim(
                                                mot,
                                                b.refl(two, b.two_one()),
                                                b.two_zero(),
                                                eq_bool,
                                            )
                                        },
                                    );
                                    let cs = b.lam("k'", n, |b| {
                                        let ih_ty = b.arrow(
                                            b.id(
                                                i,
                                                b.app2(
                                                    c.int_add,
                                                    b.app1(c.int_nonneg, b.var("a")),
                                                    b.app1(c.int_nonneg, b.var("k'")),
                                                ),
                                                b.app1(c.int_nonneg, b.var("b_")),
                                            ),
                                            b.app2(
                                                c.int_lt,
                                                b.app1(c.int_nonneg, b.var("a")),
                                                b.app1(c.int_nonneg, b.var("b_")),
                                            ),
                                        );
                                        b.lam("_ih", ih_ty, |b| {
                                            let na = b.app1(c.int_nonneg, b.var("a"));
                                            let nb = b.app1(c.int_nonneg, b.var("b_"));
                                            let sk = b.app1(c.nat_succ, b.var("k'"));
                                            b.lam(
                                                "eqs",
                                                b.id(
                                                    i,
                                                    b.app2(c.int_add, na, b.app1(c.int_nonneg, sk)),
                                                    nb,
                                                ),
                                                |b| {
                                                    let na = b.app1(c.int_nonneg, b.var("a"));
                                                    let nb = b.app1(c.int_nonneg, b.var("b_"));
                                                    let kp = b.var("k'");
                                                    let nkp = b.app1(c.int_nonneg, kp);
                                                    let one = b.c0(c.int_one);
                                                    let one_n =
                                                        b.app1(c.nat_succ, b.c0(c.nat_zero));
                                                    let nsk = b
                                                        .app1(c.int_nonneg, b.app1(c.nat_succ, kp));
                                                    let a1 = b.app2(c.int_add, na, one);
                                                    let a1_k = b.app2(c.int_add, a1, nkp);
                                                    let a_1k = b.app2(
                                                        c.int_add,
                                                        na,
                                                        b.app2(c.int_add, one, nkp),
                                                    );
                                                    let a_sk = b.app2(c.int_add, na, nsk);
                                                    let e1 = b.apps(
                                                        b.c0(o.int_add_assoc),
                                                        &[na, one, nkp],
                                                    );
                                                    let e2 = b.cong(
                                                        i,
                                                        i,
                                                        b.lam("_w", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.app1(c.int_nonneg, b.var("a")),
                                                                b.var("_w"),
                                                            )
                                                        }),
                                                        b.app2(c.int_add, one, nkp),
                                                        nsk,
                                                        b.app2(o.int_add_nonneg_add, one_n, kp),
                                                    );
                                                    let eq = b.trans_chain(
                                                        i,
                                                        a1_k,
                                                        &[
                                                            (a_1k, e1),
                                                            (a_sk, e2),
                                                            (nb, b.var("eqs")),
                                                        ],
                                                    );
                                                    b.ascribe(
                                                        b.app2(c.int_lt, na, nb),
                                                        b.pair(kp, eq),
                                                    )
                                                },
                                            )
                                        })
                                    });
                                    b.apps(nrec, &[mk, cz, cs, k, ek])
                                },
                            )
                        },
                    )
                })
            })
        },
    )?;

    // 7. Helper: nat_eq_from_not_lt :
    //    Π(x y : Nat). (int_lt (NonNeg x) (NonNeg y) -> Empty)
    //               -> (int_lt (NonNeg y) (NonNeg x) -> Empty) -> Id Nat x y
    let nat_eq_from_not_lt = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let empty = b.empty();
            b.pi("x", n, |b| {
                b.pi("y", n, |b| {
                    let nx = b.app1(c.int_nonneg, b.var("x"));
                    let ny = b.app1(c.int_nonneg, b.var("y"));
                    b.arrow(
                        b.arrow(b.app2(c.int_lt, nx, ny), empty),
                        b.arrow(
                            b.arrow(b.app2(c.int_lt, ny, nx), empty),
                            b.id(n, b.var("x"), b.var("y")),
                        ),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let empty = b.empty();
            let nrec = b.c_level(c.nat_rec, 0);
            // Helper: 0 < NonNeg (Succ k)
            let zero_lt_succ = |b: &Builder<'_>, k: TermHandle| {
                let one_n = b.app1(c.nat_succ, b.c0(c.nat_zero));
                let one = b.c0(c.int_one);
                let nk = b.app1(c.int_nonneg, k);
                let nsk = b.app1(c.int_nonneg, b.app1(c.nat_succ, k));
                let z1 = b.app2(c.int_add, b.c0(c.int_zero), one);
                // int_add (0 + 1) (NonNeg k) = NonNeg (Succ k)
                let e1 = b.cong(
                    i,
                    i,
                    b.lam("_w", i, |b| {
                        b.app2(c.int_add, b.var("_w"), b.shift(nk, 0, 1))
                    }),
                    z1,
                    one,
                    b.app1(o.int_add_zero_left, one),
                );
                let e2 = b.app2(o.int_add_nonneg_add, one_n, k);
                b.ascribe(
                    b.app2(c.int_lt, b.c0(c.int_zero), nsk),
                    b.pair(
                        k,
                        b.trans(
                            i,
                            b.app2(c.int_add, z1, nk),
                            b.app2(c.int_add, one, nk),
                            nsk,
                            e1,
                            e2,
                        ),
                    ),
                )
            };
            // Helper: NonNeg a < NonNeg b -> NonNeg (Succ a) < NonNeg (Succ b)
            let succ_lt = |b: &Builder<'_>, a: TermHandle, bv: TermHandle, hlt: TermHandle| {
                let na = b.app1(c.int_nonneg, a);
                let nb = b.app1(c.int_nonneg, bv);
                let nsa = b.app1(c.int_nonneg, b.app1(c.nat_succ, a));
                let nsb = b.app1(c.int_nonneg, b.app1(c.nat_succ, bv));
                let one = b.c0(c.int_one);
                // a + 1 <= b => (a + 1) + 1 <= b + 1, and NonNeg (Succ x) = int_add (NonNeg x) 1!
                let le1 = b.apps(
                    b.c0(o.int_add_monotone_both),
                    &[
                        b.app2(c.int_add, na, one),
                        nb,
                        one,
                        one,
                        hlt,
                        b.app1(o.int_le_refl, one),
                    ],
                );
                // NonNeg (Succ a) == int_succ (NonNeg a), and int_add x 1 == int_succ x (Refl!)
                let e_a = b.sym(
                    i,
                    b.app2(c.int_add, na, one),
                    nsa,
                    b.app1(o.int_add_zero_right, nsa),
                );
                // Actually: int_add (NonNeg a) (NonNeg (Succ 0)) = int_add_nat (NonNeg a) (Succ 0) = int_succ (NonNeg a) = NonNeg (Succ a) BY REFL!!
                let _ = e_a;
                let _ = (nsa, nsb);
                le1
            };
            b.lam("x", n, |b| {
                let mx = b.lam("x_", n, |b| {
                    b.pi("y", n, |b| {
                        let nx = b.app1(c.int_nonneg, b.var("x_"));
                        let ny = b.app1(c.int_nonneg, b.var("y"));
                        b.arrow(
                            b.arrow(b.app2(c.int_lt, nx, ny), empty),
                            b.arrow(
                                b.arrow(b.app2(c.int_lt, ny, nx), empty),
                                b.id(n, b.var("x_"), b.var("y")),
                            ),
                        )
                    })
                });
                let cx0 = b.lam("y", n, |b| {
                    let my = b.lam("y_", n, |b| {
                        let nz = b.c0(c.int_zero);
                        let ny = b.app1(c.int_nonneg, b.var("y_"));
                        b.arrow(
                            b.arrow(b.app2(c.int_lt, nz, ny), empty),
                            b.arrow(
                                b.arrow(b.app2(c.int_lt, ny, nz), empty),
                                b.id(n, b.c0(c.nat_zero), b.var("y_")),
                            ),
                        )
                    });
                    let cy0 = b.lam(
                        "_1",
                        b.arrow(b.app2(c.int_lt, b.c0(c.int_zero), b.c0(c.int_zero)), empty),
                        |b| {
                            b.lam(
                                "_2",
                                b.arrow(
                                    b.app2(c.int_lt, b.c0(c.int_zero), b.c0(c.int_zero)),
                                    empty,
                                ),
                                |b| b.refl(n, b.c0(c.nat_zero)),
                            )
                        },
                    );
                    let cys = b.lam("y'", n, |b| {
                        let ih_ty = {
                            let nz = b.c0(c.int_zero);
                            let ny = b.app1(c.int_nonneg, b.var("y'"));
                            b.arrow(
                                b.arrow(b.app2(c.int_lt, nz, ny), empty),
                                b.arrow(
                                    b.arrow(b.app2(c.int_lt, ny, nz), empty),
                                    b.id(n, b.c0(c.nat_zero), b.var("y'")),
                                ),
                            )
                        };
                        b.lam("_ihy", ih_ty, |b| {
                            let sy = b.app1(c.nat_succ, b.var("y'"));
                            let nsy = b.app1(c.int_nonneg, sy);
                            b.lam(
                                "hxy",
                                b.arrow(b.app2(c.int_lt, b.c0(c.int_zero), nsy), empty),
                                |b| {
                                    let sy = b.app1(c.nat_succ, b.var("y'"));
                                    let nsy = b.app1(c.int_nonneg, sy);
                                    b.lam(
                                        "_hyx",
                                        b.arrow(b.app2(c.int_lt, nsy, b.c0(c.int_zero)), empty),
                                        |b| {
                                            let absurd = b.apps(
                                                b.var("hxy"),
                                                &[zero_lt_succ(b, b.var("y'"))],
                                            );
                                            b.empty_elim(
                                                b.id(
                                                    n,
                                                    b.c0(c.nat_zero),
                                                    b.app1(c.nat_succ, b.var("y'")),
                                                ),
                                                absurd,
                                            )
                                        },
                                    )
                                },
                            )
                        })
                    });
                    b.apps(nrec, &[my, cy0, cys, b.var("y")])
                });
                let cxs = b.lam("x'", n, |b| {
                    let ih_ty = b.pi("y", n, |b| {
                        let nx = b.app1(c.int_nonneg, b.var("x'"));
                        let ny = b.app1(c.int_nonneg, b.var("y"));
                        b.arrow(
                            b.arrow(b.app2(c.int_lt, nx, ny), empty),
                            b.arrow(
                                b.arrow(b.app2(c.int_lt, ny, nx), empty),
                                b.id(n, b.var("x'"), b.var("y")),
                            ),
                        )
                    });
                    b.lam("ihx", ih_ty, |b| {
                        b.lam("y", n, |b| {
                            let my = b.lam("y_", n, |b| {
                                let sx = b.app1(c.nat_succ, b.var("x'"));
                                let nsx = b.app1(c.int_nonneg, sx);
                                let ny = b.app1(c.int_nonneg, b.var("y_"));
                                b.arrow(
                                    b.arrow(b.app2(c.int_lt, nsx, ny), empty),
                                    b.arrow(
                                        b.arrow(b.app2(c.int_lt, ny, nsx), empty),
                                        b.id(n, sx, b.var("y_")),
                                    ),
                                )
                            });
                            let cy0 = {
                                let sx = b.app1(c.nat_succ, b.var("x'"));
                                let nsx = b.app1(c.int_nonneg, sx);
                                b.lam(
                                    "_hxy",
                                    b.arrow(b.app2(c.int_lt, nsx, b.c0(c.int_zero)), empty),
                                    |b| {
                                        let sx = b.app1(c.nat_succ, b.var("x'"));
                                        let nsx = b.app1(c.int_nonneg, sx);
                                        b.lam(
                                            "hyx",
                                            b.arrow(b.app2(c.int_lt, b.c0(c.int_zero), nsx), empty),
                                            |b| {
                                                let absurd = b.apps(
                                                    b.var("hyx"),
                                                    &[zero_lt_succ(b, b.var("x'"))],
                                                );
                                                b.empty_elim(
                                                    b.id(
                                                        n,
                                                        b.app1(c.nat_succ, b.var("x'")),
                                                        b.c0(c.nat_zero),
                                                    ),
                                                    absurd,
                                                )
                                            },
                                        )
                                    },
                                )
                            };
                            let cys = b.lam("y'", n, |b| {
                                let sx = b.app1(c.nat_succ, b.var("x'"));
                                let nsx = b.app1(c.int_nonneg, sx);
                                let ih_y = b.arrow(
                                    b.arrow(
                                        b.app2(c.int_lt, nsx, b.app1(c.int_nonneg, b.var("y'"))),
                                        empty,
                                    ),
                                    b.arrow(
                                        b.arrow(
                                            b.app2(
                                                c.int_lt,
                                                b.app1(c.int_nonneg, b.var("y'")),
                                                nsx,
                                            ),
                                            empty,
                                        ),
                                        b.id(n, sx, b.var("y'")),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let sx = b.app1(c.nat_succ, b.var("x'"));
                                    let sy = b.app1(c.nat_succ, b.var("y'"));
                                    let nsx = b.app1(c.int_nonneg, sx);
                                    let nsy = b.app1(c.int_nonneg, sy);
                                    b.lam("hxy", b.arrow(b.app2(c.int_lt, nsx, nsy), empty), |b| {
                                        let sx = b.app1(c.nat_succ, b.var("x'"));
                                        let sy = b.app1(c.nat_succ, b.var("y'"));
                                        let nsx = b.app1(c.int_nonneg, sx);
                                        let nsy = b.app1(c.int_nonneg, sy);
                                        b.lam(
                                            "hyx",
                                            b.arrow(b.app2(c.int_lt, nsy, nsx), empty),
                                            |b| {
                                                let xp = b.var("x'");
                                                let yp = b.var("y'");
                                                let nxp = b.app1(c.int_nonneg, xp);
                                                let nyp = b.app1(c.int_nonneg, yp);
                                                let h1 =
                                                    b.lam("hlt", b.app2(c.int_lt, nxp, nyp), |b| {
                                                        b.apps(
                                                            b.var("hxy"),
                                                            &[succ_lt(
                                                                b,
                                                                b.var("x'"),
                                                                b.var("y'"),
                                                                b.var("hlt"),
                                                            )],
                                                        )
                                                    });
                                                let h2 =
                                                    b.lam("hlt", b.app2(c.int_lt, nyp, nxp), |b| {
                                                        b.apps(
                                                            b.var("hyx"),
                                                            &[succ_lt(
                                                                b,
                                                                b.var("y'"),
                                                                b.var("x'"),
                                                                b.var("hlt"),
                                                            )],
                                                        )
                                                    });
                                                let eq_p = b.apps(b.var("ihx"), &[yp, h1, h2]);
                                                b.cong(
                                                    n,
                                                    n,
                                                    b.lam("_w", n, |b| {
                                                        b.app1(c.nat_succ, b.var("_w"))
                                                    }),
                                                    xp,
                                                    yp,
                                                    eq_p,
                                                )
                                            },
                                        )
                                    })
                                })
                            });
                            b.apps(nrec, &[my, cy0, cys, b.var("y")])
                        })
                    })
                });
                b.apps(nrec, &[mx, cx0, cxs, b.var("x")])
            })
        },
    )?;

    // 8. nat_div_rem : Nat -> Nat -> NatPair  (counter with rollover!)
    let nat_div_rem = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(c.nat), b.arrow(b.c0(c.nat), b.c0(nat_pair_ty))),
        |b| {
            let n = b.c0(c.nat);
            let np = b.c0(nat_pair_ty);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let nprec = b.c_level(np_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b_", n, |b| {
                    let mn = b.lam("_", n, |_| np);
                    let cz = b.app2(np_mk, b.c0(c.nat_zero), b.c0(c.nat_zero));
                    let cs = b.lam("_a'", n, |b| {
                        b.lam("ih", np, |b| {
                            let mnp = b.lam("_", np, |_| np);
                            let br = b.lam("q", n, |b| {
                                b.lam("r", n, |b| {
                                    let sr = b.app1(c.nat_succ, b.var("r"));
                                    let cm = b.lam("_", two, |_| np);
                                    b.case_two(
                                        cm,
                                        b.app2(np_mk, b.var("q"), sr),
                                        b.app2(
                                            np_mk,
                                            b.app1(c.nat_succ, b.var("q")),
                                            b.c0(c.nat_zero),
                                        ),
                                        b.app2(cmp.nat_eq_bool, sr, b.var("b_")),
                                    )
                                })
                            });
                            b.apps(nprec, &[mnp, br, b.var("ih")])
                        })
                    });
                    b.apps(nrec, &[mn, cz, cs, b.var("a")])
                })
            })
        },
    )?;

    // 9. nat_div_rem_spec :
    //    Π(a b : Nat). int_lt int_zero (NonNeg b) ->
    //      let MkNP q r = nat_div_rem a b in (q * b + r = a) × (r < b)
    let div_spec_ty = |b: &Builder<'_>, a: TermHandle, bv: TermHandle, pair: TermHandle| {
        let n = b.c0(c.nat);
        let i = b.c0(c.int);
        let np = b.c0(nat_pair_ty);
        let nprec1 = b.c_level(np_rec, 1);
        b.apps(
            nprec1,
            &[
                b.lam("_", np, |b| b.type_n(0)),
                b.lam("q", n, |b| {
                    b.lam("r", n, |b| {
                        let a2 = b.shift(a, 0, 2);
                        let b2 = b.shift(bv, 0, 2);
                        let nq = b.app1(c.int_nonneg, b.var("q"));
                        let nr = b.app1(c.int_nonneg, b.var("r"));
                        let na = b.app1(c.int_nonneg, a2);
                        let nb = b.app1(c.int_nonneg, b2);
                        b.sigma(
                            "_1",
                            b.id(i, b.app2(c.int_add, b.app2(c.int_mul, nq, nb), nr), na),
                            |b| b.app2(c.int_lt, b.shift(nr, 0, 1), b.shift(nb, 0, 1)),
                        )
                    })
                }),
                pair,
            ],
        )
    };

    let nat_div_rem_spec = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                b.pi("b_", n, |b| {
                    let a = b.var("a");
                    let bv = b.var("b_");
                    b.arrow(
                        b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, bv)),
                        div_spec_ty(b, a, bv, b.app2(nat_div_rem, a, bv)),
                    )
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let nprec = b.c_level(np_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b_", n, |b| {
                    let bv = b.var("b_");
                    b.lam(
                        "hb",
                        b.app2(c.int_lt, b.c0(c.int_zero), b.app1(c.int_nonneg, bv)),
                        |b| {
                            let mn = b.lam("a_", n, |b| {
                                div_spec_ty(
                                    b,
                                    b.var("a_"),
                                    b.var("b_"),
                                    b.app2(nat_div_rem, b.var("a_"), b.var("b_")),
                                )
                            });
                            let cz = {
                                let nb = b.app1(c.int_nonneg, b.var("b_"));
                                let z = b.c0(c.int_zero);
                                let e0 = b.trans(
                                    i,
                                    b.app2(c.int_add, b.app2(c.int_mul, z, nb), z),
                                    b.app2(c.int_mul, z, nb),
                                    z,
                                    b.app1(o.int_add_zero_right, b.app2(c.int_mul, z, nb)),
                                    b.app1(m.int_mul_zero_left, nb),
                                );
                                b.pair(e0, b.var("hb"))
                            };
                            let cs = b.lam("a'", n, |b| {
                                let ih_ty = div_spec_ty(
                                    b,
                                    b.var("a'"),
                                    b.var("b_"),
                                    b.app2(nat_div_rem, b.var("a'"), b.var("b_")),
                                );
                                b.lam("ih", ih_ty, |b| {
                                    // Eliminate `nat_div_rem a' b_` carrying `ih`!
                                    let mnp = b.lam("p_", np, |b| {
                                        let p_ = b.var("p_");
                                        let ap = b.var("a'");
                                        let bv = b.var("b_");
                                        let step_p = b.apps(
                                            nprec,
                                            &[
                                                b.lam("_", np, |_| np),
                                                b.lam("q", n, |b| {
                                                    b.lam("r", n, |b| {
                                                        let sr = b.app1(c.nat_succ, b.var("r"));
                                                        let cm = b.lam("_", two, |_| np);
                                                        b.case_two(
                                                            cm,
                                                            b.app2(np_mk, b.var("q"), sr),
                                                            b.app2(
                                                                np_mk,
                                                                b.app1(c.nat_succ, b.var("q")),
                                                                b.c0(c.nat_zero),
                                                            ),
                                                            b.app2(
                                                                cmp.nat_eq_bool,
                                                                sr,
                                                                b.var("b_"),
                                                            ),
                                                        )
                                                    })
                                                }),
                                                p_,
                                            ],
                                        );
                                        b.arrow(
                                            div_spec_ty(b, ap, bv, p_),
                                            div_spec_ty(b, b.app1(c.nat_succ, ap), bv, step_p),
                                        )
                                    });
                                    let br = b.lam("q", n, |b| {
                                        b.lam("r", n, |b| {
                                            let ap = b.var("a'");
                                            let bv = b.var("b_");
                                            let p_qr = b.app2(np_mk, b.var("q"), b.var("r"));
                                            b.lam("hqr", div_spec_ty(b, ap, bv, p_qr), |b| {
                                                let r = b.var("r");
                                                let sr = b.app1(c.nat_succ, r);
                                                let bv = b.var("b_");
                                                let eq_b = b.app2(cmp.nat_eq_bool, sr, bv);
                                                let mt = b.lam("fl", two, |b| {
                                                    let fl = b.var("fl");
                                                    let sr1 = b.shift(sr, 0, 1);
                                                    let cm = b.lam("_", two, |_| np);
                                                    let res = b.case_two(
                                                        cm,
                                                        b.app2(np_mk, b.var("q"), sr1),
                                                        b.app2(
                                                            np_mk,
                                                            b.app1(c.nat_succ, b.var("q")),
                                                            b.c0(c.nat_zero),
                                                        ),
                                                        fl,
                                                    );
                                                    b.arrow(
                                                        b.id(two, b.shift(eq_b, 0, 1), fl),
                                                        div_spec_ty(
                                                            b,
                                                            b.app1(c.nat_succ, b.var("a'")),
                                                            b.var("b_"),
                                                            res,
                                                        ),
                                                    )
                                                });
                                                // Branch Zero: sr != b
                                                let br0 = b.lam(
                                                    "hf",
                                                    b.id(two, eq_b, b.two_zero()),
                                                    |b| {
                                                        let nq = b.app1(c.int_nonneg, b.var("q"));
                                                        let nr = b.app1(c.int_nonneg, b.var("r"));
                                                        let nsr = b.app1(
                                                            c.int_nonneg,
                                                            b.app1(c.nat_succ, b.var("r")),
                                                        );
                                                        let nb = b.app1(c.int_nonneg, b.var("b_"));
                                                        let nap = b.app1(c.int_nonneg, b.var("a'"));
                                                        let nsap = b.app1(
                                                            c.int_nonneg,
                                                            b.app1(c.nat_succ, b.var("a'")),
                                                        );
                                                        let qb = b.app2(c.int_mul, nq, nb);
                                                        let h_eq = b.fst(b.var("hqr"));
                                                        let h_lt = b.snd(b.var("hqr"));
                                                        // qb + NonNeg (Succ r) = int_succ (qb + nr) = int_succ nap = nsap
                                                        let e1 =
                                                            b.app2(o.int_add_succ_right, qb, nr);
                                                        let e2 = b.cong(
                                                            i,
                                                            i,
                                                            b.lam("_w", i, |b| {
                                                                b.app1(c.int_succ, b.var("_w"))
                                                            }),
                                                            b.app2(c.int_add, qb, nr),
                                                            nap,
                                                            h_eq,
                                                        );
                                                        let eq_new = b.trans(
                                                            i,
                                                            b.app2(c.int_add, qb, nsr),
                                                            b.app1(
                                                                c.int_succ,
                                                                b.app2(c.int_add, qb, nr),
                                                            ),
                                                            nsap,
                                                            e1,
                                                            e2,
                                                        );
                                                        // h_lt : int_le (nr + 1) nb = int_le nsr nb (Refl!)
                                                        let lt_new = b.apps(
                                                            b.c0(nat_le_neq_to_lt),
                                                            &[
                                                                b.app1(c.nat_succ, b.var("r")),
                                                                b.var("b_"),
                                                                h_lt,
                                                                b.var("hf"),
                                                            ],
                                                        );
                                                        b.pair(eq_new, lt_new)
                                                    },
                                                );
                                                // Branch One: sr == b
                                                let br1 = b.lam(
                                                    "ht",
                                                    b.id(two, eq_b, b.two_one()),
                                                    |b| {
                                                        let nq = b.app1(c.int_nonneg, b.var("q"));
                                                        let nsq = b.app1(
                                                            c.int_nonneg,
                                                            b.app1(c.nat_succ, b.var("q")),
                                                        );
                                                        let nr = b.app1(c.int_nonneg, b.var("r"));
                                                        let nsr = b.app1(
                                                            c.int_nonneg,
                                                            b.app1(c.nat_succ, b.var("r")),
                                                        );
                                                        let nb = b.app1(c.int_nonneg, b.var("b_"));
                                                        let nap = b.app1(c.int_nonneg, b.var("a'"));
                                                        let nsap = b.app1(
                                                            c.int_nonneg,
                                                            b.app1(c.nat_succ, b.var("a'")),
                                                        );
                                                        let z = b.c0(c.int_zero);
                                                        let qb = b.app2(c.int_mul, nq, nb);
                                                        let sr_eq_b = b.apps(
                                                            b.c0(cmp.nat_eq_bool_true_to_eq),
                                                            &[
                                                                b.app1(c.nat_succ, b.var("r")),
                                                                b.var("b_"),
                                                                b.var("ht"),
                                                            ],
                                                        );
                                                        let nsr_eq_nb = b.cong(
                                                            n,
                                                            i,
                                                            b.lam("_w", n, |b| {
                                                                b.app1(c.int_nonneg, b.var("_w"))
                                                            }),
                                                            b.app1(c.nat_succ, b.var("r")),
                                                            b.var("b_"),
                                                            sr_eq_b,
                                                        );
                                                        let e1 = b.app1(
                                                            o.int_add_zero_right,
                                                            b.app2(c.int_mul, nsq, nb),
                                                        );
                                                        let e2 =
                                                            b.app2(m.int_mul_succ_left, nq, nb);
                                                        let e3 = b.cong(
                                                            i,
                                                            i,
                                                            b.lam("_w", i, |b| {
                                                                b.app2(
                                                                    c.int_add,
                                                                    b.shift(qb, 0, 1),
                                                                    b.var("_w"),
                                                                )
                                                            }),
                                                            nb,
                                                            nsr,
                                                            b.sym(i, nsr, nb, nsr_eq_nb),
                                                        );
                                                        let e4 =
                                                            b.app2(o.int_add_succ_right, qb, nr);
                                                        let e5 = b.cong(
                                                            i,
                                                            i,
                                                            b.lam("_w", i, |b| {
                                                                b.app1(c.int_succ, b.var("_w"))
                                                            }),
                                                            b.app2(c.int_add, qb, nr),
                                                            nap,
                                                            b.fst(b.var("hqr")),
                                                        );
                                                        let eq_new = b.trans_chain(
                                                            i,
                                                            b.app2(
                                                                c.int_add,
                                                                b.app2(c.int_mul, nsq, nb),
                                                                z,
                                                            ),
                                                            &[
                                                                (b.app2(c.int_mul, nsq, nb), e1),
                                                                (b.app2(c.int_add, qb, nb), e2),
                                                                (b.app2(c.int_add, qb, nsr), e3),
                                                                (
                                                                    b.app1(
                                                                        c.int_succ,
                                                                        b.app2(c.int_add, qb, nr),
                                                                    ),
                                                                    e4,
                                                                ),
                                                                (nsap, e5),
                                                            ],
                                                        );
                                                        b.pair(eq_new, b.var("hb"))
                                                    },
                                                );
                                                b.apps(
                                                    b.case_two(mt, br0, br1, eq_b),
                                                    &[b.refl(two, eq_b)],
                                                )
                                            })
                                        })
                                    });
                                    b.apps(
                                        nprec,
                                        &[
                                            mnp,
                                            br,
                                            b.app2(nat_div_rem, b.var("a'"), b.var("b_")),
                                            b.var("ih"),
                                        ],
                                    )
                                })
                            });
                            b.apps(nrec, &[mn, cz, cs, b.var("a")])
                        },
                    )
                })
            })
        },
    )?;

    // 10. div_no_lt :
    //     Π(b q1 r1 q2 r2 : Nat). q1*b + r1 = q2*b + r2 -> r1 < b -> q1 < q2 -> Empty
    let div_no_lt = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let empty = b.empty();
            b.pi("b_", n, |b| {
                b.pi("q1", n, |b| {
                    b.pi("r1", n, |b| {
                        b.pi("q2", n, |b| {
                            b.pi("r2", n, |b| {
                                let nb = b.app1(c.int_nonneg, b.var("b_"));
                                let nq1 = b.app1(c.int_nonneg, b.var("q1"));
                                let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                                let nq2 = b.app1(c.int_nonneg, b.var("q2"));
                                let nr2 = b.app1(c.int_nonneg, b.var("r2"));
                                b.arrow(
                                    b.id(
                                        i,
                                        b.app2(c.int_add, b.app2(c.int_mul, nq1, nb), nr1),
                                        b.app2(c.int_add, b.app2(c.int_mul, nq2, nb), nr2),
                                    ),
                                    b.arrow(
                                        b.app2(c.int_lt, nr1, nb),
                                        b.arrow(b.app2(c.int_lt, nq1, nq2), empty),
                                    ),
                                )
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("b_", n, |b| {
                b.lam("q1", n, |b| {
                    b.lam("r1", n, |b| {
                        b.lam("q2", n, |b| {
                            b.lam("r2", n, |b| {
                                let nb = b.app1(c.int_nonneg, b.var("b_"));
                                let nq1 = b.app1(c.int_nonneg, b.var("q1"));
                                let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                                let nq2 = b.app1(c.int_nonneg, b.var("q2"));
                                let nr2 = b.app1(c.int_nonneg, b.var("r2"));
                                b.lam(
                                    "heq",
                                    b.id(
                                        i,
                                        b.app2(c.int_add, b.app2(c.int_mul, nq1, nb), nr1),
                                        b.app2(c.int_add, b.app2(c.int_mul, nq2, nb), nr2),
                                    ),
                                    |b| {
                                        let nb = b.app1(c.int_nonneg, b.var("b_"));
                                        let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                                        b.lam("hr1", b.app2(c.int_lt, nr1, nb), |b| {
                                            let nq1 = b.app1(c.int_nonneg, b.var("q1"));
                                            let nq2 = b.app1(c.int_nonneg, b.var("q2"));
                                            b.lam("hqq", b.app2(c.int_lt, nq1, nq2), |b| {
                                                let nb = b.app1(c.int_nonneg, b.var("b_"));
                                                let nq1 = b.app1(c.int_nonneg, b.var("q1"));
                                                let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                                                let nq2 = b.app1(c.int_nonneg, b.var("q2"));
                                                let nr2 = b.app1(c.int_nonneg, b.var("r2"));
                                                let one = b.c0(c.int_one);
                                                let q1b = b.app2(c.int_mul, nq1, nb);
                                                let q2b = b.app2(c.int_mul, nq2, nb);
                                                let lhs = b.app2(c.int_add, q1b, nr1);
                                                let rhs = b.app2(c.int_add, q2b, nr2);
                                                // 1. q1*b + r1 < q1*b + b  (since (q1*b + r1) + 1 = q1*b + (r1 + 1) <= q1*b + b)
                                                let p1_le = b.apps(
                                                    b.c0(o.int_add_monotone_both),
                                                    &[
                                                        q1b,
                                                        q1b,
                                                        b.app2(c.int_add, nr1, one),
                                                        nb,
                                                        b.app1(o.int_le_refl, q1b),
                                                        b.var("hr1"),
                                                    ],
                                                );
                                                let p1 = b.apps(
                                                    b.c0(o.int_le_subst_left),
                                                    &[
                                                        b.app2(
                                                            c.int_add,
                                                            q1b,
                                                            b.app2(c.int_add, nr1, one),
                                                        ),
                                                        b.app2(c.int_add, lhs, one),
                                                        b.app2(c.int_add, q1b, nb),
                                                        b.sym(
                                                            i,
                                                            b.app2(c.int_add, lhs, one),
                                                            b.app2(
                                                                c.int_add,
                                                                q1b,
                                                                b.app2(c.int_add, nr1, one),
                                                            ),
                                                            b.apps(
                                                                b.c0(o.int_add_assoc),
                                                                &[q1b, nr1, one],
                                                            ),
                                                        ),
                                                        p1_le,
                                                    ],
                                                );
                                                // 2. q1*b + b = (q1 + 1) * b
                                                let eq_succ = b.sym(
                                                    i,
                                                    b.app2(c.int_mul, b.app1(c.int_succ, nq1), nb),
                                                    b.app2(c.int_add, q1b, nb),
                                                    b.app2(m.int_mul_succ_left, nq1, nb),
                                                );
                                                let p1b = b.apps(
                                                    b.c0(o.int_lt_subst_right),
                                                    &[
                                                        lhs,
                                                        b.app2(c.int_add, q1b, nb),
                                                        b.app2(
                                                            c.int_mul,
                                                            b.app2(c.int_add, nq1, one),
                                                            nb,
                                                        ),
                                                        eq_succ,
                                                        p1,
                                                    ],
                                                );
                                                // 3. (q1 + 1) * b <= q2 * b
                                                let p2 = b.apps(
                                                    b.c0(m.int_mul_le_mono_right),
                                                    &[
                                                        b.app2(c.int_add, nq1, one),
                                                        nq2,
                                                        nb,
                                                        b.app1(nat_nonneg, b.var("b_")),
                                                        b.var("hqq"),
                                                    ],
                                                );
                                                // 4. q2 * b <= q2 * b + r2 = lhs
                                                let p3_raw = b.apps(
                                                    b.c0(o.int_add_monotone_both),
                                                    &[
                                                        q2b,
                                                        q2b,
                                                        b.c0(c.int_zero),
                                                        nr2,
                                                        b.app1(o.int_le_refl, q2b),
                                                        b.app1(nat_nonneg, b.var("r2")),
                                                    ],
                                                );
                                                let p3 = b.apps(
                                                    b.c0(o.int_le_subst_left),
                                                    &[
                                                        b.app2(c.int_add, q2b, b.c0(c.int_zero)),
                                                        q2b,
                                                        rhs,
                                                        b.app1(o.int_add_zero_right, q2b),
                                                        p3_raw,
                                                    ],
                                                );
                                                let p23 = b.apps(
                                                    b.c0(o.int_le_trans),
                                                    &[
                                                        b.app2(
                                                            c.int_mul,
                                                            b.app2(c.int_add, nq1, one),
                                                            nb,
                                                        ),
                                                        q2b,
                                                        rhs,
                                                        p2,
                                                        p3,
                                                    ],
                                                );
                                                let lt_rhs = b.apps(
                                                    b.c0(o.int_lt_le_trans),
                                                    &[
                                                        lhs,
                                                        b.app2(
                                                            c.int_mul,
                                                            b.app2(c.int_add, nq1, one),
                                                            nb,
                                                        ),
                                                        rhs,
                                                        p1b,
                                                        p23,
                                                    ],
                                                );
                                                let lt_self = b.apps(
                                                    b.c0(o.int_lt_subst_right),
                                                    &[
                                                        lhs,
                                                        rhs,
                                                        lhs,
                                                        b.sym(i, lhs, rhs, b.var("heq")),
                                                        lt_rhs,
                                                    ],
                                                );
                                                b.apps(b.c0(o.int_lt_irrefl), &[lhs, lt_self])
                                            })
                                        })
                                    },
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 11. nat_div_rem_unique :
    //     Π(a b q r : Nat). q*b + r = a -> r < b -> Id NatPair (nat_div_rem a b) (MkNP q r)
    let nat_div_rem_unique = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            b.pi("a", n, |b| {
                b.pi("b_", n, |b| {
                    b.pi("q", n, |b| {
                        b.pi("r", n, |b| {
                            let na = b.app1(c.int_nonneg, b.var("a"));
                            let nb = b.app1(c.int_nonneg, b.var("b_"));
                            let nq = b.app1(c.int_nonneg, b.var("q"));
                            let nr = b.app1(c.int_nonneg, b.var("r"));
                            b.arrow(
                                b.id(i, b.app2(c.int_add, b.app2(c.int_mul, nq, nb), nr), na),
                                b.arrow(
                                    b.app2(c.int_lt, nr, nb),
                                    b.id(
                                        np,
                                        b.app2(nat_div_rem, b.var("a"), b.var("b_")),
                                        b.app2(np_mk, b.var("q"), b.var("r")),
                                    ),
                                ),
                            )
                        })
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            let nprec = b.c_level(np_rec, 0);
            b.lam("a", n, |b| {
                b.lam("b_", n, |b| {
                    b.lam("q", n, |b| {
                        b.lam("r", n, |b| {
                            let na = b.app1(c.int_nonneg, b.var("a"));
                            let nb = b.app1(c.int_nonneg, b.var("b_"));
                            let nq = b.app1(c.int_nonneg, b.var("q"));
                            let nr = b.app1(c.int_nonneg, b.var("r"));
                            b.lam(
                                "heq",
                                b.id(i, b.app2(c.int_add, b.app2(c.int_mul, nq, nb), nr), na),
                                |b| {
                                    let nb = b.app1(c.int_nonneg, b.var("b_"));
                                    let nr = b.app1(c.int_nonneg, b.var("r"));
                                    b.lam("hr", b.app2(c.int_lt, nr, nb), |b| {
                                        // 0 <= r < b => 0 < b
                                        let hb = b.apps(
                                            b.c0(o.int_le_lt_trans),
                                            &[
                                                b.c0(c.int_zero),
                                                b.app1(c.int_nonneg, b.var("r")),
                                                b.app1(c.int_nonneg, b.var("b_")),
                                                b.app1(nat_nonneg, b.var("r")),
                                                b.var("hr"),
                                            ],
                                        );
                                        let spec = b.apps(
                                            b.c0(nat_div_rem_spec),
                                            &[b.var("a"), b.var("b_"), hb],
                                        );
                                        let mnp = b.lam("p_", np, |b| {
                                            b.arrow(
                                                div_spec_ty(
                                                    b,
                                                    b.var("a"),
                                                    b.var("b_"),
                                                    b.var("p_"),
                                                ),
                                                b.id(
                                                    np,
                                                    b.var("p_"),
                                                    b.app2(np_mk, b.var("q"), b.var("r")),
                                                ),
                                            )
                                        });
                                        let br = b.lam("q0", n, |b| {
                                            b.lam("r0", n, |b| {
                                                let p0 = b.app2(np_mk, b.var("q0"), b.var("r0"));
                                                b.lam(
                                                    "h0",
                                                    div_spec_ty(b, b.var("a"), b.var("b_"), p0),
                                                    |b| {
                                                        let q0 = b.var("q0");
                                                        let r0 = b.var("r0");
                                                        let q = b.var("q");
                                                        let r = b.var("r");
                                                        let bv = b.var("b_");
                                                        let na = b.app1(c.int_nonneg, b.var("a"));
                                                        let nb = b.app1(c.int_nonneg, bv);
                                                        let nq0 = b.app1(c.int_nonneg, q0);
                                                        let nr0 = b.app1(c.int_nonneg, r0);
                                                        let nq = b.app1(c.int_nonneg, q);
                                                        let nr = b.app1(c.int_nonneg, r);
                                                        let sum0 = b.app2(
                                                            c.int_add,
                                                            b.app2(c.int_mul, nq0, nb),
                                                            nr0,
                                                        );
                                                        let sum1 = b.app2(
                                                            c.int_add,
                                                            b.app2(c.int_mul, nq, nb),
                                                            nr,
                                                        );
                                                        let eq_01 = b.trans(
                                                            i,
                                                            sum0,
                                                            na,
                                                            sum1,
                                                            b.fst(b.var("h0")),
                                                            b.sym(i, sum1, na, b.var("heq")),
                                                        );
                                                        let eq_10 = b.sym(i, sum0, sum1, eq_01);
                                                        let eq_q = b.apps(
                                                            b.c0(nat_eq_from_not_lt),
                                                            &[
                                                                q0,
                                                                q,
                                                                b.apps(
                                                                    b.c0(div_no_lt),
                                                                    &[
                                                                        bv,
                                                                        q0,
                                                                        r0,
                                                                        q,
                                                                        r,
                                                                        eq_01,
                                                                        b.snd(b.var("h0")),
                                                                    ],
                                                                ),
                                                                b.apps(
                                                                    b.c0(div_no_lt),
                                                                    &[
                                                                        bv,
                                                                        q,
                                                                        r,
                                                                        q0,
                                                                        r0,
                                                                        eq_10,
                                                                        b.var("hr"),
                                                                    ],
                                                                ),
                                                            ],
                                                        );
                                                        let qb_eq = b.cong(
                                                            n,
                                                            i,
                                                            b.lam("_w", n, |b| {
                                                                b.app2(
                                                                    c.int_mul,
                                                                    b.app1(
                                                                        c.int_nonneg,
                                                                        b.var("_w"),
                                                                    ),
                                                                    b.app1(
                                                                        c.int_nonneg,
                                                                        b.var("b_"),
                                                                    ),
                                                                )
                                                            }),
                                                            q0,
                                                            q,
                                                            eq_q,
                                                        );
                                                        let sum_q_r0 = b.app2(
                                                            c.int_add,
                                                            b.app2(c.int_mul, nq, nb),
                                                            nr0,
                                                        );
                                                        let eq_add = b.trans(
                                                            i,
                                                            sum_q_r0,
                                                            sum0,
                                                            sum1,
                                                            b.cong(
                                                                i,
                                                                i,
                                                                b.lam("_w", i, |b| {
                                                                    b.app2(
                                                                        c.int_add,
                                                                        b.var("_w"),
                                                                        b.shift(nr0, 0, 1),
                                                                    )
                                                                }),
                                                                b.app2(c.int_mul, nq, nb),
                                                                b.app2(c.int_mul, nq0, nb),
                                                                b.sym(
                                                                    i,
                                                                    b.app2(c.int_mul, nq0, nb),
                                                                    b.app2(c.int_mul, nq, nb),
                                                                    qb_eq,
                                                                ),
                                                            ),
                                                            eq_01,
                                                        );
                                                        let eq_r = b.apps(
                                                            b.c0(int_nonneg_inj),
                                                            &[
                                                                r0,
                                                                r,
                                                                b.apps(
                                                                    b.c0(int_add_cancel_left),
                                                                    &[
                                                                        b.app2(c.int_mul, nq, nb),
                                                                        nr0,
                                                                        nr,
                                                                        eq_add,
                                                                    ],
                                                                ),
                                                            ],
                                                        );
                                                        let s1 = b.cong(
                                                            n,
                                                            np,
                                                            b.lam("_w", n, |b| {
                                                                b.app2(
                                                                    np_mk,
                                                                    b.var("_w"),
                                                                    b.var("r0"),
                                                                )
                                                            }),
                                                            q0,
                                                            q,
                                                            eq_q,
                                                        );
                                                        let s2 = b.cong(
                                                            n,
                                                            np,
                                                            b.lam("_w", n, |b| {
                                                                b.app2(
                                                                    np_mk,
                                                                    b.var("q"),
                                                                    b.var("_w"),
                                                                )
                                                            }),
                                                            r0,
                                                            r,
                                                            eq_r,
                                                        );
                                                        b.trans(
                                                            np,
                                                            b.app2(np_mk, q0, r0),
                                                            b.app2(np_mk, q, r0),
                                                            b.app2(np_mk, q, r),
                                                            s1,
                                                            s2,
                                                        )
                                                    },
                                                )
                                            })
                                        });
                                        b.apps(
                                            nprec,
                                            &[
                                                mnp,
                                                br,
                                                b.app2(nat_div_rem, b.var("a"), b.var("b_")),
                                                spec,
                                            ],
                                        )
                                    })
                                },
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 12. nat_isqrt_rem : Nat -> NatPair  (counter with rollover at 2*s!)
    let nat_isqrt_rem = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(c.nat), b.c0(nat_pair_ty)),
        |b| {
            let n = b.c0(c.nat);
            let np = b.c0(nat_pair_ty);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let nprec = b.c_level(np_rec, 0);
            b.lam("a", n, |b| {
                let mn = b.lam("_", n, |_| np);
                let cz = b.app2(np_mk, b.c0(c.nat_zero), b.c0(c.nat_zero));
                let cs = b.lam("_a'", n, |b| {
                    b.lam("ih", np, |b| {
                        let mnp = b.lam("_", np, |_| np);
                        let br = b.lam("s", n, |b| {
                            b.lam("r", n, |b| {
                                let cm = b.lam("_", two, |_| np);
                                b.case_two(
                                    cm,
                                    b.app2(np_mk, b.var("s"), b.app1(c.nat_succ, b.var("r"))),
                                    b.app2(np_mk, b.app1(c.nat_succ, b.var("s")), b.c0(c.nat_zero)),
                                    b.app2(
                                        cmp.nat_eq_bool,
                                        b.var("r"),
                                        b.app1(c.nat_double, b.var("s")),
                                    ),
                                )
                            })
                        });
                        b.apps(nprec, &[mnp, br, b.var("ih")])
                    })
                });
                b.apps(nrec, &[mn, cz, cs, b.var("a")])
            })
        },
    )?;

    // 13. Helper: int_succ_sq : Π(s : Int). Id Int ((s + 1) * (s + 1)) (int_succ (s * s + int_double s))
    let int_succ_sq = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.pi("s", i, |b| {
                let s = b.var("s");
                let ss = b.app1(c.int_succ, s);
                b.id(
                    i,
                    b.app2(c.int_mul, ss, ss),
                    b.app1(
                        c.int_succ,
                        b.app2(c.int_add, b.app2(c.int_mul, s, s), b.app1(c.int_double, s)),
                    ),
                )
            })
        },
        |b| {
            let i = b.c0(c.int);
            b.lam("s", i, |b| {
                let s = b.var("s");
                let ss = b.app1(c.int_succ, s);
                let s2 = b.app2(c.int_mul, s, s);
                let ds = b.app1(c.int_double, s);
                // (succ s) * (succ s) = s * (succ s) + succ s = (s*s + s) + succ s = succ ((s*s + s) + s) = succ (s*s + (s + s)) = succ (s*s + double s)
                let e1 = b.app2(m.int_mul_succ_left, s, ss);
                let e2 = b.cong(
                    i,
                    i,
                    b.lam("_w", i, |b| {
                        b.app2(c.int_add, b.var("_w"), b.app1(c.int_succ, b.var("s")))
                    }),
                    b.app2(c.int_mul, s, ss),
                    b.app2(c.int_add, s2, s),
                    b.app2(m.int_mul_succ_right, s, s),
                );
                let e3 = b.app2(o.int_add_succ_right, b.app2(c.int_add, s2, s), s);
                let e4 = b.cong(
                    i,
                    i,
                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                    b.app2(c.int_add, b.app2(c.int_add, s2, s), s),
                    b.app2(c.int_add, s2, b.app2(c.int_add, s, s)),
                    b.apps(b.c0(o.int_add_assoc), &[s2, s, s]),
                );
                let e5 = b.cong(
                    i,
                    i,
                    b.lam("_w", i, |b| {
                        let s = b.var("s");
                        b.app1(
                            c.int_succ,
                            b.app2(c.int_add, b.app2(c.int_mul, s, s), b.var("_w")),
                        )
                    }),
                    b.app2(c.int_add, s, s),
                    ds,
                    b.sym(
                        i,
                        ds,
                        b.app2(c.int_add, s, s),
                        b.app1(o.int_double_eq_add, s),
                    ),
                );
                b.trans_chain(
                    i,
                    b.app2(c.int_mul, ss, ss),
                    &[
                        (b.app2(c.int_add, b.app2(c.int_mul, s, ss), ss), e1),
                        (b.app2(c.int_add, b.app2(c.int_add, s2, s), ss), e2),
                        (
                            b.app1(c.int_succ, b.app2(c.int_add, b.app2(c.int_add, s2, s), s)),
                            e3,
                        ),
                        (
                            b.app1(c.int_succ, b.app2(c.int_add, s2, b.app2(c.int_add, s, s))),
                            e4,
                        ),
                        (b.app1(c.int_succ, b.app2(c.int_add, s2, ds)), e5),
                    ],
                )
            })
        },
    )?;

    // 14. nat_isqrt_rem_spec :
    //     Π(a : Nat). let MkNP s r = nat_isqrt_rem a in (s*s + r = a) × (r <= 2*s)
    let isqrt_spec_ty = |b: &Builder<'_>, a: TermHandle, pair: TermHandle| {
        let n = b.c0(c.nat);
        let i = b.c0(c.int);
        let np = b.c0(nat_pair_ty);
        let nprec1 = b.c_level(np_rec, 1);
        b.apps(
            nprec1,
            &[
                b.lam("_", np, |b| b.type_n(0)),
                b.lam("s", n, |b| {
                    b.lam("r", n, |b| {
                        let a2 = b.shift(a, 0, 2);
                        let ns = b.app1(c.int_nonneg, b.var("s"));
                        let nr = b.app1(c.int_nonneg, b.var("r"));
                        let na = b.app1(c.int_nonneg, a2);
                        b.sigma(
                            "_1",
                            b.id(i, b.app2(c.int_add, b.app2(c.int_mul, ns, ns), nr), na),
                            |b| {
                                b.app2(
                                    c.int_le,
                                    b.shift(nr, 0, 1),
                                    b.app1(c.int_double, b.shift(ns, 0, 1)),
                                )
                            },
                        )
                    })
                }),
                pair,
            ],
        )
    };

    let nat_isqrt_rem_spec = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.pi("a", n, |b| {
                let a = b.var("a");
                isqrt_spec_ty(b, a, b.app1(nat_isqrt_rem, a))
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let nprec = b.c_level(np_rec, 0);
            b.lam("a", n, |b| {
                let mn = b.lam("a_", n, |b| {
                    isqrt_spec_ty(b, b.var("a_"), b.app1(nat_isqrt_rem, b.var("a_")))
                });
                let cz = b.pair(
                    b.refl(i, b.c0(c.int_zero)),
                    b.app1(o.int_le_refl, b.c0(c.int_zero)),
                );
                let cs = b.lam("a'", n, |b| {
                    let ih_ty = isqrt_spec_ty(b, b.var("a'"), b.app1(nat_isqrt_rem, b.var("a'")));
                    b.lam("ih", ih_ty, |b| {
                        let mnp = b.lam("p_", np, |b| {
                            let p_ = b.var("p_");
                            let ap = b.var("a'");
                            let step_p = b.apps(
                                nprec,
                                &[
                                    b.lam("_", np, |_| np),
                                    b.lam("s", n, |b| {
                                        b.lam("r", n, |b| {
                                            let cm = b.lam("_", two, |_| np);
                                            b.case_two(
                                                cm,
                                                b.app2(
                                                    np_mk,
                                                    b.var("s"),
                                                    b.app1(c.nat_succ, b.var("r")),
                                                ),
                                                b.app2(
                                                    np_mk,
                                                    b.app1(c.nat_succ, b.var("s")),
                                                    b.c0(c.nat_zero),
                                                ),
                                                b.app2(
                                                    cmp.nat_eq_bool,
                                                    b.var("r"),
                                                    b.app1(c.nat_double, b.var("s")),
                                                ),
                                            )
                                        })
                                    }),
                                    p_,
                                ],
                            );
                            b.arrow(
                                isqrt_spec_ty(b, ap, p_),
                                isqrt_spec_ty(b, b.app1(c.nat_succ, ap), step_p),
                            )
                        });
                        let br = b.lam("s", n, |b| {
                            b.lam("r", n, |b| {
                                let p_sr = b.app2(np_mk, b.var("s"), b.var("r"));
                                b.lam("hsr", isqrt_spec_ty(b, b.var("a'"), p_sr), |b| {
                                    let eq_b = b.app2(
                                        cmp.nat_eq_bool,
                                        b.var("r"),
                                        b.app1(c.nat_double, b.var("s")),
                                    );
                                    let mt = b.lam("fl", two, |b| {
                                        let cm = b.lam("_", two, |_| np);
                                        let res = b.case_two(
                                            cm,
                                            b.app2(
                                                np_mk,
                                                b.var("s"),
                                                b.app1(c.nat_succ, b.var("r")),
                                            ),
                                            b.app2(
                                                np_mk,
                                                b.app1(c.nat_succ, b.var("s")),
                                                b.c0(c.nat_zero),
                                            ),
                                            b.var("fl"),
                                        );
                                        b.arrow(
                                            b.id(two, b.shift(eq_b, 0, 1), b.var("fl")),
                                            isqrt_spec_ty(b, b.app1(c.nat_succ, b.var("a'")), res),
                                        )
                                    });
                                    // Branch Zero: r != 2*s
                                    let br0 = b.lam("hf", b.id(two, eq_b, b.two_zero()), |b| {
                                        let ns = b.app1(c.int_nonneg, b.var("s"));
                                        let nr = b.app1(c.int_nonneg, b.var("r"));
                                        let nsr =
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("r")));
                                        let nap = b.app1(c.int_nonneg, b.var("a'"));
                                        let nsap =
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("a'")));
                                        let s2 = b.app2(c.int_mul, ns, ns);
                                        let e1 = b.app2(o.int_add_succ_right, s2, nr);
                                        let e2 = b.cong(
                                            i,
                                            i,
                                            b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                            b.app2(c.int_add, s2, nr),
                                            nap,
                                            b.fst(b.var("hsr")),
                                        );
                                        let eq_new = b.trans(
                                            i,
                                            b.app2(c.int_add, s2, nsr),
                                            b.app1(c.int_succ, b.app2(c.int_add, s2, nr)),
                                            nsap,
                                            e1,
                                            e2,
                                        );
                                        // r <= 2*s & r != 2*s => r < 2*s => Succ r <= 2*s!
                                        // Notice int_double (NonNeg s) == NonNeg (nat_double s) BY REFL!
                                        let lt_2s = b.apps(
                                            b.c0(nat_le_neq_to_lt),
                                            &[
                                                b.var("r"),
                                                b.app1(c.nat_double, b.var("s")),
                                                b.snd(b.var("hsr")),
                                                b.var("hf"),
                                            ],
                                        );
                                        b.pair(eq_new, lt_2s)
                                    });
                                    // Branch One: r == 2*s
                                    let br1 = b.lam("ht", b.id(two, eq_b, b.two_one()), |b| {
                                        let ns = b.app1(c.int_nonneg, b.var("s"));
                                        let nss =
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("s")));
                                        let nr = b.app1(c.int_nonneg, b.var("r"));
                                        let ds = b.app1(c.int_double, ns);
                                        let nap = b.app1(c.int_nonneg, b.var("a'"));
                                        let nsap =
                                            b.app1(c.int_nonneg, b.app1(c.nat_succ, b.var("a'")));
                                        let z = b.c0(c.int_zero);
                                        let s2 = b.app2(c.int_mul, ns, ns);
                                        let r_eq_2s = b.apps(
                                            b.c0(cmp.nat_eq_bool_true_to_eq),
                                            &[
                                                b.var("r"),
                                                b.app1(c.nat_double, b.var("s")),
                                                b.var("ht"),
                                            ],
                                        );
                                        let nr_eq_ds = b.cong(
                                            n,
                                            i,
                                            b.lam("_w", n, |b| b.app1(c.int_nonneg, b.var("_w"))),
                                            b.var("r"),
                                            b.app1(c.nat_double, b.var("s")),
                                            r_eq_2s,
                                        );
                                        let e1 = b.app1(
                                            o.int_add_zero_right,
                                            b.app2(c.int_mul, nss, nss),
                                        );
                                        let e2 = b.app1(int_succ_sq, ns);
                                        let e3 = b.cong(
                                            i,
                                            i,
                                            b.lam("_w", i, |b| {
                                                b.app1(
                                                    c.int_succ,
                                                    b.app2(
                                                        c.int_add,
                                                        b.shift(s2, 0, 1),
                                                        b.var("_w"),
                                                    ),
                                                )
                                            }),
                                            ds,
                                            nr,
                                            b.sym(i, nr, ds, nr_eq_ds),
                                        );
                                        let e4 = b.cong(
                                            i,
                                            i,
                                            b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                            b.app2(c.int_add, s2, nr),
                                            nap,
                                            b.fst(b.var("hsr")),
                                        );
                                        let eq_new = b.trans_chain(
                                            i,
                                            b.app2(c.int_add, b.app2(c.int_mul, nss, nss), z),
                                            &[
                                                (b.app2(c.int_mul, nss, nss), e1),
                                                (b.app1(c.int_succ, b.app2(c.int_add, s2, ds)), e2),
                                                (b.app1(c.int_succ, b.app2(c.int_add, s2, nr)), e3),
                                                (nsap, e4),
                                            ],
                                        );
                                        let le_new = b.app1(
                                            nat_nonneg,
                                            b.app1(c.nat_double, b.app1(c.nat_succ, b.var("s"))),
                                        );
                                        b.pair(eq_new, le_new)
                                    });
                                    b.apps(b.case_two(mt, br0, br1, eq_b), &[b.refl(two, eq_b)])
                                })
                            })
                        });
                        b.apps(
                            nprec,
                            &[mnp, br, b.app1(nat_isqrt_rem, b.var("a'")), b.var("ih")],
                        )
                    })
                });
                b.apps(nrec, &[mn, cz, cs, b.var("a")])
            })
        },
    )?;

    // 15. isqrt_no_lt :
    //     Π(s1 r1 s2 r2 : Nat). s1*s1 + r1 = s2*s2 + r2 -> r1 <= 2*s1 -> s1 < s2 -> Empty
    let isqrt_no_lt = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let empty = b.empty();
            b.pi("s1", n, |b| {
                b.pi("r1", n, |b| {
                    b.pi("s2", n, |b| {
                        b.pi("r2", n, |b| {
                            let ns1 = b.app1(c.int_nonneg, b.var("s1"));
                            let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                            let ns2 = b.app1(c.int_nonneg, b.var("s2"));
                            let nr2 = b.app1(c.int_nonneg, b.var("r2"));
                            b.arrow(
                                b.id(
                                    i,
                                    b.app2(c.int_add, b.app2(c.int_mul, ns1, ns1), nr1),
                                    b.app2(c.int_add, b.app2(c.int_mul, ns2, ns2), nr2),
                                ),
                                b.arrow(
                                    b.app2(c.int_le, nr1, b.app1(c.int_double, ns1)),
                                    b.arrow(b.app2(c.int_lt, ns1, ns2), empty),
                                ),
                            )
                        })
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            b.lam("s1", n, |b| {
                b.lam("r1", n, |b| {
                    b.lam("s2", n, |b| {
                        b.lam("r2", n, |b| {
                            let ns1 = b.app1(c.int_nonneg, b.var("s1"));
                            let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                            let ns2 = b.app1(c.int_nonneg, b.var("s2"));
                            let nr2 = b.app1(c.int_nonneg, b.var("r2"));
                            b.lam(
                                "heq",
                                b.id(
                                    i,
                                    b.app2(c.int_add, b.app2(c.int_mul, ns1, ns1), nr1),
                                    b.app2(c.int_add, b.app2(c.int_mul, ns2, ns2), nr2),
                                ),
                                |b| {
                                    let ns1 = b.app1(c.int_nonneg, b.var("s1"));
                                    let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                                    b.lam(
                                        "hr1",
                                        b.app2(c.int_le, nr1, b.app1(c.int_double, ns1)),
                                        |b| {
                                            let ns1 = b.app1(c.int_nonneg, b.var("s1"));
                                            let ns2 = b.app1(c.int_nonneg, b.var("s2"));
                                            b.lam("hss", b.app2(c.int_lt, ns1, ns2), |b| {
                                                let ns1 = b.app1(c.int_nonneg, b.var("s1"));
                                                let nr1 = b.app1(c.int_nonneg, b.var("r1"));
                                                let ns2 = b.app1(c.int_nonneg, b.var("s2"));
                                                let nr2 = b.app1(c.int_nonneg, b.var("r2"));
                                                let one = b.c0(c.int_one);
                                                let s1p1 = b.app2(c.int_add, ns1, one);
                                                let s1_sq = b.app2(c.int_mul, ns1, ns1);
                                                let s2_sq = b.app2(c.int_mul, ns2, ns2);
                                                let ds1 = b.app1(c.int_double, ns1);
                                                let lhs = b.app2(c.int_add, s1_sq, nr1);
                                                let mid = b.app2(c.int_add, s1_sq, ds1);
                                                let rhs = b.app2(c.int_add, s2_sq, nr2);
                                                // 1. s1*s1 + r1 <= s1*s1 + 2*s1
                                                let p1 = b.apps(
                                                    b.c0(o.int_add_monotone_both),
                                                    &[
                                                        s1_sq,
                                                        s1_sq,
                                                        nr1,
                                                        ds1,
                                                        b.app1(o.int_le_refl, s1_sq),
                                                        b.var("hr1"),
                                                    ],
                                                );
                                                // 2. s1*s1 + 2*s1 < (s1+1)*(s1+1)  (since mid + 1 = succ mid = (s1+1)*(s1+1)!)
                                                let eq_sq = b.sym(
                                                    i,
                                                    b.app2(c.int_mul, s1p1, s1p1),
                                                    b.app1(c.int_succ, mid),
                                                    b.app1(int_succ_sq, ns1),
                                                );
                                                let p2 = b.apps(
                                                    b.c0(o.int_eq_to_le),
                                                    &[
                                                        b.app2(c.int_add, mid, one),
                                                        b.app2(c.int_mul, s1p1, s1p1),
                                                        eq_sq,
                                                    ],
                                                );
                                                let p12 = b.apps(
                                                    b.c0(o.int_le_lt_trans),
                                                    &[
                                                        lhs,
                                                        mid,
                                                        b.app2(c.int_mul, s1p1, s1p1),
                                                        p1,
                                                        p2,
                                                    ],
                                                );
                                                // 3. (s1+1)*(s1+1) <= (s1+1)*s2 <= s2*s2
                                                let s1p1_nn = b.app1(
                                                    nat_nonneg,
                                                    b.app1(c.nat_succ, b.var("s1")),
                                                );
                                                let p3a = b.apps(
                                                    b.c0(m.int_mul_le_mono_left),
                                                    &[s1p1, s1p1, ns2, s1p1_nn, b.var("hss")],
                                                );
                                                let p3b = b.apps(
                                                    b.c0(m.int_mul_le_mono_right),
                                                    &[
                                                        s1p1,
                                                        ns2,
                                                        ns2,
                                                        b.app1(nat_nonneg, b.var("s2")),
                                                        b.var("hss"),
                                                    ],
                                                );
                                                let p3 = b.apps(
                                                    b.c0(o.int_le_trans),
                                                    &[
                                                        b.app2(c.int_mul, s1p1, s1p1),
                                                        b.app2(c.int_mul, s1p1, ns2),
                                                        s2_sq,
                                                        p3a,
                                                        p3b,
                                                    ],
                                                );
                                                // 4. s2*s2 <= s2*s2 + r2
                                                let p4_raw = b.apps(
                                                    b.c0(o.int_add_monotone_both),
                                                    &[
                                                        s2_sq,
                                                        s2_sq,
                                                        b.c0(c.int_zero),
                                                        nr2,
                                                        b.app1(o.int_le_refl, s2_sq),
                                                        b.app1(nat_nonneg, b.var("r2")),
                                                    ],
                                                );
                                                let p4 = b.apps(
                                                    b.c0(o.int_le_subst_left),
                                                    &[
                                                        b.app2(c.int_add, s2_sq, b.c0(c.int_zero)),
                                                        s2_sq,
                                                        rhs,
                                                        b.app1(o.int_add_zero_right, s2_sq),
                                                        p4_raw,
                                                    ],
                                                );
                                                let p34 = b.apps(
                                                    b.c0(o.int_le_trans),
                                                    &[
                                                        b.app2(c.int_mul, s1p1, s1p1),
                                                        s2_sq,
                                                        rhs,
                                                        p3,
                                                        p4,
                                                    ],
                                                );
                                                let lt_rhs = b.apps(
                                                    b.c0(o.int_lt_le_trans),
                                                    &[
                                                        lhs,
                                                        b.app2(c.int_mul, s1p1, s1p1),
                                                        rhs,
                                                        p12,
                                                        p34,
                                                    ],
                                                );
                                                let lt_self = b.apps(
                                                    b.c0(o.int_lt_subst_right),
                                                    &[
                                                        lhs,
                                                        rhs,
                                                        lhs,
                                                        b.sym(i, lhs, rhs, b.var("heq")),
                                                        lt_rhs,
                                                    ],
                                                );
                                                b.apps(b.c0(o.int_lt_irrefl), &[lhs, lt_self])
                                            })
                                        },
                                    )
                                },
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 16. nat_isqrt_rem_unique :
    //     Π(a s r : Nat). s*s + r = a -> r <= 2*s -> Id NatPair (nat_isqrt_rem a) (MkNP s r)
    let nat_isqrt_rem_unique = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            b.pi("a", n, |b| {
                b.pi("s", n, |b| {
                    b.pi("r", n, |b| {
                        let na = b.app1(c.int_nonneg, b.var("a"));
                        let ns = b.app1(c.int_nonneg, b.var("s"));
                        let nr = b.app1(c.int_nonneg, b.var("r"));
                        b.arrow(
                            b.id(i, b.app2(c.int_add, b.app2(c.int_mul, ns, ns), nr), na),
                            b.arrow(
                                b.app2(c.int_le, nr, b.app1(c.int_double, ns)),
                                b.id(
                                    np,
                                    b.app1(nat_isqrt_rem, b.var("a")),
                                    b.app2(np_mk, b.var("s"), b.var("r")),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let n = b.c0(c.nat);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            let nprec = b.c_level(np_rec, 0);
            b.lam("a", n, |b| {
                b.lam("s", n, |b| {
                    b.lam("r", n, |b| {
                        let na = b.app1(c.int_nonneg, b.var("a"));
                        let ns = b.app1(c.int_nonneg, b.var("s"));
                        let nr = b.app1(c.int_nonneg, b.var("r"));
                        b.lam(
                            "heq",
                            b.id(i, b.app2(c.int_add, b.app2(c.int_mul, ns, ns), nr), na),
                            |b| {
                                let ns = b.app1(c.int_nonneg, b.var("s"));
                                let nr = b.app1(c.int_nonneg, b.var("r"));
                                b.lam("hr", b.app2(c.int_le, nr, b.app1(c.int_double, ns)), |b| {
                                    let spec = b.app1(nat_isqrt_rem_spec, b.var("a"));
                                    let mnp = b.lam("p_", np, |b| {
                                        b.arrow(
                                            isqrt_spec_ty(b, b.var("a"), b.var("p_")),
                                            b.id(
                                                np,
                                                b.var("p_"),
                                                b.app2(np_mk, b.var("s"), b.var("r")),
                                            ),
                                        )
                                    });
                                    let br = b.lam("s0", n, |b| {
                                        b.lam("r0", n, |b| {
                                            let p0 = b.app2(np_mk, b.var("s0"), b.var("r0"));
                                            b.lam("h0", isqrt_spec_ty(b, b.var("a"), p0), |b| {
                                                let s0 = b.var("s0");
                                                let r0 = b.var("r0");
                                                let s = b.var("s");
                                                let r = b.var("r");
                                                let na = b.app1(c.int_nonneg, b.var("a"));
                                                let ns0 = b.app1(c.int_nonneg, s0);
                                                let nr0 = b.app1(c.int_nonneg, r0);
                                                let ns = b.app1(c.int_nonneg, s);
                                                let nr = b.app1(c.int_nonneg, r);
                                                let sum0 = b.app2(
                                                    c.int_add,
                                                    b.app2(c.int_mul, ns0, ns0),
                                                    nr0,
                                                );
                                                let sum1 = b.app2(
                                                    c.int_add,
                                                    b.app2(c.int_mul, ns, ns),
                                                    nr,
                                                );
                                                let eq_01 = b.trans(
                                                    i,
                                                    sum0,
                                                    na,
                                                    sum1,
                                                    b.fst(b.var("h0")),
                                                    b.sym(i, sum1, na, b.var("heq")),
                                                );
                                                let eq_10 = b.sym(i, sum0, sum1, eq_01);
                                                let eq_s = b.apps(
                                                    b.c0(nat_eq_from_not_lt),
                                                    &[
                                                        s0,
                                                        s,
                                                        b.apps(
                                                            b.c0(isqrt_no_lt),
                                                            &[
                                                                s0,
                                                                r0,
                                                                s,
                                                                r,
                                                                eq_01,
                                                                b.snd(b.var("h0")),
                                                            ],
                                                        ),
                                                        b.apps(
                                                            b.c0(isqrt_no_lt),
                                                            &[s, r, s0, r0, eq_10, b.var("hr")],
                                                        ),
                                                    ],
                                                );
                                                let sq_eq = b.cong(
                                                    n,
                                                    i,
                                                    b.lam("_w", n, |b| {
                                                        let nw = b.app1(c.int_nonneg, b.var("_w"));
                                                        b.app2(c.int_mul, nw, nw)
                                                    }),
                                                    s0,
                                                    s,
                                                    eq_s,
                                                );
                                                let sum_s_r0 = b.app2(
                                                    c.int_add,
                                                    b.app2(c.int_mul, ns, ns),
                                                    nr0,
                                                );
                                                let eq_add = b.trans(
                                                    i,
                                                    sum_s_r0,
                                                    sum0,
                                                    sum1,
                                                    b.cong(
                                                        i,
                                                        i,
                                                        b.lam("_w", i, |b| {
                                                            b.app2(
                                                                c.int_add,
                                                                b.var("_w"),
                                                                b.shift(nr0, 0, 1),
                                                            )
                                                        }),
                                                        b.app2(c.int_mul, ns, ns),
                                                        b.app2(c.int_mul, ns0, ns0),
                                                        b.sym(
                                                            i,
                                                            b.app2(c.int_mul, ns0, ns0),
                                                            b.app2(c.int_mul, ns, ns),
                                                            sq_eq,
                                                        ),
                                                    ),
                                                    eq_01,
                                                );
                                                let eq_r = b.apps(
                                                    b.c0(int_nonneg_inj),
                                                    &[
                                                        r0,
                                                        r,
                                                        b.apps(
                                                            b.c0(int_add_cancel_left),
                                                            &[
                                                                b.app2(c.int_mul, ns, ns),
                                                                nr0,
                                                                nr,
                                                                eq_add,
                                                            ],
                                                        ),
                                                    ],
                                                );
                                                let p1 = b.cong(
                                                    n,
                                                    np,
                                                    b.lam("_w", n, |b| {
                                                        b.app2(np_mk, b.var("_w"), b.var("r0"))
                                                    }),
                                                    s0,
                                                    s,
                                                    eq_s,
                                                );
                                                let p2 = b.cong(
                                                    n,
                                                    np,
                                                    b.lam("_w", n, |b| {
                                                        b.app2(np_mk, b.var("s"), b.var("_w"))
                                                    }),
                                                    r0,
                                                    r,
                                                    eq_r,
                                                );
                                                b.trans(
                                                    np,
                                                    b.app2(np_mk, s0, r0),
                                                    b.app2(np_mk, s, r0),
                                                    b.app2(np_mk, s, r),
                                                    p1,
                                                    p2,
                                                )
                                            })
                                        })
                                    });
                                    b.apps(
                                        nprec,
                                        &[mnp, br, b.app1(nat_isqrt_rem, b.var("a")), spec],
                                    )
                                })
                            },
                        )
                    })
                })
            })
        },
    )?;

    // 17. Binary-to-Int homomorphisms (`pos_to_nat`, `pos_to_int_succ`, `pos_to_int_add`, `pos_to_int_mul`, `pos_lt_to_int_lt`, `pos_le_to_int_le`)
    let pos_to_nat = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(ops.bin_pos), b.c0(c.nat)),
        |b| {
            let p = b.c0(ops.bin_pos);
            let n = b.c0(c.nat);
            let prec = b.c_level(ops.pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("_", p, |_| n);
                let c1 = b.app1(c.nat_succ, b.c0(c.nat_zero));
                let c0 = b.lam("_r", p, |b| {
                    b.lam("ih", n, |b| b.app1(c.nat_double, b.var("ih")))
                });
                let cx1 = b.lam("_r", p, |b| {
                    b.lam("ih", n, |b| {
                        b.app1(c.nat_succ, b.app1(c.nat_double, b.var("ih")))
                    })
                });
                b.apps(prec, &[m, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    let pos_to_nat_eq_int = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            b.pi("a", p, |b| {
                let a = b.var("a");
                b.id(
                    i,
                    b.app1(c.int_nonneg, b.app1(pos_to_nat, a)),
                    b.app1(bridge.pos_to_int, a),
                )
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            let prec = b.c_level(ops.pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("a_", p, |b| {
                    let a = b.var("a_");
                    b.id(
                        i,
                        b.app1(c.int_nonneg, b.app1(pos_to_nat, a)),
                        b.app1(bridge.pos_to_int, a),
                    )
                });
                let c1 = b.refl(i, b.c0(c.int_one));
                let step = |b: &Builder<'_>, op: u32| {
                    b.lam("r", p, |b| {
                        let r = b.var("r");
                        let ih_ty = b.id(
                            i,
                            b.app1(c.int_nonneg, b.app1(pos_to_nat, r)),
                            b.app1(bridge.pos_to_int, r),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let r = b.var("r");
                            b.cong(
                                i,
                                i,
                                b.lam("_w", i, |b| b.app1(op, b.var("_w"))),
                                b.app1(c.int_nonneg, b.app1(pos_to_nat, r)),
                                b.app1(bridge.pos_to_int, r),
                                b.var("ih"),
                            )
                        })
                    })
                };
                b.apps(
                    prec,
                    &[m, c1, step(b, c.int_double), step(b, c.int_odd), b.var("a")],
                )
            })
        },
    )?;

    // Helpers instantiating `IntegerBinaryAddLaws` at exact expressions via `Refl`.
    let succ_double = |b: &Builder<'_>, x: TermHandle| {
        let i = b.c0(c.int);
        let dx = b.app1(c.int_double, x);
        let ox = b.app1(c.int_odd, x);
        b.apps(
            b.c0(ba.int_succ_double),
            &[x, dx, ox, b.refl(i, dx), b.refl(i, ox)],
        )
    };
    let succ_odd = |b: &Builder<'_>, x: TermHandle| {
        let i = b.c0(c.int);
        let sx = b.app1(c.int_succ, x);
        let ox = b.app1(c.int_odd, x);
        let dsx = b.app1(c.int_double, sx);
        b.apps(
            b.c0(ba.int_succ_odd),
            &[x, sx, ox, dsx, b.refl(i, ox), b.refl(i, sx), b.refl(i, dsx)],
        )
    };
    let add_dd = |b: &Builder<'_>, x: TermHandle, y: TermHandle| {
        let i = b.c0(c.int);
        let dx = b.app1(c.int_double, x);
        let dy = b.app1(c.int_double, y);
        let xy = b.app2(c.int_add, x, y);
        let dxy = b.app1(c.int_double, xy);
        b.apps(
            b.c0(ba.int_add_dd),
            &[
                dx,
                dy,
                dxy,
                x,
                y,
                xy,
                b.refl(i, dx),
                b.refl(i, dy),
                b.refl(i, dxy),
                b.refl(i, xy),
            ],
        )
    };
    let add_do = |b: &Builder<'_>, x: TermHandle, y: TermHandle| {
        let i = b.c0(c.int);
        let dx = b.app1(c.int_double, x);
        let oy = b.app1(c.int_odd, y);
        let xy = b.app2(c.int_add, x, y);
        let oxy = b.app1(c.int_odd, xy);
        b.apps(
            b.c0(ba.int_add_do),
            &[
                dx,
                oy,
                oxy,
                x,
                y,
                xy,
                b.refl(i, dx),
                b.refl(i, oy),
                b.refl(i, oxy),
                b.refl(i, xy),
            ],
        )
    };
    let add_od = |b: &Builder<'_>, x: TermHandle, y: TermHandle| {
        let i = b.c0(c.int);
        let ox = b.app1(c.int_odd, x);
        let dy = b.app1(c.int_double, y);
        let xy = b.app2(c.int_add, x, y);
        let oxy = b.app1(c.int_odd, xy);
        b.apps(
            b.c0(ba.int_add_od),
            &[
                ox,
                dy,
                oxy,
                x,
                y,
                xy,
                b.refl(i, ox),
                b.refl(i, dy),
                b.refl(i, oxy),
                b.refl(i, xy),
            ],
        )
    };
    let add_oo = |b: &Builder<'_>, x: TermHandle, y: TermHandle| {
        let i = b.c0(c.int);
        let ox = b.app1(c.int_odd, x);
        let oy = b.app1(c.int_odd, y);
        let xy = b.app2(c.int_add, x, y);
        let sxy = b.app1(c.int_succ, xy);
        let dsxy = b.app1(c.int_double, sxy);
        b.apps(
            b.c0(ba.int_add_oo),
            &[
                ox,
                oy,
                dsxy,
                x,
                y,
                xy,
                sxy,
                b.refl(i, ox),
                b.refl(i, oy),
                b.refl(i, dsxy),
                b.refl(i, xy),
                b.refl(i, sxy),
            ],
        )
    };

    let pos_to_int_succ = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            b.pi("a", p, |b| {
                let a = b.var("a");
                b.id(
                    i,
                    b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                    b.app1(c.int_succ, b.app1(bridge.pos_to_int, a)),
                )
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            let prec = b.c_level(ops.pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("a_", p, |b| {
                    let a = b.var("a_");
                    b.id(
                        i,
                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                        b.app1(c.int_succ, b.app1(bridge.pos_to_int, a)),
                    )
                });
                let c1 = b.refl(i, b.app1(c.int_succ, b.c0(c.int_one)));
                let c0 = b.lam("r", p, |b| {
                    let r = b.var("r");
                    let ih_ty = b.id(
                        i,
                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, r)),
                        b.app1(c.int_succ, b.app1(bridge.pos_to_int, r)),
                    );
                    b.lam("_ih", ih_ty, |b| {
                        let pr = b.app1(bridge.pos_to_int, b.var("r"));
                        b.sym(
                            i,
                            b.app1(c.int_succ, b.app1(c.int_double, pr)),
                            b.app1(c.int_odd, pr),
                            succ_double(b, pr),
                        )
                    })
                });
                let cx1 = b.lam("r", p, |b| {
                    let r = b.var("r");
                    let ih_ty = b.id(
                        i,
                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, r)),
                        b.app1(c.int_succ, b.app1(bridge.pos_to_int, r)),
                    );
                    b.lam("ih", ih_ty, |b| {
                        let r = b.var("r");
                        let pr = b.app1(bridge.pos_to_int, r);
                        let e1 = b.cong(
                            i,
                            i,
                            b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                            b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, r)),
                            b.app1(c.int_succ, pr),
                            b.var("ih"),
                        );
                        let e2 = b.sym(
                            i,
                            b.app1(c.int_succ, b.app1(c.int_odd, pr)),
                            b.app1(c.int_double, b.app1(c.int_succ, pr)),
                            succ_odd(b, pr),
                        );
                        b.trans(
                            i,
                            b.app1(
                                c.int_double,
                                b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, r)),
                            ),
                            b.app1(c.int_double, b.app1(c.int_succ, pr)),
                            b.app1(c.int_succ, b.app1(c.int_odd, pr)),
                            e1,
                            e2,
                        )
                    })
                });
                b.apps(prec, &[m, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // 18. pos_to_int_add_pair :
    //     Π(x : BinPos). (Π(y : BinPos). pos_to_int(pos_add x y) = pos_to_int x + pos_to_int y)
    //                  × (Π(y : BinPos). pos_to_int(pos_add_carry x y) = succ (pos_to_int x + pos_to_int y))
    let pos_to_int_add_pair = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            b.pi("x", p, |b| {
                b.sigma(
                    "_1",
                    b.pi("y", p, |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        b.id(
                            i,
                            b.app1(bridge.pos_to_int, b.app2(arith.pos_add, x, y)),
                            b.app2(
                                c.int_add,
                                b.app1(bridge.pos_to_int, x),
                                b.app1(bridge.pos_to_int, y),
                            ),
                        )
                    }),
                    |b| {
                        b.pi("y", p, |b| {
                            let x = b.var("x");
                            let y = b.var("y");
                            b.id(
                                i,
                                b.app1(bridge.pos_to_int, b.app2(arith.pos_add_carry, x, y)),
                                b.app1(
                                    c.int_succ,
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, x),
                                        b.app1(bridge.pos_to_int, y),
                                    ),
                                ),
                            )
                        })
                    },
                )
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            let prec = b.c_level(ops.pos_rec, 0);
            let pair_prop = |b: &Builder<'_>, x: TermHandle| {
                b.sigma(
                    "_1",
                    b.pi("y", p, |b| {
                        let x1 = b.shift(x, 0, 1);
                        let y = b.var("y");
                        b.id(
                            i,
                            b.app1(bridge.pos_to_int, b.app2(arith.pos_add, x1, y)),
                            b.app2(
                                c.int_add,
                                b.app1(bridge.pos_to_int, x1),
                                b.app1(bridge.pos_to_int, y),
                            ),
                        )
                    }),
                    |b| {
                        b.pi("y", p, |b| {
                            let x2 = b.shift(x, 0, 2);
                            let y = b.var("y");
                            b.id(
                                i,
                                b.app1(bridge.pos_to_int, b.app2(arith.pos_add_carry, x2, y)),
                                b.app1(
                                    c.int_succ,
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, x2),
                                        b.app1(bridge.pos_to_int, y),
                                    ),
                                ),
                            )
                        })
                    },
                )
            };
            // Helper: int_add 1 z = int_succ z
            let add_one_l = |b: &Builder<'_>, z: TermHandle| {
                let one = b.c0(c.int_one);
                b.trans(
                    i,
                    b.app2(c.int_add, one, z),
                    b.app2(c.int_add, z, one),
                    b.app1(c.int_succ, z),
                    b.app2(o.int_add_comm, one, z),
                    b.refl(i, b.app1(c.int_succ, z)),
                )
            };
            // Helper: int_add z 1 = int_succ z (Refl!)
            let add_one_r_sym = |b: &Builder<'_>, z: TermHandle| b.refl(i, b.app1(c.int_succ, z));

            b.lam("x", p, |b| {
                let mx = b.lam("x_", p, |b| pair_prop(b, b.var("x_")));
                // x = POne:
                //   add 1 y = pos_succ y
                //   carry 1 y = pos_succ (pos_succ y)
                let c1 = {
                    let p_add = b.lam("y", p, |b| {
                        let y = b.var("y");
                        let py = b.app1(bridge.pos_to_int, y);
                        b.trans(
                            i,
                            b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, y)),
                            b.app1(c.int_succ, py),
                            b.app2(c.int_add, b.c0(c.int_one), py),
                            b.app1(pos_to_int_succ, y),
                            b.sym(
                                i,
                                b.app2(c.int_add, b.c0(c.int_one), py),
                                b.app1(c.int_succ, py),
                                add_one_l(b, py),
                            ),
                        )
                    });
                    let p_car = b.lam("y", p, |b| {
                        let my = b.lam("y_", p, |b| {
                            let y = b.var("y_");
                            b.id(
                                i,
                                b.app1(
                                    bridge.pos_to_int,
                                    b.app2(arith.pos_add_carry, b.c0(ops.pos_one), y),
                                ),
                                b.app1(
                                    c.int_succ,
                                    b.app2(
                                        c.int_add,
                                        b.c0(c.int_one),
                                        b.app1(bridge.pos_to_int, y),
                                    ),
                                ),
                            )
                        });
                        let y1 = b.refl(
                            i,
                            b.app1(
                                c.int_succ,
                                b.app2(c.int_add, b.c0(c.int_one), b.c0(c.int_one)),
                            ),
                        );
                        let y0 = b.lam("b_", p, |b| {
                            let ih_y = b.id(
                                i,
                                b.app1(
                                    bridge.pos_to_int,
                                    b.app2(arith.pos_add_carry, b.c0(ops.pos_one), b.var("b_")),
                                ),
                                b.app1(
                                    c.int_succ,
                                    b.app2(
                                        c.int_add,
                                        b.c0(c.int_one),
                                        b.app1(bridge.pos_to_int, b.var("b_")),
                                    ),
                                ),
                            );
                            b.lam("_ihy", ih_y, |b| {
                                let bv = b.var("b_");
                                let pb = b.app1(bridge.pos_to_int, bv);
                                let dpb = b.app1(c.int_double, pb);
                                let e1 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                    b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, bv)),
                                    b.app1(c.int_succ, pb),
                                    b.app1(pos_to_int_succ, bv),
                                );
                                let e2 = b.sym(
                                    i,
                                    b.app1(c.int_succ, b.app1(c.int_odd, pb)),
                                    b.app1(c.int_double, b.app1(c.int_succ, pb)),
                                    succ_odd(b, pb),
                                );
                                let e3 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                    b.app1(c.int_odd, pb),
                                    b.app1(c.int_succ, dpb),
                                    b.sym(
                                        i,
                                        b.app1(c.int_succ, dpb),
                                        b.app1(c.int_odd, pb),
                                        succ_double(b, pb),
                                    ),
                                );
                                let e4 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                    b.app1(c.int_succ, dpb),
                                    b.app2(c.int_add, b.c0(c.int_one), dpb),
                                    b.sym(
                                        i,
                                        b.app2(c.int_add, b.c0(c.int_one), dpb),
                                        b.app1(c.int_succ, dpb),
                                        add_one_l(b, dpb),
                                    ),
                                );
                                b.trans_chain(
                                    i,
                                    b.app1(
                                        c.int_double,
                                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, bv)),
                                    ),
                                    &[
                                        (b.app1(c.int_double, b.app1(c.int_succ, pb)), e1),
                                        (b.app1(c.int_succ, b.app1(c.int_odd, pb)), e2),
                                        (b.app1(c.int_succ, b.app1(c.int_succ, dpb)), e3),
                                        (
                                            b.app1(
                                                c.int_succ,
                                                b.app2(c.int_add, b.c0(c.int_one), dpb),
                                            ),
                                            e4,
                                        ),
                                    ],
                                )
                            })
                        });
                        let yx1 = b.lam("b_", p, |b| {
                            let ih_y = b.id(
                                i,
                                b.app1(
                                    bridge.pos_to_int,
                                    b.app2(arith.pos_add_carry, b.c0(ops.pos_one), b.var("b_")),
                                ),
                                b.app1(
                                    c.int_succ,
                                    b.app2(
                                        c.int_add,
                                        b.c0(c.int_one),
                                        b.app1(bridge.pos_to_int, b.var("b_")),
                                    ),
                                ),
                            );
                            b.lam("_ihy", ih_y, |b| {
                                let bv = b.var("b_");
                                let pb = b.app1(bridge.pos_to_int, bv);
                                let opb = b.app1(c.int_odd, pb);
                                let e1 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_odd, b.var("_w"))),
                                    b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, bv)),
                                    b.app1(c.int_succ, pb),
                                    b.app1(pos_to_int_succ, bv),
                                );
                                let e2 = b.sym(
                                    i,
                                    b.app1(
                                        c.int_succ,
                                        b.app1(c.int_double, b.app1(c.int_succ, pb)),
                                    ),
                                    b.app1(c.int_odd, b.app1(c.int_succ, pb)),
                                    succ_double(b, b.app1(c.int_succ, pb)),
                                );
                                let e3 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                    b.app1(c.int_double, b.app1(c.int_succ, pb)),
                                    b.app1(c.int_succ, opb),
                                    b.sym(
                                        i,
                                        b.app1(c.int_succ, opb),
                                        b.app1(c.int_double, b.app1(c.int_succ, pb)),
                                        succ_odd(b, pb),
                                    ),
                                );
                                let e4 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                    b.app1(c.int_succ, opb),
                                    b.app2(c.int_add, b.c0(c.int_one), opb),
                                    b.sym(
                                        i,
                                        b.app2(c.int_add, b.c0(c.int_one), opb),
                                        b.app1(c.int_succ, opb),
                                        add_one_l(b, opb),
                                    ),
                                );
                                b.trans_chain(
                                    i,
                                    b.app1(
                                        c.int_odd,
                                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, bv)),
                                    ),
                                    &[
                                        (b.app1(c.int_odd, b.app1(c.int_succ, pb)), e1),
                                        (
                                            b.app1(
                                                c.int_succ,
                                                b.app1(c.int_double, b.app1(c.int_succ, pb)),
                                            ),
                                            e2,
                                        ),
                                        (b.app1(c.int_succ, b.app1(c.int_succ, opb)), e3),
                                        (
                                            b.app1(
                                                c.int_succ,
                                                b.app2(c.int_add, b.c0(c.int_one), opb),
                                            ),
                                            e4,
                                        ),
                                    ],
                                )
                            })
                        });
                        b.apps(prec, &[my, y1, y0, yx1, b.var("y")])
                    });
                    b.ascribe(pair_prop(b, b.c0(ops.pos_one)), b.pair(p_add, p_car))
                };

                // x = PX0 a:
                let c0 = b.lam("a", p, |b| {
                    b.lam("ih", pair_prop(b, b.var("a")), |b| {
                        let p_add = b.lam("y", p, |b| {
                            let my = b.lam("y_", p, |b| {
                                let xa = b.app1(ops.pos_x0, b.var("a"));
                                let y = b.var("y_");
                                b.id(
                                    i,
                                    b.app1(bridge.pos_to_int, b.app2(arith.pos_add, xa, y)),
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, xa),
                                        b.app1(bridge.pos_to_int, y),
                                    ),
                                )
                            });
                            // y = POne: pos_to_int (PX1 a) = odd pa = succ (double pa) = double pa + 1
                            let y1 = {
                                let pa = b.app1(bridge.pos_to_int, b.var("a"));
                                let dpa = b.app1(c.int_double, pa);
                                b.trans(
                                    i,
                                    b.app1(c.int_odd, pa),
                                    b.app1(c.int_succ, dpa),
                                    b.app2(c.int_add, dpa, b.c0(c.int_one)),
                                    b.sym(
                                        i,
                                        b.app1(c.int_succ, dpa),
                                        b.app1(c.int_odd, pa),
                                        succ_double(b, pa),
                                    ),
                                    add_one_r_sym(b, dpa),
                                )
                            };
                            // y = PX0 b: double (pos_to_int (add a b)) = double (pa + pb) = double pa + double pb
                            let y0 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add,
                                            b.app1(ops.pos_x0, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, b.app1(ops.pos_x0, b.var("a"))),
                                        b.app1(bridge.pos_to_int, b.var("b_")),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                        b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        b.app2(c.int_add, pa, pb),
                                        b.apps(b.fst(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_double, pa),
                                            b.app1(c.int_double, pb),
                                        ),
                                        b.app1(c.int_double, b.app2(c.int_add, pa, pb)),
                                        add_dd(b, pa, pb),
                                    );
                                    b.trans(
                                        i,
                                        b.app1(
                                            c.int_double,
                                            b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        ),
                                        b.app1(c.int_double, b.app2(c.int_add, pa, pb)),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_double, pa),
                                            b.app1(c.int_double, pb),
                                        ),
                                        e1,
                                        e2,
                                    )
                                })
                            });
                            // y = PX1 b: odd (pos_to_int (add a b)) = odd (pa + pb) = double pa + odd pb
                            let yx1 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add,
                                            b.app1(ops.pos_x0, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, b.app1(ops.pos_x0, b.var("a"))),
                                        b.app1(bridge.pos_to_int, b.var("b_")),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_odd, b.var("_w"))),
                                        b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        b.app2(c.int_add, pa, pb),
                                        b.apps(b.fst(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_double, pa),
                                            b.app1(c.int_odd, pb),
                                        ),
                                        b.app1(c.int_odd, b.app2(c.int_add, pa, pb)),
                                        add_do(b, pa, pb),
                                    );
                                    b.trans(
                                        i,
                                        b.app1(
                                            c.int_odd,
                                            b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        ),
                                        b.app1(c.int_odd, b.app2(c.int_add, pa, pb)),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_double, pa),
                                            b.app1(c.int_odd, pb),
                                        ),
                                        e1,
                                        e2,
                                    )
                                })
                            });
                            b.apps(prec, &[my, y1, y0, yx1, b.var("y")])
                        });
                        let p_car = b.lam("y", p, |b| {
                            let my = b.lam("y_", p, |b| {
                                let xa = b.app1(ops.pos_x0, b.var("a"));
                                let y = b.var("y_");
                                b.id(
                                    i,
                                    b.app1(bridge.pos_to_int, b.app2(arith.pos_add_carry, xa, y)),
                                    b.app1(
                                        c.int_succ,
                                        b.app2(
                                            c.int_add,
                                            b.app1(bridge.pos_to_int, xa),
                                            b.app1(bridge.pos_to_int, y),
                                        ),
                                    ),
                                )
                            });
                            // y = POne: double (pos_to_int (succ a)) = double (succ pa) = succ (odd pa) = succ (succ (double pa))
                            let y1 = {
                                let a = b.var("a");
                                let pa = b.app1(bridge.pos_to_int, a);
                                let dpa = b.app1(c.int_double, pa);
                                let e1 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                    b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                                    b.app1(c.int_succ, pa),
                                    b.app1(pos_to_int_succ, a),
                                );
                                let e2 = b.sym(
                                    i,
                                    b.app1(c.int_succ, b.app1(c.int_odd, pa)),
                                    b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                    succ_odd(b, pa),
                                );
                                let e3 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                    b.app1(c.int_odd, pa),
                                    b.app1(c.int_succ, dpa),
                                    b.sym(
                                        i,
                                        b.app1(c.int_succ, dpa),
                                        b.app1(c.int_odd, pa),
                                        succ_double(b, pa),
                                    ),
                                );
                                b.trans_chain(
                                    i,
                                    b.app1(
                                        c.int_double,
                                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                                    ),
                                    &[
                                        (b.app1(c.int_double, b.app1(c.int_succ, pa)), e1),
                                        (b.app1(c.int_succ, b.app1(c.int_odd, pa)), e2),
                                        (
                                            b.app1(
                                                c.int_succ,
                                                b.app2(c.int_add, dpa, b.c0(c.int_one)),
                                            ),
                                            e3,
                                        ),
                                    ],
                                )
                            };
                            // y = PX0 b: odd (add a b) = odd (pa + pb) = succ (double (pa + pb)) = succ (double pa + double pb)
                            let y0 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add_carry,
                                            b.app1(ops.pos_x0, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app1(
                                        c.int_succ,
                                        b.app2(
                                            c.int_add,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app1(ops.pos_x0, b.var("a")),
                                            ),
                                            b.app1(bridge.pos_to_int, b.var("b_")),
                                        ),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let pab = b.app2(c.int_add, pa, pb);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_odd, b.var("_w"))),
                                        b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        pab,
                                        b.apps(b.fst(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app1(c.int_succ, b.app1(c.int_double, pab)),
                                        b.app1(c.int_odd, pab),
                                        succ_double(b, pab),
                                    );
                                    let e3 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                        b.app1(c.int_double, pab),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_double, pa),
                                            b.app1(c.int_double, pb),
                                        ),
                                        b.sym(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app1(c.int_double, pa),
                                                b.app1(c.int_double, pb),
                                            ),
                                            b.app1(c.int_double, pab),
                                            add_dd(b, pa, pb),
                                        ),
                                    );
                                    b.trans_chain(
                                        i,
                                        b.app1(
                                            c.int_odd,
                                            b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        ),
                                        &[
                                            (b.app1(c.int_odd, pab), e1),
                                            (b.app1(c.int_succ, b.app1(c.int_double, pab)), e2),
                                            (
                                                b.app1(
                                                    c.int_succ,
                                                    b.app2(
                                                        c.int_add,
                                                        b.app1(c.int_double, pa),
                                                        b.app1(c.int_double, pb),
                                                    ),
                                                ),
                                                e3,
                                            ),
                                        ],
                                    )
                                })
                            });
                            // y = PX1 b: double (carry a b) = double (succ (pa + pb)) = succ (odd (pa + pb)) = succ (double pa + odd pb)
                            let yx1 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add_carry,
                                            b.app1(ops.pos_x0, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app1(
                                        c.int_succ,
                                        b.app2(
                                            c.int_add,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app1(ops.pos_x0, b.var("a")),
                                            ),
                                            b.app1(bridge.pos_to_int, b.var("b_")),
                                        ),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let pab = b.app2(c.int_add, pa, pb);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                        b.app1(
                                            bridge.pos_to_int,
                                            b.app2(arith.pos_add_carry, a, bv),
                                        ),
                                        b.app1(c.int_succ, pab),
                                        b.apps(b.snd(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app1(c.int_succ, b.app1(c.int_odd, pab)),
                                        b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                        succ_odd(b, pab),
                                    );
                                    let e3 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                        b.app1(c.int_odd, pab),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_double, pa),
                                            b.app1(c.int_odd, pb),
                                        ),
                                        b.sym(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app1(c.int_double, pa),
                                                b.app1(c.int_odd, pb),
                                            ),
                                            b.app1(c.int_odd, pab),
                                            add_do(b, pa, pb),
                                        ),
                                    );
                                    b.trans_chain(
                                        i,
                                        b.app1(
                                            c.int_double,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app2(arith.pos_add_carry, a, bv),
                                            ),
                                        ),
                                        &[
                                            (b.app1(c.int_double, b.app1(c.int_succ, pab)), e1),
                                            (b.app1(c.int_succ, b.app1(c.int_odd, pab)), e2),
                                            (
                                                b.app1(
                                                    c.int_succ,
                                                    b.app2(
                                                        c.int_add,
                                                        b.app1(c.int_double, pa),
                                                        b.app1(c.int_odd, pb),
                                                    ),
                                                ),
                                                e3,
                                            ),
                                        ],
                                    )
                                })
                            });
                            b.apps(prec, &[my, y1, y0, yx1, b.var("y")])
                        });
                        b.pair(p_add, p_car)
                    })
                });

                // x = PX1 a:
                let cx1 = b.lam("a", p, |b| {
                    b.lam("ih", pair_prop(b, b.var("a")), |b| {
                        let p_add = b.lam("y", p, |b| {
                            let my = b.lam("y_", p, |b| {
                                let xa = b.app1(ops.pos_x1, b.var("a"));
                                let y = b.var("y_");
                                b.id(
                                    i,
                                    b.app1(bridge.pos_to_int, b.app2(arith.pos_add, xa, y)),
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, xa),
                                        b.app1(bridge.pos_to_int, y),
                                    ),
                                )
                            });
                            // y = POne: double (succ a) = double (succ pa) = succ (odd pa) = odd pa + 1
                            let y1 = {
                                let a = b.var("a");
                                let pa = b.app1(bridge.pos_to_int, a);
                                let e1 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                    b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                                    b.app1(c.int_succ, pa),
                                    b.app1(pos_to_int_succ, a),
                                );
                                let e2 = b.sym(
                                    i,
                                    b.app1(c.int_succ, b.app1(c.int_odd, pa)),
                                    b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                    succ_odd(b, pa),
                                );
                                b.trans(
                                    i,
                                    b.app1(
                                        c.int_double,
                                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                                    ),
                                    b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                    b.app2(c.int_add, b.app1(c.int_odd, pa), b.c0(c.int_one)),
                                    e1,
                                    e2,
                                )
                            };
                            // y = PX0 b: odd (add a b) = odd (pa + pb) = odd pa + double pb
                            let y0 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add,
                                            b.app1(ops.pos_x1, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, b.app1(ops.pos_x1, b.var("a"))),
                                        b.app1(bridge.pos_to_int, b.var("b_")),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_odd, b.var("_w"))),
                                        b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        b.app2(c.int_add, pa, pb),
                                        b.apps(b.fst(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_odd, pa),
                                            b.app1(c.int_double, pb),
                                        ),
                                        b.app1(c.int_odd, b.app2(c.int_add, pa, pb)),
                                        add_od(b, pa, pb),
                                    );
                                    b.trans(
                                        i,
                                        b.app1(
                                            c.int_odd,
                                            b.app1(bridge.pos_to_int, b.app2(arith.pos_add, a, bv)),
                                        ),
                                        b.app1(c.int_odd, b.app2(c.int_add, pa, pb)),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_odd, pa),
                                            b.app1(c.int_double, pb),
                                        ),
                                        e1,
                                        e2,
                                    )
                                })
                            });
                            // y = PX1 b: double (carry a b) = double (succ (pa + pb)) = odd pa + odd pb
                            let yx1 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add,
                                            b.app1(ops.pos_x1, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, b.app1(ops.pos_x1, b.var("a"))),
                                        b.app1(bridge.pos_to_int, b.var("b_")),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let pab = b.app2(c.int_add, pa, pb);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                        b.app1(
                                            bridge.pos_to_int,
                                            b.app2(arith.pos_add_carry, a, bv),
                                        ),
                                        b.app1(c.int_succ, pab),
                                        b.apps(b.snd(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_odd, pa),
                                            b.app1(c.int_odd, pb),
                                        ),
                                        b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                        add_oo(b, pa, pb),
                                    );
                                    b.trans(
                                        i,
                                        b.app1(
                                            c.int_double,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app2(arith.pos_add_carry, a, bv),
                                            ),
                                        ),
                                        b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_odd, pa),
                                            b.app1(c.int_odd, pb),
                                        ),
                                        e1,
                                        e2,
                                    )
                                })
                            });
                            b.apps(prec, &[my, y1, y0, yx1, b.var("y")])
                        });
                        let p_car = b.lam("y", p, |b| {
                            let my = b.lam("y_", p, |b| {
                                let xa = b.app1(ops.pos_x1, b.var("a"));
                                let y = b.var("y_");
                                b.id(
                                    i,
                                    b.app1(bridge.pos_to_int, b.app2(arith.pos_add_carry, xa, y)),
                                    b.app1(
                                        c.int_succ,
                                        b.app2(
                                            c.int_add,
                                            b.app1(bridge.pos_to_int, xa),
                                            b.app1(bridge.pos_to_int, y),
                                        ),
                                    ),
                                )
                            });
                            // y = POne: odd (succ a) = odd (succ pa) = succ (double (succ pa)) = succ (succ (odd pa))
                            let y1 = {
                                let a = b.var("a");
                                let pa = b.app1(bridge.pos_to_int, a);
                                let e1 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_odd, b.var("_w"))),
                                    b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                                    b.app1(c.int_succ, pa),
                                    b.app1(pos_to_int_succ, a),
                                );
                                let e2 = b.sym(
                                    i,
                                    b.app1(
                                        c.int_succ,
                                        b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                    ),
                                    b.app1(c.int_odd, b.app1(c.int_succ, pa)),
                                    succ_double(b, b.app1(c.int_succ, pa)),
                                );
                                let e3 = b.cong(
                                    i,
                                    i,
                                    b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                    b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                    b.app1(c.int_succ, b.app1(c.int_odd, pa)),
                                    b.sym(
                                        i,
                                        b.app1(c.int_succ, b.app1(c.int_odd, pa)),
                                        b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                        succ_odd(b, pa),
                                    ),
                                );
                                b.trans_chain(
                                    i,
                                    b.app1(
                                        c.int_odd,
                                        b.app1(bridge.pos_to_int, b.app1(arith.pos_succ, a)),
                                    ),
                                    &[
                                        (b.app1(c.int_odd, b.app1(c.int_succ, pa)), e1),
                                        (
                                            b.app1(
                                                c.int_succ,
                                                b.app1(c.int_double, b.app1(c.int_succ, pa)),
                                            ),
                                            e2,
                                        ),
                                        (
                                            b.app1(
                                                c.int_succ,
                                                b.app2(
                                                    c.int_add,
                                                    b.app1(c.int_odd, pa),
                                                    b.c0(c.int_one),
                                                ),
                                            ),
                                            e3,
                                        ),
                                    ],
                                )
                            };
                            // y = PX0 b: double (carry a b) = double (succ (pa + pb)) = succ (odd (pa + pb)) = succ (odd pa + double pb)
                            let y0 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add_carry,
                                            b.app1(ops.pos_x1, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app1(
                                        c.int_succ,
                                        b.app2(
                                            c.int_add,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app1(ops.pos_x1, b.var("a")),
                                            ),
                                            b.app1(bridge.pos_to_int, b.var("b_")),
                                        ),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let pab = b.app2(c.int_add, pa, pb);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                        b.app1(
                                            bridge.pos_to_int,
                                            b.app2(arith.pos_add_carry, a, bv),
                                        ),
                                        b.app1(c.int_succ, pab),
                                        b.apps(b.snd(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app1(c.int_succ, b.app1(c.int_odd, pab)),
                                        b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                        succ_odd(b, pab),
                                    );
                                    let e3 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                        b.app1(c.int_odd, pab),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_odd, pa),
                                            b.app1(c.int_double, pb),
                                        ),
                                        b.sym(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app1(c.int_odd, pa),
                                                b.app1(c.int_double, pb),
                                            ),
                                            b.app1(c.int_odd, pab),
                                            add_od(b, pa, pb),
                                        ),
                                    );
                                    b.trans_chain(
                                        i,
                                        b.app1(
                                            c.int_double,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app2(arith.pos_add_carry, a, bv),
                                            ),
                                        ),
                                        &[
                                            (b.app1(c.int_double, b.app1(c.int_succ, pab)), e1),
                                            (b.app1(c.int_succ, b.app1(c.int_odd, pab)), e2),
                                            (
                                                b.app1(
                                                    c.int_succ,
                                                    b.app2(
                                                        c.int_add,
                                                        b.app1(c.int_odd, pa),
                                                        b.app1(c.int_double, pb),
                                                    ),
                                                ),
                                                e3,
                                            ),
                                        ],
                                    )
                                })
                            });
                            // y = PX1 b: odd (carry a b) = odd (succ (pa + pb)) = succ (double (succ (pa + pb))) = succ (odd pa + odd pb)
                            let yx1 = b.lam("b_", p, |b| {
                                let ih_y = b.id(
                                    i,
                                    b.app1(
                                        bridge.pos_to_int,
                                        b.app2(
                                            arith.pos_add_carry,
                                            b.app1(ops.pos_x1, b.var("a")),
                                            b.var("b_"),
                                        ),
                                    ),
                                    b.app1(
                                        c.int_succ,
                                        b.app2(
                                            c.int_add,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app1(ops.pos_x1, b.var("a")),
                                            ),
                                            b.app1(bridge.pos_to_int, b.var("b_")),
                                        ),
                                    ),
                                );
                                b.lam("_ihy", ih_y, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b_");
                                    let pa = b.app1(bridge.pos_to_int, a);
                                    let pb = b.app1(bridge.pos_to_int, bv);
                                    let pab = b.app2(c.int_add, pa, pb);
                                    let e1 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_odd, b.var("_w"))),
                                        b.app1(
                                            bridge.pos_to_int,
                                            b.app2(arith.pos_add_carry, a, bv),
                                        ),
                                        b.app1(c.int_succ, pab),
                                        b.apps(b.snd(b.var("ih")), &[bv]),
                                    );
                                    let e2 = b.sym(
                                        i,
                                        b.app1(
                                            c.int_succ,
                                            b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                        ),
                                        b.app1(c.int_odd, b.app1(c.int_succ, pab)),
                                        succ_double(b, b.app1(c.int_succ, pab)),
                                    );
                                    let e3 = b.cong(
                                        i,
                                        i,
                                        b.lam("_w", i, |b| b.app1(c.int_succ, b.var("_w"))),
                                        b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                        b.app2(
                                            c.int_add,
                                            b.app1(c.int_odd, pa),
                                            b.app1(c.int_odd, pb),
                                        ),
                                        b.sym(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app1(c.int_odd, pa),
                                                b.app1(c.int_odd, pb),
                                            ),
                                            b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                            add_oo(b, pa, pb),
                                        ),
                                    );
                                    b.trans_chain(
                                        i,
                                        b.app1(
                                            c.int_odd,
                                            b.app1(
                                                bridge.pos_to_int,
                                                b.app2(arith.pos_add_carry, a, bv),
                                            ),
                                        ),
                                        &[
                                            (b.app1(c.int_odd, b.app1(c.int_succ, pab)), e1),
                                            (
                                                b.app1(
                                                    c.int_succ,
                                                    b.app1(c.int_double, b.app1(c.int_succ, pab)),
                                                ),
                                                e2,
                                            ),
                                            (
                                                b.app1(
                                                    c.int_succ,
                                                    b.app2(
                                                        c.int_add,
                                                        b.app1(c.int_odd, pa),
                                                        b.app1(c.int_odd, pb),
                                                    ),
                                                ),
                                                e3,
                                            ),
                                        ],
                                    )
                                })
                            });
                            b.apps(prec, &[my, y1, y0, yx1, b.var("y")])
                        });
                        b.pair(p_add, p_car)
                    })
                });

                b.apps(prec, &[mx, c1, c0, cx1, b.var("x")])
            })
        },
    )?;

    let pos_to_int_add = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            b.pi("x", p, |b| {
                b.pi("y", p, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.id(
                        i,
                        b.app1(bridge.pos_to_int, b.app2(arith.pos_add, x, y)),
                        b.app2(
                            c.int_add,
                            b.app1(bridge.pos_to_int, x),
                            b.app1(bridge.pos_to_int, y),
                        ),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            b.lam("x", p, |b| b.fst(b.app1(pos_to_int_add_pair, b.var("x"))))
        },
    )?;

    // 19. pos_to_int_mul : Π(x y : BinPos). pos_to_int (pos_mul x y) = pos_to_int x * pos_to_int y
    let pos_to_int_mul = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            b.pi("x", p, |b| {
                b.pi("y", p, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.id(
                        i,
                        b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, x, y)),
                        b.app2(
                            c.int_mul,
                            b.app1(bridge.pos_to_int, x),
                            b.app1(bridge.pos_to_int, y),
                        ),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            let prec = b.c_level(ops.pos_rec, 0);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let mx = b.lam("x_", p, |b| {
                        let x = b.var("x_");
                        let y = b.var("y");
                        b.id(
                            i,
                            b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, x, y)),
                            b.app2(
                                c.int_mul,
                                b.app1(bridge.pos_to_int, x),
                                b.app1(bridge.pos_to_int, y),
                            ),
                        )
                    });
                    let c1 = {
                        let py = b.app1(bridge.pos_to_int, b.var("y"));
                        b.sym(
                            i,
                            b.app2(c.int_mul, b.c0(c.int_one), py),
                            py,
                            b.app1(m.int_mul_one_left, py),
                        )
                    };
                    let c0 = b.lam("a", p, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let ih_ty = b.id(
                            i,
                            b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, a, y)),
                            b.app2(
                                c.int_mul,
                                b.app1(bridge.pos_to_int, a),
                                b.app1(bridge.pos_to_int, y),
                            ),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let pa = b.app1(bridge.pos_to_int, a);
                            let py = b.app1(bridge.pos_to_int, y);
                            let e1 = b.cong(
                                i,
                                i,
                                b.lam("_w", i, |b| b.app1(c.int_double, b.var("_w"))),
                                b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, a, y)),
                                b.app2(c.int_mul, pa, py),
                                b.var("ih"),
                            );
                            let e2 = b.sym(
                                i,
                                b.app2(c.int_mul, b.app1(c.int_double, pa), py),
                                b.app1(c.int_double, b.app2(c.int_mul, pa, py)),
                                b.app2(m.int_double_mul, pa, py),
                            );
                            b.trans(
                                i,
                                b.app1(
                                    c.int_double,
                                    b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, a, y)),
                                ),
                                b.app1(c.int_double, b.app2(c.int_mul, pa, py)),
                                b.app2(c.int_mul, b.app1(c.int_double, pa), py),
                                e1,
                                e2,
                            )
                        })
                    });
                    let cx1 = b.lam("a", p, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let ih_ty = b.id(
                            i,
                            b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, a, y)),
                            b.app2(
                                c.int_mul,
                                b.app1(bridge.pos_to_int, a),
                                b.app1(bridge.pos_to_int, y),
                            ),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let a = b.var("a");
                            let y = b.var("y");
                            let pa = b.app1(bridge.pos_to_int, a);
                            let py = b.app1(bridge.pos_to_int, y);
                            let dpa = b.app1(c.int_double, pa);
                            let ay = b.app2(arith.pos_mul, a, y);
                            let e1 = b.app2(pos_to_int_add, y, b.app1(ops.pos_x0, ay));
                            let e2 = b.cong(
                                i,
                                i,
                                b.lam("_w", i, |b| {
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, b.var("y")),
                                        b.app1(c.int_double, b.var("_w")),
                                    )
                                }),
                                b.app1(bridge.pos_to_int, ay),
                                b.app2(c.int_mul, pa, py),
                                b.var("ih"),
                            );
                            let e3 = b.cong(
                                i,
                                i,
                                b.lam("_w", i, |b| {
                                    b.app2(
                                        c.int_add,
                                        b.app1(bridge.pos_to_int, b.var("y")),
                                        b.var("_w"),
                                    )
                                }),
                                b.app1(c.int_double, b.app2(c.int_mul, pa, py)),
                                b.app2(c.int_mul, dpa, py),
                                b.sym(
                                    i,
                                    b.app2(c.int_mul, dpa, py),
                                    b.app1(c.int_double, b.app2(c.int_mul, pa, py)),
                                    b.app2(m.int_double_mul, pa, py),
                                ),
                            );
                            let e4 = b.app2(o.int_add_comm, py, b.app2(c.int_mul, dpa, py));
                            let e5 = b.sym(
                                i,
                                b.app2(c.int_mul, b.app1(c.int_succ, dpa), py),
                                b.app2(c.int_add, b.app2(c.int_mul, dpa, py), py),
                                b.app2(m.int_mul_succ_left, dpa, py),
                            );
                            let e6 = b.cong(
                                i,
                                i,
                                b.lam("_w", i, |b| {
                                    b.app2(
                                        c.int_mul,
                                        b.var("_w"),
                                        b.app1(bridge.pos_to_int, b.var("y")),
                                    )
                                }),
                                b.app1(c.int_succ, dpa),
                                b.app1(c.int_odd, pa),
                                succ_double(b, pa),
                            );
                            b.trans_chain(
                                i,
                                b.app1(
                                    bridge.pos_to_int,
                                    b.app2(arith.pos_add, y, b.app1(ops.pos_x0, ay)),
                                ),
                                &[
                                    (
                                        b.app2(
                                            c.int_add,
                                            py,
                                            b.app1(c.int_double, b.app1(bridge.pos_to_int, ay)),
                                        ),
                                        e1,
                                    ),
                                    (
                                        b.app2(
                                            c.int_add,
                                            py,
                                            b.app1(c.int_double, b.app2(c.int_mul, pa, py)),
                                        ),
                                        e2,
                                    ),
                                    (b.app2(c.int_add, py, b.app2(c.int_mul, dpa, py)), e3),
                                    (b.app2(c.int_add, b.app2(c.int_mul, dpa, py), py), e4),
                                    (b.app2(c.int_mul, b.app1(c.int_succ, dpa), py), e5),
                                    (b.app2(c.int_mul, b.app1(c.int_odd, pa), py), e6),
                                ],
                            )
                        })
                    });
                    b.apps(prec, &[mx, c1, c0, cx1, b.var("x")])
                })
            })
        },
    )?;

    // 20. pos_to_int_pos : Π(a : BinPos). int_lt int_zero (pos_to_int a)
    let pos_to_int_pos = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            b.pi("a", p, |b| {
                b.app2(
                    c.int_lt,
                    b.c0(c.int_zero),
                    b.app1(bridge.pos_to_int, b.var("a")),
                )
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            let prec = b.c_level(ops.pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("a_", p, |b| {
                    b.app2(
                        c.int_lt,
                        b.c0(c.int_zero),
                        b.app1(bridge.pos_to_int, b.var("a_")),
                    )
                });
                let c1 = b.app1(o.int_le_refl, b.c0(c.int_one));
                let c0 = b.lam("r", p, |b| {
                    let pr = b.app1(bridge.pos_to_int, b.var("r"));
                    b.lam("ih", b.app2(c.int_lt, b.c0(c.int_zero), pr), |b| {
                        let pr = b.app1(bridge.pos_to_int, b.var("r"));
                        let z = b.c0(c.int_zero);
                        let le0 = b.apps(b.c0(o.int_lt_to_le), &[z, pr, b.var("ih")]);
                        // 0 + 1 <= pr + 0 <= pr + pr = double pr
                        let p1 = b.apps(
                            b.c0(o.int_add_monotone_both),
                            &[b.c0(c.int_one), pr, z, pr, b.var("ih"), le0],
                        );
                        let p2 = b.apps(
                            b.c0(o.int_le_subst_left),
                            &[
                                b.app2(c.int_add, b.c0(c.int_one), z),
                                b.c0(c.int_one),
                                b.app2(c.int_add, pr, pr),
                                b.app1(o.int_add_zero_right, b.c0(c.int_one)),
                                p1,
                            ],
                        );
                        b.apps(
                            b.c0(o.int_le_subst_right),
                            &[
                                b.c0(c.int_one),
                                b.app2(c.int_add, pr, pr),
                                b.app1(c.int_double, pr),
                                b.sym(
                                    i,
                                    b.app1(c.int_double, pr),
                                    b.app2(c.int_add, pr, pr),
                                    b.app1(o.int_double_eq_add, pr),
                                ),
                                p2,
                            ],
                        )
                    })
                });
                let cx1 = b.lam("r", p, |b| {
                    let pr = b.app1(bridge.pos_to_int, b.var("r"));
                    b.lam("ih", b.app2(c.int_lt, b.c0(c.int_zero), pr), |b| {
                        let pr = b.app1(bridge.pos_to_int, b.var("r"));
                        let z = b.c0(c.int_zero);
                        let dpr = b.app1(c.int_double, pr);
                        let le0 = b.apps(b.c0(o.int_lt_to_le), &[z, pr, b.var("ih")]);
                        let d_nn_raw =
                            b.apps(b.c0(o.int_add_monotone_both), &[z, pr, z, pr, le0, le0]);
                        let d_nn = b.apps(
                            b.c0(o.int_le_subst_right),
                            &[
                                z,
                                b.app2(c.int_add, pr, pr),
                                dpr,
                                b.sym(
                                    i,
                                    dpr,
                                    b.app2(c.int_add, pr, pr),
                                    b.app1(o.int_double_eq_add, pr),
                                ),
                                d_nn_raw,
                            ],
                        );
                        let p1 = b.apps(
                            b.c0(o.int_add_monotone_both),
                            &[
                                z,
                                dpr,
                                b.c0(c.int_one),
                                b.c0(c.int_one),
                                d_nn,
                                b.app1(o.int_le_refl, b.c0(c.int_one)),
                            ],
                        );
                        b.apps(
                            b.c0(o.int_le_subst_right),
                            &[
                                b.app2(c.int_add, z, b.c0(c.int_one)),
                                b.app2(c.int_add, dpr, b.c0(c.int_one)),
                                b.app1(c.int_odd, pr),
                                succ_double(b, pr),
                                p1,
                            ],
                        )
                    })
                });
                b.apps(prec, &[m, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // 21. pos_cmp_lt_sound :
    //     Π(x y : BinPos). Π(acc : Cmp3). Id Cmp3 (pos_cmp_acc x y acc) CLt ->
    //       match acc { CLt => pos_to_int x <= pos_to_int y, CEq | CGt => pos_to_int x < pos_to_int y }
    let cmp_lt_goal = |b: &Builder<'_>, acc: TermHandle, x: TermHandle, y: TermHandle| {
        let cm = b.c0(ops.cmp3);
        let crec1 = b.c_level(ops.cmp3_rec, 1);
        let px = b.app1(bridge.pos_to_int, x);
        let py = b.app1(bridge.pos_to_int, y);
        b.apps(
            crec1,
            &[
                b.lam("_", cm, |b| b.type_n(0)),
                b.app2(c.int_le, px, py),
                b.app2(c.int_lt, px, py),
                b.app2(c.int_lt, px, py),
                acc,
            ],
        )
    };

    let pos_cmp_lt_sound = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let cm = b.c0(ops.cmp3);
            b.pi("x", p, |b| {
                b.pi("y", p, |b| {
                    b.pi("acc", cm, |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let acc = b.var("acc");
                        b.arrow(
                            b.id(
                                cm,
                                b.apps(b.c0(ops.pos_cmp_acc), &[x, y, acc]),
                                b.c0(ops.cmp_lt),
                            ),
                            cmp_lt_goal(b, acc, x, y),
                        )
                    })
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let i = b.c0(c.int);
            let cm = b.c0(ops.cmp3);
            let prec = b.c_level(ops.pos_rec, 0);
            let crec = b.c_level(ops.cmp3_rec, 0);

            // Helper: `int_lt px py -> cmp_lt_goal acc x y` (works for ANY acc!)
            let lt_to_goal = |b: &Builder<'_>,
                              acc: TermHandle,
                              x: TermHandle,
                              y: TermHandle,
                              hlt: TermHandle| {
                let px = b.app1(bridge.pos_to_int, x);
                let py = b.app1(bridge.pos_to_int, y);
                let mc = b.lam("a_", cm, |b| {
                    cmp_lt_goal(b, b.var("a_"), b.shift(x, 0, 1), b.shift(y, 0, 1))
                });
                let hle = b.apps(b.c0(o.int_lt_to_le), &[px, py, hlt]);
                b.apps(crec, &[mc, hle, hlt, hlt, acc])
            };
            // Helper: double_le : x <= y -> 2x <= 2y
            let double_le = |b: &Builder<'_>, x: TermHandle, y: TermHandle, h: TermHandle| {
                let p1 = b.apps(b.c0(o.int_add_monotone_both), &[x, y, x, y, h, h]);
                let p2 = b.apps(
                    b.c0(o.int_le_subst_left),
                    &[
                        b.app2(c.int_add, x, x),
                        b.app1(c.int_double, x),
                        b.app2(c.int_add, y, y),
                        b.sym(
                            i,
                            b.app1(c.int_double, x),
                            b.app2(c.int_add, x, x),
                            b.app1(o.int_double_eq_add, x),
                        ),
                        p1,
                    ],
                );
                b.apps(
                    b.c0(o.int_le_subst_right),
                    &[
                        b.app1(c.int_double, x),
                        b.app2(c.int_add, y, y),
                        b.app1(c.int_double, y),
                        b.sym(
                            i,
                            b.app1(c.int_double, y),
                            b.app2(c.int_add, y, y),
                            b.app1(o.int_double_eq_add, y),
                        ),
                        p2,
                    ],
                )
            };
            // Helper: double_lt : x < y -> 2x + 1 < 2y  (stronger: implies BOTH 2x < 2y and 2x+1 < 2y and 2x+1 < 2y+1!)
            let odd_lt_double = |b: &Builder<'_>, x: TermHandle, y: TermHandle, hlt: TermHandle| {
                // x + 1 <= y => 2(x + 1) <= 2y, and 2(x + 1) = succ (odd x) = odd x + 1!
                let x1 = b.app2(c.int_add, x, b.c0(c.int_one));
                let p1 = double_le(b, x1, y, hlt);
                b.apps(
                    b.c0(o.int_le_subst_left),
                    &[
                        b.app1(c.int_double, x1),
                        b.app2(c.int_add, b.app1(c.int_odd, x), b.c0(c.int_one)),
                        b.app1(c.int_double, y),
                        b.sym(
                            i,
                            b.app1(c.int_succ, b.app1(c.int_odd, x)),
                            b.app1(c.int_double, b.app1(c.int_succ, x)),
                            succ_odd(b, x),
                        ),
                        p1,
                    ],
                )
            };
            // Helper: double_lt_odd : x <= y -> 2x < 2y + 1
            let double_lt_odd = |b: &Builder<'_>, x: TermHandle, y: TermHandle, hle: TermHandle| {
                // 2x <= 2y => 2x + 1 <= 2y + 1 = odd y!
                let p1 = b.apps(
                    b.c0(o.int_add_monotone_both),
                    &[
                        b.app1(c.int_double, x),
                        b.app1(c.int_double, y),
                        b.c0(c.int_one),
                        b.c0(c.int_one),
                        double_le(b, x, y, hle),
                        b.app1(o.int_le_refl, b.c0(c.int_one)),
                    ],
                );
                b.apps(
                    b.c0(o.int_le_subst_right),
                    &[
                        b.app2(c.int_add, b.app1(c.int_double, x), b.c0(c.int_one)),
                        b.app2(c.int_add, b.app1(c.int_double, y), b.c0(c.int_one)),
                        b.app1(c.int_odd, y),
                        succ_double(b, y),
                        p1,
                    ],
                )
            };
            // Helper: odd_le : x <= y -> 2x + 1 <= 2y + 1
            let odd_le = |b: &Builder<'_>, x: TermHandle, y: TermHandle, hle: TermHandle| {
                let p1 = double_lt_odd(b, x, y, hle);
                b.apps(
                    b.c0(o.int_le_subst_left),
                    &[
                        b.app2(c.int_add, b.app1(c.int_double, x), b.c0(c.int_one)),
                        b.app1(c.int_odd, x),
                        b.app1(c.int_odd, y),
                        succ_double(b, x),
                        p1,
                    ],
                )
            };
            // Helper: double_lt : x < y -> 2x < 2y
            let double_lt = |b: &Builder<'_>, x: TermHandle, y: TermHandle, hlt: TermHandle| {
                // 2x < 2x + 1 < 2y
                let p_ev = b.app1(o.int_even_before_odd, x);
                let p_od = odd_lt_double(b, x, y, hlt);
                b.apps(
                    b.c0(o.int_lt_trans),
                    &[
                        b.app1(c.int_double, x),
                        b.app1(c.int_odd, x),
                        b.app1(c.int_double, y),
                        p_ev,
                        p_od,
                    ],
                )
            };
            // Helper: odd_lt : x < y -> 2x + 1 < 2y + 1
            let odd_lt = |b: &Builder<'_>, x: TermHandle, y: TermHandle, hlt: TermHandle| {
                let p_od = odd_lt_double(b, x, y, hlt);
                let p_ev = b.app1(o.int_even_before_odd, y);
                b.apps(
                    b.c0(o.int_lt_trans),
                    &[
                        b.app1(c.int_odd, x),
                        b.app1(c.int_double, y),
                        b.app1(c.int_odd, y),
                        p_od,
                        p_ev,
                    ],
                )
            };

            let x_prop = |b: &Builder<'_>, x: TermHandle| {
                b.pi("y", p, |b| {
                    b.pi("acc", cm, |b| {
                        let x2 = b.shift(x, 0, 2);
                        let y = b.var("y");
                        let acc = b.var("acc");
                        b.arrow(
                            b.id(
                                cm,
                                b.apps(b.c0(ops.pos_cmp_acc), &[x2, y, acc]),
                                b.c0(ops.cmp_lt),
                            ),
                            cmp_lt_goal(b, acc, x2, y),
                        )
                    })
                })
            };

            b.lam("x", p, |b| {
                let mx = b.lam("x_", p, |b| x_prop(b, b.var("x_")));
                // x = POne:
                let c1 = b.lam("y", p, |b| {
                    let my = b.lam("y_", p, |b| {
                        b.pi("acc", cm, |b| {
                            let y = b.var("y_");
                            let acc = b.var("acc");
                            b.arrow(
                                b.id(
                                    cm,
                                    b.apps(b.c0(ops.pos_cmp_acc), &[b.c0(ops.pos_one), y, acc]),
                                    b.c0(ops.cmp_lt),
                                ),
                                cmp_lt_goal(b, acc, b.c0(ops.pos_one), y),
                            )
                        })
                    });
                    let y1 = b.lam("acc", cm, |b| {
                        let ma = b.lam("a_", cm, |b| {
                            b.arrow(
                                b.id(cm, b.var("a_"), b.c0(ops.cmp_lt)),
                                cmp_lt_goal(b, b.var("a_"), b.c0(ops.pos_one), b.c0(ops.pos_one)),
                            )
                        });
                        let blt = b.lam("_", b.id(cm, b.c0(ops.cmp_lt), b.c0(ops.cmp_lt)), |b| {
                            b.app1(o.int_le_refl, b.c0(c.int_one))
                        });
                        let beq = b.lam("h", b.id(cm, b.c0(ops.cmp_eq), b.c0(ops.cmp_lt)), |b| {
                            cmp3_disc(
                                b,
                                ops,
                                1,
                                0,
                                b.app2(c.int_lt, b.c0(c.int_one), b.c0(c.int_one)),
                                b.var("h"),
                            )
                        });
                        let bgt = b.lam("h", b.id(cm, b.c0(ops.cmp_gt), b.c0(ops.cmp_lt)), |b| {
                            cmp3_disc(
                                b,
                                ops,
                                2,
                                0,
                                b.app2(c.int_lt, b.c0(c.int_one), b.c0(c.int_one)),
                                b.var("h"),
                            )
                        });
                        b.apps(crec, &[ma, blt, beq, bgt, b.var("acc")])
                    });
                    let y_gt1 = |b: &Builder<'_>, odd: bool| {
                        let ctor = if odd { ops.pos_x1 } else { ops.pos_x0 };
                        b.lam("b_", p, |b| {
                            let ih_ty = b.pi("acc", cm, |b| {
                                let y = b.var("b_");
                                let acc = b.var("acc");
                                b.arrow(
                                    b.id(
                                        cm,
                                        b.apps(b.c0(ops.pos_cmp_acc), &[b.c0(ops.pos_one), y, acc]),
                                        b.c0(ops.cmp_lt),
                                    ),
                                    cmp_lt_goal(b, acc, b.c0(ops.pos_one), y),
                                )
                            });
                            b.lam("_ihy", ih_ty, |b| {
                                b.lam("acc", cm, |b| {
                                    b.lam("_h", b.id(cm, b.c0(ops.cmp_lt), b.c0(ops.cmp_lt)), |b| {
                                        let bv = b.var("b_");
                                        let pb = b.app1(bridge.pos_to_int, bv);
                                        // 0 < pb => 1 <= pb => 2 <= 2*pb => 1 < 2*pb (and 1 < 2*pb + 1)
                                        let h1_le_b = b.app1(pos_to_int_pos, bv);
                                        let h2_le_db = double_le(b, b.c0(c.int_one), pb, h1_le_b);
                                        let hlt_db = h2_le_db; // 1 + 1 == 2 == double 1 (Refl!)
                                        let hlt = if odd {
                                            b.apps(
                                                b.c0(o.int_lt_trans),
                                                &[
                                                    b.c0(c.int_one),
                                                    b.app1(c.int_double, pb),
                                                    b.app1(c.int_odd, pb),
                                                    hlt_db,
                                                    b.app1(o.int_even_before_odd, pb),
                                                ],
                                            )
                                        } else {
                                            hlt_db
                                        };
                                        lt_to_goal(
                                            b,
                                            b.var("acc"),
                                            b.c0(ops.pos_one),
                                            b.app1(ctor, bv),
                                            hlt,
                                        )
                                    })
                                })
                            })
                        })
                    };
                    b.apps(prec, &[my, y1, y_gt1(b, false), y_gt1(b, true), b.var("y")])
                });

                // x = PX0 a or PX1 a:
                let step_x = |b: &Builder<'_>, x_odd: bool| {
                    let x_ctor = if x_odd { ops.pos_x1 } else { ops.pos_x0 };
                    b.lam("a", p, |b| {
                        b.lam("ihx", x_prop(b, b.var("a")), |b| {
                            b.lam("y", p, |b| {
                                let my = b.lam("y_", p, |b| {
                                    b.pi("acc", cm, |b| {
                                        let xa = b.app1(x_ctor, b.var("a"));
                                        let y = b.var("y_");
                                        let acc = b.var("acc");
                                        b.arrow(
                                            b.id(
                                                cm,
                                                b.apps(b.c0(ops.pos_cmp_acc), &[xa, y, acc]),
                                                b.c0(ops.cmp_lt),
                                            ),
                                            cmp_lt_goal(b, acc, xa, y),
                                        )
                                    })
                                });
                                // y = POne: pos_cmp_acc returns CGt -> impossible!
                                let y1 = b.lam("acc", cm, |b| {
                                    b.lam("h", b.id(cm, b.c0(ops.cmp_gt), b.c0(ops.cmp_lt)), |b| {
                                        cmp3_disc(
                                            b,
                                            ops,
                                            2,
                                            0,
                                            cmp_lt_goal(
                                                b,
                                                b.var("acc"),
                                                b.app1(x_ctor, b.var("a")),
                                                b.c0(ops.pos_one),
                                            ),
                                            b.var("h"),
                                        )
                                    })
                                });
                                let step_y = |b: &Builder<'_>, y_odd: bool| {
                                    b.lam("b_", p, |b| {
                                        let ih_y = b.pi("acc", cm, |b| {
                                            let xa = b.app1(x_ctor, b.var("a"));
                                            let y = b.var("b_");
                                            let acc = b.var("acc");
                                            b.arrow(
                                                b.id(
                                                    cm,
                                                    b.apps(b.c0(ops.pos_cmp_acc), &[xa, y, acc]),
                                                    b.c0(ops.cmp_lt),
                                                ),
                                                cmp_lt_goal(b, acc, xa, y),
                                            )
                                        });
                                        b.lam("_ihy", ih_y, |b| {
                                            b.lam("acc", cm, |b| {
                                                let a = b.var("a");
                                                let bv = b.var("b_");
                                                let acc = b.var("acc");
                                                let rec_acc = match (x_odd, y_odd) {
                                                    (false, false) | (true, true) => acc,
                                                    (false, true) => b.c0(ops.cmp_lt),
                                                    (true, false) => b.c0(ops.cmp_gt),
                                                };
                                                b.lam(
                                                    "h",
                                                    b.id(
                                                        cm,
                                                        b.apps(
                                                            b.c0(ops.pos_cmp_acc),
                                                            &[a, bv, rec_acc],
                                                        ),
                                                        b.c0(ops.cmp_lt),
                                                    ),
                                                    |b| {
                                                        let a = b.var("a");
                                                        let bv = b.var("b_");
                                                        let acc = b.var("acc");
                                                        let pa = b.app1(bridge.pos_to_int, a);
                                                        let pb = b.app1(bridge.pos_to_int, bv);
                                                        match (x_odd, y_odd) {
                                                            (false, false) => {
                                                                let ih_res = b.apps(
                                                                    b.var("ihx"),
                                                                    &[bv, acc, b.var("h")],
                                                                );
                                                                let ma = b.lam("a_", cm, |b| {
                                                                    let a1 = b.var("a");
                                                                    let b1 = b.var("b_");
                                                                    b.arrow(
                                                                        cmp_lt_goal(
                                                                            b,
                                                                            b.var("a_"),
                                                                            a1,
                                                                            b1,
                                                                        ),
                                                                        cmp_lt_goal(
                                                                            b,
                                                                            b.var("a_"),
                                                                            b.app1(ops.pos_x0, a1),
                                                                            b.app1(ops.pos_x0, b1),
                                                                        ),
                                                                    )
                                                                });
                                                                let blt = b.lam(
                                                                    "p_",
                                                                    b.app2(c.int_le, pa, pb),
                                                                    |b| {
                                                                        double_le(
                                                                            b,
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("a"),
                                                                            ),
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("b_"),
                                                                            ),
                                                                            b.var("p_"),
                                                                        )
                                                                    },
                                                                );
                                                                let blt2 = b.lam(
                                                                    "p_",
                                                                    b.app2(c.int_lt, pa, pb),
                                                                    |b| {
                                                                        double_lt(
                                                                            b,
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("a"),
                                                                            ),
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("b_"),
                                                                            ),
                                                                            b.var("p_"),
                                                                        )
                                                                    },
                                                                );
                                                                b.apps(
                                                                    crec,
                                                                    &[
                                                                        ma, blt, blt2, blt2, acc,
                                                                        ih_res,
                                                                    ],
                                                                )
                                                            }
                                                            (true, true) => {
                                                                let ih_res = b.apps(
                                                                    b.var("ihx"),
                                                                    &[bv, acc, b.var("h")],
                                                                );
                                                                let ma = b.lam("a_", cm, |b| {
                                                                    let a1 = b.var("a");
                                                                    let b1 = b.var("b_");
                                                                    b.arrow(
                                                                        cmp_lt_goal(
                                                                            b,
                                                                            b.var("a_"),
                                                                            a1,
                                                                            b1,
                                                                        ),
                                                                        cmp_lt_goal(
                                                                            b,
                                                                            b.var("a_"),
                                                                            b.app1(ops.pos_x1, a1),
                                                                            b.app1(ops.pos_x1, b1),
                                                                        ),
                                                                    )
                                                                });
                                                                let blt = b.lam(
                                                                    "p_",
                                                                    b.app2(c.int_le, pa, pb),
                                                                    |b| {
                                                                        odd_le(
                                                                            b,
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("a"),
                                                                            ),
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("b_"),
                                                                            ),
                                                                            b.var("p_"),
                                                                        )
                                                                    },
                                                                );
                                                                let blt2 = b.lam(
                                                                    "p_",
                                                                    b.app2(c.int_lt, pa, pb),
                                                                    |b| {
                                                                        odd_lt(
                                                                            b,
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("a"),
                                                                            ),
                                                                            b.app1(
                                                                                bridge.pos_to_int,
                                                                                b.var("b_"),
                                                                            ),
                                                                            b.var("p_"),
                                                                        )
                                                                    },
                                                                );
                                                                b.apps(
                                                                    crec,
                                                                    &[
                                                                        ma, blt, blt2, blt2, acc,
                                                                        ih_res,
                                                                    ],
                                                                )
                                                            }
                                                            (false, true) => {
                                                                let hle = b.apps(
                                                                    b.var("ihx"),
                                                                    &[
                                                                        bv,
                                                                        b.c0(ops.cmp_lt),
                                                                        b.var("h"),
                                                                    ],
                                                                );
                                                                let hlt =
                                                                    double_lt_odd(b, pa, pb, hle);
                                                                lt_to_goal(
                                                                    b,
                                                                    acc,
                                                                    b.app1(ops.pos_x0, a),
                                                                    b.app1(ops.pos_x1, bv),
                                                                    hlt,
                                                                )
                                                            }
                                                            (true, false) => {
                                                                let hlt_ab = b.apps(
                                                                    b.var("ihx"),
                                                                    &[
                                                                        bv,
                                                                        b.c0(ops.cmp_gt),
                                                                        b.var("h"),
                                                                    ],
                                                                );
                                                                let hlt = odd_lt_double(
                                                                    b, pa, pb, hlt_ab,
                                                                );
                                                                lt_to_goal(
                                                                    b,
                                                                    acc,
                                                                    b.app1(ops.pos_x1, a),
                                                                    b.app1(ops.pos_x0, bv),
                                                                    hlt,
                                                                )
                                                            }
                                                        }
                                                    },
                                                )
                                            })
                                        })
                                    })
                                };
                                b.apps(
                                    prec,
                                    &[my, y1, step_y(b, false), step_y(b, true), b.var("y")],
                                )
                            })
                        })
                    })
                };

                b.apps(
                    prec,
                    &[mx, c1, step_x(b, false), step_x(b, true), b.var("x")],
                )
            })
        },
    )?;

    // 22. pos_lt_to_int_lt & pos_le_to_int_le
    let pos_lt_to_int_lt = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let two = b.two();
            b.pi("x", p, |b| {
                b.pi("y", p, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.arrow(
                        b.id(two, b.app2(ops.pos_lt, x, y), b.two_one()),
                        b.app2(
                            c.int_lt,
                            b.app1(bridge.pos_to_int, x),
                            b.app1(bridge.pos_to_int, y),
                        ),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let cm = b.c0(ops.cmp3);
            let two = b.two();
            let crec = b.c_level(ops.cmp3_rec, 0);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.lam("h", b.id(two, b.app2(ops.pos_lt, x, y), b.two_one()), |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let cmp_v = b.apps(b.c0(ops.pos_cmp_acc), &[x, y, b.c0(ops.cmp_eq)]);
                        let mc = b.lam("c_", cm, |b| {
                            let c_ = b.var("c_");
                            let x1 = b.var("x");
                            let y1 = b.var("y");
                            b.arrow(
                                b.id(cm, b.shift(cmp_v, 0, 1), c_),
                                b.arrow(
                                    b.id(two, b.app1(ops.cmp3_is_lt, c_), b.two_one()),
                                    b.app2(
                                        c.int_lt,
                                        b.app1(bridge.pos_to_int, x1),
                                        b.app1(bridge.pos_to_int, y1),
                                    ),
                                ),
                            )
                        });
                        let blt = b.lam("heq", b.id(cm, cmp_v, b.c0(ops.cmp_lt)), |b| {
                            b.lam("_", b.id(two, b.two_one(), b.two_one()), |b| {
                                b.apps(
                                    b.c0(pos_cmp_lt_sound),
                                    &[b.var("x"), b.var("y"), b.c0(ops.cmp_eq), b.var("heq")],
                                )
                            })
                        });
                        let bad = |b: &Builder<'_>, ctor: u32| {
                            b.lam("_", b.id(cm, cmp_v, b.c0(ctor)), |b| {
                                b.lam("hz", b.id(two, b.two_zero(), b.two_one()), |b| {
                                    let goal = b.app2(
                                        c.int_lt,
                                        b.app1(bridge.pos_to_int, b.var("x")),
                                        b.app1(bridge.pos_to_int, b.var("y")),
                                    );
                                    let mot = b.lam("_tw", two, |b| {
                                        let tw = b.var("_tw");
                                        b.lam("_tp", b.id(two, b.two_zero(), tw), |b| {
                                            let dm = b.lam("_b", two, |b| b.type_n(0));
                                            b.case_two(
                                                dm,
                                                b.id(two, b.two_zero(), b.two_zero()),
                                                b.shift(goal, 0, 2),
                                                b.var("_tw"),
                                            )
                                        })
                                    });
                                    b.id_elim(
                                        mot,
                                        b.refl(two, b.two_zero()),
                                        b.two_one(),
                                        b.var("hz"),
                                    )
                                })
                            })
                        };
                        b.apps(
                            crec,
                            &[
                                mc,
                                blt,
                                bad(b, ops.cmp_eq),
                                bad(b, ops.cmp_gt),
                                cmp_v,
                                b.refl(cm, cmp_v),
                                b.var("h"),
                            ],
                        )
                    })
                })
            })
        },
    )?;

    let pos_le_to_int_le = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let two = b.two();
            b.pi("x", p, |b| {
                b.pi("y", p, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.arrow(
                        b.id(two, b.app2(ops.pos_le, x, y), b.two_one()),
                        b.app2(
                            c.int_le,
                            b.app1(bridge.pos_to_int, x),
                            b.app1(bridge.pos_to_int, y),
                        ),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let cm = b.c0(ops.cmp3);
            let two = b.two();
            let crec = b.c_level(ops.cmp3_rec, 0);
            b.lam("x", p, |b| {
                b.lam("y", p, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    b.lam("h", b.id(two, b.app2(ops.pos_le, x, y), b.two_one()), |b| {
                        let x = b.var("x");
                        let y = b.var("y");
                        let cmp_v = b.apps(b.c0(ops.pos_cmp_acc), &[x, y, b.c0(ops.cmp_lt)]);
                        let mc = b.lam("c_", cm, |b| {
                            let c_ = b.var("c_");
                            let x1 = b.var("x");
                            let y1 = b.var("y");
                            b.arrow(
                                b.id(cm, b.shift(cmp_v, 0, 1), c_),
                                b.arrow(
                                    b.id(two, b.app1(ops.cmp3_is_lt, c_), b.two_one()),
                                    b.app2(
                                        c.int_le,
                                        b.app1(bridge.pos_to_int, x1),
                                        b.app1(bridge.pos_to_int, y1),
                                    ),
                                ),
                            )
                        });
                        let blt = b.lam("heq", b.id(cm, cmp_v, b.c0(ops.cmp_lt)), |b| {
                            b.lam("_", b.id(two, b.two_one(), b.two_one()), |b| {
                                b.apps(
                                    b.c0(pos_cmp_lt_sound),
                                    &[b.var("x"), b.var("y"), b.c0(ops.cmp_lt), b.var("heq")],
                                )
                            })
                        });
                        let bad = |b: &Builder<'_>, ctor: u32| {
                            b.lam("_", b.id(cm, cmp_v, b.c0(ctor)), |b| {
                                b.lam("hz", b.id(two, b.two_zero(), b.two_one()), |b| {
                                    let goal = b.app2(
                                        c.int_le,
                                        b.app1(bridge.pos_to_int, b.var("x")),
                                        b.app1(bridge.pos_to_int, b.var("y")),
                                    );
                                    let mot = b.lam("_tw", two, |b| {
                                        let tw = b.var("_tw");
                                        b.lam("_tp", b.id(two, b.two_zero(), tw), |b| {
                                            let dm = b.lam("_b", two, |b| b.type_n(0));
                                            b.case_two(
                                                dm,
                                                b.id(two, b.two_zero(), b.two_zero()),
                                                b.shift(goal, 0, 2),
                                                b.var("_tw"),
                                            )
                                        })
                                    });
                                    b.id_elim(
                                        mot,
                                        b.refl(two, b.two_zero()),
                                        b.two_one(),
                                        b.var("hz"),
                                    )
                                })
                            })
                        };
                        b.apps(
                            crec,
                            &[
                                mc,
                                blt,
                                bad(b, ops.cmp_eq),
                                bad(b, ops.cmp_gt),
                                cmp_v,
                                b.refl(cm, cmp_v),
                                b.var("h"),
                            ],
                        )
                    })
                })
            })
        },
    )?;

    // 23. pos_div_rem & pos_div_rem_unique; pos_isqrt_rem & pos_isqrt_rem_unique!
    let np_to_bdr = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(nat_pair_ty), b.c0(bin_div_rem_ty)),
        |b| {
            let n = b.c0(c.nat);
            let np = b.c0(nat_pair_ty);
            let bdr = b.c0(bin_div_rem_ty);
            let nprec = b.c_level(np_rec, 0);
            b.lam("p_", np, |b| {
                let m = b.lam("_", np, |_| bdr);
                let br = b.lam("q", n, |b| {
                    b.lam("r", n, |b| {
                        b.app2(
                            bin_div_rem_mk,
                            b.app1(bridge.int_to_bin, b.app1(c.int_nonneg, b.var("q"))),
                            b.app1(bridge.int_to_bin, b.app1(c.int_nonneg, b.var("r"))),
                        )
                    })
                });
                b.apps(nprec, &[m, br, b.var("p_")])
            })
        },
    )?;

    let pos_div_rem = push_def(
        arena,
        declarations,
        |b| {
            b.arrow(
                b.c0(ops.bin_pos),
                b.arrow(b.c0(ops.bin_pos), b.c0(bin_div_rem_ty)),
            )
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            b.lam("a", p, |b| {
                b.lam("b_", p, |b| {
                    b.app1(
                        np_to_bdr,
                        b.app2(
                            nat_div_rem,
                            b.app1(pos_to_nat, b.var("a")),
                            b.app1(pos_to_nat, b.var("b_")),
                        ),
                    )
                })
            })
        },
    )?;

    let pos_isqrt_rem = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(ops.bin_pos), b.c0(bin_div_rem_ty)),
        |b| {
            let p = b.c0(ops.bin_pos);
            b.lam("a", p, |b| {
                b.app1(
                    np_to_bdr,
                    b.app1(nat_isqrt_rem, b.app1(pos_to_nat, b.var("a"))),
                )
            })
        },
    )?;

    // Helper: `bin_to_int_eq_add_nonneg`: given `bin_add (BPos x) r = BPos a` and `r = BZero | BPos rp`,
    // produce `int_add (pos_to_int x) (bin_to_int r) = pos_to_int a`!
    // Even simpler: eliminate `r : BinInt` directly inside `pos_div_rem_unique` and `pos_isqrt_rem_unique`!
    let pos_div_rem_unique = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let bi = b.c0(ops.bin_int);
            let two = b.two();
            let bdr = b.c0(bin_div_rem_ty);
            b.pi("a", p, |b| {
                b.pi("b_", p, |b| {
                    b.pi("q", p, |b| {
                        b.pi("r", bi, |b| {
                            let a = b.var("a");
                            let bv = b.var("b_");
                            let q = b.var("q");
                            let r = b.var("r");
                            let qb = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, q, bv));
                            b.arrow(
                                b.id(
                                    bi,
                                    b.app2(arith.bin_add, qb, r),
                                    b.app1(ops.bin_pos_ctor, a),
                                ),
                                b.arrow(
                                    b.id(
                                        two,
                                        b.app2(ops.bin_le, b.c0(ops.bin_zero), r),
                                        b.two_one(),
                                    ),
                                    b.arrow(
                                        b.id(
                                            two,
                                            b.app2(ops.bin_lt, r, b.app1(ops.bin_pos_ctor, bv)),
                                            b.two_one(),
                                        ),
                                        b.id(
                                            bdr,
                                            b.app2(pos_div_rem, a, bv),
                                            b.app2(bin_div_rem_mk, b.app1(ops.bin_pos_ctor, q), r),
                                        ),
                                    ),
                                ),
                            )
                        })
                    })
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let bi = b.c0(ops.bin_int);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            let two = b.two();
            let bdr = b.c0(bin_div_rem_ty);
            let brec = b.c_level(ops.bin_int_rec, 0);
            b.lam("a", p, |b| {
                b.lam("b_", p, |b| {
                    b.lam("q", p, |b| {
                        b.lam("r", bi, |b| {
                            let mr = b.lam("r_", bi, |b| {
                                let a = b.var("a");
                                let bv = b.var("b_");
                                let q = b.var("q");
                                let r = b.var("r_");
                                let qb = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, q, bv));
                                b.arrow(
                                    b.id(
                                        bi,
                                        b.app2(arith.bin_add, qb, r),
                                        b.app1(ops.bin_pos_ctor, a),
                                    ),
                                    b.arrow(
                                        b.id(
                                            two,
                                            b.app2(ops.bin_le, b.c0(ops.bin_zero), r),
                                            b.two_one(),
                                        ),
                                        b.arrow(
                                            b.id(
                                                two,
                                                b.app2(ops.bin_lt, r, b.app1(ops.bin_pos_ctor, bv)),
                                                b.two_one(),
                                            ),
                                            b.id(
                                                bdr,
                                                b.app2(pos_div_rem, a, bv),
                                                b.app2(
                                                    bin_div_rem_mk,
                                                    b.app1(ops.bin_pos_ctor, q),
                                                    r,
                                                ),
                                            ),
                                        ),
                                    ),
                                )
                            });
                            // Case r = BZero:
                            let rz = {
                                let a = b.var("a");
                                let bv = b.var("b_");
                                let q = b.var("q");
                                let qb = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, q, bv));
                                b.lam("heq", b.id(bi, qb, b.app1(ops.bin_pos_ctor, a)), |b| {
                                    b.lam("_hge", b.id(two, b.two_one(), b.two_one()), |b| {
                                        b.lam("_hlt", b.id(two, b.two_one(), b.two_one()), |b| {
                                            let a = b.var("a");
                                            let bv = b.var("b_");
                                            let q = b.var("q");
                                            let an = b.app1(pos_to_nat, a);
                                            let bn = b.app1(pos_to_nat, bv);
                                            let qn = b.app1(pos_to_nat, q);
                                            let na = b.app1(c.int_nonneg, an);
                                            let nb = b.app1(c.int_nonneg, bn);
                                            let nq = b.app1(c.int_nonneg, qn);
                                            let pa = b.app1(bridge.pos_to_int, a);
                                            let pb = b.app1(bridge.pos_to_int, bv);
                                            let pq = b.app1(bridge.pos_to_int, q);
                                            let e_mul_l = b.cong(
                                                i,
                                                i,
                                                b.lam("_w", i, |b| {
                                                    b.app2(
                                                        c.int_mul,
                                                        b.var("_w"),
                                                        b.shift(nb, 0, 1),
                                                    )
                                                }),
                                                nq,
                                                pq,
                                                b.app1(pos_to_nat_eq_int, q),
                                            );
                                            let e_mul_r = b.cong(
                                                i,
                                                i,
                                                b.lam("_w", i, |b| {
                                                    b.app2(
                                                        c.int_mul,
                                                        b.shift(pq, 0, 1),
                                                        b.var("_w"),
                                                    )
                                                }),
                                                nb,
                                                pb,
                                                b.app1(pos_to_nat_eq_int, bv),
                                            );
                                            let e_mul_bin = b.sym(
                                                i,
                                                b.app1(
                                                    bridge.pos_to_int,
                                                    b.app2(arith.pos_mul, q, bv),
                                                ),
                                                b.app2(c.int_mul, pq, pb),
                                                b.app2(pos_to_int_mul, q, bv),
                                            );
                                            let e_heq = b.cong(
                                                bi,
                                                i,
                                                b.c0(bridge.bin_to_int),
                                                b.app1(
                                                    ops.bin_pos_ctor,
                                                    b.app2(arith.pos_mul, q, bv),
                                                ),
                                                b.app1(ops.bin_pos_ctor, a),
                                                b.var("heq"),
                                            );
                                            let eq_int = b.trans_chain(
                                                i,
                                                b.app2(
                                                    c.int_add,
                                                    b.app2(c.int_mul, nq, nb),
                                                    b.c0(c.int_zero),
                                                ),
                                                &[
                                                    (
                                                        b.app2(c.int_mul, nq, nb),
                                                        b.app1(
                                                            o.int_add_zero_right,
                                                            b.app2(c.int_mul, nq, nb),
                                                        ),
                                                    ),
                                                    (b.app2(c.int_mul, pq, nb), e_mul_l),
                                                    (b.app2(c.int_mul, pq, pb), e_mul_r),
                                                    (
                                                        b.app1(
                                                            bridge.pos_to_int,
                                                            b.app2(arith.pos_mul, q, bv),
                                                        ),
                                                        e_mul_bin,
                                                    ),
                                                    (pa, e_heq),
                                                    (
                                                        na,
                                                        b.sym(
                                                            i,
                                                            na,
                                                            pa,
                                                            b.app1(pos_to_nat_eq_int, a),
                                                        ),
                                                    ),
                                                ],
                                            );
                                            let lt_b = b.apps(
                                                b.c0(o.int_lt_subst_right),
                                                &[
                                                    b.c0(c.int_zero),
                                                    pb,
                                                    nb,
                                                    b.sym(i, nb, pb, b.app1(pos_to_nat_eq_int, bv)),
                                                    b.app1(pos_to_int_pos, bv),
                                                ],
                                            );
                                            let eq_np = b.apps(
                                                b.c0(nat_div_rem_unique),
                                                &[an, bn, qn, b.c0(c.nat_zero), eq_int, lt_b],
                                            );
                                            let s1 = b.cong(
                                                np,
                                                bdr,
                                                b.c0(np_to_bdr),
                                                b.app2(nat_div_rem, an, bn),
                                                b.app2(np_mk, qn, b.c0(c.nat_zero)),
                                                eq_np,
                                            );
                                            // int_to_bin (NonNeg qn) = int_to_bin (pos_to_int q) = BPos q
                                            let eq_q_bin = b.trans(
                                                bi,
                                                b.app1(bridge.int_to_bin, nq),
                                                b.app1(bridge.int_to_bin, pq),
                                                b.app1(ops.bin_pos_ctor, q),
                                                b.cong(
                                                    i,
                                                    bi,
                                                    b.c0(bridge.int_to_bin),
                                                    nq,
                                                    pq,
                                                    b.app1(pos_to_nat_eq_int, q),
                                                ),
                                                b.app1(
                                                    bridge.int_to_bin_bin_to_int,
                                                    b.app1(ops.bin_pos_ctor, q),
                                                ),
                                            );
                                            let s2 = b.cong(
                                                bi,
                                                bdr,
                                                b.lam("_w", bi, |b| {
                                                    b.app2(
                                                        bin_div_rem_mk,
                                                        b.var("_w"),
                                                        b.c0(ops.bin_zero),
                                                    )
                                                }),
                                                b.app1(bridge.int_to_bin, nq),
                                                b.app1(ops.bin_pos_ctor, q),
                                                eq_q_bin,
                                            );
                                            b.trans(
                                                bdr,
                                                b.app2(pos_div_rem, a, bv),
                                                b.app2(
                                                    bin_div_rem_mk,
                                                    b.app1(bridge.int_to_bin, nq),
                                                    b.c0(ops.bin_zero),
                                                ),
                                                b.app2(
                                                    bin_div_rem_mk,
                                                    b.app1(ops.bin_pos_ctor, q),
                                                    b.c0(ops.bin_zero),
                                                ),
                                                s1,
                                                s2,
                                            )
                                        })
                                    })
                                })
                            };
                            // Case r = BPos rp:
                            let rp_br = b.lam("rp", p, |b| {
                                let a = b.var("a");
                                let bv = b.var("b_");
                                let q = b.var("q");
                                let rp = b.var("rp");
                                let qb_r = b.app1(
                                    ops.bin_pos_ctor,
                                    b.app2(arith.pos_add, b.app2(arith.pos_mul, q, bv), rp),
                                );
                                b.lam("heq", b.id(bi, qb_r, b.app1(ops.bin_pos_ctor, a)), |b| {
                                    b.lam("_hge", b.id(two, b.two_one(), b.two_one()), |b| {
                                        let rp = b.var("rp");
                                        let bv = b.var("b_");
                                        b.lam(
                                            "hlt",
                                            b.id(two, b.app2(ops.pos_lt, rp, bv), b.two_one()),
                                            |b| {
                                                let a = b.var("a");
                                                let bv = b.var("b_");
                                                let q = b.var("q");
                                                let rp = b.var("rp");
                                                let an = b.app1(pos_to_nat, a);
                                                let bn = b.app1(pos_to_nat, bv);
                                                let qn = b.app1(pos_to_nat, q);
                                                let rn = b.app1(pos_to_nat, rp);
                                                let na = b.app1(c.int_nonneg, an);
                                                let nb = b.app1(c.int_nonneg, bn);
                                                let nq = b.app1(c.int_nonneg, qn);
                                                let nr = b.app1(c.int_nonneg, rn);
                                                let pa = b.app1(bridge.pos_to_int, a);
                                                let pb = b.app1(bridge.pos_to_int, bv);
                                                let pq = b.app1(bridge.pos_to_int, q);
                                                let pr = b.app1(bridge.pos_to_int, rp);
                                                let qb_p = b.app2(arith.pos_mul, q, bv);
                                                let e_q = b.cong(
                                                    i,
                                                    i,
                                                    b.lam("_w", i, |b| {
                                                        b.app2(
                                                            c.int_add,
                                                            b.app2(
                                                                c.int_mul,
                                                                b.var("_w"),
                                                                b.shift(nb, 0, 1),
                                                            ),
                                                            b.shift(nr, 0, 1),
                                                        )
                                                    }),
                                                    nq,
                                                    pq,
                                                    b.app1(pos_to_nat_eq_int, q),
                                                );
                                                let e_b = b.cong(
                                                    i,
                                                    i,
                                                    b.lam("_w", i, |b| {
                                                        b.app2(
                                                            c.int_add,
                                                            b.app2(
                                                                c.int_mul,
                                                                b.shift(pq, 0, 1),
                                                                b.var("_w"),
                                                            ),
                                                            b.shift(nr, 0, 1),
                                                        )
                                                    }),
                                                    nb,
                                                    pb,
                                                    b.app1(pos_to_nat_eq_int, bv),
                                                );
                                                let e_r = b.cong(
                                                    i,
                                                    i,
                                                    b.lam("_w", i, |b| {
                                                        b.app2(
                                                            c.int_add,
                                                            b.app2(
                                                                c.int_mul,
                                                                b.shift(pq, 0, 1),
                                                                b.shift(pb, 0, 1),
                                                            ),
                                                            b.var("_w"),
                                                        )
                                                    }),
                                                    nr,
                                                    pr,
                                                    b.app1(pos_to_nat_eq_int, rp),
                                                );
                                                let e_mul = b.cong(
                                                    i,
                                                    i,
                                                    b.lam("_w", i, |b| {
                                                        b.app2(
                                                            c.int_add,
                                                            b.var("_w"),
                                                            b.shift(pr, 0, 1),
                                                        )
                                                    }),
                                                    b.app2(c.int_mul, pq, pb),
                                                    b.app1(bridge.pos_to_int, qb_p),
                                                    b.sym(
                                                        i,
                                                        b.app1(bridge.pos_to_int, qb_p),
                                                        b.app2(c.int_mul, pq, pb),
                                                        b.app2(pos_to_int_mul, q, bv),
                                                    ),
                                                );
                                                let e_add = b.sym(
                                                    i,
                                                    b.app1(
                                                        bridge.pos_to_int,
                                                        b.app2(arith.pos_add, qb_p, rp),
                                                    ),
                                                    b.app2(
                                                        c.int_add,
                                                        b.app1(bridge.pos_to_int, qb_p),
                                                        pr,
                                                    ),
                                                    b.app2(pos_to_int_add, qb_p, rp),
                                                );
                                                let e_heq = b.cong(
                                                    bi,
                                                    i,
                                                    b.c0(bridge.bin_to_int),
                                                    b.app1(
                                                        ops.bin_pos_ctor,
                                                        b.app2(arith.pos_add, qb_p, rp),
                                                    ),
                                                    b.app1(ops.bin_pos_ctor, a),
                                                    b.var("heq"),
                                                );
                                                let eq_int = b.trans_chain(
                                                    i,
                                                    b.app2(
                                                        c.int_add,
                                                        b.app2(c.int_mul, nq, nb),
                                                        nr,
                                                    ),
                                                    &[
                                                        (
                                                            b.app2(
                                                                c.int_add,
                                                                b.app2(c.int_mul, pq, nb),
                                                                nr,
                                                            ),
                                                            e_q,
                                                        ),
                                                        (
                                                            b.app2(
                                                                c.int_add,
                                                                b.app2(c.int_mul, pq, pb),
                                                                nr,
                                                            ),
                                                            e_b,
                                                        ),
                                                        (
                                                            b.app2(
                                                                c.int_add,
                                                                b.app2(c.int_mul, pq, pb),
                                                                pr,
                                                            ),
                                                            e_r,
                                                        ),
                                                        (
                                                            b.app2(
                                                                c.int_add,
                                                                b.app1(bridge.pos_to_int, qb_p),
                                                                pr,
                                                            ),
                                                            e_mul,
                                                        ),
                                                        (
                                                            b.app1(
                                                                bridge.pos_to_int,
                                                                b.app2(arith.pos_add, qb_p, rp),
                                                            ),
                                                            e_add,
                                                        ),
                                                        (pa, e_heq),
                                                        (
                                                            na,
                                                            b.sym(
                                                                i,
                                                                na,
                                                                pa,
                                                                b.app1(pos_to_nat_eq_int, a),
                                                            ),
                                                        ),
                                                    ],
                                                );
                                                let lt_pr = b.apps(
                                                    b.c0(pos_lt_to_int_lt),
                                                    &[rp, bv, b.var("hlt")],
                                                );
                                                let lt_1 = b.apps(
                                                    b.c0(o.int_lt_subst_left),
                                                    &[
                                                        pr,
                                                        nr,
                                                        pb,
                                                        b.sym(
                                                            i,
                                                            nr,
                                                            pr,
                                                            b.app1(pos_to_nat_eq_int, rp),
                                                        ),
                                                        lt_pr,
                                                    ],
                                                );
                                                let lt_nr = b.apps(
                                                    b.c0(o.int_lt_subst_right),
                                                    &[
                                                        nr,
                                                        pb,
                                                        nb,
                                                        b.sym(
                                                            i,
                                                            nb,
                                                            pb,
                                                            b.app1(pos_to_nat_eq_int, bv),
                                                        ),
                                                        lt_1,
                                                    ],
                                                );
                                                let eq_np = b.apps(
                                                    b.c0(nat_div_rem_unique),
                                                    &[an, bn, qn, rn, eq_int, lt_nr],
                                                );
                                                let s1 = b.cong(
                                                    np,
                                                    bdr,
                                                    b.c0(np_to_bdr),
                                                    b.app2(nat_div_rem, an, bn),
                                                    b.app2(np_mk, qn, rn),
                                                    eq_np,
                                                );
                                                let eq_q_bin = b.trans(
                                                    bi,
                                                    b.app1(bridge.int_to_bin, nq),
                                                    b.app1(bridge.int_to_bin, pq),
                                                    b.app1(ops.bin_pos_ctor, q),
                                                    b.cong(
                                                        i,
                                                        bi,
                                                        b.c0(bridge.int_to_bin),
                                                        nq,
                                                        pq,
                                                        b.app1(pos_to_nat_eq_int, q),
                                                    ),
                                                    b.app1(
                                                        bridge.int_to_bin_bin_to_int,
                                                        b.app1(ops.bin_pos_ctor, q),
                                                    ),
                                                );
                                                let eq_r_bin = b.trans(
                                                    bi,
                                                    b.app1(bridge.int_to_bin, nr),
                                                    b.app1(bridge.int_to_bin, pr),
                                                    b.app1(ops.bin_pos_ctor, rp),
                                                    b.cong(
                                                        i,
                                                        bi,
                                                        b.c0(bridge.int_to_bin),
                                                        nr,
                                                        pr,
                                                        b.app1(pos_to_nat_eq_int, rp),
                                                    ),
                                                    b.app1(
                                                        bridge.int_to_bin_bin_to_int,
                                                        b.app1(ops.bin_pos_ctor, rp),
                                                    ),
                                                );
                                                let s2 = b.cong(
                                                    bi,
                                                    bdr,
                                                    b.lam("_w", bi, |b| {
                                                        b.app2(
                                                            bin_div_rem_mk,
                                                            b.var("_w"),
                                                            b.app1(
                                                                bridge.int_to_bin,
                                                                b.shift(nr, 0, 1),
                                                            ),
                                                        )
                                                    }),
                                                    b.app1(bridge.int_to_bin, nq),
                                                    b.app1(ops.bin_pos_ctor, q),
                                                    eq_q_bin,
                                                );
                                                let s3 = b.cong(
                                                    bi,
                                                    bdr,
                                                    b.lam("_w", bi, |b| {
                                                        b.app2(
                                                            bin_div_rem_mk,
                                                            b.app1(ops.bin_pos_ctor, b.var("q")),
                                                            b.var("_w"),
                                                        )
                                                    }),
                                                    b.app1(bridge.int_to_bin, nr),
                                                    b.app1(ops.bin_pos_ctor, rp),
                                                    eq_r_bin,
                                                );
                                                b.trans_chain(
                                                    bdr,
                                                    b.app2(pos_div_rem, a, bv),
                                                    &[
                                                        (
                                                            b.app2(
                                                                bin_div_rem_mk,
                                                                b.app1(bridge.int_to_bin, nq),
                                                                b.app1(bridge.int_to_bin, nr),
                                                            ),
                                                            s1,
                                                        ),
                                                        (
                                                            b.app2(
                                                                bin_div_rem_mk,
                                                                b.app1(ops.bin_pos_ctor, q),
                                                                b.app1(bridge.int_to_bin, nr),
                                                            ),
                                                            s2,
                                                        ),
                                                        (
                                                            b.app2(
                                                                bin_div_rem_mk,
                                                                b.app1(ops.bin_pos_ctor, q),
                                                                b.app1(ops.bin_pos_ctor, rp),
                                                            ),
                                                            s3,
                                                        ),
                                                    ],
                                                )
                                            },
                                        )
                                    })
                                })
                            });
                            // Case r = BNeg rn: bin_le BZero (BNeg rn) = Zero = One -> impossible!
                            let rn_br = b.lam("rn", p, |b| {
                                let a = b.var("a");
                                let bv = b.var("b_");
                                let q = b.var("q");
                                let rn = b.var("rn");
                                let qb = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, q, bv));
                                b.lam(
                                    "_heq",
                                    b.id(
                                        bi,
                                        b.app2(arith.bin_add, qb, b.app1(ops.bin_neg_ctor, rn)),
                                        b.app1(ops.bin_pos_ctor, a),
                                    ),
                                    |b| {
                                        b.lam("hz", b.id(two, b.two_zero(), b.two_one()), |b| {
                                            b.lam(
                                                "_hlt",
                                                b.id(two, b.two_one(), b.two_one()),
                                                |b| {
                                                    let goal = b.id(
                                                        bdr,
                                                        b.app2(
                                                            pos_div_rem,
                                                            b.var("a"),
                                                            b.var("b_"),
                                                        ),
                                                        b.app2(
                                                            bin_div_rem_mk,
                                                            b.app1(ops.bin_pos_ctor, b.var("q")),
                                                            b.app1(ops.bin_neg_ctor, b.var("rn")),
                                                        ),
                                                    );
                                                    let mot = b.lam("_tw", two, |b| {
                                                        let tw = b.var("_tw");
                                                        b.lam(
                                                            "_tp",
                                                            b.id(two, b.two_zero(), tw),
                                                            |b| {
                                                                let dm = b.lam("_b", two, |b| {
                                                                    b.type_n(0)
                                                                });
                                                                b.case_two(
                                                                    dm,
                                                                    b.id(
                                                                        two,
                                                                        b.two_zero(),
                                                                        b.two_zero(),
                                                                    ),
                                                                    b.shift(goal, 0, 2),
                                                                    b.var("_tw"),
                                                                )
                                                            },
                                                        )
                                                    });
                                                    b.id_elim(
                                                        mot,
                                                        b.refl(two, b.two_zero()),
                                                        b.two_one(),
                                                        b.var("hz"),
                                                    )
                                                },
                                            )
                                        })
                                    },
                                )
                            });
                            b.apps(brec, &[mr, rz, rp_br, rn_br, b.var("r")])
                        })
                    })
                })
            })
        },
    )?;

    let pos_isqrt_rem_unique = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(ops.bin_pos);
            let bi = b.c0(ops.bin_int);
            let two = b.two();
            let bdr = b.c0(bin_div_rem_ty);
            b.pi("a", p, |b| {
                b.pi("s", p, |b| {
                    b.pi("r", bi, |b| {
                        let a = b.var("a");
                        let s = b.var("s");
                        let r = b.var("r");
                        let s2 = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, s, s));
                        b.arrow(
                            b.id(
                                bi,
                                b.app2(arith.bin_add, s2, r),
                                b.app1(ops.bin_pos_ctor, a),
                            ),
                            b.arrow(
                                b.id(two, b.app2(ops.bin_le, b.c0(ops.bin_zero), r), b.two_one()),
                                b.arrow(
                                    b.id(
                                        two,
                                        b.app2(
                                            ops.bin_le,
                                            r,
                                            b.app1(ops.bin_pos_ctor, b.app1(ops.pos_x0, s)),
                                        ),
                                        b.two_one(),
                                    ),
                                    b.id(
                                        bdr,
                                        b.app1(pos_isqrt_rem, a),
                                        b.app2(bin_div_rem_mk, b.app1(ops.bin_pos_ctor, s), r),
                                    ),
                                ),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let p = b.c0(ops.bin_pos);
            let bi = b.c0(ops.bin_int);
            let i = b.c0(c.int);
            let np = b.c0(nat_pair_ty);
            let two = b.two();
            let bdr = b.c0(bin_div_rem_ty);
            let brec = b.c_level(ops.bin_int_rec, 0);
            b.lam("a", p, |b| {
                b.lam("s", p, |b| {
                    b.lam("r", bi, |b| {
                        let mr = b.lam("r_", bi, |b| {
                            let a = b.var("a");
                            let s = b.var("s");
                            let r = b.var("r_");
                            let s2 = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, s, s));
                            b.arrow(
                                b.id(
                                    bi,
                                    b.app2(arith.bin_add, s2, r),
                                    b.app1(ops.bin_pos_ctor, a),
                                ),
                                b.arrow(
                                    b.id(
                                        two,
                                        b.app2(ops.bin_le, b.c0(ops.bin_zero), r),
                                        b.two_one(),
                                    ),
                                    b.arrow(
                                        b.id(
                                            two,
                                            b.app2(
                                                ops.bin_le,
                                                r,
                                                b.app1(ops.bin_pos_ctor, b.app1(ops.pos_x0, s)),
                                            ),
                                            b.two_one(),
                                        ),
                                        b.id(
                                            bdr,
                                            b.app1(pos_isqrt_rem, a),
                                            b.app2(bin_div_rem_mk, b.app1(ops.bin_pos_ctor, s), r),
                                        ),
                                    ),
                                ),
                            )
                        });
                        // Case r = BZero:
                        let rz = {
                            let a = b.var("a");
                            let s = b.var("s");
                            let s2 = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, s, s));
                            b.lam("heq", b.id(bi, s2, b.app1(ops.bin_pos_ctor, a)), |b| {
                                b.lam("_hge", b.id(two, b.two_one(), b.two_one()), |b| {
                                    b.lam("_hle", b.id(two, b.two_one(), b.two_one()), |b| {
                                        let a = b.var("a");
                                        let s = b.var("s");
                                        let an = b.app1(pos_to_nat, a);
                                        let sn = b.app1(pos_to_nat, s);
                                        let na = b.app1(c.int_nonneg, an);
                                        let ns = b.app1(c.int_nonneg, sn);
                                        let pa = b.app1(bridge.pos_to_int, a);
                                        let ps = b.app1(bridge.pos_to_int, s);
                                        let e_sq = b.cong(
                                            i,
                                            i,
                                            b.lam("_w", i, |b| {
                                                b.app2(c.int_mul, b.var("_w"), b.var("_w"))
                                            }),
                                            ns,
                                            ps,
                                            b.app1(pos_to_nat_eq_int, s),
                                        );
                                        let e_mul_bin = b.sym(
                                            i,
                                            b.app1(bridge.pos_to_int, b.app2(arith.pos_mul, s, s)),
                                            b.app2(c.int_mul, ps, ps),
                                            b.app2(pos_to_int_mul, s, s),
                                        );
                                        let e_heq = b.cong(
                                            bi,
                                            i,
                                            b.c0(bridge.bin_to_int),
                                            b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, s, s)),
                                            b.app1(ops.bin_pos_ctor, a),
                                            b.var("heq"),
                                        );
                                        let eq_int = b.trans_chain(
                                            i,
                                            b.app2(
                                                c.int_add,
                                                b.app2(c.int_mul, ns, ns),
                                                b.c0(c.int_zero),
                                            ),
                                            &[
                                                (
                                                    b.app2(c.int_mul, ns, ns),
                                                    b.app1(
                                                        o.int_add_zero_right,
                                                        b.app2(c.int_mul, ns, ns),
                                                    ),
                                                ),
                                                (b.app2(c.int_mul, ps, ps), e_sq),
                                                (
                                                    b.app1(
                                                        bridge.pos_to_int,
                                                        b.app2(arith.pos_mul, s, s),
                                                    ),
                                                    e_mul_bin,
                                                ),
                                                (pa, e_heq),
                                                (
                                                    na,
                                                    b.sym(i, na, pa, b.app1(pos_to_nat_eq_int, a)),
                                                ),
                                            ],
                                        );
                                        let le_2s = b.app1(nat_nonneg, b.app1(c.nat_double, sn));
                                        let eq_np = b.apps(
                                            b.c0(nat_isqrt_rem_unique),
                                            &[an, sn, b.c0(c.nat_zero), eq_int, le_2s],
                                        );
                                        let s1 = b.cong(
                                            np,
                                            bdr,
                                            b.c0(np_to_bdr),
                                            b.app1(nat_isqrt_rem, an),
                                            b.app2(np_mk, sn, b.c0(c.nat_zero)),
                                            eq_np,
                                        );
                                        let eq_s_bin = b.trans(
                                            bi,
                                            b.app1(bridge.int_to_bin, ns),
                                            b.app1(bridge.int_to_bin, ps),
                                            b.app1(ops.bin_pos_ctor, s),
                                            b.cong(
                                                i,
                                                bi,
                                                b.c0(bridge.int_to_bin),
                                                ns,
                                                ps,
                                                b.app1(pos_to_nat_eq_int, s),
                                            ),
                                            b.app1(
                                                bridge.int_to_bin_bin_to_int,
                                                b.app1(ops.bin_pos_ctor, s),
                                            ),
                                        );
                                        let s2 = b.cong(
                                            bi,
                                            bdr,
                                            b.lam("_w", bi, |b| {
                                                b.app2(
                                                    bin_div_rem_mk,
                                                    b.var("_w"),
                                                    b.c0(ops.bin_zero),
                                                )
                                            }),
                                            b.app1(bridge.int_to_bin, ns),
                                            b.app1(ops.bin_pos_ctor, s),
                                            eq_s_bin,
                                        );
                                        b.trans(
                                            bdr,
                                            b.app1(pos_isqrt_rem, a),
                                            b.app2(
                                                bin_div_rem_mk,
                                                b.app1(bridge.int_to_bin, ns),
                                                b.c0(ops.bin_zero),
                                            ),
                                            b.app2(
                                                bin_div_rem_mk,
                                                b.app1(ops.bin_pos_ctor, s),
                                                b.c0(ops.bin_zero),
                                            ),
                                            s1,
                                            s2,
                                        )
                                    })
                                })
                            })
                        };
                        // Case r = BPos rp:
                        let rp_br = b.lam("rp", p, |b| {
                            let a = b.var("a");
                            let s = b.var("s");
                            let rp = b.var("rp");
                            let s2_r = b.app1(
                                ops.bin_pos_ctor,
                                b.app2(arith.pos_add, b.app2(arith.pos_mul, s, s), rp),
                            );
                            b.lam("heq", b.id(bi, s2_r, b.app1(ops.bin_pos_ctor, a)), |b| {
                                b.lam("_hge", b.id(two, b.two_one(), b.two_one()), |b| {
                                    let rp = b.var("rp");
                                    let s = b.var("s");
                                    b.lam(
                                        "hle",
                                        b.id(
                                            two,
                                            b.app2(ops.pos_le, rp, b.app1(ops.pos_x0, s)),
                                            b.two_one(),
                                        ),
                                        |b| {
                                            let a = b.var("a");
                                            let s = b.var("s");
                                            let rp = b.var("rp");
                                            let an = b.app1(pos_to_nat, a);
                                            let sn = b.app1(pos_to_nat, s);
                                            let rn = b.app1(pos_to_nat, rp);
                                            let na = b.app1(c.int_nonneg, an);
                                            let ns = b.app1(c.int_nonneg, sn);
                                            let nr = b.app1(c.int_nonneg, rn);
                                            let pa = b.app1(bridge.pos_to_int, a);
                                            let ps = b.app1(bridge.pos_to_int, s);
                                            let pr = b.app1(bridge.pos_to_int, rp);
                                            let s2_p = b.app2(arith.pos_mul, s, s);
                                            let e_sq = b.cong(
                                                i,
                                                i,
                                                b.lam("_w", i, |b| {
                                                    b.app2(
                                                        c.int_add,
                                                        b.app2(c.int_mul, b.var("_w"), b.var("_w")),
                                                        b.shift(nr, 0, 1),
                                                    )
                                                }),
                                                ns,
                                                ps,
                                                b.app1(pos_to_nat_eq_int, s),
                                            );
                                            let e_r = b.cong(
                                                i,
                                                i,
                                                b.lam("_w", i, |b| {
                                                    b.app2(
                                                        c.int_add,
                                                        b.app2(
                                                            c.int_mul,
                                                            b.shift(ps, 0, 1),
                                                            b.shift(ps, 0, 1),
                                                        ),
                                                        b.var("_w"),
                                                    )
                                                }),
                                                nr,
                                                pr,
                                                b.app1(pos_to_nat_eq_int, rp),
                                            );
                                            let e_mul = b.cong(
                                                i,
                                                i,
                                                b.lam("_w", i, |b| {
                                                    b.app2(
                                                        c.int_add,
                                                        b.var("_w"),
                                                        b.shift(pr, 0, 1),
                                                    )
                                                }),
                                                b.app2(c.int_mul, ps, ps),
                                                b.app1(bridge.pos_to_int, s2_p),
                                                b.sym(
                                                    i,
                                                    b.app1(bridge.pos_to_int, s2_p),
                                                    b.app2(c.int_mul, ps, ps),
                                                    b.app2(pos_to_int_mul, s, s),
                                                ),
                                            );
                                            let e_add = b.sym(
                                                i,
                                                b.app1(
                                                    bridge.pos_to_int,
                                                    b.app2(arith.pos_add, s2_p, rp),
                                                ),
                                                b.app2(
                                                    c.int_add,
                                                    b.app1(bridge.pos_to_int, s2_p),
                                                    pr,
                                                ),
                                                b.app2(pos_to_int_add, s2_p, rp),
                                            );
                                            let e_heq = b.cong(
                                                bi,
                                                i,
                                                b.c0(bridge.bin_to_int),
                                                b.app1(
                                                    ops.bin_pos_ctor,
                                                    b.app2(arith.pos_add, s2_p, rp),
                                                ),
                                                b.app1(ops.bin_pos_ctor, a),
                                                b.var("heq"),
                                            );
                                            let eq_int = b.trans_chain(
                                                i,
                                                b.app2(c.int_add, b.app2(c.int_mul, ns, ns), nr),
                                                &[
                                                    (
                                                        b.app2(
                                                            c.int_add,
                                                            b.app2(c.int_mul, ps, ps),
                                                            nr,
                                                        ),
                                                        e_sq,
                                                    ),
                                                    (
                                                        b.app2(
                                                            c.int_add,
                                                            b.app2(c.int_mul, ps, ps),
                                                            pr,
                                                        ),
                                                        e_r,
                                                    ),
                                                    (
                                                        b.app2(
                                                            c.int_add,
                                                            b.app1(bridge.pos_to_int, s2_p),
                                                            pr,
                                                        ),
                                                        e_mul,
                                                    ),
                                                    (
                                                        b.app1(
                                                            bridge.pos_to_int,
                                                            b.app2(arith.pos_add, s2_p, rp),
                                                        ),
                                                        e_add,
                                                    ),
                                                    (pa, e_heq),
                                                    (
                                                        na,
                                                        b.sym(
                                                            i,
                                                            na,
                                                            pa,
                                                            b.app1(pos_to_nat_eq_int, a),
                                                        ),
                                                    ),
                                                ],
                                            );
                                            let le_pr = b.apps(
                                                b.c0(pos_le_to_int_le),
                                                &[rp, b.app1(ops.pos_x0, s), b.var("hle")],
                                            );
                                            let le_1 = b.apps(
                                                b.c0(o.int_le_subst_left),
                                                &[
                                                    pr,
                                                    nr,
                                                    b.app1(c.int_double, ps),
                                                    b.sym(i, nr, pr, b.app1(pos_to_nat_eq_int, rp)),
                                                    le_pr,
                                                ],
                                            );
                                            let le_nr = b.apps(
                                                b.c0(o.int_le_subst_right),
                                                &[
                                                    nr,
                                                    b.app1(c.int_double, ps),
                                                    b.app1(c.int_double, ns),
                                                    b.cong(
                                                        i,
                                                        i,
                                                        b.lam("_w", i, |b| {
                                                            b.app1(c.int_double, b.var("_w"))
                                                        }),
                                                        ps,
                                                        ns,
                                                        b.sym(
                                                            i,
                                                            ns,
                                                            ps,
                                                            b.app1(pos_to_nat_eq_int, s),
                                                        ),
                                                    ),
                                                    le_1,
                                                ],
                                            );
                                            let eq_np = b.apps(
                                                b.c0(nat_isqrt_rem_unique),
                                                &[an, sn, rn, eq_int, le_nr],
                                            );
                                            let s1 = b.cong(
                                                np,
                                                bdr,
                                                b.c0(np_to_bdr),
                                                b.app1(nat_isqrt_rem, an),
                                                b.app2(np_mk, sn, rn),
                                                eq_np,
                                            );
                                            let eq_s_bin = b.trans(
                                                bi,
                                                b.app1(bridge.int_to_bin, ns),
                                                b.app1(bridge.int_to_bin, ps),
                                                b.app1(ops.bin_pos_ctor, s),
                                                b.cong(
                                                    i,
                                                    bi,
                                                    b.c0(bridge.int_to_bin),
                                                    ns,
                                                    ps,
                                                    b.app1(pos_to_nat_eq_int, s),
                                                ),
                                                b.app1(
                                                    bridge.int_to_bin_bin_to_int,
                                                    b.app1(ops.bin_pos_ctor, s),
                                                ),
                                            );
                                            let eq_r_bin = b.trans(
                                                bi,
                                                b.app1(bridge.int_to_bin, nr),
                                                b.app1(bridge.int_to_bin, pr),
                                                b.app1(ops.bin_pos_ctor, rp),
                                                b.cong(
                                                    i,
                                                    bi,
                                                    b.c0(bridge.int_to_bin),
                                                    nr,
                                                    pr,
                                                    b.app1(pos_to_nat_eq_int, rp),
                                                ),
                                                b.app1(
                                                    bridge.int_to_bin_bin_to_int,
                                                    b.app1(ops.bin_pos_ctor, rp),
                                                ),
                                            );
                                            let s2 = b.cong(
                                                bi,
                                                bdr,
                                                b.lam("_w", bi, |b| {
                                                    b.app2(
                                                        bin_div_rem_mk,
                                                        b.var("_w"),
                                                        b.app1(
                                                            bridge.int_to_bin,
                                                            b.shift(nr, 0, 1),
                                                        ),
                                                    )
                                                }),
                                                b.app1(bridge.int_to_bin, ns),
                                                b.app1(ops.bin_pos_ctor, s),
                                                eq_s_bin,
                                            );
                                            let s3 = b.cong(
                                                bi,
                                                bdr,
                                                b.lam("_w", bi, |b| {
                                                    b.app2(
                                                        bin_div_rem_mk,
                                                        b.app1(ops.bin_pos_ctor, b.var("s")),
                                                        b.var("_w"),
                                                    )
                                                }),
                                                b.app1(bridge.int_to_bin, nr),
                                                b.app1(ops.bin_pos_ctor, rp),
                                                eq_r_bin,
                                            );
                                            b.trans_chain(
                                                bdr,
                                                b.app1(pos_isqrt_rem, a),
                                                &[
                                                    (
                                                        b.app2(
                                                            bin_div_rem_mk,
                                                            b.app1(bridge.int_to_bin, ns),
                                                            b.app1(bridge.int_to_bin, nr),
                                                        ),
                                                        s1,
                                                    ),
                                                    (
                                                        b.app2(
                                                            bin_div_rem_mk,
                                                            b.app1(ops.bin_pos_ctor, s),
                                                            b.app1(bridge.int_to_bin, nr),
                                                        ),
                                                        s2,
                                                    ),
                                                    (
                                                        b.app2(
                                                            bin_div_rem_mk,
                                                            b.app1(ops.bin_pos_ctor, s),
                                                            b.app1(ops.bin_pos_ctor, rp),
                                                        ),
                                                        s3,
                                                    ),
                                                ],
                                            )
                                        },
                                    )
                                })
                            })
                        });
                        // Case r = BNeg rn: impossible!
                        let rn_br = b.lam("rn", p, |b| {
                            let a = b.var("a");
                            let s = b.var("s");
                            let rn = b.var("rn");
                            let s2 = b.app1(ops.bin_pos_ctor, b.app2(arith.pos_mul, s, s));
                            b.lam(
                                "_heq",
                                b.id(
                                    bi,
                                    b.app2(arith.bin_add, s2, b.app1(ops.bin_neg_ctor, rn)),
                                    b.app1(ops.bin_pos_ctor, a),
                                ),
                                |b| {
                                    b.lam("hz", b.id(two, b.two_zero(), b.two_one()), |b| {
                                        b.lam("_hle", b.id(two, b.two_one(), b.two_one()), |b| {
                                            let goal = b.id(
                                                bdr,
                                                b.app1(pos_isqrt_rem, b.var("a")),
                                                b.app2(
                                                    bin_div_rem_mk,
                                                    b.app1(ops.bin_pos_ctor, b.var("s")),
                                                    b.app1(ops.bin_neg_ctor, b.var("rn")),
                                                ),
                                            );
                                            let mot = b.lam("_tw", two, |b| {
                                                let tw = b.var("_tw");
                                                b.lam("_tp", b.id(two, b.two_zero(), tw), |b| {
                                                    let dm = b.lam("_b", two, |b| b.type_n(0));
                                                    b.case_two(
                                                        dm,
                                                        b.id(two, b.two_zero(), b.two_zero()),
                                                        b.shift(goal, 0, 2),
                                                        b.var("_tw"),
                                                    )
                                                })
                                            });
                                            b.id_elim(
                                                mot,
                                                b.refl(two, b.two_zero()),
                                                b.two_one(),
                                                b.var("hz"),
                                            )
                                        })
                                    })
                                },
                            )
                        });
                        b.apps(brec, &[mr, rz, rp_br, rn_br, b.var("r")])
                    })
                })
            })
        },
    )?;

    Some(BinaryDivSqrtOps {
        bin_div_rem_ty,
        bin_div_rem_mk,
        bin_div_rem_rec,
        pos_div_rem,
        pos_div_rem_unique,
        pos_isqrt_rem,
        pos_isqrt_rem_unique,
    })
}
