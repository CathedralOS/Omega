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
    let cmp3_flip = define_term! { arena, declarations,
        let cmp3_type = (decl cmp3);
        let rec = (decl_level cmp3_rec, 0);
        (arrow (decl cmp3), (decl cmp3))
        := (lam [x: cmp3_type]
            (apply rec, (lam [_: cmp3_type] cmp3_type), (decl cmp_gt), (decl cmp_eq), (decl cmp_lt), (var x)))
    }?;

    // 5. cmp3_is_lt : Cmp3 -> Two
    let cmp3_is_lt = define_term! { arena, declarations,
        let cmp3_type = (decl cmp3);
        let rec = (decl_level cmp3_rec, 0);
        (arrow (decl cmp3), (two))
        := (lam [x: cmp3_type] (apply rec, (lam [_: cmp3_type] (two)), (two_one), (two_zero), (two_zero), (var x)))
    }?;

    // 6. cmp3_is_eq : Cmp3 -> Two
    let cmp3_is_eq = define_term! { arena, declarations,
        let cmp3_type = (decl cmp3);
        let rec = (decl_level cmp3_rec, 0);
        (arrow (decl cmp3), (two))
        := (lam [x: cmp3_type] (apply rec, (lam [_: cmp3_type] (two)), (two_zero), (two_one), (two_zero), (var x)))
    }?;

    // 7. pos_cmp_acc : BinPos -> BinPos -> Cmp3 -> Cmp3
    //    Single-pass structural comparison (LSB to MSB with tie-breaker accumulator).
    let pos_cmp_acc = define_term! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        let cmp3_type = (decl cmp3);
        let rec = (decl_level pos_rec, 0);
        (arrow (decl bin_pos), (decl bin_pos), (decl cmp3), (decl cmp3))
        := {
            let comparison_step_type = (arrow bin_pos_type, cmp3_type, cmp3_type);
            let motive = (lam [_: bin_pos_type] comparison_step_type);
            let c_one = (lam [y: bin_pos_type] {
                let lambda_term_0 = (lam [_b: bin_pos_type, _ih: (arrow cmp3_type, cmp3_type), _acc: cmp3_type] (decl cmp_lt));
                let yx1 = (lam [_b: bin_pos_type, _ih: (arrow cmp3_type, cmp3_type), _acc: cmp3_type] (decl cmp_lt));
                (apply rec, (lam [_: bin_pos_type] (arrow cmp3_type, cmp3_type)), (lam [acc: cmp3_type] (var acc)), lambda_term_0, yx1,
                    (var y))
            });
            let c_x0 = (lam [_a: bin_pos_type, ih: comparison_step_type, y: bin_pos_type] {
                let lambda_term_0 = (lam ["b'": bin_pos_type, _ihy: (arrow cmp3_type, cmp3_type), acc: cmp3_type]
                    (apply (var ih), (var "b'"), (var acc)));
                let yx1 = (lam ["b'": bin_pos_type, _ihy: (arrow cmp3_type, cmp3_type), _acc: cmp3_type]
                    (apply (var ih), (var "b'"), (decl cmp_lt)));
                (apply rec, (lam [_: bin_pos_type] (arrow cmp3_type, cmp3_type)), (lam [_acc: cmp3_type] (decl cmp_gt)), lambda_term_0, yx1,
                    (var y))
            });
            let c_x1 = (lam [_a: bin_pos_type, ih: comparison_step_type, y: bin_pos_type] {
                let lambda_term_0 = (lam ["b'": bin_pos_type, _ihy: (arrow cmp3_type, cmp3_type), _acc: cmp3_type]
                    (apply (var ih), (var "b'"), (decl cmp_gt)));
                let yx1 = (lam ["b'": bin_pos_type, _ihy: (arrow cmp3_type, cmp3_type), acc: cmp3_type]
                    (apply (var ih), (var "b'"), (var acc)));
                (apply rec, (lam [_: bin_pos_type] (arrow cmp3_type, cmp3_type)), (lam [_acc: cmp3_type] (decl cmp_gt)), lambda_term_0, yx1,
                    (var y))
            });
            (lam [x: bin_pos_type] (apply rec, motive, c_one, c_x0, c_x1, (var x)))
        }
    }?;

    // 8. pos_eq, pos_lt, pos_le : BinPos -> BinPos -> Two
    let pos_eq = define_term! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        (arrow (decl bin_pos), (decl bin_pos), (two))
        := (lam [x: bin_pos_type, y: bin_pos_type]
            (call cmp3_is_eq, (call pos_cmp_acc, (var x), (var y), (decl cmp_eq))))
    }?;
    let pos_lt = define_term! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        (arrow (decl bin_pos), (decl bin_pos), (two))
        := (lam [x: bin_pos_type, y: bin_pos_type]
            (call cmp3_is_lt, (call pos_cmp_acc, (var x), (var y), (decl cmp_eq))))
    }?;
    let pos_le = define_term! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        (arrow (decl bin_pos), (decl bin_pos), (two))
        := (lam [x: bin_pos_type, y: bin_pos_type]
            (call cmp3_is_lt, (call pos_cmp_acc, (var x), (var y), (decl cmp_lt))))
    }?;

    // 9. bin_neg : BinInt -> BinInt
    let bin_neg = define_term! { arena, declarations,
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level bin_int_rec, 0);
        (arrow (decl bin_int), (decl bin_int))
        := (lam [x: bi]
            (apply rec, (lam [_: bi] bi), (decl bin_zero), (lam [a: bin_pos_type] (call bin_neg_ctor, (var a))),
                (lam [a: bin_pos_type] (call bin_pos_ctor, (var a))), (var x)))
    }?;

    // 10. bin_eq, bin_lt, bin_le : BinInt -> BinInt -> Two
    let emit_bin_rel = |arena: &mut TermArena,
                        declarations: &mut Vec<Declaration>,
                        mode: u8| // 0=eq, 1=lt, 2=le
     -> Option<u32> {
        define_term! { arena, declarations, |builder|
            let bi = (decl bin_int);
            let bin_pos_type = (decl bin_pos);
            let two = (two);
            let rec = (decl_level bin_int_rec, 0);
            (arrow (decl bin_int), (decl bin_int), (two))
            := {
                let mx = (lam [_: bi] (arrow bi, two));
                let my = (lam [_: bi] two);
                let cz = (lam [y: bi] {
                    let bz = (expr if mode == 1 { kernel_term!(builder, (two_zero)) } else { kernel_term!(builder, (two_one)) });
                    let bp = (lam [_b: bin_pos_type]
                        (expr if mode == 0 {
                            kernel_term!(builder, (two_zero))
                        } else {
                            kernel_term!(builder, (two_one))
                        }));
                    (apply rec, my, bz, bp, (lam [_b: bin_pos_type] (two_zero)), (var y))
                });
                let cp = (lam [a: bin_pos_type, y: bi] {
                    let bp = (lam [b: bin_pos_type] {
                        let rel = (expr match mode {
                                0 => pos_eq,
                                1 => pos_lt,
                                _ => pos_le,
                            });
                        (call rel, (var a), (var b))
                    });
                    (apply rec, my, (two_zero), bp, (lam [_b: bin_pos_type] (two_zero)), (var y))
                });
                let cn = (lam [a: bin_pos_type, y: bi] {
                    let bz = (expr if mode == 0 { kernel_term!(builder, (two_zero)) } else { kernel_term!(builder, (two_one)) });
                    let bp = (lam [_b: bin_pos_type]
                        (expr if mode == 0 {
                                kernel_term!(builder, (two_zero))
                            } else {
                                kernel_term!(builder, (two_one))
                            }));
                    let bn = (lam [b: bin_pos_type]
                        (expr match mode {
                            0 => kernel_term!(builder, (call pos_eq, (var a), (var b))),
                            1 => kernel_term!(builder, (call pos_lt, (var b), (var a))),
                            _ => kernel_term!(builder, (call pos_le, (var b), (var a))),
                        }));
                    (apply rec, my, bz, bp, bn, (var y))
                });
                (lam [x: bi] (apply rec, mx, cz, cp, cn, (var x)))
            }
        }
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
