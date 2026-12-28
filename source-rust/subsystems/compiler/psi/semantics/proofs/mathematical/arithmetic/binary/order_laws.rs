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
    let cmp3_is_eq_true = define_theorem! { arena, declarations,
        let cmp3_type = (decl cmp3);
        let rec = (decl_level cmp3_rec, 0);
        [x: cmp3_type]
        => (arrow (id (two), (call cmp3_is_eq, (var x)), (two_one)), (id cmp3_type, (var x), (decl cmp_eq)))
        := {
            let motive = (lam [x_: cmp3_type]
                (arrow (id (two), (call cmp3_is_eq, (var x_)), (two_one)), (id cmp3_type, (var x_), (decl cmp_eq))));
            (apply rec, motive,
                (lam [h: (id (two), (two_zero), (two_one))]
                    (two_disc false, (id cmp3_type, (decl cmp_lt), (decl cmp_eq)), (var h))),
                (lam [_h: (id (two), (two_one), (two_one))] (refl cmp3_type, (decl cmp_eq))),
                (lam [h: (id (two), (two_zero), (two_one))]
                    (two_disc false, (id cmp3_type, (decl cmp_gt), (decl cmp_eq)), (var h))),
                (var x))
        }
    }?;

    // 2. cmp3_is_lt_true : Π(x : Cmp3). Id Two (cmp3_is_lt x) One -> Id Cmp3 x CLt
    let cmp3_is_lt_true = define_theorem! { arena, declarations,
        let cmp3_type = (decl cmp3);
        let rec = (decl_level cmp3_rec, 0);
        [x: cmp3_type]
        => (arrow (id (two), (call cmp3_is_lt, (var x)), (two_one)), (id cmp3_type, (var x), (decl cmp_lt)))
        := {
            let motive = (lam [x_: cmp3_type]
                (arrow (id (two), (call cmp3_is_lt, (var x_)), (two_one)), (id cmp3_type, (var x_), (decl cmp_lt))));
            (apply rec, motive, (lam [_h: (id (two), (two_one), (two_one))] (refl cmp3_type, (decl cmp_lt))),
                (lam [h: (id (two), (two_zero), (two_one))]
                    (two_disc false, (id cmp3_type, (decl cmp_eq), (decl cmp_lt)), (var h))),
                (lam [h: (id (two), (two_zero), (two_one))]
                    (two_disc false, (id cmp3_type, (decl cmp_gt), (decl cmp_lt)), (var h))),
                (var x))
        }
    }?;

    // 3. pos_cmp_acc_refl : Π(a : BinPos) (acc : Cmp3). Id Cmp3 (pos_cmp_acc a a acc) acc
    let pos_cmp_acc_refl = define_term! { arena, declarations,
        let cmp3_type = (decl cmp3);
        let bin_pos_type = (decl bin_pos);
        let rec = (decl_level pos_rec, 0);
        (pi [a: (decl bin_pos), acc: cmp3_type]
            (id cmp3_type, (call pos_cmp_acc, (var a), (var a), (var acc)), (var acc)))
        := (lam [a: bin_pos_type] {
            let motive = (lam [a_: bin_pos_type]
                (pi [acc: cmp3_type]
                    (id cmp3_type, (call pos_cmp_acc, (var a_), (var a_), (var acc)), (var acc))));
            let c0 = (lam [
                "a'": bin_pos_type,
                ih: (pi [acc: cmp3_type]
                    (id cmp3_type, (call pos_cmp_acc, (var "a'"), (var "a'"), (var acc)), (var acc))),
            ]
                (var ih));
            let cx1 = (lam [
                "a'": bin_pos_type,
                ih: (pi [acc: cmp3_type]
                    (id cmp3_type, (call pos_cmp_acc, (var "a'"), (var "a'"), (var acc)), (var acc))),
            ]
                (var ih));
            (apply rec, motive, (lam [acc: cmp3_type] (refl cmp3_type, (var acc))), c0, cx1, (var a))
        })
    }?;

    // 4. pos_cmp_acc_eq_spec :
    //    Π(a b : BinPos) (acc : Cmp3). Id Cmp3 (pos_cmp_acc a b acc) CEq -> Σ(_ : Id BinPos a b). Id Cmp3 acc CEq
    let pos_cmp_acc_eq_spec = define_term! { arena, declarations, |builder|
            let bin_pos_type = (decl bin_pos);
            let cmp3_type = (decl cmp3);
            let rec = (decl_level pos_rec, 0);
            (pi [a: bin_pos_type, b: bin_pos_type, acc: cmp3_type]
                (arrow (id cmp3_type, (call pos_cmp_acc, (var a), (var b), (var acc)), (decl cmp_eq)),
                    (sigma [_e: (id bin_pos_type, (var a), (var b))] (id cmp3_type, (var acc), (decl cmp_eq)))))
            := {
                let goal_of = (expr |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle, accumulator: TermHandle| kernel_term!(builder, (sigma [_e: (id bin_pos_type, left_term, bv)] (id cmp3_type, (shift accumulator, 0, 1), (decl cmp_eq)))));
                let motive_a = (lam [a_: bin_pos_type]
                    (pi [b: bin_pos_type, acc: cmp3_type] {
                        let a_ = (var a_);
                        let bv = (var b);
                        let accumulator = (var acc);
                        (arrow (id cmp3_type, (call pos_cmp_acc, a_, bv, accumulator), (decl cmp_eq)),
                            (expr goal_of(builder, a_, bv, accumulator)))
                    }));
                let c1 = (lam [b: bin_pos_type] {
                    let mb = (lam [b_: bin_pos_type]
                        (pi [acc: cmp3_type] {
                            let b_ = (var b_);
                            let accumulator = (var acc);
                            (arrow (id cmp3_type, (call pos_cmp_acc, (decl pos_one), b_, accumulator), (decl cmp_eq)),
                                (expr goal_of(builder, kernel_term!(builder, (decl pos_one)), b_, accumulator)))
                        }));
                    (expr pos_case(
                        builder,
                        ops,
                        mb,
                        kernel_term!(builder, (var b)),
                        |builder| {
                            kernel_term!(builder, (lam [acc: cmp3_type, h: (id cmp3_type, (var acc), (decl cmp_eq))] {
        let accumulator = (var acc);
        (ascribe
            (expr goal_of(builder, kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (decl pos_one)), accumulator)),
            (pair (refl bin_pos_type, (decl pos_one)), (var h)))
    }))
                        },
                        |builder, b0| {
                            kernel_term!(builder, (lam [acc: cmp3_type, h: (id cmp3_type, (decl cmp_lt), (decl cmp_eq))] {
        let b0_ = (shift b0, 0, 2);
        let goal_type = (expr goal_of(builder, kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (call pos_x0, b0_)), kernel_term!(builder, (var acc))));
        (expr cmp3_disc(builder, ops, 0, 1, goal_type, kernel_term!(builder, (var h))))
    }))
                        },
                        |builder, b1| {
                            kernel_term!(builder, (lam [acc: cmp3_type, h: (id cmp3_type, (decl cmp_lt), (decl cmp_eq))] {
        let b1_ = (shift b1, 0, 2);
        let goal_type = (expr goal_of(builder, kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (call pos_x1, b1_)), kernel_term!(builder, (var acc))));
        (expr cmp3_disc(builder, ops, 0, 1, goal_type, kernel_term!(builder, (var h))))
    }))
                        },
                    ))
                });
                let step_branch = (expr |builder: &Builder<'_>, bit: bool| kernel_term!(builder, {
        let ctor_a = (expr if bit { pos_x1 } else { pos_x0 });
        (lam ["a'": bin_pos_type] {
            let ih_ty = (pi [b: bin_pos_type, acc: cmp3_type] {
                let left_term = (var "a'");
                let bv = (var b);
                let accumulator = (var acc);
                (arrow (id cmp3_type, (call pos_cmp_acc, left_term, bv, accumulator), (decl cmp_eq)),
                    (expr goal_of(builder, left_term, bv, accumulator)))
            });
            (lam [ih: ih_ty, b: bin_pos_type] {
                let mb = (lam [b_: bin_pos_type]
                    (pi [acc: cmp3_type] {
                        let xa = (call ctor_a, (var "a'"));
                        let b_ = (var b_);
                        let accumulator = (var acc);
                        (arrow (id cmp3_type, (call pos_cmp_acc, xa, b_, accumulator), (decl cmp_eq)),
                            (expr goal_of(builder, xa, b_, accumulator)))
                    }));
                (expr pos_case(
                                    builder,
                                    ops,
                                    mb,
                                    kernel_term!(builder, (var b)),
                                    // b = POne => cmp = CGt != CEq
                                    |builder| {
                                        kernel_term!(builder, (lam [acc: cmp3_type, h: (id cmp3_type, (decl cmp_gt), (decl cmp_eq))] {
        let xa = (call ctor_a, (var "a'"));
        let goal_type = (expr goal_of(builder, xa, kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (var acc))));
        (expr cmp3_disc(builder, ops, 2, 1, goal_type, kernel_term!(builder, (var h))))
    }))
                                    },
                                    // b = PX0 b'
                                    |builder, b0| {
                                        kernel_term!(builder, (lam [acc: cmp3_type] {
        let accumulator = (var acc);
        let rec_acc = (expr if bit { kernel_term!(builder, (decl cmp_gt)) } else { accumulator });
        (lam [h: (id cmp3_type, (call pos_cmp_acc, (var "a'"), (shift b0, 0, 1), rec_acc), (decl cmp_eq))] {
            let left_term = (var "a'");
            let b0_ = (shift b0, 0, 2);
            let accumulator = (var acc);
            let rec_acc = (expr if bit { kernel_term!(builder, (decl cmp_gt)) } else { accumulator });
            let result = (apply (var ih), b0_, rec_acc, (var h));
            let xa = (call ctor_a, left_term);
            let xb = (call pos_x0, b0_);
            let goal_type = (expr goal_of(builder, xa, xb, accumulator));
            (expr if bit {
                                                    // snd res : Id Cmp3 CGt CEq -> absurd!
                                                    cmp3_disc(builder, ops, 2, 1, goal_type, kernel_term!(builder, (snd result)))
                                                } else {
                                                    let eq_ab = kernel_term!(builder, (fst result));
                                                    let branch_fn =
                                                        kernel_term!(builder, (lam [_z: bin_pos_type] (call pos_x0, (var _z))));
                                                    let eq_x = kernel_term!(builder, (cong bin_pos_type, bin_pos_type, branch_fn, left_term, b0_, eq_ab));
                                                    kernel_term!(builder, (ascribe goal_type, (pair eq_x, (snd result))))
                                                })
        })
    }))
                                    },
                                    // b = PX1 b'
                                    |builder, b1| {
                                        kernel_term!(builder, (lam [acc: cmp3_type] {
        let accumulator = (var acc);
        let rec_acc = (expr if bit { accumulator } else { kernel_term!(builder, (decl cmp_lt)) });
        (lam [h: (id cmp3_type, (call pos_cmp_acc, (var "a'"), (shift b1, 0, 1), rec_acc), (decl cmp_eq))] {
            let left_term = (var "a'");
            let b1_ = (shift b1, 0, 2);
            let accumulator = (var acc);
            let rec_acc = (expr if bit { accumulator } else { kernel_term!(builder, (decl cmp_lt)) });
            let result = (apply (var ih), b1_, rec_acc, (var h));
            let xa = (call ctor_a, left_term);
            let xb = (call pos_x1, b1_);
            let goal_type = (expr goal_of(builder, xa, xb, accumulator));
            (expr if !bit {
                                                    // snd res : Id Cmp3 CLt CEq -> absurd!
                                                    cmp3_disc(builder, ops, 0, 1, goal_type, kernel_term!(builder, (snd result)))
                                                } else {
                                                    let eq_ab = kernel_term!(builder, (fst result));
                                                    let branch_fn =
                                                        kernel_term!(builder, (lam [_z: bin_pos_type] (call pos_x1, (var _z))));
                                                    let eq_x = kernel_term!(builder, (cong bin_pos_type, bin_pos_type, branch_fn, left_term, b1_, eq_ab));
                                                    kernel_term!(builder, (ascribe goal_type, (pair eq_x, (snd result))))
                                                })
        })
    }))
                                    },
                                ))
            })
        })
    }));
                let c0 = (expr step_branch(builder, false));
                let cx1 = (expr step_branch(builder, true));
                (lam [a: bin_pos_type] (apply rec, motive_a, c1, c0, cx1, (var a)))
            }
        }?;

    // 5. pos_cmp_acc_flip :
    //    Π(a b : BinPos) (acc : Cmp3).
    //      Id Cmp3 (pos_cmp_acc b a (cmp3_flip acc)) (cmp3_flip (pos_cmp_acc a b acc))
    let pos_cmp_acc_flip = define_term! { arena, declarations, |builder|
            let bin_pos_type = (decl bin_pos);
            let cmp3_type = (decl cmp3);
            let rec = (decl_level pos_rec, 0);
            (pi [a: bin_pos_type, b: bin_pos_type, acc: cmp3_type]
                (id cmp3_type, (call pos_cmp_acc, (var b), (var a), (call cmp3_flip, (var acc))),
                    (call cmp3_flip, (call pos_cmp_acc, (var a), (var b), (var acc)))))
            := {
                let motive_a = (lam [a_: bin_pos_type]
                    (pi [b: bin_pos_type, acc: cmp3_type]
                        (id cmp3_type, (call pos_cmp_acc, (var b), (var a_), (call cmp3_flip, (var acc))),
                            (call cmp3_flip, (call pos_cmp_acc, (var a_), (var b), (var acc))))));
                let c1 = (lam [b: bin_pos_type] {
                    let mb = (lam [b_: bin_pos_type]
                        (pi [acc: cmp3_type]
                            (id cmp3_type, (call pos_cmp_acc, (var b_), (decl pos_one), (call cmp3_flip, (var acc))),
                                (call cmp3_flip, (call pos_cmp_acc, (decl pos_one), (var b_), (var acc))))));
                    (expr pos_case(
                        builder,
                        ops,
                        mb,
                        kernel_term!(builder, (var b)),
                        |builder| kernel_term!(builder, (lam [acc: cmp3_type] (refl cmp3_type, (call cmp3_flip, (var acc))))),
                        |builder, _| kernel_term!(builder, (lam [acc: cmp3_type] (refl cmp3_type, (decl cmp_gt)))),
                        |builder, _| kernel_term!(builder, (lam [acc: cmp3_type] (refl cmp3_type, (decl cmp_gt)))),
                    ))
                });
                let step_branch = (expr |builder: &Builder<'_>, bit: bool| kernel_term!(builder, {
        let ctor_a = (expr if bit { pos_x1 } else { pos_x0 });
        (lam ["a'": bin_pos_type] {
            let ih_ty = (pi [b: bin_pos_type, acc: cmp3_type]
                (id cmp3_type, (call pos_cmp_acc, (var b), (var "a'"), (call cmp3_flip, (var acc))),
                    (call cmp3_flip, (call pos_cmp_acc, (var "a'"), (var b), (var acc)))));
            (lam [ih: ih_ty, b: bin_pos_type] {
                let mb = (lam [b_: bin_pos_type]
                    (pi [acc: cmp3_type] {
                        let xa = (call ctor_a, (var "a'"));
                        (id cmp3_type, (call pos_cmp_acc, (var b_), xa, (call cmp3_flip, (var acc))),
                            (call cmp3_flip, (call pos_cmp_acc, xa, (var b_), (var acc))))
                    }));
                (expr pos_case(
                                    builder,
                                    ops,
                                    mb,
                                    kernel_term!(builder, (var b)),
                                    |builder| kernel_term!(builder, (lam [acc: cmp3_type] (refl cmp3_type, (decl cmp_lt)))),
                                    |builder, b0| {
                                        kernel_term!(builder, (lam [acc: cmp3_type] {
        let rec_acc = (expr if bit { kernel_term!(builder, (decl cmp_gt)) } else { kernel_term!(builder, (var acc)) });
        (apply (var ih), (shift b0, 0, 1), rec_acc)
    }))
                                    },
                                    |builder, b1| {
                                        kernel_term!(builder, (lam [acc: cmp3_type] {
        let rec_acc = (expr if bit { kernel_term!(builder, (var acc)) } else { kernel_term!(builder, (decl cmp_lt)) });
        (apply (var ih), (shift b1, 0, 1), rec_acc)
    }))
                                    },
                                ))
            })
        })
    }));
                let c0 = (expr step_branch(builder, false));
                let cx1 = (expr step_branch(builder, true));
                (lam [a: bin_pos_type] (apply rec, motive_a, c1, c0, cx1, (var a)))
            }
        }?;

    // 6. pos_cmp_acc_acc_mono :
    //    Π(a b : BinPos) (acc1 acc2 : Cmp3).
    //      Id Cmp3 (pos_cmp_acc a b acc1) CLt ->
    //      (Id Cmp3 acc1 CLt -> Id Cmp3 acc2 CLt) ->
    //      Id Cmp3 (pos_cmp_acc a b acc2) CLt
    //    Since `pos_cmp_acc a b acc` only returns `acc` when `a == b`, and otherwise ignores `acc`,
    //    this single lemma gives lt->le (`CEq -> CLt`), lt->gt_acc (`CEq -> CGt`), and gt_acc->lt (`CGt -> CEq`)!
    let pos_cmp_acc_mono = define_term! { arena, declarations, |builder|
            let bin_pos_type = (decl bin_pos);
            let cmp3_type = (decl cmp3);
            let rec = (decl_level pos_rec, 0);
            (pi [a: bin_pos_type, b: bin_pos_type, acc1: cmp3_type, acc2: cmp3_type]
                (arrow (id cmp3_type, (call pos_cmp_acc, (var a), (var b), (var acc1)), (decl cmp_lt)),
                    (arrow (id cmp3_type, (var acc1), (decl cmp_lt)), (id cmp3_type, (var acc2), (decl cmp_lt))),
                    (id cmp3_type, (call pos_cmp_acc, (var a), (var b), (var acc2)), (decl cmp_lt))))
            := {
                let body_ty = (expr |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle| kernel_term!(builder, (pi [acc1: cmp3_type, acc2: cmp3_type] {
        let left_term = (shift left_term, 0, 2);
        let bv = (shift bv, 0, 2);
        (arrow (id cmp3_type, (call pos_cmp_acc, left_term, bv, (var acc1)), (decl cmp_lt)),
            (arrow (id cmp3_type, (var acc1), (decl cmp_lt)), (id cmp3_type, (var acc2), (decl cmp_lt))),
            (id cmp3_type, (call pos_cmp_acc, left_term, bv, (var acc2)), (decl cmp_lt)))
    })));
                let motive_a = (lam [a_: bin_pos_type]
                    (pi [b: bin_pos_type]
                        (expr body_ty(builder, kernel_term!(builder, (var a_)), kernel_term!(builder, (var b))))));
                let c1 = (lam [b: bin_pos_type] {
                    let mb = (lam [b_: bin_pos_type]
                        (expr body_ty(builder, kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (var b_)))));
                    (expr pos_case(
                        builder,
                        ops,
                        mb,
                        kernel_term!(builder, (var b)),
                        |builder| {
                            kernel_term!(builder, (lam [
        acc1: cmp3_type,
        acc2: cmp3_type,
        h: (id cmp3_type, (var acc1), (decl cmp_lt)),
        imp: (arrow (id cmp3_type, (var acc1), (decl cmp_lt)), (id cmp3_type, (var acc2), (decl cmp_lt))),
    ]
        (apply (var imp), (var h))))
                        },
                        |builder, _| {
                            kernel_term!(builder, (lam [
        acc1: cmp3_type,
        acc2: cmp3_type,
        h: (id cmp3_type, (decl cmp_lt), (decl cmp_lt)),
        _imp: (arrow (id cmp3_type, (var acc1), (decl cmp_lt)), (id cmp3_type, (var acc2), (decl cmp_lt))),
    ]
        (refl cmp3_type, (decl cmp_lt))))
                        },
                        |builder, _| {
                            kernel_term!(builder, (lam [
        acc1: cmp3_type,
        acc2: cmp3_type,
        h: (id cmp3_type, (decl cmp_lt), (decl cmp_lt)),
        _imp: (arrow (id cmp3_type, (var acc1), (decl cmp_lt)), (id cmp3_type, (var acc2), (decl cmp_lt))),
    ]
        (refl cmp3_type, (decl cmp_lt))))
                        },
                    ))
                });
                let step_branch = (expr |builder: &Builder<'_>, bit: bool| kernel_term!(builder, {
        let ctor_a = (expr if bit { pos_x1 } else { pos_x0 });
        (lam ["a'": bin_pos_type] {
            let ih_ty = (pi [b: bin_pos_type]
                (expr body_ty(builder, kernel_term!(builder, (var "a'")), kernel_term!(builder, (var b)))));
            (lam [ih: ih_ty, b: bin_pos_type] {
                let mb = (lam [b_: bin_pos_type]
                    (expr body_ty(builder, kernel_term!(builder, (call ctor_a, (var "a'"))), kernel_term!(builder, (var b_)))));
                (expr pos_case(
                                    builder,
                                    ops,
                                    mb,
                                    kernel_term!(builder, (var b)),
                                    // b = POne => h : Id Cmp3 CGt CLt
                                    |builder| {
                                        kernel_term!(builder, (lam [
        acc1: cmp3_type,
        acc2: cmp3_type,
        h: (id cmp3_type, (decl cmp_gt), (decl cmp_lt)),
        _imp: (arrow (id cmp3_type, (var acc1), (decl cmp_lt)), (id cmp3_type, (var acc2), (decl cmp_lt))),
    ]
        (var h)))
                                    },
                                    // b = PX0 b'
                                    |builder, b0| {
                                        kernel_term!(builder, (lam [acc1: cmp3_type, acc2: cmp3_type] {
        let b0_ = (shift b0, 0, 2);
        (expr if !bit {
                                                    kernel_term!(builder, (apply (var ih), b0_, (var acc1), (var acc2)))
                                                } else {
                                                    let left_term = kernel_term!(builder, (var "a'"));
                                                    let h_ty = kernel_term!(builder, (id cmp3_type, (call pos_cmp_acc, left_term, b0_, (decl cmp_gt)), (decl cmp_lt)));
                                                    kernel_term!(builder, (lam [
        h: h_ty,
        _imp: (arrow (id cmp3_type, (var acc1), (decl cmp_lt)), (id cmp3_type, (var acc2), (decl cmp_lt))),
    ]
        (var h)))
                                                })
    }))
                                    },
                                    // b = PX1 b'
                                    |builder, b1| {
                                        kernel_term!(builder, (lam [acc1: cmp3_type, acc2: cmp3_type] {
        let b1_ = (shift b1, 0, 2);
        (expr if bit {
                                                    kernel_term!(builder, (apply (var ih), b1_, (var acc1), (var acc2)))
                                                } else {
                                                    let left_term = kernel_term!(builder, (var "a'"));
                                                    let h_ty = kernel_term!(builder, (id cmp3_type, (call pos_cmp_acc, left_term, b1_, (decl cmp_lt)), (decl cmp_lt)));
                                                    kernel_term!(builder, (lam [
        h: h_ty,
        _imp: (arrow (id cmp3_type, (var acc1), (decl cmp_lt)), (id cmp3_type, (var acc2), (decl cmp_lt))),
    ]
        (var h)))
                                                })
    }))
                                    },
                                ))
            })
        })
    }));
                let c0 = (expr step_branch(builder, false));
                let cx1 = (expr step_branch(builder, true));
                (lam [a: bin_pos_type] (apply rec, motive_a, c1, c0, cx1, (var a)))
            }
        }?;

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
    let pos_cmp_acc_trans = define_term! { arena, declarations, |builder|
            let bin_pos_type = (decl bin_pos);
            let cmp3_type = (decl cmp3);
            let rec = (decl_level pos_rec, 0);
            (pi [
                a: bin_pos_type,
                b: bin_pos_type,
                c: bin_pos_type,
                acc1: cmp3_type,
                acc2: cmp3_type,
                acc3: cmp3_type,
            ] {
                let comb = (arrow (id cmp3_type, (var acc1), (decl cmp_lt)), (id cmp3_type, (var acc2), (decl cmp_lt)),
                    (id cmp3_type, (var acc3), (decl cmp_lt)));
                (arrow (id cmp3_type, (call pos_cmp_acc, (var a), (var b), (var acc1)), (decl cmp_lt)),
                    (id cmp3_type, (call pos_cmp_acc, (var b), (var c), (var acc2)), (decl cmp_lt)), comb,
                    (id cmp3_type, (call pos_cmp_acc, (var a), (var c), (var acc3)), (decl cmp_lt)))
            })
            := {
                let tail_ty = (expr |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle, cv: TermHandle| kernel_term!(builder, (pi [acc1: cmp3_type, acc2: cmp3_type, acc3: cmp3_type] {
        let left_term = (shift left_term, 0, 3);
        let bv = (shift bv, 0, 3);
        let cv = (shift cv, 0, 3);
        let comb = (arrow (id cmp3_type, (var acc1), (decl cmp_lt)), (id cmp3_type, (var acc2), (decl cmp_lt)),
            (id cmp3_type, (var acc3), (decl cmp_lt)));
        (arrow (id cmp3_type, (call pos_cmp_acc, left_term, bv, (var acc1)), (decl cmp_lt)),
            (id cmp3_type, (call pos_cmp_acc, bv, cv, (var acc2)), (decl cmp_lt)), comb,
            (id cmp3_type, (call pos_cmp_acc, left_term, cv, (var acc3)), (decl cmp_lt)))
    })));
                let abs_lam = (expr |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle, cv: TermHandle, which: u8| kernel_term!(builder, (lam [acc1: cmp3_type, acc2: cmp3_type, acc3: cmp3_type] {
        let left_term = (shift left_term, 0, 3);
        let bv = (shift bv, 0, 3);
        let cv = (shift cv, 0, 3);
        let h2_ty = (id cmp3_type, (call pos_cmp_acc, bv, cv, (var acc2)), (decl cmp_lt));
        let comb_ty = (arrow (id cmp3_type, (var acc1), (decl cmp_lt)), (id cmp3_type, (var acc2), (decl cmp_lt)),
            (id cmp3_type, (var acc3), (decl cmp_lt)));
        (lam [
            h1: (id cmp3_type, (call pos_cmp_acc, left_term, bv, (var acc1)), (decl cmp_lt)),
            h2: (shift h2_ty, 0, 1),
            comb: (shift comb_ty, 0, 2),
        ] {
            let goal_type = (id cmp3_type, (call pos_cmp_acc, (shift left_term, 0, 3), (shift cv, 0, 3), (var acc3)), (decl cmp_lt));
            (expr match which {
                                                    0 => kernel_term!(builder, (refl cmp3_type, (decl cmp_lt))),
                                                    1 => cmp3_disc(builder, ops, 2, 0, goal_type, kernel_term!(builder, (var h1))),
                                                    _ => cmp3_disc(builder, ops, 2, 0, goal_type, kernel_term!(builder, (var h2))),
                                                })
        })
    })));
                let motive_a = (lam [a_: bin_pos_type]
                    (pi [b: bin_pos_type, c: bin_pos_type]
                        (expr tail_ty(builder, kernel_term!(builder, (var a_)), kernel_term!(builder, (var b)), kernel_term!(builder, (var c))))));
                let c1 = (lam [b: bin_pos_type] {
                    let mb = (lam [b_: bin_pos_type]
                        (pi [c: bin_pos_type]
                            (expr tail_ty(builder, kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (var b_)), kernel_term!(builder, (var c))))));
                    (expr pos_case(
                        builder,
                        ops,
                        mb,
                        kernel_term!(builder, (var b)),
                        // a = POne, b = POne
                        |builder| {
                            kernel_term!(builder, (lam [c: bin_pos_type] {
        let mc = (lam [c_: bin_pos_type]
            (expr tail_ty(builder, kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (var c_)))));
        (expr pos_case(
                                    builder,
                                    ops,
                                    mc,
                                    kernel_term!(builder, (var c)),
                                    // c = POne: acc1 = CLt, acc2 = CLt -> comb h1 h2
                                    |builder| {
                                        kernel_term!(builder, (lam [acc1: cmp3_type, acc2: cmp3_type, acc3: cmp3_type] {
        let comb_ty = (arrow (id cmp3_type, (var acc1), (decl cmp_lt)), (id cmp3_type, (var acc2), (decl cmp_lt)),
            (id cmp3_type, (var acc3), (decl cmp_lt)));
        (lam [
            h1: (id cmp3_type, (var acc1), (decl cmp_lt)),
            h2: (id cmp3_type, (var acc2), (decl cmp_lt)),
            comb: (shift comb_ty, 0, 2),
        ]
            (apply (var comb), (var h1), (var h2)))
    }))
                                    },
                                    // c = PX0 c' => CLt = CLt
                                    |builder, c0| {
                                        abs_lam(builder, kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (call pos_x0, c0)), 0)
                                    },
                                    // c = PX1 c' => CLt = CLt
                                    |builder, c1| {
                                        abs_lam(builder, kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (call pos_x1, c1)), 0)
                                    },
                                ))
    }))
                        },
                        // a = POne, b = PX0 b'
                        |builder, b0| {
                            kernel_term!(builder, (lam [c: bin_pos_type] {
        let xb = (call pos_x0, (shift b0, 0, 1));
        let mc = (lam [c_: bin_pos_type]
            (expr tail_ty(builder, kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (shift xb, 0, 1)), kernel_term!(builder, (var c_)))));
        (expr pos_case(
                                    builder,
                                    ops,
                                    mc,
                                    kernel_term!(builder, (var c)),
                                    |builder| abs_lam(builder, kernel_term!(builder, (decl pos_one)), xb, kernel_term!(builder, (decl pos_one)), 2),
                                    |builder, c0| {
                                        abs_lam(
                                            builder,
                                            kernel_term!(builder, (decl pos_one)),
                                            kernel_term!(builder, (shift xb, 0, 2)),
                                            kernel_term!(builder, (call pos_x0, c0)),
                                            0,
                                        )
                                    },
                                    |builder, c1| {
                                        abs_lam(
                                            builder,
                                            kernel_term!(builder, (decl pos_one)),
                                            kernel_term!(builder, (shift xb, 0, 2)),
                                            kernel_term!(builder, (call pos_x1, c1)),
                                            0,
                                        )
                                    },
                                ))
    }))
                        },
                        // a = POne, b = PX1 b'
                        |builder, b1| {
                            kernel_term!(builder, (lam [c: bin_pos_type] {
        let xb = (call pos_x1, (shift b1, 0, 1));
        let mc = (lam [c_: bin_pos_type]
            (expr tail_ty(builder, kernel_term!(builder, (decl pos_one)), kernel_term!(builder, (shift xb, 0, 1)), kernel_term!(builder, (var c_)))));
        (expr pos_case(
                                    builder,
                                    ops,
                                    mc,
                                    kernel_term!(builder, (var c)),
                                    |builder| abs_lam(builder, kernel_term!(builder, (decl pos_one)), xb, kernel_term!(builder, (decl pos_one)), 2),
                                    |builder, c0| {
                                        abs_lam(
                                            builder,
                                            kernel_term!(builder, (decl pos_one)),
                                            kernel_term!(builder, (shift xb, 0, 2)),
                                            kernel_term!(builder, (call pos_x0, c0)),
                                            0,
                                        )
                                    },
                                    |builder, c1| {
                                        abs_lam(
                                            builder,
                                            kernel_term!(builder, (decl pos_one)),
                                            kernel_term!(builder, (shift xb, 0, 2)),
                                            kernel_term!(builder, (call pos_x1, c1)),
                                            0,
                                        )
                                    },
                                ))
    }))
                        },
                    ))
                });
                let step_a = (expr |builder: &Builder<'_>, bit_a: bool| kernel_term!(builder, {
        let ctor_a = (expr if bit_a { pos_x1 } else { pos_x0 });
        (lam ["a'": bin_pos_type] {
            let ih_ty = (pi [b: bin_pos_type, c: bin_pos_type]
                (expr tail_ty(builder, kernel_term!(builder, (var "a'")), kernel_term!(builder, (var b)), kernel_term!(builder, (var c)))));
            (lam [ih: ih_ty, b: bin_pos_type] {
                let mb = (lam [b_: bin_pos_type]
                    (pi [c: bin_pos_type]
                        (expr tail_ty(builder, kernel_term!(builder, (call ctor_a, (var "a'"))), kernel_term!(builder, (var b_)), kernel_term!(builder, (var c))))));
                (expr pos_case(
                                    builder,
                                    ops,
                                    mb,
                                    kernel_term!(builder, (var b)),
                                    // b = POne => h1 : CGt = CLt
                                    |builder| {
                                        kernel_term!(builder, (lam [c: bin_pos_type]
        (expr abs_lam(
                                                builder,
                                                kernel_term!(builder, (call ctor_a, (var "a'"))),
                                                kernel_term!(builder, (decl pos_one)),
                                                kernel_term!(builder, (var c)),
                                                1,
                                            ))))
                                    },
                                    // b = PX0 b' (bit_b = false)
                                    |builder, b0| {
                                        let bit_b = false;
                                        let ctor_b = pos_x0;
                                        kernel_term!(builder, (lam [c: bin_pos_type] {
        let b0_ = (shift b0, 0, 1);
        let mc = (lam [c_: bin_pos_type]
            (expr tail_ty(
                                                    builder,
                                                    kernel_term!(builder, (call ctor_a, (var "a'"))),
                                                    kernel_term!(builder, (call ctor_b, (shift b0_, 0, 1))),
                                                    kernel_term!(builder, (var c_)),
                                                )));
        let make_step_c = (expr |builder: &Builder<'_>, bit_c: bool, csub: TermHandle| kernel_term!(builder, {
        let ctor_c = (expr if bit_c { pos_x1 } else { pos_x0 });
        let b0_c = (shift b0_, 0, 2);
        (lam [acc1: cmp3_type, acc2: cmp3_type, acc3: cmp3_type] {
            let bsub = (shift b0_c, 0, 3);
            let csub = (shift csub, 0, 3);
            let first_accumulator = (var acc1);
            let second_accumulator = (var acc2);
            let third_accumulator = (var acc3);
            let r1 = (expr match (bit_a, bit_b) {
                                                                (false, true) => kernel_term!(builder, (decl cmp_lt)),
                                                                (true, false) => kernel_term!(builder, (decl cmp_gt)),
                                                                _ => first_accumulator,
                                                            });
            let r2 = (expr match (bit_b, bit_c) {
                                                                (false, true) => kernel_term!(builder, (decl cmp_lt)),
                                                                (true, false) => kernel_term!(builder, (decl cmp_gt)),
                                                                _ => second_accumulator,
                                                            });
            let r3 = (expr match (bit_a, bit_c) {
                                                                (false, true) => kernel_term!(builder, (decl cmp_lt)),
                                                                (true, false) => kernel_term!(builder, (decl cmp_gt)),
                                                                _ => third_accumulator,
                                                            });
            let h2_ty = (id cmp3_type, (call pos_cmp_acc, bsub, csub, r2), (decl cmp_lt));
            let comb_ty = (arrow (id cmp3_type, first_accumulator, (decl cmp_lt)), (id cmp3_type, second_accumulator, (decl cmp_lt)), (id cmp3_type, third_accumulator, (decl cmp_lt)));
            (lam [
                h1: (id cmp3_type, (call pos_cmp_acc, (var "a'"), bsub, r1), (decl cmp_lt)),
                h2: (shift h2_ty, 0, 1),
                comb: (shift comb_ty, 0, 2),
            ] {
                let r1 = (shift r1, 0, 3);
                let r2 = (shift r2, 0, 3);
                let r3 = (shift r3, 0, 3);
                let _ = ctor_c;
                let inner_comb = (expr match (bit_a, bit_b, bit_c) {
                                                                                (false, false, false) | (true, true, true) => {
                                                                                    kernel_term!(builder, (var comb))
                                                                                }
                                                                                (false, false, true) | (false, true, true) => {
                                                                                    // r3 = CLt!
                                                                                    kernel_term!(builder, (lam [_p1: (id cmp3_type, r1, (decl cmp_lt)), _p2: (id cmp3_type, (shift r2, 0, 1), (decl cmp_lt))]
        (refl cmp3_type, (decl cmp_lt))))
                                                                                }
                                                                                (true, false, false) | (true, false, true) => {
                                                                                    // r1 = CGt -> absurd!
                                                                                    kernel_term!(builder, (lam [p1: (id cmp3_type, (decl cmp_gt), (decl cmp_lt)), _p2: (id cmp3_type, (shift r2, 0, 1), (decl cmp_lt))]
        (expr cmp3_disc(builder, ops, 2, 0, kernel_term!(builder, (id cmp3_type, (shift r3, 0, 2), (decl cmp_lt))), kernel_term!(builder, (var p1))))))
                                                                                }
                                                                                (false, true, false) | (true, true, false) => {
                                                                                    // r2 = CGt -> absurd!
                                                                                    kernel_term!(builder, (lam [_p1: (id cmp3_type, r1, (decl cmp_lt)), p2: (id cmp3_type, (decl cmp_gt), (decl cmp_lt))]
        (expr cmp3_disc(builder, ops, 2, 0, kernel_term!(builder, (id cmp3_type, (shift r3, 0, 2), (decl cmp_lt))), kernel_term!(builder, (var p2))))))
                                                                                }
                                                                            });
                (apply (var ih), (shift bsub, 0, 3), (shift csub, 0, 3), r1, r2, r3, (var h1), (var h2), inner_comb)
            })
        })
    }));
        (expr pos_case(
                                                builder,
                                                ops,
                                                mc,
                                                kernel_term!(builder, (var c)),
                                                |builder| {
                                                    abs_lam(
                                                        builder,
                                                        kernel_term!(builder, (call ctor_a, (var "a'"))),
                                                        kernel_term!(builder, (call ctor_b, b0_)),
                                                        kernel_term!(builder, (decl pos_one)),
                                                        2,
                                                    )
                                                },
                                                |builder, c0| make_step_c(builder, false, c0),
                                                |builder, c1| make_step_c(builder, true, c1),
                                            ))
    }))
                                    },
                                    // b = PX1 b' (bit_b = true)
                                    |builder, b1| {
                                        let bit_b = true;
                                        let ctor_b = pos_x1;
                                        kernel_term!(builder, (lam [c: bin_pos_type] {
        let b1_ = (shift b1, 0, 1);
        let mc = (lam [c_: bin_pos_type]
            (expr tail_ty(
                                                    builder,
                                                    kernel_term!(builder, (call ctor_a, (var "a'"))),
                                                    kernel_term!(builder, (call ctor_b, (shift b1_, 0, 1))),
                                                    kernel_term!(builder, (var c_)),
                                                )));
        let make_step_c = (expr |builder: &Builder<'_>, bit_c: bool, csub: TermHandle| kernel_term!(builder, {
        let b1_c = (shift b1_, 0, 2);
        (lam [acc1: cmp3_type, acc2: cmp3_type, acc3: cmp3_type] {
            let bsub = (shift b1_c, 0, 3);
            let csub = (shift csub, 0, 3);
            let first_accumulator = (var acc1);
            let second_accumulator = (var acc2);
            let third_accumulator = (var acc3);
            let r1 = (expr match (bit_a, bit_b) {
                                                                (false, true) => kernel_term!(builder, (decl cmp_lt)),
                                                                (true, false) => kernel_term!(builder, (decl cmp_gt)),
                                                                _ => first_accumulator,
                                                            });
            let r2 = (expr match (bit_b, bit_c) {
                                                                (false, true) => kernel_term!(builder, (decl cmp_lt)),
                                                                (true, false) => kernel_term!(builder, (decl cmp_gt)),
                                                                _ => second_accumulator,
                                                            });
            let r3 = (expr match (bit_a, bit_c) {
                                                                (false, true) => kernel_term!(builder, (decl cmp_lt)),
                                                                (true, false) => kernel_term!(builder, (decl cmp_gt)),
                                                                _ => third_accumulator,
                                                            });
            let h2_ty = (id cmp3_type, (call pos_cmp_acc, bsub, csub, r2), (decl cmp_lt));
            let comb_ty = (arrow (id cmp3_type, first_accumulator, (decl cmp_lt)), (id cmp3_type, second_accumulator, (decl cmp_lt)), (id cmp3_type, third_accumulator, (decl cmp_lt)));
            (lam [
                h1: (id cmp3_type, (call pos_cmp_acc, (var "a'"), bsub, r1), (decl cmp_lt)),
                h2: (shift h2_ty, 0, 1),
                comb: (shift comb_ty, 0, 2),
            ] {
                let r1 = (shift r1, 0, 3);
                let r2 = (shift r2, 0, 3);
                let r3 = (shift r3, 0, 3);
                let inner_comb = (expr match (bit_a, bit_b, bit_c) {
                                                                                (false, false, false) | (true, true, true) => {
                                                                                    kernel_term!(builder, (var comb))
                                                                                }
                                                                                (false, false, true) | (false, true, true) => {
                                                                                    kernel_term!(builder, (lam [_p1: (id cmp3_type, r1, (decl cmp_lt)), _p2: (id cmp3_type, (shift r2, 0, 1), (decl cmp_lt))]
        (refl cmp3_type, (decl cmp_lt))))
                                                                                }
                                                                                (true, false, false) | (true, false, true) => {
                                                                                    kernel_term!(builder, (lam [p1: (id cmp3_type, (decl cmp_gt), (decl cmp_lt)), _p2: (id cmp3_type, (shift r2, 0, 1), (decl cmp_lt))]
        (expr cmp3_disc(builder, ops, 2, 0, kernel_term!(builder, (id cmp3_type, (shift r3, 0, 2), (decl cmp_lt))), kernel_term!(builder, (var p1))))))
                                                                                }
                                                                                (false, true, false) | (true, true, false) => {
                                                                                    kernel_term!(builder, (lam [_p1: (id cmp3_type, r1, (decl cmp_lt)), p2: (id cmp3_type, (decl cmp_gt), (decl cmp_lt))]
        (expr cmp3_disc(builder, ops, 2, 0, kernel_term!(builder, (id cmp3_type, (shift r3, 0, 2), (decl cmp_lt))), kernel_term!(builder, (var p2))))))
                                                                                }
                                                                            });
                (apply (var ih), (shift bsub, 0, 3), (shift csub, 0, 3), r1, r2, r3, (var h1), (var h2), inner_comb)
            })
        })
    }));
        (expr pos_case(
                                                builder,
                                                ops,
                                                mc,
                                                kernel_term!(builder, (var c)),
                                                |builder| {
                                                    abs_lam(
                                                        builder,
                                                        kernel_term!(builder, (call ctor_a, (var "a'"))),
                                                        kernel_term!(builder, (call ctor_b, b1_)),
                                                        kernel_term!(builder, (decl pos_one)),
                                                        2,
                                                    )
                                                },
                                                |builder, c0| make_step_c(builder, false, c0),
                                                |builder, c1| make_step_c(builder, true, c1),
                                            ))
    }))
                                    },
                                ))
            })
        })
    }));
                let c0 = (expr step_a(builder, false));
                let cx1 = (expr step_a(builder, true));
                (lam [a: bin_pos_type] (apply rec, motive_a, c1, c0, cx1, (var a)))
            }
        }?;

    // Helper: `pos_eq_sym : Π a b. Id Two (pos_eq a b) (pos_eq b a)`
    let pos_eq_sym = define_term! { arena, declarations, |builder|
        let bin_pos_type = (decl bin_pos);
        let cmp3_type = (decl cmp3);
        let two = (two);
        let rec = (decl_level cmp3_rec, 0);
        (pi [a: bin_pos_type, b: bin_pos_type]
            (id (two), (call pos_eq, (var a), (var b)), (call pos_eq, (var b), (var a))))
        := {
            let is_eq_flip = (expr |builder: &Builder<'_>, value_term: TermHandle| kernel_term!(builder, (apply rec,
    (lam [c_: cmp3_type] (id two, (call cmp3_is_eq, (call cmp3_flip, (var c_))), (call cmp3_is_eq, (var c_)))),
    (refl two, (two_zero)), (refl two, (two_one)), (refl two, (two_zero)), value_term)));
            (lam [a: bin_pos_type, b: bin_pos_type] {
                let ab = (call pos_cmp_acc, (var a), (var b), (decl cmp_eq));
                let ba = (call pos_cmp_acc, (var b), (var a), (decl cmp_eq));
                let step1 = (cong cmp3_type, two, (lam [_x: cmp3_type] (call cmp3_is_eq, (var _x))), ba, (call cmp3_flip, ab),
                    (call pos_cmp_acc_flip, (var a), (var b), (decl cmp_eq)));
                let step2 = (expr is_eq_flip(builder, ab));
                (sym two, (call cmp3_is_eq, ba), (call cmp3_is_eq, ab),
                    (trans two, (call cmp3_is_eq, ba), (call cmp3_is_eq, (call cmp3_flip, ab)), (call cmp3_is_eq, ab), step1, step2))
            })
        }
    }?;

    // Helper: `pos_eq_true_to_id : Π a b. Id Two (pos_eq a b) One -> Id BinPos a b`
    let pos_eq_true_to_id = define_theorem! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        [a: bin_pos_type, b: bin_pos_type, h: (id (two), (call pos_eq, (var a), (var b)), (two_one))]
        => (id bin_pos_type, (var a), (var b))
        := {
            let pair = (call pos_cmp_acc_eq_spec, (var a), (var b), (decl cmp_eq),
                (call cmp3_is_eq_true, (call pos_cmp_acc, (var a), (var b), (decl cmp_eq)), (var h)));
            (fst pair)
        }
    }?;

    // Helper: `pos_eq_to_le`, `pos_lt_to_le`, and the 4 `pos_*_trans` lemmas
    let pos_eq_to_le = define_theorem! { arena, declarations,
        let bin_pos_type = (decl bin_pos);
        let cmp3_type = (decl cmp3);
        let two = (two);
        [a: bin_pos_type, b: bin_pos_type]
        => (arrow (id (two), (call pos_eq, (var a), (var b)), (two_one)),
            (id (two), (call pos_le, (var a), (var b)), (two_one)))
        := (lam [h: (id two, (call pos_eq, (var a), (var b)), (two_one))] {
            let aa_le = (cong cmp3_type, two, (lam [_c: cmp3_type] (call cmp3_is_lt, (var _c))),
                (call pos_cmp_acc, (var a), (var a), (decl cmp_lt)), (decl cmp_lt),
                (call pos_cmp_acc_refl, (var a), (decl cmp_lt)));
            (transport bin_pos_type, (lam [w: bin_pos_type] (id two, (call pos_le, (var a), (var w)), (two_one))), (var a),
                (var b), (call pos_eq_true_to_id, (var a), (var b), (var h)), aa_le)
        })
    }?;

    let pos_lt_to_le = define_theorem! { arena, declarations, |builder|
        let bin_pos_type = (decl bin_pos);
        let cmp3_type = (decl cmp3);
        let two = (two);
        [a: bin_pos_type, b: bin_pos_type]
        => (arrow (id (two), (call pos_lt, (var a), (var b)), (two_one)),
            (id (two), (call pos_le, (var a), (var b)), (two_one)))
        := (lam [h: (id two, (call pos_lt, (var a), (var b)), (two_one))] {
            let left_term = (var a);
            let bv = (var b);
            let ab_lt = (call cmp3_is_lt_true, (call pos_cmp_acc, left_term, bv, (decl cmp_eq)), (var h));
            let ab_le = (expr lift_non_lt_acc(
                                builder,
                                left_term,
                                bv,
                                1,
                                kernel_term!(builder, (decl cmp_lt)),
                                ab_lt,
                            ));
            (cong cmp3_type, two, (lam [_c: cmp3_type] (call cmp3_is_lt, (var _c))),
                (call pos_cmp_acc, left_term, bv, (decl cmp_lt)), (decl cmp_lt), ab_le)
        })
    }?;

    let emit_pos_trans = |arena: &mut TermArena,
                          declarations: &mut Vec<Declaration>,
                          r1_strict: bool,
                          r2_strict: bool|
     -> Option<u32> {
        let r1 = if r1_strict { pos_lt } else { pos_le };
        let r2 = if r2_strict { pos_lt } else { pos_le };
        let r3_strict = r1_strict || r2_strict;
        let r3 = if r3_strict { pos_lt } else { pos_le };
        define_theorem! { arena, declarations, |builder|
            let bin_pos_type = (decl bin_pos);
            let two = (two);
            let cmp3_type = (decl cmp3);
            [
                a: bin_pos_type,
                b: bin_pos_type,
                c: bin_pos_type,
                h1: (id two, (call r1, (var a), (var b)), (two_one)),
                h2: (id two, (call r2, (var b), (var c)), (two_one)),
            ]
            => (id two, (call r3, (var a), (var c)), (two_one))
            := {
                let acc1 = (expr if r1_strict {
                                            kernel_term!(builder, (decl cmp_eq))
                                        } else {
                                            kernel_term!(builder, (decl cmp_lt))
                                        });
                let acc2 = (expr if r2_strict {
                                            kernel_term!(builder, (decl cmp_eq))
                                        } else {
                                            kernel_term!(builder, (decl cmp_lt))
                                        });
                let acc3 = (expr if r3_strict {
                                            kernel_term!(builder, (decl cmp_eq))
                                        } else {
                                            kernel_term!(builder, (decl cmp_lt))
                                        });
                let comb = (lam [p1: (id cmp3_type, acc1, (decl cmp_lt)), p2: (id cmp3_type, acc2, (decl cmp_lt))]
                    (expr if !r3_strict {
                                                    kernel_term!(builder, (refl cmp3_type, (decl cmp_lt)))
                                                } else if r1_strict {
                                                    cmp3_disc(
                                                        builder,
                                                        ops,
                                                        1,
                                                        0,
                                                        kernel_term!(builder, (id cmp3_type, (decl cmp_eq), (decl cmp_lt))),
                                                        kernel_term!(builder, (var p1)),
                                                    )
                                                } else {
                                                    cmp3_disc(
                                                        builder,
                                                        ops,
                                                        1,
                                                        0,
                                                        kernel_term!(builder, (id cmp3_type, (decl cmp_eq), (decl cmp_lt))),
                                                        kernel_term!(builder, (var p2)),
                                                    )
                                                }));
                let c3 = (call pos_cmp_acc_trans, (var a), (var b), (var c), acc1, acc2, acc3,
                    (call cmp3_is_lt_true, (call pos_cmp_acc, (var a), (var b), acc1), (var h1)),
                    (call cmp3_is_lt_true, (call pos_cmp_acc, (var b), (var c), acc2), (var h2)), comb);
                (cong cmp3_type, two, (lam [_c: cmp3_type] (call cmp3_is_lt, (var _c))),
                    (call pos_cmp_acc, (var a), (var c), acc3), (decl cmp_lt), c3)
            }
        }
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
    let bin_eq_sym = define_theorem! { arena, declarations, |builder|
        let bi = (decl bin_int);
        let bin_pos_type = (decl bin_pos);
        let two = (two);
        [a: bi]
        => (pi [b: bi] (id (two), (call bin_eq, (var a), (var b)), (call bin_eq, (var b), (var a))))
        := {
            let ma = (lam [a_: bi]
                (pi [b: bi] (id two, (call bin_eq, (var a_), (var b)), (call bin_eq, (var b), (var a_)))));
            let cz = (lam [b: bi] {
                let mb = (lam [b_: bi]
                    (id two, (call bin_eq, (decl bin_zero), (var b_)), (call bin_eq, (var b_), (decl bin_zero))));
                (expr bin_case(
                        builder,
                        mb,
                        kernel_term!(builder, (var b)),
                        kernel_term!(builder, (refl two, (two_one))),
                        kernel_term!(builder, (lam [_: bin_pos_type] (refl two, (two_zero)))),
                        kernel_term!(builder, (lam [_: bin_pos_type] (refl two, (two_zero)))),
                    ))
            });
            let cp = (lam [pa: bin_pos_type, b: bi] {
                let mb = (lam [b_: bi] {
                    let xa = (call bin_pos_ctor, (var pa));
                    (id two, (call bin_eq, xa, (var b_)), (call bin_eq, (var b_), xa))
                });
                (expr bin_case(
                            builder,
                            mb,
                            kernel_term!(builder, (var b)),
                            kernel_term!(builder, (refl two, (two_zero))),
                            kernel_term!(builder, (lam [pb: bin_pos_type] (call pos_eq_sym, (var pa), (var pb)))),
                            kernel_term!(builder, (lam [_: bin_pos_type] (refl two, (two_zero)))),
                        ))
            });
            let cn = (lam [pa: bin_pos_type, b: bi] {
                let mb = (lam [b_: bi] {
                    let xa = (call bin_neg_ctor, (var pa));
                    (id two, (call bin_eq, xa, (var b_)), (call bin_eq, (var b_), xa))
                });
                (expr bin_case(
                            builder,
                            mb,
                            kernel_term!(builder, (var b)),
                            kernel_term!(builder, (refl two, (two_zero))),
                            kernel_term!(builder, (lam [_: bin_pos_type] (refl two, (two_zero)))),
                            kernel_term!(builder, (lam [pb: bin_pos_type] (call pos_eq_sym, (var pa), (var pb)))),
                        ))
            });
            (expr bin_case(builder, ma, kernel_term!(builder, (var a)), cz, cp, cn))
        }
    }?;

    // 9. bin_eq_true_to_id : Π(a b : BinInt). Id Two (bin_eq a b) One -> Id BinInt a b
    let bin_eq_true_to_id = define_term! { arena, declarations, |builder|
            let bi = (decl bin_int);
            let bin_pos_type = (decl bin_pos);
            let two = (two);
            (pi [a: bi, b: bi]
                (arrow (id (two), (call bin_eq, (var a), (var b)), (two_one)), (id bi, (var a), (var b))))
            := {
                let abs = (expr |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle| kernel_term!(builder, (lam [h: (id two, (two_zero), (two_one))]
        (two_disc false, (id bi, (shift left_term, 0, 1), (shift bv, 0, 1)), (var h)))));
                (lam [a: bi] {
                    let ma = (lam [a_: bi]
                        (pi [b: bi]
                            (arrow (id two, (call bin_eq, (var a_), (var b)), (two_one)), (id bi, (var a_), (var b)))));
                    let cz = (lam [b: bi] {
                        let mb = (lam [b_: bi]
                            (arrow (id two, (call bin_eq, (decl bin_zero), (var b_)), (two_one)), (id bi, (decl bin_zero), (var b_))));
                        (expr bin_case(
                            builder,
                            mb,
                            kernel_term!(builder, (var b)),
                            kernel_term!(builder, (lam [_h: (id two, (two_one), (two_one))] (refl bi, (decl bin_zero)))),
                            kernel_term!(builder, (lam [pb: bin_pos_type]
        (expr abs(builder, kernel_term!(builder, (decl bin_zero)), kernel_term!(builder, (call bin_pos_ctor, (var pb))))))),
                            kernel_term!(builder, (lam [pb: bin_pos_type]
        (expr abs(builder, kernel_term!(builder, (decl bin_zero)), kernel_term!(builder, (call bin_neg_ctor, (var pb))))))),
                        ))
                    });
                    let same_sign = (expr |builder: &Builder<'_>, ctor: u32, is_pos: bool| kernel_term!(builder, (lam [pa: bin_pos_type, b: bi] {
        let xa = (call ctor, (var pa));
        let mb = (lam [b_: bi] {
            let xa = (shift xa, 0, 1);
            (arrow (id two, (call bin_eq, xa, (var b_)), (two_one)), (id bi, xa, (var b_)))
        });
        let match_branch = (lam [pb: bin_pos_type, h: (id two, (call pos_eq, (var pa), (var pb)), (two_one))]
            (cong bin_pos_type, bi, (lam [_z: bin_pos_type] (call ctor, (var _z))), (var pa), (var pb),
                (call pos_eq_true_to_id, (var pa), (var pb), (var h))));
        let mismatch_p = (lam [pb: bin_pos_type]
            (expr abs(
                                        builder,
                                        kernel_term!(builder, (call ctor, (var pa))),
                                        kernel_term!(builder, (call bin_pos_ctor, (var pb))),
                                    )));
        let mismatch_n = (lam [pb: bin_pos_type]
            (expr abs(
                                        builder,
                                        kernel_term!(builder, (call ctor, (var pa))),
                                        kernel_term!(builder, (call bin_neg_ctor, (var pb))),
                                    )));
        (expr bin_case(
                                    builder,
                                    mb,
                                    kernel_term!(builder, (var b)),
                                    abs(builder, xa, kernel_term!(builder, (decl bin_zero))),
                                    if is_pos { match_branch } else { mismatch_p },
                                    if !is_pos { match_branch } else { mismatch_n },
                                ))
    })));
                    (expr bin_case(
                        builder,
                        ma,
                        kernel_term!(builder, (var a)),
                        cz,
                        same_sign(builder, bin_pos_ctor, true),
                        same_sign(builder, bin_neg_ctor, false),
                    ))
                })
            }
        }?;

    // 10. bin_eq_to_le & bin_lt_to_le
    let emit_bin_weaken = |arena: &mut TermArena,
                           declarations: &mut Vec<Declaration>,
                           is_lt: bool|
     -> Option<u32> {
        let source_relation = if is_lt { bin_lt } else { bin_eq };
        let pos_w = if is_lt { pos_lt_to_le } else { pos_eq_to_le };
        define_term! { arena, declarations, |builder|
                let bi = (decl bin_int);
                let two = (two);
                let bin_pos_type = (decl bin_pos);
                (pi [a: bi, b: bi]
                    (arrow (id two, (call source_relation, (var a), (var b)), (two_one)),
                        (id two, (call bin_le, (var a), (var b)), (two_one))))
                := {
                    let trivial_one = (expr |builder: &Builder<'_>| kernel_term!(builder, (lam [_h: (id two, (two_one), (two_one))] (refl two, (two_one)))));
                    let trivial_zero_ok = (expr |builder: &Builder<'_>| kernel_term!(builder, (lam [_h: (id two, (two_zero), (two_one))] (refl two, (two_one)))));
                    let trivial_absurd = (expr |builder: &Builder<'_>| kernel_term!(builder, (lam [h: (id two, (two_zero), (two_one))] (var h))));
                    (lam [a: bi] {
                        let ma = (lam [a_: bi]
                            (pi [b: bi]
                                (arrow (id two, (call source_relation, (var a_), (var b)), (two_one)),
                                    (id two, (call bin_le, (var a_), (var b)), (two_one)))));
                        let cz = (lam [b: bi] {
                            let mb = (lam [b_: bi]
                                (arrow (id two, (call source_relation, (decl bin_zero), (var b_)), (two_one)),
                                    (id two, (call bin_le, (decl bin_zero), (var b_)), (two_one))));
                            (expr bin_case(
                                builder,
                                mb,
                                kernel_term!(builder, (var b)),
                                if is_lt {
                                    trivial_zero_ok(builder)
                                } else {
                                    trivial_one(builder)
                                },
                                kernel_term!(builder, (lam [_: bin_pos_type]
        (expr if is_lt {
                                        trivial_one(builder)
                                    } else {
                                        trivial_zero_ok(builder)
                                    }))),
                                builder.lam("_", bin_pos_type, trivial_absurd),
                            ))
                        });
                        let cp = (lam [pa: bin_pos_type, b: bi] {
                            let xa = (call bin_pos_ctor, (var pa));
                            let mb = (lam [b_: bi] {
                                let xa = (shift xa, 0, 1);
                                (arrow (id two, (call source_relation, xa, (var b_)), (two_one)),
                                    (id two, (call bin_le, xa, (var b_)), (two_one)))
                            });
                            (expr bin_case(
                                    builder,
                                    mb,
                                    kernel_term!(builder, (var b)),
                                    trivial_absurd(builder),
                                    kernel_term!(builder, (lam [pb: bin_pos_type] (call pos_w, (var pa), (var pb)))),
                                    builder.lam("_", bin_pos_type, trivial_absurd),
                                ))
                        });
                        let cn = (lam [pa: bin_pos_type, b: bi] {
                            let xa = (call bin_neg_ctor, (var pa));
                            let mb = (lam [b_: bi] {
                                let xa = (shift xa, 0, 1);
                                (arrow (id two, (call source_relation, xa, (var b_)), (two_one)),
                                    (id two, (call bin_le, xa, (var b_)), (two_one)))
                            });
                            (expr bin_case(
                                    builder,
                                    mb,
                                    kernel_term!(builder, (var b)),
                                    if is_lt {
                                        trivial_one(builder)
                                    } else {
                                        trivial_zero_ok(builder)
                                    },
                                    kernel_term!(builder, (lam [_: bin_pos_type]
        (expr if is_lt {
                                            trivial_one(builder)
                                        } else {
                                            trivial_zero_ok(builder)
                                        }))),
                                    kernel_term!(builder, (lam [pb: bin_pos_type]
        (expr if is_lt {
                                            kernel_term!(builder, (call pos_lt_to_le, (var pb), (var pa)))
                                        } else {
                                            let pa = kernel_term!(builder, (var pa));
                                            let pb = kernel_term!(builder, (var pb));
                                            kernel_term!(builder, (lam [h: (id two, (call pos_eq, pa, pb), (two_one))]
        (call pos_eq_to_le, (var pb), (var pa),
            (trans two, (call pos_eq, (var pb), (var pa)), (call pos_eq, (var pa), (var pb)), (two_one),
                (call pos_eq_sym, (var pb), (var pa)), (var h)))))
                                        }))),
                                ))
                        });
                        (expr bin_case(builder, ma, kernel_term!(builder, (var a)), cz, cp, cn))
                    })
                }
            }
    };
    let bin_eq_to_le = emit_bin_weaken(arena, declarations, false)?;
    let bin_lt_to_le = emit_bin_weaken(arena, declarations, true)?;

    // 11. bin_eq_trans : via `bin_eq_true_to_id` + `transport`!
    let bin_eq_trans = define_theorem! { arena, declarations,
        let bi = (decl bin_int);
        let two = (two);
        [
            a: bi,
            b: bi,
            c: bi,
            h1: (id two, (call bin_eq, (var a), (var b)), (two_one)),
            h2: (id two, (call bin_eq, (var b), (var c)), (two_one)),
        ]
        => (id two, (call bin_eq, (var a), (var c)), (two_one))
        := (transport bi, (lam [w: bi] (id two, (call bin_eq, (var w), (var c)), (two_one))), (var b), (var a),
            (sym bi, (var a), (var b), (call bin_eq_true_to_id, (var a), (var b), (var h1))), (var h2))
    }?;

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
        define_term! { arena, declarations, |builder|
                    let bi = (decl bin_int);
                    let two = (two);
                    let bin_pos_type = (decl bin_pos);
                    (pi [a: bi, b: bi, c: bi]
                        (arrow (id two, (call r1, (var a), (var b)), (two_one)), (id two, (call r2, (var b), (var c)), (two_one)),
                            (id two, (call r3, (var a), (var c)), (two_one))))
                    := {
                        let term_of = (expr |builder: &Builder<'_>, tag: Tag, name: &'static str| kernel_term!(builder, (expr match tag {
                            Tag::Zero => kernel_term!(builder, (decl bin_zero)),
                            Tag::Pos => kernel_term!(builder, (call bin_pos_ctor, (expr builder.var(name)))),
                            Tag::Neg => kernel_term!(builder, (call bin_neg_ctor, (expr builder.var(name)))),
                        })));
                        let leaf = (expr |builder: &Builder<'_>, ta: Tag, tb: Tag, tc: Tag| kernel_term!(builder, {
            let av = (expr term_of(builder, ta, "pa"));
            let bv = (expr term_of(builder, tb, "pb"));
            let cv = (expr term_of(builder, tc, "pc"));
            let h2_ty = (id two, (call r2, bv, cv), (two_one));
            let goal = (id two, (call r3, av, cv), (two_one));
            (lam [h1: (id two, (call r1, av, bv), (two_one)), h2: (shift h2_ty, 0, 1)] {
                let goal = (shift goal, 0, 2);
                (expr match (
                                        eval_bin_tag(r1_strict, ta, tb),
                                        eval_bin_tag(r2_strict, tb, tc),
                                        eval_bin_tag(r3_strict, ta, tc),
                                    ) {
                                        (Some(false), _, _) => kernel_term!(builder, (two_disc false, goal, (var h1))),
                                        (_, Some(false), _) => kernel_term!(builder, (two_disc false, goal, (var h2))),
                                        (_, _, Some(true)) => kernel_term!(builder, (refl two, (two_one))),
                                        (None, None, None) if ta == Tag::Pos => kernel_term!(builder, (call pos_tr_fwd, (var pa), (var pb), (var pc), (var h1), (var h2))),
                                        (None, None, None) if ta == Tag::Neg => kernel_term!(builder, (call pos_tr_rev, (var pc), (var pb), (var pa), (var h2), (var h1))),
                                        _ => unreachable!("bin_int transitivity tag table is complete"),
                                    })
            })
        }));
                        (lam [a: bi] {
                            let ma = (lam [a_: bi]
                                (pi [b: bi, c: bi]
                                    (arrow (id two, (call r1, (var a_), (var b)), (two_one)), (id two, (call r2, (var b), (var c)), (two_one)),
                                        (id two, (call r3, (var a_), (var c)), (two_one)))));
                            let for_a = (expr |builder: &Builder<'_>, ta: Tag| kernel_term!(builder, (lam [b: bi] {
            let mb = (lam [b_: bi]
                (pi [c: bi] {
                    let left_term = (expr term_of(builder, ta, "pa"));
                    (arrow (id two, (call r1, left_term, (var b_)), (two_one)), (id two, (call r2, (var b_), (var c)), (two_one)),
                        (id two, (call r3, left_term, (var c)), (two_one)))
                }));
            let for_b = (expr |builder: &Builder<'_>, tb: Tag| kernel_term!(builder, (lam [c: bi] {
            let mc = (lam [c_: bi] {
                let left_term = (expr term_of(builder, ta, "pa"));
                let bv = (expr term_of(builder, tb, "pb"));
                (arrow (id two, (call r1, left_term, bv), (two_one)), (id two, (call r2, bv, (var c_)), (two_one)),
                    (id two, (call r3, left_term, (var c_)), (two_one)))
            });
            (expr bin_case(
                                                builder,
                                                mc,
                                                kernel_term!(builder, (var c)),
                                                leaf(builder, ta, tb, Tag::Zero),
                                                kernel_term!(builder, (lam [pc: bin_pos_type] (expr leaf(builder, ta, tb, Tag::Pos)))),
                                                kernel_term!(builder, (lam [pc: bin_pos_type] (expr leaf(builder, ta, tb, Tag::Neg)))),
                                            ))
        })));
            (expr bin_case(
                                        builder,
                                        mb,
                                        kernel_term!(builder, (var b)),
                                        for_b(builder, Tag::Zero),
                                        kernel_term!(builder, (lam [pb: bin_pos_type] (expr for_b(builder, Tag::Pos)))),
                                        kernel_term!(builder, (lam [pb: bin_pos_type] (expr for_b(builder, Tag::Neg)))),
                                    ))
        })));
                            (expr bin_case(
                                builder,
                                ma,
                                kernel_term!(builder, (var a)),
                                for_a(builder, Tag::Zero),
                                kernel_term!(builder, (lam [pa: bin_pos_type] (expr for_a(builder, Tag::Pos)))),
                                kernel_term!(builder, (lam [pa: bin_pos_type] (expr for_a(builder, Tag::Neg)))),
                            ))
                        })
                    }
                }
    };
    let bin_le_trans = emit_bin_trans(arena, declarations, false, false)?;
    let bin_lt_trans = emit_bin_trans(arena, declarations, true, true)?;
    let bin_lt_le_trans = emit_bin_trans(arena, declarations, true, false)?;
    let bin_le_lt_trans = emit_bin_trans(arena, declarations, false, true)?;

    // 13. bin_pos_ne_zero & bin_neg_ne_zero
    let bin_pos_ne_zero = define_theorem! { arena, declarations, |builder|
        let bi = (decl bin_int);
        [p: (decl bin_pos), h: (id bi, (call bin_pos_ctor, (var p)), (decl bin_zero))]
        => (empty)
        := (expr bin_nonzero_ne_zero(
                        builder,
                        ops,
                        true,
                        kernel_term!(builder, (call bin_pos_ctor, (var p))),
                        kernel_term!(builder, (var h)),
                    ))
    }?;
    let bin_neg_ne_zero = define_theorem! { arena, declarations, |builder|
        let bi = (decl bin_int);
        [p: (decl bin_pos), h: (id bi, (call bin_neg_ctor, (var p)), (decl bin_zero))]
        => (empty)
        := (expr bin_nonzero_ne_zero(
                        builder,
                        ops,
                        false,
                        kernel_term!(builder, (call bin_neg_ctor, (var p))),
                        kernel_term!(builder, (var h)),
                    ))
    }?;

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
