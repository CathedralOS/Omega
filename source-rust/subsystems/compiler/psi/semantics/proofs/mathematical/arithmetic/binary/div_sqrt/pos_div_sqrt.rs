// Bridges binary order comparisons (`pos_cmp_acc`, `pos_lt`, `pos_le`) to `Int` order
// and emits `pos_div_rem`, `pos_isqrt_rem`, and their pure-binary uniqueness theorems.

use super::nat_div::NatDivOps;
use super::nat_isqrt::NatIsqrtOps;
use super::pos_homomorphisms::PosHomomorphisms;
use super::*;

pub(super) fn emit_pos_div_sqrt_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    binary_add_laws: IntegerBinaryAddLaws,
    ops: BinaryOps,
    arith: BinaryArithOps,
    bridge: BinaryIntBridge,
    nat_div_ops: &NatDivOps,
    nat_isqrt_ops: &NatIsqrtOps,
    pos_homomorphisms: &PosHomomorphisms,
) -> Option<BinaryDivSqrtOps> {
    let NatDivOps {
        nat_pair_ty,
        np_mk,
        np_rec,
        bin_div_rem_ty,
        bin_div_rem_mk,
        bin_div_rem_rec,
        nat_nonneg,
        nat_div_rem,
        nat_div_rem_unique,
        ..
    } = *nat_div_ops;
    let NatIsqrtOps {
        nat_isqrt_rem,
        nat_isqrt_rem_unique,
    } = *nat_isqrt_ops;
    let PosHomomorphisms {
        pos_to_nat,
        pos_to_nat_eq_int,
        pos_to_int_add,
        pos_to_int_mul,
        pos_to_int_pos,
    } = *pos_homomorphisms;
    let succ_double = |builder: &Builder<'_>, value_term: TermHandle| {
        super::succ_double(builder, core, binary_add_laws, value_term)
    };
    let succ_odd = |builder: &Builder<'_>, value_term: TermHandle| {
        super::succ_odd(builder, core, binary_add_laws, value_term)
    };
    // 21. pos_cmp_lt_sound :
    //     Π(x y : BinPos). Π(acc : Cmp3). Id Cmp3 (pos_cmp_acc x y acc) CLt ->
    //       match acc { CLt => pos_to_int x <= pos_to_int y, CEq | CGt => pos_to_int x < pos_to_int y }
    let cmp_lt_goal = |builder: &Builder<'_>,
                       accumulator: TermHandle,
                       value_term: TermHandle,
                       right_term: TermHandle| {
        let cm = builder.c0(ops.cmp3);
        let crec1 = builder.c_level(ops.cmp3_rec, 1);
        let px = builder.app1(bridge.pos_to_int, value_term);
        let py = builder.app1(bridge.pos_to_int, right_term);
        builder.apps(
            crec1,
            &[
                builder.lam("_", cm, |builder| builder.type_n(0)),
                builder.app2(core.int_le, px, py),
                builder.app2(core.int_lt, px, py),
                builder.app2(core.int_lt, px, py),
                accumulator,
            ],
        )
    };

    let pos_cmp_lt_sound = define_term! { arena, declarations, |builder|
            let bin_pos_type = (decl ops.bin_pos);
            let cm = (decl ops.cmp3);
            let int_type = (decl core.int);
            let prec = (decl_level ops.pos_rec, 0);
            let crec = (decl_level ops.cmp3_rec, 0);
            (pi [x: bin_pos_type, y: bin_pos_type, acc: cm] {
                let value_term = (var x);
                let right_term = (var y);
                let accumulator = (var acc);
                (arrow (id cm, (call ops.pos_cmp_acc, value_term, right_term, accumulator), (decl ops.cmp_lt)),
                    (expr cmp_lt_goal(builder, accumulator, value_term, right_term)))
            })
            := {
                let lt_to_goal = (expr |builder: &Builder<'_>,
                                  accumulator: TermHandle,
                                  value_term: TermHandle,
                                  right_term: TermHandle,
                                  hlt: TermHandle| kernel_term!(builder, {
        let mc = (lam [a_: cm]
            (expr cmp_lt_goal(builder, kernel_term!(builder, (var a_)), kernel_term!(builder, (shift value_term, 0, 1)), kernel_term!(builder, (shift right_term, 0, 1)))));
        (apply crec, mc,
            (call order_laws.int_lt_to_le, (call bridge.pos_to_int, value_term), (call bridge.pos_to_int, right_term), hlt),
            hlt, hlt, accumulator)
    }));
                let double_le = (expr |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle, hypothesis: TermHandle| kernel_term!(builder, {
        let multi_argument_application_2 = (call order_laws.int_le_subst_left, (call core.int_add, value_term, value_term),
            (call core.int_double, value_term), (call core.int_add, right_term, right_term),
            (sym int_type, (call core.int_double, value_term), (call core.int_add, value_term, value_term),
                (call order_laws.int_double_eq_add, value_term)),
            (call order_laws.int_add_monotone_both, value_term, right_term, value_term, right_term, hypothesis, hypothesis));
        (call order_laws.int_le_subst_right, (call core.int_double, value_term),
            (call core.int_add, right_term, right_term), (call core.int_double, right_term),
            (sym int_type, (call core.int_double, right_term), (call core.int_add, right_term, right_term),
                (call order_laws.int_double_eq_add, right_term)),
            multi_argument_application_2)
    }));
                let odd_lt_double = (expr |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle, hlt: TermHandle| kernel_term!(builder, {
        let x1 = (call core.int_add, value_term, (decl core.int_one));
        let p1 = (expr double_le(builder, x1, right_term, hlt));
        (call order_laws.int_le_subst_left, (call core.int_double, x1),
            (call core.int_add, (call core.int_odd, value_term), (decl core.int_one)),
            (call core.int_double, right_term),
            (sym int_type, (call core.int_succ, (call core.int_odd, value_term)),
                (call core.int_double, (call core.int_succ, value_term)), (expr succ_odd(builder, value_term))),
            p1)
    }));
                let double_lt_odd = (expr |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle, hle: TermHandle| kernel_term!(builder, {
        let p1 = (call order_laws.int_add_monotone_both, (call core.int_double, value_term), (call core.int_double, right_term),
            (decl core.int_one), (decl core.int_one), (expr double_le(builder, value_term, right_term, hle)),
            (call order_laws.int_le_refl, (decl core.int_one)));
        (call order_laws.int_le_subst_right,
            (call core.int_add, (call core.int_double, value_term), (decl core.int_one)),
            (call core.int_add, (call core.int_double, right_term), (decl core.int_one)),
            (call core.int_odd, right_term), (expr succ_double(builder, right_term)), p1)
    }));
                let odd_le = (expr |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle, hle: TermHandle| kernel_term!(builder, {
        let p1 = (expr double_lt_odd(builder, value_term, right_term, hle));
        (call order_laws.int_le_subst_left, (call core.int_add, (call core.int_double, value_term), (decl core.int_one)),
            (call core.int_odd, value_term), (call core.int_odd, right_term),
            (expr succ_double(builder, value_term)), p1)
    }));
                let double_lt = (expr |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle, hlt: TermHandle| kernel_term!(builder, {
        let p_od = (expr odd_lt_double(builder, value_term, right_term, hlt));
        (call order_laws.int_lt_trans, (call core.int_double, value_term), (call core.int_odd, value_term),
            (call core.int_double, right_term), (call order_laws.int_even_before_odd, value_term), p_od)
    }));
                let odd_lt = (expr |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle, hlt: TermHandle| kernel_term!(builder, {
        let p_od = (expr odd_lt_double(builder, value_term, right_term, hlt));
        (call order_laws.int_lt_trans, (call core.int_odd, value_term), (call core.int_double, right_term),
            (call core.int_odd, right_term), p_od, (call order_laws.int_even_before_odd, right_term))
    }));
                let x_prop = (expr |builder: &Builder<'_>, value_term: TermHandle| kernel_term!(builder, (pi [y: bin_pos_type, acc: cm] {
        let x2 = (shift value_term, 0, 2);
        let right_term = (var y);
        let accumulator = (var acc);
        (arrow (id cm, (call ops.pos_cmp_acc, x2, right_term, accumulator), (decl ops.cmp_lt)),
            (expr cmp_lt_goal(builder, accumulator, x2, right_term)))
    })));
                (lam [x: bin_pos_type] {
                    let mx = (lam [x_: bin_pos_type] (expr x_prop(builder, kernel_term!(builder, (var x_)))));
                    let lambda_term_1 = (lam [y: bin_pos_type] {
                        let my = (lam [y_: bin_pos_type]
                            (pi [acc: cm] {
                                let right_term = (var y_);
                                let accumulator = (var acc);
                                (arrow (id cm, (call ops.pos_cmp_acc, (decl ops.pos_one), right_term, accumulator), (decl ops.cmp_lt)),
                                    (expr cmp_lt_goal(builder, accumulator, kernel_term!(builder, (decl ops.pos_one)), right_term)))
                            }));
                        let y1 = (lam [acc: cm] {
                            let ma = (lam [a_: cm]
                                (arrow (id cm, (var a_), (decl ops.cmp_lt)),
                                    (expr cmp_lt_goal(builder, kernel_term!(builder, (var a_)), kernel_term!(builder, (decl ops.pos_one)), kernel_term!(builder, (decl ops.pos_one))))));
                            let beq = (lam [h: (id cm, (decl ops.cmp_eq), (decl ops.cmp_lt))]
                                (expr cmp3_disc(
                                    builder,
                                    ops,
                                    1,
                                    0,
                                    kernel_term!(builder, (call core.int_lt, (decl core.int_one), (decl core.int_one))),
                                    kernel_term!(builder, (var h)),
                                )));
                            let bgt = (lam [h: (id cm, (decl ops.cmp_gt), (decl ops.cmp_lt))]
                                (expr cmp3_disc(
                                    builder,
                                    ops,
                                    2,
                                    0,
                                    kernel_term!(builder, (call core.int_lt, (decl core.int_one), (decl core.int_one))),
                                    kernel_term!(builder, (var h)),
                                )));
                            (apply crec, ma,
                                (lam [_: (id cm, (decl ops.cmp_lt), (decl ops.cmp_lt))]
                                    (call order_laws.int_le_refl, (decl core.int_one))),
                                beq, bgt, (var acc))
                        });
                        let y_gt1 = (expr |builder: &Builder<'_>, odd: bool| kernel_term!(builder, {
        let ctor = (expr if odd { ops.pos_x1 } else { ops.pos_x0 });
        (lam [b_: bin_pos_type] {
            let induction_hypothesis_type = (pi [acc: cm] {
                let right_term = (var b_);
                let accumulator = (var acc);
                (arrow (id cm, (call ops.pos_cmp_acc, (decl ops.pos_one), right_term, accumulator), (decl ops.cmp_lt)),
                    (expr cmp_lt_goal(builder, accumulator, kernel_term!(builder, (decl ops.pos_one)), right_term)))
            });
            (lam [_ihy: induction_hypothesis_type, acc: cm, _h: (id cm, (decl ops.cmp_lt), (decl ops.cmp_lt))] {
                let bv = (var b_);
                let pb = (call bridge.pos_to_int, bv);
                let h1_le_b = (call pos_to_int_pos, bv);
                let h2_le_db = (expr double_le(builder, kernel_term!(builder, (decl core.int_one)), pb, h1_le_b));
                let hlt_db = h2_le_db;
                let hlt = (expr if odd {
                                                kernel_term!(builder, (call order_laws.int_lt_trans, (decl core.int_one), (call core.int_double, pb), (call core.int_odd, pb), hlt_db,
        (call order_laws.int_even_before_odd, pb)))
                                            } else {
                                                hlt_db
                                            });
                (expr lt_to_goal(
                                                builder,
                                                kernel_term!(builder, (var acc)),
                                                kernel_term!(builder, (decl ops.pos_one)),
                                                kernel_term!(builder, (call ctor, bv)),
                                                hlt,
                                            ))
            })
        })
    }));
                        (apply prec, my, y1, (expr y_gt1(builder, false)), (expr y_gt1(builder, true)), (var y))
                    });
                    let step_x = (expr |builder: &Builder<'_>, x_odd: bool| kernel_term!(builder, {
        let x_ctor = (expr if x_odd { ops.pos_x1 } else { ops.pos_x0 });
        (lam [a: bin_pos_type, ihx: (expr x_prop(builder, kernel_term!(builder, (var a)))), y: bin_pos_type] {
            let my = (lam [y_: bin_pos_type]
                (pi [acc: cm] {
                    let xa = (call x_ctor, (var a));
                    let right_term = (var y_);
                    let accumulator = (var acc);
                    (arrow (id cm, (call ops.pos_cmp_acc, xa, right_term, accumulator), (decl ops.cmp_lt)),
                        (expr cmp_lt_goal(builder, accumulator, xa, right_term)))
                }));
            let y1 = (lam [acc: cm, h: (id cm, (decl ops.cmp_gt), (decl ops.cmp_lt))]
                (expr cmp3_disc(
                                                builder,
                                                ops,
                                                2,
                                                0,
                                                cmp_lt_goal(
                                                    builder,
                                                    kernel_term!(builder, (var acc)),
                                                    kernel_term!(builder, (call x_ctor, (var a))),
                                                    kernel_term!(builder, (decl ops.pos_one)),
                                                ),
                                                kernel_term!(builder, (var h)),
                                            )));
            let step_y = (expr |builder: &Builder<'_>, y_odd: bool| kernel_term!(builder, (lam [b_: bin_pos_type] {
        let ih_y = (pi [acc: cm] {
            let xa = (call x_ctor, (var a));
            let right_term = (var b_);
            let accumulator = (var acc);
            (arrow (id cm, (call ops.pos_cmp_acc, xa, right_term, accumulator), (decl ops.cmp_lt)),
                (expr cmp_lt_goal(builder, accumulator, xa, right_term)))
        });
        (lam [_ihy: ih_y, acc: cm] {
            let accumulator = (var acc);
            let rec_acc = (expr match (x_odd, y_odd) {
                                                        (false, false) | (true, true) => accumulator,
                                                        (false, true) => kernel_term!(builder, (decl ops.cmp_lt)),
                                                        (true, false) => kernel_term!(builder, (decl ops.cmp_gt)),
                                                    });
            (lam [h: (id cm, (call ops.pos_cmp_acc, (var a), (var b_), rec_acc), (decl ops.cmp_lt))] {
                let left_term = (var a);
                let bv = (var b_);
                let accumulator = (var acc);
                let pa = (call bridge.pos_to_int, left_term);
                let pb = (call bridge.pos_to_int, bv);
                (expr match (x_odd, y_odd) {
                                                                (false, false) => {
                                                                    let ih_res = kernel_term!(builder, (apply (var ihx), bv, accumulator, (var h)));
                                                                    let ma = kernel_term!(builder, (lam [a_: cm] {
        let a1 = (var a);
        let b1 = (var b_);
        (arrow
            (expr cmp_lt_goal(
                                                                                builder,
                                                                                kernel_term!(builder, (var a_)),
                                                                                a1,
                                                                                b1,
                                                                            )),
            (expr cmp_lt_goal(
                                                                                builder,
                                                                                kernel_term!(builder, (var a_)),
                                                                                kernel_term!(builder, (call ops.pos_x0, a1)),
                                                                                kernel_term!(builder, (call ops.pos_x0, b1)),
                                                                            )))
    }));
                                                                    let blt = kernel_term!(builder, (lam [p_: (call core.int_le, pa, pb)]
        (expr double_le(
                                                                                builder,
                                                                                kernel_term!(builder, (call bridge.pos_to_int, (var a))),
                                                                                kernel_term!(builder, (call bridge.pos_to_int, (var b_))),
                                                                                kernel_term!(builder, (var p_)),
                                                                            ))));
                                                                    let lambda_term_2 = kernel_term!(builder, (lam [p_: (call core.int_lt, pa, pb)]
        (expr double_lt(
                                                                                builder,
                                                                                kernel_term!(builder, (call bridge.pos_to_int, (var a))),
                                                                                kernel_term!(builder, (call bridge.pos_to_int, (var b_))),
                                                                                kernel_term!(builder, (var p_)),
                                                                            ))));
                                                                    kernel_term!(builder, (apply crec, ma, blt, lambda_term_2, lambda_term_2, accumulator, ih_res))
                                                                }
                                                                (true, true) => {
                                                                    let ih_res = kernel_term!(builder, (apply (var ihx), bv, accumulator, (var h)));
                                                                    let ma = kernel_term!(builder, (lam [a_: cm] {
        let a1 = (var a);
        let b1 = (var b_);
        (arrow
            (expr cmp_lt_goal(
                                                                                builder,
                                                                                kernel_term!(builder, (var a_)),
                                                                                a1,
                                                                                b1,
                                                                            )),
            (expr cmp_lt_goal(
                                                                                builder,
                                                                                kernel_term!(builder, (var a_)),
                                                                                kernel_term!(builder, (call ops.pos_x1, a1)),
                                                                                kernel_term!(builder, (call ops.pos_x1, b1)),
                                                                            )))
    }));
                                                                    let blt = kernel_term!(builder, (lam [p_: (call core.int_le, pa, pb)]
        (expr odd_le(
                                                                                builder,
                                                                                kernel_term!(builder, (call bridge.pos_to_int, (var a))),
                                                                                kernel_term!(builder, (call bridge.pos_to_int, (var b_))),
                                                                                kernel_term!(builder, (var p_)),
                                                                            ))));
                                                                    let lambda_term_2 = kernel_term!(builder, (lam [p_: (call core.int_lt, pa, pb)]
        (expr odd_lt(
                                                                                builder,
                                                                                kernel_term!(builder, (call bridge.pos_to_int, (var a))),
                                                                                kernel_term!(builder, (call bridge.pos_to_int, (var b_))),
                                                                                kernel_term!(builder, (var p_)),
                                                                            ))));
                                                                    kernel_term!(builder, (apply crec, ma, blt, lambda_term_2, lambda_term_2, accumulator, ih_res))
                                                                }
                                                                (false, true) => {
                                                                    let hle = kernel_term!(builder, (apply (var ihx), bv, (decl ops.cmp_lt), (var h)));
                                                                    let hlt =
                                                                        double_lt_odd(builder, pa, pb, hle);
                                                                    lt_to_goal(
                                                                        builder,
                                                                        accumulator,
                                                                        kernel_term!(builder, (call ops.pos_x0, left_term)),
                                                                        kernel_term!(builder, (call ops.pos_x1, bv)),
                                                                        hlt,
                                                                    )
                                                                }
                                                                (true, false) => {
                                                                    let hlt_ab = kernel_term!(builder, (apply (var ihx), bv, (decl ops.cmp_gt), (var h)));
                                                                    let hlt = odd_lt_double(
                                                                        builder, pa, pb, hlt_ab,
                                                                    );
                                                                    lt_to_goal(
                                                                        builder,
                                                                        accumulator,
                                                                        kernel_term!(builder, (call ops.pos_x1, left_term)),
                                                                        kernel_term!(builder, (call ops.pos_x0, bv)),
                                                                        hlt,
                                                                    )
                                                                }
                                                            })
            })
        })
    })));
            (apply prec, my, y1, (expr step_y(builder, false)), (expr step_y(builder, true)), (var y))
        })
    }));
                    (apply prec, mx, lambda_term_1, (expr step_x(builder, false)), (expr step_x(builder, true)), (var x))
                })
            }
        }?;

    // 22. pos_lt_to_int_lt & pos_le_to_int_le
    let pos_lt_to_int_lt = define_theorem! { arena, declarations, |builder|
            let bin_pos_type = (decl ops.bin_pos);
            let two = (two);
            let cm = (decl ops.cmp3);
            let crec = (decl_level ops.cmp3_rec, 0);
            [x: bin_pos_type, y: bin_pos_type, h: (id two, (call ops.pos_lt, (var x), (var y)), (two_one))]
            => (call core.int_lt, (call bridge.pos_to_int, (var x)), (call bridge.pos_to_int, (var y)))
            := {
                let cmp_v = (call ops.pos_cmp_acc, (var x), (var y), (decl ops.cmp_eq));
                let mc = (lam [c_: cm]
                    (arrow (id cm, (shift cmp_v, 0, 1), (var c_)), (id two, (call ops.cmp3_is_lt, (var c_)), (two_one)),
                        (call core.int_lt, (call bridge.pos_to_int, (var x)), (call bridge.pos_to_int, (var y)))));
                let blt = (lam [heq: (id cm, cmp_v, (decl ops.cmp_lt)), _: (id two, (two_one), (two_one))]
                    (call pos_cmp_lt_sound, (var x), (var y), (decl ops.cmp_eq), (var heq)));
                let bad = (expr |builder: &Builder<'_>, ctor: u32| kernel_term!(builder, (lam [_: (id cm, cmp_v, (decl ctor)), hz: (id two, (two_zero), (two_one))] {
        let goal = (call core.int_lt, (call bridge.pos_to_int, (var x)), (call bridge.pos_to_int, (var y)));
        let mot = (lam [_tw: two, _tp: (id two, (two_zero), (var _tw))]
            (case_two (lam [_b: two] (type_sort 0)), (id two, (two_zero), (two_zero)), (shift goal, 0, 2), (var _tw)));
        (id_eliminate mot, (refl two, (two_zero)), (two_one), (var hz))
    })));
                (apply crec, mc, blt, (expr bad(builder, ops.cmp_eq)), (expr bad(builder, ops.cmp_gt)), cmp_v, (refl cm, cmp_v),
                    (var h))
            }
        }?;

    let pos_le_to_int_le = define_theorem! { arena, declarations, |builder|
            let bin_pos_type = (decl ops.bin_pos);
            let two = (two);
            let cm = (decl ops.cmp3);
            let crec = (decl_level ops.cmp3_rec, 0);
            [x: bin_pos_type, y: bin_pos_type, h: (id two, (call ops.pos_le, (var x), (var y)), (two_one))]
            => (call core.int_le, (call bridge.pos_to_int, (var x)), (call bridge.pos_to_int, (var y)))
            := {
                let cmp_v = (call ops.pos_cmp_acc, (var x), (var y), (decl ops.cmp_lt));
                let mc = (lam [c_: cm]
                    (arrow (id cm, (shift cmp_v, 0, 1), (var c_)), (id two, (call ops.cmp3_is_lt, (var c_)), (two_one)),
                        (call core.int_le, (call bridge.pos_to_int, (var x)), (call bridge.pos_to_int, (var y)))));
                let blt = (lam [heq: (id cm, cmp_v, (decl ops.cmp_lt)), _: (id two, (two_one), (two_one))]
                    (call pos_cmp_lt_sound, (var x), (var y), (decl ops.cmp_lt), (var heq)));
                let bad = (expr |builder: &Builder<'_>, ctor: u32| kernel_term!(builder, (lam [_: (id cm, cmp_v, (decl ctor)), hz: (id two, (two_zero), (two_one))] {
        let goal = (call core.int_le, (call bridge.pos_to_int, (var x)), (call bridge.pos_to_int, (var y)));
        let mot = (lam [_tw: two, _tp: (id two, (two_zero), (var _tw))]
            (case_two (lam [_b: two] (type_sort 0)), (id two, (two_zero), (two_zero)), (shift goal, 0, 2), (var _tw)));
        (id_eliminate mot, (refl two, (two_zero)), (two_one), (var hz))
    })));
                (apply crec, mc, blt, (expr bad(builder, ops.cmp_eq)), (expr bad(builder, ops.cmp_gt)), cmp_v, (refl cm, cmp_v),
                    (var h))
            }
        }?;

    // 23. pos_div_rem & pos_div_rem_unique; pos_isqrt_rem & pos_isqrt_rem_unique!
    let np_to_bdr = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nat_pair_type = (decl nat_pair_ty);
        let bdr = (decl bin_div_rem_ty);
        let nprec = (decl_level np_rec, 0);
        (arrow (decl nat_pair_ty), (decl bin_div_rem_ty))
        := (lam [p_: nat_pair_type] {
            let br = (lam [q: nat_type, r: nat_type]
                (call bin_div_rem_mk, (call bridge.int_to_bin, (call core.int_nonneg, (var q))),
                    (call bridge.int_to_bin, (call core.int_nonneg, (var r)))));
            (apply nprec, (lam [_: nat_pair_type] bdr), br, (var p_))
        })
    }?;

    let pos_div_rem = define_term! { arena, declarations,
        let bin_pos_type = (decl ops.bin_pos);
        (arrow (decl ops.bin_pos), (decl ops.bin_pos), (decl bin_div_rem_ty))
        := (lam [a: bin_pos_type, b_: bin_pos_type]
            (call np_to_bdr, (call nat_div_rem, (call pos_to_nat, (var a)), (call pos_to_nat, (var b_)))))
    }?;

    let pos_isqrt_rem = define_theorem! { arena, declarations,
        [a: (decl ops.bin_pos)]
        => (decl bin_div_rem_ty)
        := (call np_to_bdr, (call nat_isqrt_rem, (call pos_to_nat, (var a))))
    }?;

    // Helper: `bin_to_int_eq_add_nonneg`: given `bin_add (BPos x) r = BPos a` and `r = BZero | BPos rp`,
    // produce `int_add (pos_to_int x) (bin_to_int r) = pos_to_int a`!
    // Even simpler: eliminate `r : BinInt` directly inside `pos_div_rem_unique` and `pos_isqrt_rem_unique`!
    let pos_div_rem_unique = define_theorem! { arena, declarations,
        let bin_pos_type = (decl ops.bin_pos);
        let bi = (decl ops.bin_int);
        let two = (two);
        let bdr = (decl bin_div_rem_ty);
        let int_type = (decl core.int);
        let nat_pair_type = (decl nat_pair_ty);
        let brec = (decl_level ops.bin_int_rec, 0);
        [a: bin_pos_type, b_: bin_pos_type, q: bin_pos_type, r: bi]
        => (arrow
            (id bi, (call arith.bin_add, (call ops.bin_pos_ctor, (call arith.pos_mul, (var q), (var b_))), (var r)),
                (call ops.bin_pos_ctor, (var a))),
            (id two, (call ops.bin_le, (decl ops.bin_zero), (var r)), (two_one)),
            (id two, (call ops.bin_lt, (var r), (call ops.bin_pos_ctor, (var b_))), (two_one)),
            (id bdr, (call pos_div_rem, (var a), (var b_)),
                (call bin_div_rem_mk, (call ops.bin_pos_ctor, (var q)), (var r))))
        := {
            let mr = (lam [r_: bi]
                (arrow
                    (id bi, (call arith.bin_add, (call ops.bin_pos_ctor, (call arith.pos_mul, (var q), (var b_))), (var r_)),
                        (call ops.bin_pos_ctor, (var a))),
                    (id two, (call ops.bin_le, (decl ops.bin_zero), (var r_)), (two_one)),
                    (id two, (call ops.bin_lt, (var r_), (call ops.bin_pos_ctor, (var b_))), (two_one)),
                    (id bdr, (call pos_div_rem, (var a), (var b_)),
                        (call bin_div_rem_mk, (call ops.bin_pos_ctor, (var q)), (var r_)))));
            let rz = (lam [
                heq: (id bi, (call ops.bin_pos_ctor, (call arith.pos_mul, (var q), (var b_))), (call ops.bin_pos_ctor, (var a))),
                _hge: (id two, (two_one), (two_one)),
                _hlt: (id two, (two_one), (two_one)),
            ] {
                let an = (call pos_to_nat, (var a));
                let bn = (call pos_to_nat, (var b_));
                let qn = (call pos_to_nat, (var q));
                let na = (call core.int_nonneg, an);
                let nb = (call core.int_nonneg, bn);
                let nq = (call core.int_nonneg, qn);
                let pa = (call bridge.pos_to_int, (var a));
                let pb = (call bridge.pos_to_int, (var b_));
                let pq = (call bridge.pos_to_int, (var q));
                let e_mul_l = (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var _w), (shift nb, 0, 1))), nq, pq,
                    (call pos_to_nat_eq_int, (var q)));
                let e_mul_r = (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (shift pq, 0, 1), (var _w))), nb, pb,
                    (call pos_to_nat_eq_int, (var b_)));
                let e_mul_bin = (sym int_type, (call bridge.pos_to_int, (call arith.pos_mul, (var q), (var b_))), (call core.int_mul, pq, pb),
                    (call pos_to_int_mul, (var q), (var b_)));
                let e_heq = (cong bi, int_type, (decl bridge.bin_to_int), (call ops.bin_pos_ctor, (call arith.pos_mul, (var q), (var b_))),
                    (call ops.bin_pos_ctor, (var a)), (var heq));
                let lt_b = (call order_laws.int_lt_subst_right, (decl core.int_zero), pb, nb,
                    (sym int_type, nb, pb, (call pos_to_nat_eq_int, (var b_))), (call pos_to_int_pos, (var b_)));
                let eq_np = (call nat_div_rem_unique, an, bn, qn, (decl core.nat_zero),
                    (trans_chain int_type, (call core.int_add, (call core.int_mul, nq, nb), (decl core.int_zero)),
                        [(call core.int_mul, nq, nb), (call order_laws.int_add_zero_right, (call core.int_mul, nq, nb))],
                        [(call core.int_mul, pq, nb), e_mul_l], [(call core.int_mul, pq, pb), e_mul_r],
                        [(call bridge.pos_to_int, (call arith.pos_mul, (var q), (var b_))), e_mul_bin],
                        [pa, e_heq], [na, (sym int_type, na, pa, (call pos_to_nat_eq_int, (var a)))]),
                    lt_b);
                let s2 = (cong bi, bdr, (lam [_w: bi] (call bin_div_rem_mk, (var _w), (decl ops.bin_zero))), (call bridge.int_to_bin, nq),
                    (call ops.bin_pos_ctor, (var q)),
                    (trans bi, (call bridge.int_to_bin, nq), (call bridge.int_to_bin, pq), (call ops.bin_pos_ctor, (var q)),
                        (cong int_type, bi, (decl bridge.int_to_bin), nq, pq, (call pos_to_nat_eq_int, (var q))),
                        (call bridge.int_to_bin_bin_to_int, (call ops.bin_pos_ctor, (var q)))));
                (trans bdr, (call pos_div_rem, (var a), (var b_)),
                    (call bin_div_rem_mk, (call bridge.int_to_bin, nq), (decl ops.bin_zero)),
                    (call bin_div_rem_mk, (call ops.bin_pos_ctor, (var q)), (decl ops.bin_zero)),
                    (cong nat_pair_type, bdr, (decl np_to_bdr), (call nat_div_rem, an, bn), (call np_mk, qn, (decl core.nat_zero)),
                        eq_np),
                    s2)
            });
            let rp_br = (lam [
                rp: bin_pos_type,
                heq: (id bi, (call ops.bin_pos_ctor, (call arith.pos_add, (call arith.pos_mul, (var q), (var b_)), (var rp))),
                    (call ops.bin_pos_ctor, (var a))),
                _hge: (id two, (two_one), (two_one)),
                hlt: (id two, (call ops.pos_lt, (var rp), (var b_)), (two_one)),
            ] {
                let an = (call pos_to_nat, (var a));
                let bn = (call pos_to_nat, (var b_));
                let qn = (call pos_to_nat, (var q));
                let rn = (call pos_to_nat, (var rp));
                let na = (call core.int_nonneg, an);
                let nb = (call core.int_nonneg, bn);
                let nq = (call core.int_nonneg, qn);
                let nr = (call core.int_nonneg, rn);
                let pa = (call bridge.pos_to_int, (var a));
                let pb = (call bridge.pos_to_int, (var b_));
                let pq = (call bridge.pos_to_int, (var q));
                let pr = (call bridge.pos_to_int, (var rp));
                let qb_p = (call arith.pos_mul, (var q), (var b_));
                let e_q = (cong int_type, int_type,
                    (lam [_w: int_type]
                        (call core.int_add, (call core.int_mul, (var _w), (shift nb, 0, 1)), (shift nr, 0, 1))),
                    nq, pq, (call pos_to_nat_eq_int, (var q)));
                let e_b = (cong int_type, int_type,
                    (lam [_w: int_type]
                        (call core.int_add, (call core.int_mul, (shift pq, 0, 1), (var _w)), (shift nr, 0, 1))),
                    nb, pb, (call pos_to_nat_eq_int, (var b_)));
                let e_r = (cong int_type, int_type,
                    (lam [_w: int_type]
                        (call core.int_add, (call core.int_mul, (shift pq, 0, 1), (shift pb, 0, 1)), (var _w))),
                    nr, pr, (call pos_to_nat_eq_int, (var rp)));
                let e_mul = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (shift pr, 0, 1))),
                    (call core.int_mul, pq, pb), (call bridge.pos_to_int, qb_p),
                    (sym int_type, (call bridge.pos_to_int, qb_p), (call core.int_mul, pq, pb),
                        (call pos_to_int_mul, (var q), (var b_))));
                let e_add = (sym int_type, (call bridge.pos_to_int, (call arith.pos_add, qb_p, (var rp))),
                    (call core.int_add, (call bridge.pos_to_int, qb_p), pr),
                    (call pos_to_int_add, qb_p, (var rp)));
                let e_heq = (cong bi, int_type, (decl bridge.bin_to_int), (call ops.bin_pos_ctor, (call arith.pos_add, qb_p, (var rp))),
                    (call ops.bin_pos_ctor, (var a)), (var heq));
                let lt_1 = (call order_laws.int_lt_subst_left, pr, nr, pb, (sym int_type, nr, pr, (call pos_to_nat_eq_int, (var rp))),
                    (call pos_lt_to_int_lt, (var rp), (var b_), (var hlt)));
                let eq_np = (call nat_div_rem_unique, an, bn, qn, rn,
                    (trans_chain int_type, (call core.int_add, (call core.int_mul, nq, nb), nr),
                        [(call core.int_add, (call core.int_mul, pq, nb), nr), e_q],
                        [(call core.int_add, (call core.int_mul, pq, pb), nr), e_b],
                        [(call core.int_add, (call core.int_mul, pq, pb), pr), e_r],
                        [(call core.int_add, (call bridge.pos_to_int, qb_p), pr), e_mul],
                        [(call bridge.pos_to_int, (call arith.pos_add, qb_p, (var rp))), e_add], [pa, e_heq],
                        [na, (sym int_type, na, pa, (call pos_to_nat_eq_int, (var a)))]),
                    (call order_laws.int_lt_subst_right, nr, pb, nb, (sym int_type, nb, pb, (call pos_to_nat_eq_int, (var b_))),
                        lt_1));
                let s2 = (cong bi, bdr, (lam [_w: bi] (call bin_div_rem_mk, (var _w), (call bridge.int_to_bin, (shift nr, 0, 1)))),
                    (call bridge.int_to_bin, nq), (call ops.bin_pos_ctor, (var q)),
                    (trans bi, (call bridge.int_to_bin, nq), (call bridge.int_to_bin, pq), (call ops.bin_pos_ctor, (var q)),
                        (cong int_type, bi, (decl bridge.int_to_bin), nq, pq, (call pos_to_nat_eq_int, (var q))),
                        (call bridge.int_to_bin_bin_to_int, (call ops.bin_pos_ctor, (var q)))));
                let congruence_proof_3 = (cong bi, bdr, (lam [_w: bi] (call bin_div_rem_mk, (call ops.bin_pos_ctor, (var q)), (var _w))),
                    (call bridge.int_to_bin, nr), (call ops.bin_pos_ctor, (var rp)),
                    (trans bi, (call bridge.int_to_bin, nr), (call bridge.int_to_bin, pr), (call ops.bin_pos_ctor, (var rp)),
                        (cong int_type, bi, (decl bridge.int_to_bin), nr, pr, (call pos_to_nat_eq_int, (var rp))),
                        (call bridge.int_to_bin_bin_to_int, (call ops.bin_pos_ctor, (var rp)))));
                (trans_chain bdr, (call pos_div_rem, (var a), (var b_)),
                    [(call bin_div_rem_mk, (call bridge.int_to_bin, nq), (call bridge.int_to_bin, nr)), (cong nat_pair_type, bdr, (decl np_to_bdr), (call nat_div_rem, an, bn), (call np_mk, qn, rn), eq_np)],
                    [(call bin_div_rem_mk, (call ops.bin_pos_ctor, (var q)), (call bridge.int_to_bin, nr)), s2],
                    [(call bin_div_rem_mk, (call ops.bin_pos_ctor, (var q)), (call ops.bin_pos_ctor, (var rp))), congruence_proof_3])
            });
            let rn_br = (lam [
                rn: bin_pos_type,
                _heq: (id bi,
                    (call arith.bin_add, (call ops.bin_pos_ctor, (call arith.pos_mul, (var q), (var b_))),
                        (call ops.bin_neg_ctor, (var rn))),
                    (call ops.bin_pos_ctor, (var a))),
                hz: (id two, (two_zero), (two_one)),
                _hlt: (id two, (two_one), (two_one)),
            ] {
                let goal = (id bdr, (call pos_div_rem, (var a), (var b_)),
                    (call bin_div_rem_mk, (call ops.bin_pos_ctor, (var q)), (call ops.bin_neg_ctor, (var rn))));
                let mot = (lam [_tw: two, _tp: (id two, (two_zero), (var _tw))]
                    (case_two (lam [_b: two] (type_sort 0)), (id two, (two_zero), (two_zero)), (shift goal, 0, 2), (var _tw)));
                (id_eliminate mot, (refl two, (two_zero)), (two_one), (var hz))
            });
            (apply brec, mr, rz, rp_br, rn_br, (var r))
        }
    }?;

    let pos_isqrt_rem_unique = define_theorem! { arena, declarations,
        let bin_pos_type = (decl ops.bin_pos);
        let bi = (decl ops.bin_int);
        let two = (two);
        let bdr = (decl bin_div_rem_ty);
        let int_type = (decl core.int);
        let nat_pair_type = (decl nat_pair_ty);
        let brec = (decl_level ops.bin_int_rec, 0);
        [a: bin_pos_type, s: bin_pos_type, r: bi]
        => (arrow
            (id bi, (call arith.bin_add, (call ops.bin_pos_ctor, (call arith.pos_mul, (var s), (var s))), (var r)),
                (call ops.bin_pos_ctor, (var a))),
            (id two, (call ops.bin_le, (decl ops.bin_zero), (var r)), (two_one)),
            (id two, (call ops.bin_le, (var r), (call ops.bin_pos_ctor, (call ops.pos_x0, (var s)))), (two_one)),
            (id bdr, (call pos_isqrt_rem, (var a)), (call bin_div_rem_mk, (call ops.bin_pos_ctor, (var s)), (var r))))
        := {
            let mr = (lam [r_: bi]
                (arrow
                    (id bi, (call arith.bin_add, (call ops.bin_pos_ctor, (call arith.pos_mul, (var s), (var s))), (var r_)),
                        (call ops.bin_pos_ctor, (var a))),
                    (id two, (call ops.bin_le, (decl ops.bin_zero), (var r_)), (two_one)),
                    (id two, (call ops.bin_le, (var r_), (call ops.bin_pos_ctor, (call ops.pos_x0, (var s)))), (two_one)),
                    (id bdr, (call pos_isqrt_rem, (var a)), (call bin_div_rem_mk, (call ops.bin_pos_ctor, (var s)), (var r_)))));
            let rz = (lam [
                heq: (id bi, (call ops.bin_pos_ctor, (call arith.pos_mul, (var s), (var s))), (call ops.bin_pos_ctor, (var a))),
                _hge: (id two, (two_one), (two_one)),
                _hle: (id two, (two_one), (two_one)),
            ] {
                let an = (call pos_to_nat, (var a));
                let sn = (call pos_to_nat, (var s));
                let na = (call core.int_nonneg, an);
                let ns = (call core.int_nonneg, sn);
                let pa = (call bridge.pos_to_int, (var a));
                let ps = (call bridge.pos_to_int, (var s));
                let e_sq = (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var _w), (var _w))), ns, ps,
                    (call pos_to_nat_eq_int, (var s)));
                let e_mul_bin = (sym int_type, (call bridge.pos_to_int, (call arith.pos_mul, (var s), (var s))), (call core.int_mul, ps, ps),
                    (call pos_to_int_mul, (var s), (var s)));
                let e_heq = (cong bi, int_type, (decl bridge.bin_to_int), (call ops.bin_pos_ctor, (call arith.pos_mul, (var s), (var s))),
                    (call ops.bin_pos_ctor, (var a)), (var heq));
                let eq_np = (call nat_isqrt_rem_unique, an, sn, (decl core.nat_zero),
                    (trans_chain int_type, (call core.int_add, (call core.int_mul, ns, ns), (decl core.int_zero)),
                        [(call core.int_mul, ns, ns), (call order_laws.int_add_zero_right, (call core.int_mul, ns, ns))],
                        [(call core.int_mul, ps, ps), e_sq],
                        [(call bridge.pos_to_int, (call arith.pos_mul, (var s), (var s))), e_mul_bin],
                        [pa, e_heq], [na, (sym int_type, na, pa, (call pos_to_nat_eq_int, (var a)))]),
                    (call nat_nonneg, (call core.nat_double, sn)));
                let s2 = (cong bi, bdr, (lam [_w: bi] (call bin_div_rem_mk, (var _w), (decl ops.bin_zero))), (call bridge.int_to_bin, ns),
                    (call ops.bin_pos_ctor, (var s)),
                    (trans bi, (call bridge.int_to_bin, ns), (call bridge.int_to_bin, ps), (call ops.bin_pos_ctor, (var s)),
                        (cong int_type, bi, (decl bridge.int_to_bin), ns, ps, (call pos_to_nat_eq_int, (var s))),
                        (call bridge.int_to_bin_bin_to_int, (call ops.bin_pos_ctor, (var s)))));
                (trans bdr, (call pos_isqrt_rem, (var a)),
                    (call bin_div_rem_mk, (call bridge.int_to_bin, ns), (decl ops.bin_zero)),
                    (call bin_div_rem_mk, (call ops.bin_pos_ctor, (var s)), (decl ops.bin_zero)),
                    (cong nat_pair_type, bdr, (decl np_to_bdr), (call nat_isqrt_rem, an), (call np_mk, sn, (decl core.nat_zero)),
                        eq_np),
                    s2)
            });
            let rp_br = (lam [
                rp: bin_pos_type,
                heq: (id bi, (call ops.bin_pos_ctor, (call arith.pos_add, (call arith.pos_mul, (var s), (var s)), (var rp))),
                    (call ops.bin_pos_ctor, (var a))),
                _hge: (id two, (two_one), (two_one)),
                hle: (id two, (call ops.pos_le, (var rp), (call ops.pos_x0, (var s))), (two_one)),
            ] {
                let an = (call pos_to_nat, (var a));
                let sn = (call pos_to_nat, (var s));
                let rn = (call pos_to_nat, (var rp));
                let na = (call core.int_nonneg, an);
                let ns = (call core.int_nonneg, sn);
                let nr = (call core.int_nonneg, rn);
                let pa = (call bridge.pos_to_int, (var a));
                let ps = (call bridge.pos_to_int, (var s));
                let pr = (call bridge.pos_to_int, (var rp));
                let positive_root_square = (call arith.pos_mul, (var s), (var s));
                let e_sq = (cong int_type, int_type,
                    (lam [_w: int_type]
                        (call core.int_add, (call core.int_mul, (var _w), (var _w)), (shift nr, 0, 1))),
                    ns, ps, (call pos_to_nat_eq_int, (var s)));
                let e_r = (cong int_type, int_type,
                    (lam [_w: int_type]
                        (call core.int_add, (call core.int_mul, (shift ps, 0, 1), (shift ps, 0, 1)), (var _w))),
                    nr, pr, (call pos_to_nat_eq_int, (var rp)));
                let e_mul = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (shift pr, 0, 1))),
                    (call core.int_mul, ps, ps), (call bridge.pos_to_int, positive_root_square),
                    (sym int_type, (call bridge.pos_to_int, positive_root_square), (call core.int_mul, ps, ps),
                        (call pos_to_int_mul, (var s), (var s))));
                let e_add = (sym int_type, (call bridge.pos_to_int, (call arith.pos_add, positive_root_square, (var rp))),
                    (call core.int_add, (call bridge.pos_to_int, positive_root_square), pr),
                    (call pos_to_int_add, positive_root_square, (var rp)));
                let e_heq = (cong bi, int_type, (decl bridge.bin_to_int), (call ops.bin_pos_ctor, (call arith.pos_add, positive_root_square, (var rp))),
                    (call ops.bin_pos_ctor, (var a)), (var heq));
                let le_1 = (call order_laws.int_le_subst_left, pr, nr, (call core.int_double, ps),
                    (sym int_type, nr, pr, (call pos_to_nat_eq_int, (var rp))),
                    (call pos_le_to_int_le, (var rp), (call ops.pos_x0, (var s)), (var hle)));
                let le_nr = (call order_laws.int_le_subst_right, nr, (call core.int_double, ps), (call core.int_double, ns),
                    (cong int_type, int_type, (lam [_w: int_type] (call core.int_double, (var _w))), ps, ns,
                        (sym int_type, ns, ps, (call pos_to_nat_eq_int, (var s)))),
                    le_1);
                let eq_np = (call nat_isqrt_rem_unique, an, sn, rn,
                    (trans_chain int_type, (call core.int_add, (call core.int_mul, ns, ns), nr),
                        [(call core.int_add, (call core.int_mul, ps, ps), nr), e_sq],
                        [(call core.int_add, (call core.int_mul, ps, ps), pr), e_r],
                        [(call core.int_add, (call bridge.pos_to_int, positive_root_square), pr), e_mul],
                        [(call bridge.pos_to_int, (call arith.pos_add, positive_root_square, (var rp))), e_add], [pa, e_heq],
                        [na, (sym int_type, na, pa, (call pos_to_nat_eq_int, (var a)))]),
                    le_nr);
                let s2 = (cong bi, bdr, (lam [_w: bi] (call bin_div_rem_mk, (var _w), (call bridge.int_to_bin, (shift nr, 0, 1)))),
                    (call bridge.int_to_bin, ns), (call ops.bin_pos_ctor, (var s)),
                    (trans bi, (call bridge.int_to_bin, ns), (call bridge.int_to_bin, ps), (call ops.bin_pos_ctor, (var s)),
                        (cong int_type, bi, (decl bridge.int_to_bin), ns, ps, (call pos_to_nat_eq_int, (var s))),
                        (call bridge.int_to_bin_bin_to_int, (call ops.bin_pos_ctor, (var s)))));
                let congruence_proof_3 = (cong bi, bdr, (lam [_w: bi] (call bin_div_rem_mk, (call ops.bin_pos_ctor, (var s)), (var _w))),
                    (call bridge.int_to_bin, nr), (call ops.bin_pos_ctor, (var rp)),
                    (trans bi, (call bridge.int_to_bin, nr), (call bridge.int_to_bin, pr), (call ops.bin_pos_ctor, (var rp)),
                        (cong int_type, bi, (decl bridge.int_to_bin), nr, pr, (call pos_to_nat_eq_int, (var rp))),
                        (call bridge.int_to_bin_bin_to_int, (call ops.bin_pos_ctor, (var rp)))));
                (trans_chain bdr, (call pos_isqrt_rem, (var a)),
                    [(call bin_div_rem_mk, (call bridge.int_to_bin, ns), (call bridge.int_to_bin, nr)), (cong nat_pair_type, bdr, (decl np_to_bdr), (call nat_isqrt_rem, an), (call np_mk, sn, rn), eq_np)],
                    [(call bin_div_rem_mk, (call ops.bin_pos_ctor, (var s)), (call bridge.int_to_bin, nr)), s2],
                    [(call bin_div_rem_mk, (call ops.bin_pos_ctor, (var s)), (call ops.bin_pos_ctor, (var rp))), congruence_proof_3])
            });
            let rn_br = (lam [
                rn: bin_pos_type,
                _heq: (id bi,
                    (call arith.bin_add, (call ops.bin_pos_ctor, (call arith.pos_mul, (var s), (var s))),
                        (call ops.bin_neg_ctor, (var rn))),
                    (call ops.bin_pos_ctor, (var a))),
                hz: (id two, (two_zero), (two_one)),
                _hle: (id two, (two_one), (two_one)),
            ] {
                let goal = (id bdr, (call pos_isqrt_rem, (var a)),
                    (call bin_div_rem_mk, (call ops.bin_pos_ctor, (var s)), (call ops.bin_neg_ctor, (var rn))));
                let mot = (lam [_tw: two, _tp: (id two, (two_zero), (var _tw))]
                    (case_two (lam [_b: two] (type_sort 0)), (id two, (two_zero), (two_zero)), (shift goal, 0, 2), (var _tw)));
                (id_eliminate mot, (refl two, (two_zero)), (two_one), (var hz))
            });
            (apply brec, mr, rz, rp_br, rn_br, (var r))
        }
    }?;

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
