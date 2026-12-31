// Emits remainder `< |b|` bounds, negative-divisor remainder invariance, and
// non-strict quotient interval bounds (`DivBoundLaws`).

use super::core_rem::DivCoreRemLaws;
use super::*;

pub(super) struct DivBoundLaws {
    pub(super) int_div_bound_nonneg: u32,
    pub(super) int_div_bound_nonpos: u32,
    pub(super) nat_rem_lt: u32,          // `0 < d -> nat_rem a d < d`.
    pub(super) int_rem_lt_pos: u32,      // `0 < b -> int_rem a b < b`.
    pub(super) int_rem_gt_neg_pos: u32,  // `0 < b -> -b < int_rem a b`.
    pub(super) int_rem_neg_divisor: u32, // `int_rem a (-b) = int_rem a b`.
    pub(super) int_quot_bound_pos_upper: u32,
    pub(super) int_quot_bound_pos_lower: u32,
    pub(super) int_quot_bound_neg_upper: u32,
    pub(super) int_quot_bound_neg_lower: u32,
}

pub(super) fn emit_bound_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    cmp: IntegerCompareOps,
    div_ops: IntegerDivOps,
    cr: &DivCoreRemLaws,
) -> Option<DivBoundLaws> {
    let DivCoreRemLaws {
        nat_add_zero_right,
        nat_add_succ_right,
        int_quot_rem_eq,
        int_rem_nonneg,
        int_rem_nonpos,
        ..
    } = *cr;
    // 14. int_div_bound_nonneg : Π(a b : Int). int_le int_zero a -> int_le (int_mul (int_quot a b) b) a
    let int_div_bound_nonneg = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, b: int_type, ha: (call core.int_le, (decl core.int_zero), (var a))]
        => (call core.int_le, (call core.int_mul, (call div_ops.int_quot, (var a), (var b)), (var b)), (var a))
        := {
            let remainder = (call div_ops.int_rem, (var a), (var b));
            let qb = (call core.int_mul, (call div_ops.int_quot, (var a), (var b)), (var b));
            let h_rem = (call int_rem_nonneg, (var a), (var b), (var ha));
            let witness = (fst h_rem);
            let nw = (call core.int_nonneg, witness);
            let e1 = (cong int_type, int_type, (lam [_x: int_type] (call core.int_add, (shift qb, 0, 1), (var _x))), nw, remainder,
                (trans int_type, nw, (call core.int_add, (decl core.int_zero), nw), remainder,
                    (sym int_type, (call core.int_add, (decl core.int_zero), nw), nw, (call order_laws.int_add_zero_left, nw)),
                    (snd h_rem)));
            (ascribe (call core.int_le, qb, (var a)),
                (pair witness,
                    (trans int_type, (call core.int_add, qb, nw), (call core.int_add, qb, remainder), (var a), e1,
                        (call int_quot_rem_eq, (var a), (var b)))))
        }
    }?;

    // 15. int_div_bound_nonpos : Π(a b : Int). int_le a int_zero -> int_le a (int_mul (int_quot a b) b)
    let int_div_bound_nonpos = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, b: int_type, ha: (call core.int_le, (var a), (decl core.int_zero))]
        => (call core.int_le, (var a), (call core.int_mul, (call div_ops.int_quot, (var a), (var b)), (var b)))
        := {
            let remainder = (call div_ops.int_rem, (var a), (var b));
            let qb = (call core.int_mul, (call div_ops.int_quot, (var a), (var b)), (var b));
            let h_rem = (call int_rem_nonpos, (var a), (var b), (var ha));
            let witness = (fst h_rem);
            let nw = (call core.int_nonneg, witness);
            let e1 = (cong int_type, int_type, (lam [_x: int_type] (call core.int_add, (var _x), (shift nw, 0, 1))), (var a),
                (call core.int_add, qb, remainder),
                (sym int_type, (call core.int_add, qb, remainder), (var a), (call int_quot_rem_eq, (var a), (var b))));
            let e3 = (cong int_type, int_type, (lam [_x: int_type] (call core.int_add, (shift qb, 0, 1), (var _x))),
                (call core.int_add, remainder, nw), (decl core.int_zero), (snd h_rem));
            (ascribe (call core.int_le, (var a), qb),
                (pair witness,
                    (trans_chain int_type, (call core.int_add, (var a), nw),
                        [(call core.int_add, (call core.int_add, qb, remainder), nw), e1],
                        [(call core.int_add, qb, (call core.int_add, remainder, nw)), (call order_laws.int_add_assoc, qb, remainder, nw)],
                        [(call core.int_add, qb, (decl core.int_zero)), e3],
                        [qb, (call order_laws.int_add_zero_right, qb)])))
        }
    }?;

    // 16. nat_rem_lt : Π(a dd : Nat). int_lt (NonNeg (nat_rem a (S dd))) (NonNeg (S dd))
    let nat_rem_lt = define_term! { arena, declarations, |builder|
            let nat_type = (decl core.nat);
            let int_type = (decl core.int);
            let two = (two);
            let nrec = (decl_level core.nat_rec, 0);
            (pi [a: nat_type, dd: nat_type] {
                let sdd = (call core.nat_succ, (var dd));
                (call core.int_lt, (call core.int_nonneg, (call div_ops.nat_rem, (var a), sdd)), (call core.int_nonneg, sdd))
            })
            := {
                let zero_lt_succ = (expr |builder: &Builder<'_>, dd: TermHandle| -> TermHandle { kernel_term!(builder, {
        let int_zero_term = (decl core.int_zero);
        let one = (decl core.int_one);
        let ndd = (call core.int_nonneg, dd);
        let nsdd = (call core.int_nonneg, (call core.nat_succ, dd));
        let e1 = (cong int_type, int_type, (lam [_x: int_type] (call core.int_add, (var _x), (shift ndd, 0, 1))),
            (call core.int_add, int_zero_term, one), one, (call order_laws.int_add_zero_left, one));
        (ascribe (call core.int_lt, int_zero_term, nsdd),
            (pair dd,
                (trans int_type, (call core.int_add, (call core.int_add, int_zero_term, one), ndd),
                    (call core.int_add, one, ndd), nsdd, e1,
                    (call order_laws.int_add_nonneg_add, (call core.nat_succ, (decl core.nat_zero)), dd))))
    }) });
                (lam [a: nat_type, dd: nat_type] {
                    let dd = (var dd);
                    let sdd = (call core.nat_succ, dd);
                    let motive = (lam [k: nat_type] {
                        let sdd1 = (shift sdd, 0, 1);
                        (call core.int_lt, (call core.int_nonneg, (call div_ops.nat_rem, (var k), sdd1)), (call core.int_nonneg, sdd1))
                    });
                    let zero_case = (expr zero_lt_succ(builder, dd));
                    let succ_case = (lam [k: nat_type] {
                        let sdd1 = (shift sdd, 0, 1);
                        (lam [
                            ih: (call core.int_lt, (call core.int_nonneg, (call div_ops.nat_rem, (var k), sdd1)), (call core.int_nonneg, sdd1)),
                        ] {
                            let induction_hypothesis = (var ih);
                            let dd2 = (shift dd, 0, 2);
                            let sdd2 = (shift sdd, 0, 2);
                            let remainder_term = (call div_ops.nat_rem, (var k), sdd2);
                            let sr = (call core.nat_succ, remainder_term);
                            let eq_bool = (call cmp.nat_eq_bool, sr, sdd2);
                            let cm_n = (lam [_: two] nat_type);
                            let case_motive = (lam [t: two]
                                (arrow (id two, (shift eq_bool, 0, 1), (var t)),
                                    (call core.int_lt,
                                        (call core.int_nonneg, (case_two (shift cm_n, 0, 1), (shift sr, 0, 1), (decl core.nat_zero), (var t))),
                                        (call core.int_nonneg, (shift sdd2, 0, 1)))));
                            let zero_branch = (lam [h: (id two, eq_bool, (two_zero))] {
                                let ih1 = (shift induction_hypothesis, 0, 1);
                                let hypothesis = (var h);
                                let r1 = (shift remainder_term, 0, 1);
                                let sr1 = (shift sr, 0, 1);
                                let sdd3 = (shift sdd2, 0, 1);
                                let one = (decl core.int_one);
                                let w_motive = (lam [w: nat_type] {
                                    let sdd4 = (shift sdd3, 0, 1);
                                    let eq_ty = (id int_type,
                                        (call core.int_add, (call core.int_add, (call core.int_nonneg, (shift r1, 0, 1)), one),
                                            (call core.int_nonneg, (var w))),
                                        (call core.int_nonneg, sdd4));
                                    (arrow eq_ty, (call core.int_lt, (call core.int_nonneg, (shift sr1, 0, 1)), (call core.int_nonneg, sdd4)))
                                });
                                let w_z = (lam [
                                    ew: (id int_type, (call core.int_add, (call core.int_add, (call core.int_nonneg, r1), one), (decl core.int_zero)),
                                        (call core.int_nonneg, sdd3)),
                                ] {
                                    let r2 = (shift r1, 0, 1);
                                    let sr2 = (shift sr1, 0, 1);
                                    let sdd4 = (shift sdd3, 0, 1);
                                    let nsr = (call core.int_nonneg, sr2);
                                    let nsdd = (call core.int_nonneg, sdd4);
                                    let nr1 = (call core.int_add, (call core.int_nonneg, r2), one);
                                    let sr_eq_sdd = (cong int_type, nat_type, (decl div_ops.int_abs_nat), nsr, nsdd,
                                        (trans_chain int_type, nsr,
                                            [nr1, (sym int_type, nr1, nsr,
                                                    (trans int_type, nr1,
                                                        (call core.int_nonneg, (call core.nat_add, r2, (call core.nat_succ, (decl core.nat_zero)))),
                                                        nsr,
                                                        (call order_laws.int_add_nonneg_add, r2, (call core.nat_succ, (decl core.nat_zero))),
                                                        (cong nat_type, int_type, (decl core.int_nonneg),
                                                            (call core.nat_add, r2, (call core.nat_succ, (decl core.nat_zero))),
                                                            sr2,
                                                            (trans nat_type, (call core.nat_add, r2, (call core.nat_succ, (decl core.nat_zero))),
                                                                (call core.nat_succ, (call core.nat_add, r2, (decl core.nat_zero))),
                                                                sr2,
                                                                (call nat_add_succ_right, r2, (decl core.nat_zero)),
                                                                (cong nat_type, nat_type, (decl core.nat_succ), (call core.nat_add, r2, (decl core.nat_zero)), r2,
                                                                    (call nat_add_zero_right, r2))))))],
                                            [(call core.int_add, nr1, (decl core.int_zero)), (sym int_type, (call core.int_add, nr1, (decl core.int_zero)), nr1, (call order_laws.int_add_zero_right, nr1))],
                                            [nsdd, (var ew)]));
                                    let empty = (empty);
                                    let box_empty = (boxed empty);
                                    let boxed_absurd = (transport two,
                                        (lam [t: two]
                                            (case_two (lam [_: two] (type_sort 0)), box_empty, (two), (var t))),
                                        (two_one), (two_zero),
                                        (trans_chain two, (two_one),
                                            [(call cmp.nat_eq_bool, sr2, sr2), (sym two, (call cmp.nat_eq_bool, sr2, sr2), (two_one), (call cmp.nat_eq_bool_refl, sr2))],
                                            [(call cmp.nat_eq_bool, sr2, sdd4), (cong nat_type, two,
                                                    (lam [_z: nat_type]
                                                        (call cmp.nat_eq_bool, (shift sr2, 0, 1), (var _z))),
                                                    sr2, sdd4, sr_eq_sdd)],
                                            [(two_zero), (shift hypothesis, 0, 1)]),
                                        (two_zero));
                                    (empty_eliminate (call core.int_lt, nsr, nsdd),
                                        (box_eliminate (lam [_bx: box_empty] empty), (lam [_e: empty] (var _e)), boxed_absurd))
                                });
                                let w_s = (lam [w0: nat_type] {
                                    let sdd4 = (shift sdd3, 0, 1);
                                    let ih_w_type = (arrow
                                        (id int_type,
                                            (call core.int_add, (call core.int_add, (call core.int_nonneg, (shift r1, 0, 1)), one),
                                                (call core.int_nonneg, (var w0))),
                                            (call core.int_nonneg, sdd4)),
                                        (call core.int_lt, (call core.int_nonneg, (shift sr1, 0, 1)), (call core.int_nonneg, sdd4)));
                                    (lam [_ihw: ih_w_type] {
                                        let ew_ty = (id int_type,
                                            (call core.int_add, (call core.int_add, (call core.int_nonneg, (shift r1, 0, 2)), one),
                                                (call core.int_nonneg, (call core.nat_succ, (var w0)))),
                                            (call core.int_nonneg, (shift sdd3, 0, 2)));
                                        (lam [ew: ew_ty] {
                                            let r4 = (shift r1, 0, 3);
                                            let sr4 = (shift sr1, 0, 3);
                                            let nsr = (call core.int_nonneg, sr4);
                                            let integer_nonneg_application_0 = (call core.int_nonneg, (var w0));
                                            let nsw0 = (call core.int_nonneg, (call core.nat_succ, (var w0)));
                                            let nsdd = (call core.int_nonneg, (shift sdd3, 0, 3));
                                            let nr1 = (call core.int_add, (call core.int_nonneg, r4), one);
                                            let e2 = (cong int_type, int_type,
                                                (lam [_z: int_type]
                                                    (call core.int_add, (shift nsr, 0, 1), (var _z))),
                                                (call core.int_add, one, integer_nonneg_application_0), nsw0,
                                                (call order_laws.int_add_nonneg_add, (call core.nat_succ, (decl core.nat_zero)), (var w0)));
                                            let e3 = (cong int_type, int_type,
                                                (lam [_z: int_type]
                                                    (call core.int_add, (var _z), (shift nsw0, 0, 1))),
                                                nsr, nr1,
                                                (sym int_type, nr1, nsr,
                                                    (trans int_type, nr1,
                                                        (call core.int_nonneg, (call core.nat_add, r4, (call core.nat_succ, (decl core.nat_zero)))),
                                                        nsr,
                                                        (call order_laws.int_add_nonneg_add, r4, (call core.nat_succ, (decl core.nat_zero))),
                                                        (cong nat_type, int_type, (decl core.int_nonneg),
                                                            (call core.nat_add, r4, (call core.nat_succ, (decl core.nat_zero))),
                                                            sr4,
                                                            (trans nat_type, (call core.nat_add, r4, (call core.nat_succ, (decl core.nat_zero))),
                                                                (call core.nat_succ, (call core.nat_add, r4, (decl core.nat_zero))),
                                                                sr4,
                                                                (call nat_add_succ_right, r4, (decl core.nat_zero)),
                                                                (cong nat_type, nat_type, (decl core.nat_succ), (call core.nat_add, r4, (decl core.nat_zero)), r4,
                                                                    (call nat_add_zero_right, r4)))))));
                                            (ascribe (call core.int_lt, nsr, nsdd),
                                                (pair (var w0),
                                                    (trans_chain int_type, (call core.int_add, (call core.int_add, nsr, one), integer_nonneg_application_0),
                                                        [(call core.int_add, nsr, (call core.int_add, one, integer_nonneg_application_0)), (call order_laws.int_add_assoc, nsr, one, integer_nonneg_application_0)],
                                                        [(call core.int_add, nsr, nsw0), e2],
                                                        [(call core.int_add, nr1, nsw0), e3], [nsdd, (var ew)])))
                                        })
                                    })
                                });
                                (apply (apply nrec, w_motive, w_z, w_s, (fst ih1)), (snd ih1))
                            });
                            let one_branch = (lam [_h: (id two, eq_bool, (two_one))]
                                (expr zero_lt_succ(builder, kernel_term!(builder, (shift dd2, 0, 1)))));
                            (apply (case_two case_motive, zero_branch, one_branch, eq_bool), (refl two, eq_bool))
                        })
                    });
                    (apply nrec, motive, zero_case, succ_case, (var a))
                })
            }
        }?;

    // 17. int_rem_lt_pos : Π(a b : Int). int_lt int_zero b -> int_lt (int_rem a b) b
    let int_rem_lt_pos = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        [a: int_type, b: int_type]
        => (arrow (call core.int_lt, (decl core.int_zero), (var b)),
            (call core.int_lt, (call div_ops.int_rem, (var a), (var b)), (var b)))
        := {
            let bb = (var b);
            let motive_a = (lam [x: int_type] {
                let bb1 = (shift bb, 0, 1);
                (arrow (call core.int_lt, (decl core.int_zero), bb1),
                    (call core.int_lt, (call div_ops.int_rem, (var x), bb1), bb1))
            });
            let a_nonneg = (lam [na: nat_type] {
                let na = (var na);
                let motive_b = (lam [y: int_type]
                    (arrow (call core.int_lt, (decl core.int_zero), (var y)),
                        (call core.int_lt, (call div_ops.int_rem, (call core.int_nonneg, (shift na, 0, 1)), (var y)), (var y))));
                let b_nonneg = (lam [nb: nat_type] {
                    let na1 = (shift na, 0, 1);
                    let motive_nb = (lam [k: nat_type]
                        (arrow (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (var k))),
                            (call core.int_lt, (call core.int_nonneg, (call div_ops.nat_rem, (shift na1, 0, 1), (var k))),
                                (call core.int_nonneg, (var k)))));
                    let nb_z = (lam [hb: (call core.int_lt, (decl core.int_zero), (decl core.int_zero))]
                        (empty_eliminate
                            (call core.int_lt, (call core.int_nonneg, (call div_ops.nat_rem, (shift na1, 0, 1), (decl core.nat_zero))),
                                (decl core.int_zero)),
                            (call order_laws.int_lt_irrefl, (decl core.int_zero), (var hb))));
                    let nb_s = (lam [dd: nat_type] {
                        let induction_hypothesis_type = (arrow (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (var dd))),
                            (call core.int_lt, (call core.int_nonneg, (call div_ops.nat_rem, (shift na1, 0, 1), (var dd))),
                                (call core.int_nonneg, (var dd))));
                        (lam [
                            _ih: induction_hypothesis_type,
                            _hb: (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (call core.nat_succ, (var dd)))),
                        ]
                            (call nat_rem_lt, (shift na1, 0, 3), (var dd)))
                    });
                    (apply nrec, motive_nb, nb_z, nb_s, (var nb))
                });
                let b_negsucc = (lam [nb: nat_type] {
                    let na1 = (shift na, 0, 1);
                    (lam [hb: (call core.int_lt, (decl core.int_zero), (call core.int_negsucc, (var nb)))] {
                        let nb = (var nb);
                        let nnb = (call core.int_negsucc, nb);
                        let multi_argument_application_0 = (call order_laws.int_lt_to_le, (decl core.int_zero), nnb, (var hb));
                        let absurd = (expr zero_le_negsucc_absurd(builder, core, order_laws, nb, multi_argument_application_0));
                        (empty_eliminate (call core.int_lt, (call div_ops.int_rem, (call core.int_nonneg, (shift na1, 0, 1)), nnb), nnb),
                            absurd)
                    })
                });
                (apply irec, motive_b, b_nonneg, b_negsucc, (shift bb, 0, 1))
            });
            let a_negsucc = (lam [na: nat_type, hb: (call core.int_lt, (decl core.int_zero), (shift bb, 0, 1))] {
                let bb2 = (shift bb, 0, 2);
                let remainder_term = (call div_ops.nat_rem, (call core.nat_succ, (var na)), (call div_ops.int_abs_nat, bb2));
                let rem_le_0 = (expr neg_nonneg_le_zero(builder, core, order_laws, remainder_term));
                (call order_laws.int_le_lt_trans, (call core.int_neg, (call core.int_nonneg, remainder_term)),
                    (decl core.int_zero), bb2, rem_le_0, (var hb))
            });
            (apply irec, motive_a, a_nonneg, a_negsucc, (var a))
        }
    }?;

    // 18. int_rem_gt_neg_pos : Π(a b : Int). int_lt int_zero b -> int_lt (int_neg b) (int_rem a b)
    let int_rem_gt_neg_pos = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        [a: int_type, b: int_type]
        => (arrow (call core.int_lt, (decl core.int_zero), (var b)),
            (call core.int_lt, (call core.int_neg, (var b)), (call div_ops.int_rem, (var a), (var b))))
        := {
            let bb = (var b);
            let motive_a = (lam [x: int_type] {
                let bb1 = (shift bb, 0, 1);
                (arrow (call core.int_lt, (decl core.int_zero), bb1),
                    (call core.int_lt, (call core.int_neg, bb1), (call div_ops.int_rem, (var x), bb1)))
            });
            let a_nonneg = (lam [na: nat_type, hb: (call core.int_lt, (decl core.int_zero), (shift bb, 0, 1))] {
                let bb2 = (shift bb, 0, 2);
                let remainder_term = (call div_ops.nat_rem, (var na), (call div_ops.int_abs_nat, bb2));
                let z_le_rem = (expr zero_le_nonneg(builder, core, order_laws, remainder_term));
                (call order_laws.int_lt_le_trans, (call core.int_neg, bb2), (decl core.int_zero),
                    (call core.int_nonneg, remainder_term),
                    (call order_laws.int_negate_order, (decl core.int_zero), bb2, (var hb)), z_le_rem)
            });
            let a_negsucc = (lam [na: nat_type] {
                let na = (var na);
                let motive_b = (lam [y: int_type]
                    (arrow (call core.int_lt, (decl core.int_zero), (var y)),
                        (call core.int_lt, (call core.int_neg, (var y)),
                            (call div_ops.int_rem, (call core.int_negsucc, (shift na, 0, 1)), (var y)))));
                let b_nonneg = (lam [nb: nat_type] {
                    let na1 = (shift na, 0, 1);
                    let motive_nb = (lam [k: nat_type]
                        (arrow (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (var k))),
                            (call core.int_lt, (call core.int_neg, (call core.int_nonneg, (var k))),
                                (call core.int_neg,
                                    (call core.int_nonneg, (call div_ops.nat_rem, (call core.nat_succ, (shift na1, 0, 1)), (var k)))))));
                    let nb_z = (lam [hb: (call core.int_lt, (decl core.int_zero), (decl core.int_zero))]
                        (empty_eliminate
                            (call core.int_lt, (call core.int_neg, (decl core.int_zero)),
                                (call core.int_neg,
                                    (call core.int_nonneg, (call div_ops.nat_rem, (call core.nat_succ, (shift na1, 0, 1)), (decl core.nat_zero))))),
                            (call order_laws.int_lt_irrefl, (decl core.int_zero), (var hb))));
                    let nb_s = (lam [dd: nat_type] {
                        let induction_hypothesis_type = (arrow (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (var dd))),
                            (call core.int_lt, (call core.int_neg, (call core.int_nonneg, (var dd))),
                                (call core.int_neg,
                                    (call core.int_nonneg, (call div_ops.nat_rem, (call core.nat_succ, (shift na1, 0, 1)), (var dd))))));
                        (lam [
                            _ih: induction_hypothesis_type,
                            _hb: (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (call core.nat_succ, (var dd)))),
                        ] {
                            let sna = (call core.nat_succ, (shift na1, 0, 3));
                            let sdd = (call core.nat_succ, (var dd));
                            (call order_laws.int_negate_order, (call core.int_nonneg, (call div_ops.nat_rem, sna, sdd)),
                                (call core.int_nonneg, sdd), (call nat_rem_lt, sna, (var dd)))
                        })
                    });
                    (apply nrec, motive_nb, nb_z, nb_s, (var nb))
                });
                let b_negsucc = (lam [nb: nat_type] {
                    let na1 = (shift na, 0, 1);
                    (lam [hb: (call core.int_lt, (decl core.int_zero), (call core.int_negsucc, (var nb)))] {
                        let nb = (var nb);
                        let nnb = (call core.int_negsucc, nb);
                        let multi_argument_application_0 = (call order_laws.int_lt_to_le, (decl core.int_zero), nnb, (var hb));
                        let absurd = (expr zero_le_negsucc_absurd(builder, core, order_laws, nb, multi_argument_application_0));
                        (empty_eliminate
                            (call core.int_lt, (call core.int_neg, nnb),
                                (call div_ops.int_rem, (call core.int_negsucc, (shift na1, 0, 1)), nnb)),
                            absurd)
                    })
                });
                (apply irec, motive_b, b_nonneg, b_negsucc, (shift bb, 0, 1))
            });
            (apply irec, motive_a, a_nonneg, a_negsucc, (var a))
        }
    }?;

    // Helper for the two negative-divisor remainder bounds: int_rem a b = int_rem a (int_neg b)!
    // Proof: int_abs_nat (int_neg b) = int_abs_nat b (by int_rec on b; for NonNeg 0 both are 0,
    // for NonNeg (S k) both are S k, for NegSucc k both are S k).
    let int_rem_neg_divisor = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        [a: int_type, b: int_type]
        => (id int_type, (call div_ops.int_rem, (var a), (call core.int_neg, (var b))),
            (call div_ops.int_rem, (var a), (var b)))
        := {
            let dividend = (var a);
            let motive_b = (lam [y: int_type] {
                let a1 = (shift dividend, 0, 1);
                (id int_type, (call div_ops.int_rem, a1, (call core.int_neg, (var y))), (call div_ops.int_rem, a1, (var y)))
            });
            let b_nonneg = (lam [nb: nat_type] {
                let a1 = (shift dividend, 0, 1);
                let motive_nb = (lam [k: nat_type] {
                    let a2 = (shift a1, 0, 1);
                    let nk = (call core.int_nonneg, (var k));
                    (id int_type, (call div_ops.int_rem, a2, (call core.int_neg, nk)), (call div_ops.int_rem, a2, nk))
                });
                let nb_s = (lam [k: nat_type] {
                    let a2 = (shift a1, 0, 1);
                    let nk = (call core.int_nonneg, (var k));
                    (lam [
                        _ih: (id int_type, (call div_ops.int_rem, a2, (call core.int_neg, nk)), (call div_ops.int_rem, a2, nk)),
                    ] {
                        let sk = (call core.nat_succ, (var k));
                        let nsk = (call core.int_nonneg, sk);
                        let motive_a = (lam [x: int_type] {
                            let nsk1 = (shift nsk, 0, 1);
                            (id int_type, (call div_ops.int_rem, (var x), (call core.int_neg, nsk1)), (call div_ops.int_rem, (var x), nsk1))
                        });
                        let a_ns = (lam [na: nat_type]
                            (refl int_type,
                                (call core.int_neg,
                                    (call core.int_nonneg, (call div_ops.nat_rem, (call core.nat_succ, (var na)), (shift sk, 0, 1))))));
                        (apply irec, motive_a,
                            (lam [na: nat_type]
                                (refl int_type, (call core.int_nonneg, (call div_ops.nat_rem, (var na), (shift sk, 0, 1))))),
                            a_ns, (shift a1, 0, 2))
                    })
                });
                (apply nrec, motive_nb, (refl int_type, (call div_ops.int_rem, a1, (decl core.int_zero))), nb_s, (var nb))
            });
            let b_negsucc = (lam [nb: nat_type] {
                let snb = (call core.nat_succ, (var nb));
                let nnb = (call core.int_negsucc, (var nb));
                let motive_a = (lam [x: int_type] {
                    let nnb1 = (shift nnb, 0, 1);
                    (id int_type, (call div_ops.int_rem, (var x), (call core.int_neg, nnb1)), (call div_ops.int_rem, (var x), nnb1))
                });
                let a_ns = (lam [na: nat_type]
                    (refl int_type,
                        (call core.int_neg,
                            (call core.int_nonneg, (call div_ops.nat_rem, (call core.nat_succ, (var na)), (shift snb, 0, 1))))));
                (apply irec, motive_a,
                    (lam [na: nat_type]
                        (refl int_type, (call core.int_nonneg, (call div_ops.nat_rem, (var na), (shift snb, 0, 1))))),
                    a_ns, (shift dividend, 0, 1))
            });
            (apply irec, motive_b, b_nonneg, b_negsucc, (var b))
        }
    }?;

    let pos_from_one_le = |builder: &Builder<'_>, bb: TermHandle, h_1b: TermHandle| -> TermHandle {
        let int_zero_term = builder.c0(core.int_zero);
        let one = builder.c0(core.int_one);
        let z_plus_1 = builder.app2(core.int_add, int_zero_term, one);
        let eq = builder.app1(order_laws.int_add_zero_left, one);
        let multi_argument_application_01 = builder.apps(
            builder.c0(order_laws.int_le_subst_left),
            &[
                one,
                z_plus_1,
                bb,
                builder.sym(builder.c0(core.int), z_plus_1, one, eq),
                h_1b,
            ],
        );
        builder.apps(
            builder.c0(order_laws.int_add_one_le_to_lt),
            &[int_zero_term, bb, multi_argument_application_01],
        )
    };

    // Helper: from `b <= -1` derive `b < 0`.
    let neg_from_le_neg_one =
        |builder: &Builder<'_>, bb: TermHandle, h_bm1: TermHandle| -> TermHandle {
            let int_zero_term = builder.c0(core.int_zero);
            let integer_neg_one_constant_1 = builder.c0(core.int_neg_one);
            // -1 < 0: (-1 + 1) + 0 = 0
            let m1_lt_0 = builder.ascribe(
                builder.app2(core.int_lt, integer_neg_one_constant_1, int_zero_term),
                builder.pair(
                    builder.c0(core.nat_zero),
                    builder.refl(builder.c0(core.int), int_zero_term),
                ),
            );
            builder.apps(
                builder.c0(order_laws.int_le_lt_trans),
                &[
                    bb,
                    integer_neg_one_constant_1,
                    int_zero_term,
                    h_bm1,
                    m1_lt_0,
                ],
            )
        };

    // Helper: `int_lt u v` -> `int_lt (y + u) (y + v)`.
    let add_lt_right = |builder: &Builder<'_>,
                        right_term: TermHandle,
                        other_left: TermHandle,
                        other_right: TermHandle,
                        h_uv: TermHandle|
     -> TermHandle {
        let int_type = builder.c0(core.int);
        let one = builder.c0(core.int_one);
        let u1 = builder.app2(core.int_add, other_left, one);
        let yu = builder.app2(core.int_add, right_term, other_left);
        let yv = builder.app2(core.int_add, right_term, other_right);
        let y_u1 = builder.app2(core.int_add, right_term, u1);
        let yu_1 = builder.app2(core.int_add, yu, one);
        let u1_le_v = builder.apps(
            builder.c0(order_laws.int_lt_to_add_one_le),
            &[other_left, other_right, h_uv],
        );
        let le_y_u1 = builder.apps(
            builder.c0(order_laws.int_add_monotone_both),
            &[
                right_term,
                right_term,
                u1,
                other_right,
                builder.app1(order_laws.int_le_refl, right_term),
                u1_le_v,
            ],
        );
        let eq_assoc = builder.sym(
            int_type,
            yu_1,
            y_u1,
            builder.apps(
                builder.c0(order_laws.int_add_assoc),
                &[right_term, other_left, one],
            ),
        );
        let multi_argument_application_1 = builder.apps(
            builder.c0(order_laws.int_le_subst_left),
            &[y_u1, yu_1, yv, eq_assoc, le_y_u1],
        );
        builder.apps(
            builder.c0(order_laws.int_add_one_le_to_lt),
            &[yu, yv, multi_argument_application_1],
        )
    };

    // Helper: `int_le x y` and `int_lt u v` -> `int_lt (x + u) (y + v)`.
    let add_le_lt = |builder: &Builder<'_>,
                     left_term: TermHandle,
                     right_term: TermHandle,
                     other_left: TermHandle,
                     other_right: TermHandle,
                     h_xy: TermHandle,
                     h_uv: TermHandle|
     -> TermHandle {
        let xu = builder.app2(core.int_add, left_term, other_left);
        let yu = builder.app2(core.int_add, right_term, other_left);
        let yv = builder.app2(core.int_add, right_term, other_right);
        let le_step = builder.apps(
            builder.c0(order_laws.int_add_monotone_both),
            &[
                left_term,
                right_term,
                other_left,
                other_left,
                h_xy,
                builder.app1(order_laws.int_le_refl, other_left),
            ],
        );
        let lt_step = add_lt_right(builder, right_term, other_left, other_right, h_uv);
        builder.apps(
            builder.c0(order_laws.int_le_lt_trans),
            &[xu, yu, yv, le_step, lt_step],
        )
    };

    // Helper: `int_mul (int_add u int_one) v = int_add (int_mul u v) v`.
    let mul_add_one_left =
        |builder: &Builder<'_>, other_left: TermHandle, other_right: TermHandle| -> TermHandle {
            let int_type = builder.c0(core.int);
            let one = builder.c0(core.int_one);
            let lhs = builder.app2(
                core.int_mul,
                builder.app2(core.int_add, other_left, one),
                other_right,
            );
            let uv = builder.app2(core.int_mul, other_left, other_right);
            let one_v = builder.app2(core.int_mul, one, other_right);
            let s1 = builder.app2(core.int_add, uv, one_v);
            let rhs = builder.app2(core.int_add, uv, other_right);
            let add_uv = builder.lam("_z", int_type, |builder| {
                builder.app2(core.int_add, builder.shift(uv, 0, 1), builder.var("_z"))
            });
            let e1 = builder.apps(
                builder.c0(mul_laws.int_mul_distrib_add_right),
                &[other_left, one, other_right],
            );
            let e2 = builder.cong(
                int_type,
                int_type,
                add_uv,
                one_v,
                other_right,
                builder.app1(mul_laws.int_mul_one_left, other_right),
            );
            builder.trans(int_type, lhs, s1, rhs, e1, e2)
        };

    // Helper: `(x + y) + (-y) = x`.
    let add_cancel_neg_right =
        |builder: &Builder<'_>, left_term: TermHandle, right_term: TermHandle| -> TermHandle {
            let int_type = builder.c0(core.int);
            let ny = builder.app1(core.int_neg, right_term);
            let lhs = builder.app2(
                core.int_add,
                builder.app2(core.int_add, left_term, right_term),
                ny,
            );
            let s1 = builder.app2(
                core.int_add,
                left_term,
                builder.app2(core.int_add, right_term, ny),
            );
            let s2 = builder.app2(core.int_add, left_term, builder.c0(core.int_zero));
            let add_x = builder.lam("_z", int_type, |builder| {
                builder.app2(
                    core.int_add,
                    builder.shift(left_term, 0, 1),
                    builder.var("_z"),
                )
            });
            let e1 = builder.apps(
                builder.c0(order_laws.int_add_assoc),
                &[left_term, right_term, ny],
            );
            let e2 = builder.cong(
                int_type,
                int_type,
                add_x,
                builder.app2(core.int_add, right_term, ny),
                builder.c0(core.int_zero),
                builder.app1(order_laws.int_add_neg_right, right_term),
            );
            let e3 = builder.app1(order_laws.int_add_zero_right, left_term);
            builder.trans_chain(int_type, lhs, &[(s1, e1), (s2, e2), (left_term, e3)])
        };

    // 19. int_quot_bound_pos_upper : Π(b a c : Int). int_le int_one b -> int_le a (int_mul c b) -> int_le (int_quot a b) c
    let int_quot_bound_pos_upper = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        [
            b: int_type,
            a: int_type,
            c: int_type,
            hb: (call core.int_le, (decl core.int_one), (var b)),
            ha: (call core.int_le, (var a), (call core.int_mul, (var c), (var b))),
        ]
        => (call core.int_le, (call div_ops.int_quot, (var a), (var b)), (var c))
        := {
            let bb = (var b);
            let dividend = (var a);
            let cc = (var c);
            let hb = (var hb);
            let ha = (var ha);
            let quotient = (call div_ops.int_quot, dividend, bb);
            let target = (call core.int_le, quotient, cc);
            (expr int_le_or_lt_elim(
                                            builder,
                                            core,
                                            order_laws,
                                            quotient,
                                            cc,
                                            target,
                                            |_builder, h_le| h_le,
                                            |builder, h_c_lt_q| {
                                                let bb2 = kernel_term!(builder, (shift bb, 0, 2));
                                                let a2 = kernel_term!(builder, (shift dividend, 0, 2));
                                                let cc2 = kernel_term!(builder, (shift cc, 0, 2));
                                                let hb2 = kernel_term!(builder, (shift hb, 0, 2));
                                                let ha2 = kernel_term!(builder, (shift ha, 0, 2));
                                                let integer_quot_application_2 = kernel_term!(builder, (call div_ops.int_quot, a2, bb2));
                                                let r2 = kernel_term!(builder, (call div_ops.int_rem, a2, bb2));
                                                let cb = kernel_term!(builder, (call core.int_mul, cc2, bb2));
                                                let qb = kernel_term!(builder, (call core.int_mul, integer_quot_application_2, bb2));
                                                let c1 = kernel_term!(builder, (call core.int_add, cc2, (decl core.int_one)));
                                                let c1b = kernel_term!(builder, (call core.int_mul, c1, bb2));
                                                let cb_plus_b = kernel_term!(builder, (call core.int_add, cb, bb2));
                                                let neg_b = kernel_term!(builder, (call core.int_neg, bb2));
                                                let h_pos = pos_from_one_le(builder, bb2, hb2);
                                                let c1_le_q = kernel_term!(builder, (call order_laws.int_lt_to_add_one_le, cc2, integer_quot_application_2, h_c_lt_q));
                                                let c1b_le_qb = kernel_term!(builder, (call mul_laws.int_mul_monotone_pos, c1, integer_quot_application_2, bb2, c1_le_q, hb2));
                                                let cbb_le_qb = kernel_term!(builder, (call order_laws.int_le_subst_left, c1b, cb_plus_b, qb, (expr mul_add_one_left(builder, cc2, bb2)), c1b_le_qb));
                                                let nb_lt_r = kernel_term!(builder, (call int_rem_gt_neg_pos, a2, bb2, h_pos));
                                                let raw_lt = add_le_lt(
                                                    builder, cb_plus_b, qb, neg_b, r2, cbb_le_qb,
                                                    nb_lt_r,
                                                );
                                                let lhs_lt = kernel_term!(builder, (call order_laws.int_lt_subst_left, (call core.int_add, cb_plus_b, neg_b), cb, (call core.int_add, qb, r2),
    (expr add_cancel_neg_right(builder, cb, bb2)), raw_lt));
                                                let cb_lt_a = kernel_term!(builder, (call order_laws.int_lt_subst_right, cb, (call core.int_add, qb, r2), a2, (call int_quot_rem_eq, a2, bb2),
    lhs_lt));
                                                let a_lt_a = kernel_term!(builder, (call order_laws.int_le_lt_trans, a2, cb, a2, ha2, cb_lt_a));
                                                let absurd = kernel_term!(builder, (call order_laws.int_lt_irrefl, a2, a_lt_a));
                                                kernel_term!(builder, (empty_eliminate (call core.int_le, integer_quot_application_2, cc2), absurd))
                                            },
                                        ))
        }
    }?;

    // 20. int_quot_bound_pos_lower : Π(b a c : Int). int_le int_one b -> int_le (int_mul c b) a -> int_le c (int_quot a b)
    let int_quot_bound_pos_lower = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        [
            b: int_type,
            a: int_type,
            c: int_type,
            hb: (call core.int_le, (decl core.int_one), (var b)),
            ha: (call core.int_le, (call core.int_mul, (var c), (var b)), (var a)),
        ]
        => (call core.int_le, (var c), (call div_ops.int_quot, (var a), (var b)))
        := {
            let bb = (var b);
            let dividend = (var a);
            let cc = (var c);
            let hb = (var hb);
            let ha = (var ha);
            let quotient = (call div_ops.int_quot, dividend, bb);
            let target = (call core.int_le, cc, quotient);
            (expr int_le_or_lt_elim(
                                            builder,
                                            core,
                                            order_laws,
                                            cc,
                                            quotient,
                                            target,
                                            |_builder, h_le| h_le,
                                            |builder, h_q_lt_c| {
                                                let bb2 = kernel_term!(builder, (shift bb, 0, 2));
                                                let a2 = kernel_term!(builder, (shift dividend, 0, 2));
                                                let cc2 = kernel_term!(builder, (shift cc, 0, 2));
                                                let hb2 = kernel_term!(builder, (shift hb, 0, 2));
                                                let ha2 = kernel_term!(builder, (shift ha, 0, 2));
                                                let integer_quot_application_2 = kernel_term!(builder, (call div_ops.int_quot, a2, bb2));
                                                let r2 = kernel_term!(builder, (call div_ops.int_rem, a2, bb2));
                                                let cb = kernel_term!(builder, (call core.int_mul, cc2, bb2));
                                                let qb = kernel_term!(builder, (call core.int_mul, integer_quot_application_2, bb2));
                                                let q1 = kernel_term!(builder, (call core.int_add, integer_quot_application_2, (decl core.int_one)));
                                                let q1b = kernel_term!(builder, (call core.int_mul, q1, bb2));
                                                let qb_plus_b = kernel_term!(builder, (call core.int_add, qb, bb2));
                                                let h_pos = pos_from_one_le(builder, bb2, hb2);
                                                let q1_le_c = kernel_term!(builder, (call order_laws.int_lt_to_add_one_le, integer_quot_application_2, cc2, h_q_lt_c));
                                                let q1b_le_cb = kernel_term!(builder, (call mul_laws.int_mul_monotone_pos, q1, cc2, bb2, q1_le_c, hb2));
                                                let qbb_le_cb = kernel_term!(builder, (call order_laws.int_le_subst_left, q1b, qb_plus_b, cb, (expr mul_add_one_left(builder, integer_quot_application_2, bb2)), q1b_le_cb));
                                                let r_lt_b = kernel_term!(builder, (call int_rem_lt_pos, a2, bb2, h_pos));
                                                let qr_lt_qb =
                                                    add_lt_right(builder, qb, r2, bb2, r_lt_b);
                                                let a_lt_qb = kernel_term!(builder, (call order_laws.int_lt_subst_left, (call core.int_add, qb, r2), a2, qb_plus_b, (call int_quot_rem_eq, a2, bb2),
    qr_lt_qb));
                                                let a_lt_cb = kernel_term!(builder, (call order_laws.int_lt_le_trans, a2, qb_plus_b, cb, a_lt_qb, qbb_le_cb));
                                                let a_lt_a = kernel_term!(builder, (call order_laws.int_lt_le_trans, a2, cb, a2, a_lt_cb, ha2));
                                                let absurd = kernel_term!(builder, (call order_laws.int_lt_irrefl, a2, a_lt_a));
                                                kernel_term!(builder, (empty_eliminate (call core.int_le, cc2, integer_quot_application_2), absurd))
                                            },
                                        ))
        }
    }?;

    // 21. int_quot_bound_neg_upper : Π(b a c : Int). int_le b int_neg_one -> int_le (int_mul c b) a -> int_le (int_quot a b) c
    let int_quot_bound_neg_upper = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        [
            b: int_type,
            a: int_type,
            c: int_type,
            hb: (call core.int_le, (var b), (decl core.int_neg_one)),
            ha: (call core.int_le, (call core.int_mul, (var c), (var b)), (var a)),
        ]
        => (call core.int_le, (call div_ops.int_quot, (var a), (var b)), (var c))
        := {
            let bb = (var b);
            let dividend = (var a);
            let cc = (var c);
            let hb = (var hb);
            let ha = (var ha);
            let quotient = (call div_ops.int_quot, dividend, bb);
            let target = (call core.int_le, quotient, cc);
            (expr int_le_or_lt_elim(
                                            builder,
                                            core,
                                            order_laws,
                                            quotient,
                                            cc,
                                            target,
                                            |_builder, h_le| h_le,
                                            |builder, h_c_lt_q| {
                                                let bb2 = kernel_term!(builder, (shift bb, 0, 2));
                                                let a2 = kernel_term!(builder, (shift dividend, 0, 2));
                                                let cc2 = kernel_term!(builder, (shift cc, 0, 2));
                                                let hb2 = kernel_term!(builder, (shift hb, 0, 2));
                                                let ha2 = kernel_term!(builder, (shift ha, 0, 2));
                                                let integer_quot_application_2 = kernel_term!(builder, (call div_ops.int_quot, a2, bb2));
                                                let r2 = kernel_term!(builder, (call div_ops.int_rem, a2, bb2));
                                                let cb = kernel_term!(builder, (call core.int_mul, cc2, bb2));
                                                let qb = kernel_term!(builder, (call core.int_mul, integer_quot_application_2, bb2));
                                                let c1 = kernel_term!(builder, (call core.int_add, cc2, (decl core.int_one)));
                                                let c1b = kernel_term!(builder, (call core.int_mul, c1, bb2));
                                                let cb_plus_b = kernel_term!(builder, (call core.int_add, cb, bb2));
                                                let neg_b = kernel_term!(builder, (call core.int_neg, bb2));
                                                let h_neg = neg_from_le_neg_one(builder, bb2, hb2);
                                                let h_neg_pos = kernel_term!(builder, (call order_laws.int_negate_order, bb2, (decl core.int_zero), h_neg));
                                                let c1_le_q = kernel_term!(builder, (call order_laws.int_lt_to_add_one_le, cc2, integer_quot_application_2, h_c_lt_q));
                                                let qb_le_c1b = kernel_term!(builder, (call mul_laws.int_mul_antitone_neg, c1, integer_quot_application_2, bb2, c1_le_q, hb2));
                                                let qb_le_cbb = kernel_term!(builder, (call order_laws.int_le_subst_right, qb, c1b, cb_plus_b, (expr mul_add_one_left(builder, cc2, bb2)), qb_le_c1b));
                                                // r = int_rem a b = int_rem a (-b) < -b
                                                let r_neg_lt = kernel_term!(builder, (call int_rem_lt_pos, a2, neg_b, h_neg_pos));
                                                let r_lt_nb = kernel_term!(builder, (call order_laws.int_lt_subst_left, (call div_ops.int_rem, a2, neg_b), r2, neg_b,
    (call int_rem_neg_divisor, a2, bb2), r_neg_lt));
                                                let raw_lt = add_le_lt(
                                                    builder, qb, cb_plus_b, r2, neg_b, qb_le_cbb,
                                                    r_lt_nb,
                                                );
                                                let a_lt_raw = kernel_term!(builder, (call order_laws.int_lt_subst_left, (call core.int_add, qb, r2), a2, (call core.int_add, cb_plus_b, neg_b),
    (call int_quot_rem_eq, a2, bb2), raw_lt));
                                                let a_lt_cb = kernel_term!(builder, (call order_laws.int_lt_subst_right, a2, (call core.int_add, cb_plus_b, neg_b), cb,
    (expr add_cancel_neg_right(builder, cb, bb2)), a_lt_raw));
                                                let a_lt_a = kernel_term!(builder, (call order_laws.int_lt_le_trans, a2, cb, a2, a_lt_cb, ha2));
                                                let absurd = kernel_term!(builder, (call order_laws.int_lt_irrefl, a2, a_lt_a));
                                                kernel_term!(builder, (empty_eliminate (call core.int_le, integer_quot_application_2, cc2), absurd))
                                            },
                                        ))
        }
    }?;

    // 22. int_quot_bound_neg_lower : Π(b a c : Int). int_le b int_neg_one -> int_le a (int_mul c b) -> int_le c (int_quot a b)
    let int_quot_bound_neg_lower = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        [
            b: int_type,
            a: int_type,
            c: int_type,
            hb: (call core.int_le, (var b), (decl core.int_neg_one)),
            ha: (call core.int_le, (var a), (call core.int_mul, (var c), (var b))),
        ]
        => (call core.int_le, (var c), (call div_ops.int_quot, (var a), (var b)))
        := {
            let bb = (var b);
            let dividend = (var a);
            let cc = (var c);
            let hb = (var hb);
            let ha = (var ha);
            let quotient = (call div_ops.int_quot, dividend, bb);
            let target = (call core.int_le, cc, quotient);
            (expr int_le_or_lt_elim(
                                            builder,
                                            core,
                                            order_laws,
                                            cc,
                                            quotient,
                                            target,
                                            |_builder, h_le| h_le,
                                            |builder, h_q_lt_c| {
                                                let bb2 = kernel_term!(builder, (shift bb, 0, 2));
                                                let a2 = kernel_term!(builder, (shift dividend, 0, 2));
                                                let cc2 = kernel_term!(builder, (shift cc, 0, 2));
                                                let hb2 = kernel_term!(builder, (shift hb, 0, 2));
                                                let ha2 = kernel_term!(builder, (shift ha, 0, 2));
                                                let integer_quot_application_2 = kernel_term!(builder, (call div_ops.int_quot, a2, bb2));
                                                let r2 = kernel_term!(builder, (call div_ops.int_rem, a2, bb2));
                                                let cb = kernel_term!(builder, (call core.int_mul, cc2, bb2));
                                                let qb = kernel_term!(builder, (call core.int_mul, integer_quot_application_2, bb2));
                                                let q1 = kernel_term!(builder, (call core.int_add, integer_quot_application_2, (decl core.int_one)));
                                                let q1b = kernel_term!(builder, (call core.int_mul, q1, bb2));
                                                let qb_plus_b = kernel_term!(builder, (call core.int_add, qb, bb2));
                                                let neg_b = kernel_term!(builder, (call core.int_neg, bb2));
                                                let neg_neg_b = kernel_term!(builder, (call core.int_neg, neg_b));
                                                let h_neg = neg_from_le_neg_one(builder, bb2, hb2);
                                                let h_neg_pos = kernel_term!(builder, (call order_laws.int_negate_order, bb2, (decl core.int_zero), h_neg));
                                                let q1_le_c = kernel_term!(builder, (call order_laws.int_lt_to_add_one_le, integer_quot_application_2, cc2, h_q_lt_c));
                                                let cb_le_q1b = kernel_term!(builder, (call mul_laws.int_mul_antitone_neg, q1, cc2, bb2, q1_le_c, hb2));
                                                let cb_le_qbb = kernel_term!(builder, (call order_laws.int_le_subst_right, cb, q1b, qb_plus_b, (expr mul_add_one_left(builder, integer_quot_application_2, bb2)), cb_le_q1b));
                                                // b = -(-b) < int_rem a (-b) = int_rem a b = r
                                                let nnb_lt_rneg = kernel_term!(builder, (call int_rem_gt_neg_pos, a2, neg_b, h_neg_pos));
                                                let b_lt_rneg = kernel_term!(builder, (call order_laws.int_lt_subst_left, neg_neg_b, bb2, (call div_ops.int_rem, a2, neg_b),
    (call order_laws.int_neg_neg, bb2), nnb_lt_rneg));
                                                let b_lt_r = kernel_term!(builder, (call order_laws.int_lt_subst_right, bb2, (call div_ops.int_rem, a2, neg_b), r2,
    (call int_rem_neg_divisor, a2, bb2), b_lt_rneg));
                                                let qbb_lt_qr =
                                                    add_lt_right(builder, qb, bb2, r2, b_lt_r);
                                                let qbb_lt_a = kernel_term!(builder, (call order_laws.int_lt_subst_right, qb_plus_b, (call core.int_add, qb, r2), a2, (call int_quot_rem_eq, a2, bb2),
    qbb_lt_qr));
                                                let cb_lt_a = kernel_term!(builder, (call order_laws.int_le_lt_trans, cb, qb_plus_b, a2, cb_le_qbb, qbb_lt_a));
                                                let a_lt_a = kernel_term!(builder, (call order_laws.int_le_lt_trans, a2, cb, a2, ha2, cb_lt_a));
                                                let absurd = kernel_term!(builder, (call order_laws.int_lt_irrefl, a2, a_lt_a));
                                                kernel_term!(builder, (empty_eliminate (call core.int_le, cc2, integer_quot_application_2), absurd))
                                            },
                                        ))
        }
    }?;
    Some(DivBoundLaws {
        int_div_bound_nonneg,
        int_div_bound_nonpos,
        nat_rem_lt,
        int_rem_lt_pos,
        int_rem_gt_neg_pos,
        int_rem_neg_divisor,
        int_quot_bound_pos_upper,
        int_quot_bound_pos_lower,
        int_quot_bound_neg_upper,
        int_quot_bound_neg_lower,
    })
}
