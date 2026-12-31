// Emits modular wrap-range (`IntegerWrapLaws`) and floor-division bound laws
// (`IntegerFloorDivLaws`) built over `IntegerDivLaws`.

use super::*;

pub(in crate::arithmetic) fn emit_wrap_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    div_ops: IntegerDivOps,
    dl: IntegerDivLaws,
) -> Option<IntegerWrapLaws> {
    // 1. int_rem_small : Π(x mv : Int). int_le int_zero x -> int_lt x mv -> Id Int (int_rem x mv) x
    let int_rem_small = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            x: int_type,
            mv: int_type,
            h0: (call core.int_le, (decl core.int_zero), (var x)),
            h1: (call core.int_lt, (var x), (var mv)),
        ]
        => (id int_type, (call div_ops.int_rem, (var x), (var mv)), (var x))
        := {
            let int_zero_term = (decl core.int_zero);
            let one = (decl core.int_one);
            let z1_le_mv = (call order_laws.int_lt_to_add_one_le, int_zero_term, (var mv),
                (call order_laws.int_le_lt_trans, int_zero_term, (var x), (var mv), (var h0), (var h1)));
            let z1 = (call core.int_add, int_zero_term, one);
            let z1_eq_1 = (call order_laws.int_add_zero_left, one);
            let one_le_mv = (call order_laws.int_le_subst_left, z1, one, (var mv), z1_eq_1, z1_le_mv);
            let zm = (call core.int_mul, int_zero_term, (var mv));
            let zm_eq_z = (call mul_laws.int_mul_zero_left, (var mv));
            let quotient = (call div_ops.int_quot, (var x), (var mv));
            let z_le_q = (call dl.int_quot_bound_pos_lower, (var mv), (var x), int_zero_term, one_le_mv,
                (call order_laws.int_le_subst_left, int_zero_term, zm, (var x), (sym int_type, zm, int_zero_term, zm_eq_z),
                    (var h0)));
            let z1m = (call core.int_mul, z1, (var mv));
            let z1m_eq_1m = {
                let motive = (lam [
                    w: int_type,
                    _p: (id int_type, (call core.int_add, (decl core.int_zero), (decl core.int_one)), (var w)),
                ]
                    (id int_type, (call core.int_mul, (call core.int_add, (decl core.int_zero), (decl core.int_one)), (var mv)),
                        (call core.int_mul, (var w), (var mv))));
                (id_eliminate motive, (refl int_type, z1m), one, z1_eq_1)
            };
            let mv_eq_z1m = (sym int_type, z1m, (var mv),
                (trans int_type, z1m, (call core.int_mul, one, (var mv)), (var mv), z1m_eq_1m,
                    (call mul_laws.int_mul_one_left, (var mv))));
            let q_le_z = (call dl.int_quot_bound_pos_upper_strict, (var mv), (var x), int_zero_term,
                (call order_laws.int_le_refl, int_zero_term), one_le_mv,
                (call order_laws.int_lt_subst_right, (var x), (var mv), z1m, mv_eq_z1m, (var h1)));
            let remainder_term = (call div_ops.int_rem, (var x), (var mv));
            let qm_plus_r = (call core.int_add, (call core.int_mul, quotient, (var mv)), remainder_term);
            let zm_plus_r = (call core.int_add, zm, remainder_term);
            let qmr_eq_zmr = {
                let motive = (lam [w: int_type, _p: (id int_type, (call div_ops.int_quot, (var x), (var mv)), (var w))] {
                    let remainder_term = (call div_ops.int_rem, (var x), (var mv));
                    (id int_type,
                        (call core.int_add, (call core.int_mul, (call div_ops.int_quot, (var x), (var mv)), (var mv)), remainder_term),
                        (call core.int_add, (call core.int_mul, (var w), (var mv)), remainder_term))
                });
                (id_eliminate motive, (refl int_type, qm_plus_r), int_zero_term,
                    (call order_laws.int_le_antisym, quotient, int_zero_term, q_le_z, z_le_q))
            };
            let zmr_eq_zr = {
                let motive = (lam [
                    w: int_type,
                    _p: (id int_type, (call core.int_mul, (decl core.int_zero), (var mv)), (var w)),
                ] {
                    let remainder_term = (call div_ops.int_rem, (var x), (var mv));
                    (id int_type, (call core.int_add, (call core.int_mul, (decl core.int_zero), (var mv)), remainder_term),
                        (call core.int_add, (var w), remainder_term))
                });
                (id_eliminate motive, (refl int_type, zm_plus_r), int_zero_term, zm_eq_z)
            };
            let r_eq_qmr = (sym int_type, qm_plus_r, remainder_term,
                (trans_chain int_type, qm_plus_r, [zm_plus_r, qmr_eq_zmr],
                    [(call core.int_add, int_zero_term, remainder_term), zmr_eq_zr],
                    [remainder_term, (call order_laws.int_add_zero_left, remainder_term)]));
            (trans int_type, remainder_term, qm_plus_r, (var x), r_eq_qmr, (call dl.int_quot_rem_eq, (var x), (var mv)))
        }
    }?;

    // 2. int_euc_mod_adjust_of_nonneg : Π(r mv : Int). int_le int_zero r -> Id Int (int_euc_mod_adjust r mv) r
    let int_euc_mod_adjust_of_nonneg = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec0 = (decl_level core.int_rec, 0);
        let irec1 = (decl_level core.int_rec, 1);
        [r: int_type, mv: int_type]
        => (arrow (call core.int_le, (decl core.int_zero), (var r)),
            (id int_type, (call div_ops.int_euc_mod_adjust, (var r), (var mv)), (var r)))
        := {
            let motive = (lam [x: int_type]
                (arrow (call core.int_le, (decl core.int_zero), (var x)),
                    (id int_type, (call div_ops.int_euc_mod_adjust, (var x), (var mv)), (var x))));
            let nonneg = (lam [k: nat_type, _h: (call core.int_le, (decl core.int_zero), (call core.int_nonneg, (var k)))]
                (refl int_type, (call core.int_nonneg, (var k))));
            let negsucc = (lam [k: nat_type, h: (call core.int_le, (decl core.int_zero), (call core.int_negsucc, (var k)))] {
                let nk = (call core.int_negsucc, (var k));
                let nd = (call core.int_nonneg, (fst (var h)));
                let z_plus_nd = (call core.int_add, (decl core.int_zero), nd);
                let box_empty = (boxed (empty));
                let disc_motive = (lam [_: int_type] (type_sort 0));
                let disc_nonneg = (lam [_m: nat_type] (two));
                let disc_negsucc = (lam [_m: nat_type] box_empty);
                let id_motive = (lam [w: int_type, _p: (id int_type, (call core.int_nonneg, (fst (var h))), (var w))]
                    (apply irec1, disc_motive, disc_nonneg, disc_negsucc, (var w)));
                let boxed_absurd = (id_eliminate id_motive, (two_zero), nk,
                    (trans int_type, nd, z_plus_nd, nk, (sym int_type, z_plus_nd, nd, (call order_laws.int_add_zero_left, nd)),
                        (snd (var h))));
                let box_motive = (lam [_bx: box_empty] {
                    let nk = (call core.int_negsucc, (var k));
                    (id int_type, (call div_ops.int_euc_mod_adjust, nk, (var mv)), nk)
                });
                let box_body = (lam [e: (empty)] {
                    let nk = (call core.int_negsucc, (var k));
                    (empty_eliminate (id int_type, (call div_ops.int_euc_mod_adjust, nk, (var mv)), nk), (var e))
                });
                (box_eliminate box_motive, box_body, boxed_absurd)
            });
            (apply irec0, motive, nonneg, negsucc, (var r))
        }
    }?;

    // 3. int_wrap_range_id : Π(lo mv x : Int). int_le lo x -> int_lt x (int_add lo mv) -> Id Int (int_wrap_range lo mv x) x
    let int_wrap_range_id = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            lo: int_type,
            mv: int_type,
            x: int_type,
            h_lo: (call core.int_le, (var lo), (var x)),
            h_hi: (call core.int_lt, (var x), (call core.int_add, (var lo), (var mv))),
        ]
        => (id int_type, (call div_ops.int_wrap_range, (var lo), (var mv), (var x)), (var x))
        := {
            let int_zero_term = (decl core.int_zero);
            let one = (decl core.int_one);
            let neg_lo = (call core.int_neg, (var lo));
            let lo_refl = (call order_laws.int_le_refl, (var lo));
            let xm = (call core.int_sub, (var x), (var lo));
            let z_le_xm = (call order_laws.int_le_subst_left, (call core.int_sub, (var lo), (var lo)), int_zero_term, xm,
                (call order_laws.int_sub_self_zero, (var lo)),
                (call order_laws.int_sub_monotone_antitone, (var lo), (var x), (var lo), (var lo), (var h_lo), lo_refl));
            let lom = (call core.int_add, (var lo), (var mv));
            let integer_sum_1 = (call core.int_add, (var x), one);
            let lhs0 = (call core.int_sub, integer_sum_1, (var lo));
            let rhs0 = (call core.int_sub, lom, (var lo));
            let step_sub = (call order_laws.int_sub_monotone_antitone, integer_sum_1, lom, (var lo), (var lo),
                (call order_laws.int_lt_to_add_one_le, (var x), lom, (var h_hi)), lo_refl);
            let lhs1 = (call core.int_add, (var x), (call core.int_add, one, neg_lo));
            let lhs2 = (call core.int_add, (var x), (call core.int_add, neg_lo, one));
            let lhs3 = (call core.int_add, xm, one);
            let l12 = {
                let motive = (lam [
                    w: int_type,
                    _p: (id int_type, (call core.int_add, (decl core.int_one), (call core.int_neg, (var lo))), (var w)),
                ]
                    (id int_type,
                        (call core.int_add, (var x), (call core.int_add, (decl core.int_one), (call core.int_neg, (var lo)))),
                        (call core.int_add, (var x), (var w))));
                (id_eliminate motive, (refl int_type, lhs1), (call core.int_add, neg_lo, one),
                    (call order_laws.int_add_comm, one, neg_lo))
            };
            let mlo = (call core.int_add, (var mv), (var lo));
            let rhs2 = (call core.int_add, (var mv), (call core.int_add, (var lo), neg_lo));
            let r01 = {
                let motive = (lam [w: int_type, _p: (id int_type, (call core.int_add, (var lo), (var mv)), (var w))]
                    (id int_type, (call core.int_sub, (call core.int_add, (var lo), (var mv)), (var lo)),
                        (call core.int_sub, (var w), (var lo))));
                (id_eliminate motive, (refl int_type, rhs0), mlo, (call order_laws.int_add_comm, (var lo), (var mv)))
            };
            let r23 = {
                let motive = (lam [
                    w: int_type,
                    _p: (id int_type, (call core.int_add, (var lo), (call core.int_neg, (var lo))), (var w)),
                ]
                    (id int_type, (call core.int_add, (var mv), (call core.int_add, (var lo), (call core.int_neg, (var lo)))),
                        (call core.int_add, (var mv), (var w))));
                (id_eliminate motive, (refl int_type, rhs2), int_zero_term, (call order_laws.int_add_neg_right, (var lo)))
            };
            let step_l = (call order_laws.int_le_subst_left, lhs0, lhs3, rhs0,
                (trans_chain int_type, lhs0, [lhs1, (call order_laws.int_add_assoc, (var x), one, neg_lo)], [lhs2, l12],
                    [lhs3, (sym int_type, lhs3, lhs2, (call order_laws.int_add_assoc, (var x), neg_lo, one))]),
                step_sub);
            let xm1_le_mv = (call order_laws.int_le_subst_right, lhs3, rhs0, (var mv),
                (trans_chain int_type, rhs0, [(call core.int_sub, mlo, (var lo)), r01],
                    [rhs2, (call order_laws.int_add_assoc, (var mv), (var lo), neg_lo)],
                    [(call core.int_add, (var mv), int_zero_term), r23],
                    [(var mv), (call order_laws.int_add_zero_right, (var mv))]),
                step_l);
            let adj_rem = (call div_ops.int_euc_mod_adjust, (call div_ops.int_rem, xm, (var mv)), (var mv));
            let adj_congr = {
                let motive = (lam [
                    w: int_type,
                    _p: (id int_type, (call div_ops.int_rem, (call core.int_sub, (var x), (var lo)), (var mv)), (var w)),
                ]
                    (id int_type,
                        (call div_ops.int_euc_mod_adjust, (call div_ops.int_rem, (call core.int_sub, (var x), (var lo)), (var mv)),
                            (var mv)),
                        (call div_ops.int_euc_mod_adjust, (var w), (var mv))));
                (id_eliminate motive, (refl int_type, adj_rem), xm,
                    (call int_rem_small, xm, (var mv), z_le_xm, (call order_laws.int_add_one_le_to_lt, xm, (var mv), xm1_le_mv)))
            };
            let w_term = (call core.int_add, (var lo), adj_rem);
            let w_eq_loxm = {
                let motive = (lam [
                    w: int_type,
                    _p: (id int_type,
                        (call div_ops.int_euc_mod_adjust, (call div_ops.int_rem, (call core.int_sub, (var x), (var lo)), (var mv)),
                            (var mv)),
                        (var w)),
                ] {
                    let start_term = (call core.int_add, (var lo),
                        (call div_ops.int_euc_mod_adjust, (call div_ops.int_rem, (call core.int_sub, (var x), (var lo)), (var mv)),
                            (var mv)));
                    (id int_type, start_term, (call core.int_add, (var lo), (var w)))
                });
                (id_eliminate motive, (refl int_type, w_term), xm,
                    (trans int_type, adj_rem, (call div_ops.int_euc_mod_adjust, xm, (var mv)), xm, adj_congr,
                        (call int_euc_mod_adjust_of_nonneg, xm, (var mv), z_le_xm)))
            };
            (trans_chain int_type, w_term, [(call core.int_add, (var lo), xm), w_eq_loxm],
                [(call core.int_add, xm, (var lo)), (call order_laws.int_add_comm, (var lo), xm)],
                [(var x), (call order_laws.int_add_cancel_sub, (var x), (var lo))])
        }
    }?;

    Some(IntegerWrapLaws {
        int_rem_small,
        int_euc_mod_adjust_of_nonneg,
        int_wrap_range_id,
    })
}

pub(in crate::arithmetic) fn emit_floor_div_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    cmp: IntegerCompareOps,
    div_ops: IntegerDivOps,
    dl: IntegerDivLaws,
) -> Option<IntegerFloorDivLaws> {
    // Helper 1: int_floor_div_mul_le : Π(x mv : Int). int_lt int_zero mv -> int_le (int_mul (int_floor_div x mv) mv) x
    let int_floor_div_mul_le = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let two = (two);
        let irec = (decl_level core.int_rec, 0);
        [x: int_type, mv: int_type, hd: (call core.int_lt, (decl core.int_zero), (var mv))]
        => (call core.int_le, (call core.int_mul, (call div_ops.int_floor_div, (var x), (var mv)), (var mv)), (var x))
        := {
            let remainder_term = (call div_ops.int_rem, (var x), (var mv));
            let motive = (lam [rv: int_type] {
                let quotient = (call div_ops.int_quot, (var x), (var mv));
                let fd_rv = (case_two (lam [_: two] int_type), (call core.int_sub, quotient, (decl core.int_one)), quotient,
                    (call cmp.int_is_nonneg, (var rv)));
                (arrow (id int_type, (call div_ops.int_rem, (var x), (var mv)), (var rv)),
                    (call core.int_le, (call core.int_mul, fd_rv, (var mv)), (var x)))
            });
            let nonneg_branch = (lam [
                k: nat_type,
                hr: (id int_type, (call div_ops.int_rem, (var x), (var mv)), (call core.int_nonneg, (var k))),
            ] {
                let int_zero_term = (decl core.int_zero);
                let remainder_term = (call div_ops.int_rem, (var x), (var mv));
                let nk = (call core.int_nonneg, (var k));
                let qd = (call core.int_mul, (call div_ops.int_quot, (var x), (var mv)), (var mv));
                let z_le_r = (call order_laws.int_le_subst_right, int_zero_term, nk, remainder_term,
                    (sym int_type, remainder_term, nk, (var hr)),
                    (pair (var k), (call order_laws.int_add_zero_left, nk)));
                let qd0_le_qdr = (call order_laws.int_add_monotone_both, qd, qd, int_zero_term, remainder_term, (call order_laws.int_le_refl, qd),
                    z_le_r);
                let qdr = (call core.int_add, qd, remainder_term);
                let qd_le_qdr = (call order_laws.int_le_subst_left, (call core.int_add, qd, int_zero_term), qd, qdr,
                    (call order_laws.int_add_zero_right, qd), qd0_le_qdr);
                (call order_laws.int_le_subst_right, qd, qdr, (var x), (call dl.int_quot_rem_eq, (var x), (var mv)), qd_le_qdr)
            });
            let negsucc_branch = (lam [
                k: nat_type,
                _hr: (id int_type, (call div_ops.int_rem, (var x), (var mv)), (call core.int_negsucc, (var k))),
            ] {
                let one = (decl core.int_one);
                let neg_one = (call core.int_neg, one);
                let neg_d = (call core.int_neg, (var mv));
                let quotient = (call div_ops.int_quot, (var x), (var mv));
                let remainder_term = (call div_ops.int_rem, (var x), (var mv));
                let qd = (call core.int_mul, quotient, (var mv));
                let qm1_d = (call core.int_mul, (call core.int_sub, quotient, one), (var mv));
                let qd_nd = (call core.int_add, qd, neg_d);
                let qd_nd_le_qdr = (call order_laws.int_add_monotone_both, qd, qd, neg_d, remainder_term, (call order_laws.int_le_refl, qd),
                    (call order_laws.int_lt_to_le, neg_d, remainder_term, (call dl.int_rem_gt_neg_pos, (var x), (var mv), (var hd))));
                let qd_nd_le_x = (call order_laws.int_le_subst_right, qd_nd, (call core.int_add, qd, remainder_term), (var x),
                    (call dl.int_quot_rem_eq, (var x), (var mv)), qd_nd_le_qdr);
                let n1_d = (call core.int_mul, neg_one, (var mv));
                let one_d = (call core.int_mul, one, (var mv));
                let neg_one_d = (call core.int_neg, one_d);
                let congruence_proof_12 = (cong int_type, int_type, (lam [_t: int_type] (call core.int_add, (shift qd, 0, 1), (var _t))), n1_d, neg_one_d,
                    (call mul_laws.int_mul_neg_left, one, (var mv)));
                let congruence_proof_23 = (cong int_type, int_type, (lam [_t: int_type] (call core.int_add, (shift qd, 0, 1), (var _t))), neg_one_d, neg_d,
                    (cong int_type, int_type, (decl core.int_neg), one_d, (var mv), (call mul_laws.int_mul_one_left, (var mv))));
                let eq_sym = (sym int_type, qm1_d, qd_nd,
                    (trans_chain int_type, qm1_d,
                        [(call core.int_add, qd, n1_d), (call mul_laws.int_mul_distrib_add_right, quotient, neg_one, (var mv))],
                        [(call core.int_add, qd, neg_one_d), congruence_proof_12], [qd_nd, congruence_proof_23]));
                (call order_laws.int_le_subst_left, qd_nd, qm1_d, (var x), eq_sym, qd_nd_le_x)
            });
            (apply (apply irec, motive, nonneg_branch, negsucc_branch, remainder_term), (refl int_type, remainder_term))
        }
    }?;

    // Helper 2: int_floor_div_lt_succ_mul : Π(x mv : Int). int_lt int_zero mv -> int_lt x (int_mul (int_add (int_floor_div x mv) int_one) mv)
    let int_floor_div_lt_succ_mul = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let two = (two);
        let irec = (decl_level core.int_rec, 0);
        [x: int_type, mv: int_type, hd: (call core.int_lt, (decl core.int_zero), (var mv))]
        => (call core.int_lt, (var x),
            (call core.int_mul, (call core.int_add, (call div_ops.int_floor_div, (var x), (var mv)), (decl core.int_one)),
                (var mv)))
        := {
            let remainder_term = (call div_ops.int_rem, (var x), (var mv));
            let motive = (lam [rv: int_type] {
                let quotient = (call div_ops.int_quot, (var x), (var mv));
                let fd_rv = (case_two (lam [_: two] int_type), (call core.int_sub, quotient, (decl core.int_one)), quotient,
                    (call cmp.int_is_nonneg, (var rv)));
                (arrow (id int_type, (call div_ops.int_rem, (var x), (var mv)), (var rv)),
                    (call core.int_lt, (var x), (call core.int_mul, (call core.int_add, fd_rv, (decl core.int_one)), (var mv))))
            });
            let nonneg_branch = (lam [
                k: nat_type,
                _hr: (id int_type, (call div_ops.int_rem, (var x), (var mv)), (call core.int_nonneg, (var k))),
            ] {
                let one = (decl core.int_one);
                let quotient = (call div_ops.int_quot, (var x), (var mv));
                let remainder_term = (call div_ops.int_rem, (var x), (var mv));
                let qd = (call core.int_mul, quotient, (var mv));
                let qdr = (call core.int_add, qd, remainder_term);
                let qd_d = (call core.int_add, qd, (var mv));
                let q1_d = (call core.int_mul, (call core.int_add, quotient, one), (var mv));
                let r1 = (call core.int_add, remainder_term, one);
                let qd_r1_le = (call order_laws.int_add_monotone_both, qd, qd, r1, (var mv), (call order_laws.int_le_refl, qd),
                    (call order_laws.int_lt_to_add_one_le, remainder_term, (var mv),
                        (call dl.int_rem_lt_pos, (var x), (var mv), (var hd))));
                let qdr_1 = (call core.int_add, qdr, one);
                let qd_r1 = (call core.int_add, qd, r1);
                let qdr1_le_qdd = (call order_laws.int_le_subst_left, qd_r1, qdr_1, qd_d,
                    (sym int_type, qdr_1, qd_r1, (call order_laws.int_add_assoc, qd, remainder_term, one)),
                    qd_r1_le);
                let x_lt_qdd = (call order_laws.int_lt_subst_left, qdr, (var x), qd_d, (call dl.int_quot_rem_eq, (var x), (var mv)),
                    (call order_laws.int_add_one_le_to_lt, qdr, qd_d, qdr1_le_qdd));
                let one_d = (call core.int_mul, one, (var mv));
                let congruence_proof_12 = (cong int_type, int_type, (lam [_t: int_type] (call core.int_add, (shift qd, 0, 1), (var _t))), one_d, (var mv),
                    (call mul_laws.int_mul_one_left, (var mv)));
                let qdd_eq_q1d = (sym int_type, q1_d, qd_d,
                    (trans int_type, q1_d, (call core.int_add, qd, one_d), qd_d,
                        (call mul_laws.int_mul_distrib_add_right, quotient, one, (var mv)), congruence_proof_12));
                (call order_laws.int_lt_subst_right, (var x), qd_d, q1_d, qdd_eq_q1d, x_lt_qdd)
            });
            let negsucc_branch = (lam [
                k: nat_type,
                hr: (id int_type, (call div_ops.int_rem, (var x), (var mv)), (call core.int_negsucc, (var k))),
            ] {
                let mv = (var mv);
                let int_zero_term = (decl core.int_zero);
                let one = (decl core.int_one);
                let quotient = (call div_ops.int_quot, (var x), mv);
                let remainder_term = (call div_ops.int_rem, (var x), mv);
                let qm1_p1 = (call core.int_add, (call core.int_sub, quotient, one), one);
                let qd = (call core.int_mul, quotient, mv);
                let qdr = (call core.int_add, qd, remainder_term);
                let integer_sum_0 = (call core.int_add, qd, int_zero_term);
                let nk = (call core.int_negsucc, (var k));
                let nsk = (call core.int_nonneg, (call core.nat_succ, (var k)));
                let nk_pos = (call core.int_nonneg, (var k));
                let z1 = (call core.int_add, int_zero_term, one);
                let e_z1 = (cong int_type, int_type, (lam [_t: int_type] (call core.int_add, (var _t), (shift nk_pos, 0, 1))), z1, one,
                    (call order_laws.int_add_zero_left, one));
                let z_lt_nsk = (pair (var k),
                    (trans int_type, (call core.int_add, z1, nk_pos), (call core.int_add, one, nk_pos), nsk, e_z1,
                        (call order_laws.int_add_nonneg_add, (call core.nat_succ, (decl core.nat_zero)), (var k))));
                let nk_lt_z = (call order_laws.int_lt_subst_right, nk, (call core.int_neg, int_zero_term), int_zero_term,
                    (decl order_laws.int_negate_zero),
                    (call order_laws.int_negate_order, int_zero_term, nsk, z_lt_nsk));
                let r_lt_z = (call order_laws.int_lt_subst_left, nk, remainder_term, int_zero_term,
                    (sym int_type, remainder_term, nk, (var hr)), nk_lt_z);
                let r1 = (call core.int_add, remainder_term, one);
                let qd_r1_le = (call order_laws.int_add_monotone_both, qd, qd, r1, int_zero_term, (call order_laws.int_le_refl, qd),
                    (call order_laws.int_lt_to_add_one_le, remainder_term, int_zero_term, r_lt_z));
                let qdr_1 = (call core.int_add, qdr, one);
                let qd_r1 = (call core.int_add, qd, r1);
                let qdr1_le_qd0 = (call order_laws.int_le_subst_left, qd_r1, qdr_1, integer_sum_0,
                    (sym int_type, qdr_1, qd_r1, (call order_laws.int_add_assoc, qd, remainder_term, one)),
                    qd_r1_le);
                let qdr_lt_qd = (call order_laws.int_add_one_le_to_lt, qdr, qd,
                    (call order_laws.int_le_subst_right, qdr_1, integer_sum_0, qd, (call order_laws.int_add_zero_right, qd), qdr1_le_qd0));
                let qd_eq_target = (cong int_type, int_type, (lam [_t: int_type] (call core.int_mul, (var _t), (shift mv, 0, 1))), quotient, qm1_p1,
                    (sym int_type, qm1_p1, quotient, (call order_laws.int_add_cancel_sub, quotient, one)));
                (call order_laws.int_lt_subst_right, (var x), qd, (call core.int_mul, qm1_p1, mv), qd_eq_target,
                    (call order_laws.int_lt_subst_left, qdr, (var x), qd, (call dl.int_quot_rem_eq, (var x), mv), qdr_lt_qd))
            });
            (apply (apply irec, motive, nonneg_branch, negsucc_branch, remainder_term), (refl int_type, remainder_term))
        }
    }?;

    // 1. int_floor_div_lower : Π(x mv k : Int). int_lt int_zero mv -> int_le (int_mul k mv) x -> int_le k (int_floor_div x mv)
    let int_floor_div_lower = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        [x: int_type, mv: int_type, k: int_type]
        => (arrow (call core.int_lt, (decl core.int_zero), (var mv)),
            (call core.int_le, (call core.int_mul, (var k), (var mv)), (var x)),
            (call core.int_le, (var k), (call div_ops.int_floor_div, (var x), (var mv))))
        := {
            let int_zero_term = (decl core.int_zero);
            (lam [
                hd: (call core.int_lt, int_zero_term, (var mv)),
                h_le: (call core.int_le, (call core.int_mul, (var k), (var mv)), (var x)),
            ] {
                let value_term = (var x);
                let mv = (var mv);
                let step_nat = (var k);
                let fd = (call div_ops.int_floor_div, value_term, mv);
                let target = (call core.int_le, step_nat, fd);
                (expr int_le_or_lt_elim(
                                            builder,
                                            core,
                                            order_laws,
                                            step_nat,
                                            fd,
                                            target,
                                            |_builder, le| le,
                                            |builder, fd_lt_k| {
                                                let value_term = kernel_term!(builder, (var x));
                                                let mv = kernel_term!(builder, (var mv));
                                                let step_nat = kernel_term!(builder, (var k));
                                                let hd = kernel_term!(builder, (var hd));
                                                let h_le = kernel_term!(builder, (var h_le));
                                                let int_zero_term = kernel_term!(builder, (decl core.int_zero));
                                                let one = kernel_term!(builder, (decl core.int_one));
                                                let fd = kernel_term!(builder, (call div_ops.int_floor_div, value_term, mv));
                                                let fd1 = kernel_term!(builder, (call core.int_add, fd, one));
                                                let fd1_le_k = kernel_term!(builder, (call order_laws.int_lt_to_add_one_le, fd, step_nat, fd_lt_k));
                                                let z_le_d = kernel_term!(builder, (call order_laws.int_lt_to_le, int_zero_term, mv, hd));
                                                let fd1_d_le_kd = kernel_term!(builder, (call mul_laws.int_mul_le_mono_right, fd1, step_nat, mv, z_le_d, fd1_le_k));
                                                let fd1_d = kernel_term!(builder, (call core.int_mul, fd1, mv));
                                                let kd = kernel_term!(builder, (call core.int_mul, step_nat, mv));
                                                let fd1_d_le_x = kernel_term!(builder, (call order_laws.int_le_trans, fd1_d, kd, value_term, fd1_d_le_kd, h_le));
                                                let x_lt_fd1_d = kernel_term!(builder, (call int_floor_div_lt_succ_mul, value_term, mv, hd));
                                                let absurd_lt = kernel_term!(builder, (call order_laws.int_lt_le_trans, value_term, fd1_d, value_term, x_lt_fd1_d, fd1_d_le_x));
                                                let absurd = kernel_term!(builder, (call order_laws.int_lt_irrefl, value_term, absurd_lt));
                                                kernel_term!(builder, (empty_eliminate (call core.int_le, step_nat, fd), absurd))
                                            },
                                        ))
            })
        }
    }?;

    // 2. int_floor_div_upper : Π(x mv k : Int). int_lt int_zero mv -> int_lt x (int_mul (int_add k int_one) mv) -> int_le (int_floor_div x mv) k
    let int_floor_div_upper = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        [x: int_type, mv: int_type, k: int_type]
        => (arrow (call core.int_lt, (decl core.int_zero), (var mv)),
            (call core.int_lt, (var x), (call core.int_mul, (call core.int_add, (var k), (decl core.int_one)), (var mv))),
            (call core.int_le, (call div_ops.int_floor_div, (var x), (var mv)), (var k)))
        := {
            let int_zero_term = (decl core.int_zero);
            let one = (decl core.int_one);
            (lam [
                hd: (call core.int_lt, int_zero_term, (var mv)),
                h_lt: (call core.int_lt, (var x), (call core.int_mul, (call core.int_add, (var k), one), (var mv))),
            ] {
                let value_term = (var x);
                let mv = (var mv);
                let step_nat = (var k);
                let fd = (call div_ops.int_floor_div, value_term, mv);
                let target = (call core.int_le, fd, step_nat);
                (expr int_le_or_lt_elim(
                                            builder,
                                            core,
                                            order_laws,
                                            fd,
                                            step_nat,
                                            target,
                                            |_builder, le| le,
                                            |builder, k_lt_fd| {
                                                let value_term = kernel_term!(builder, (var x));
                                                let mv = kernel_term!(builder, (var mv));
                                                let step_nat = kernel_term!(builder, (var k));
                                                let hd = kernel_term!(builder, (var hd));
                                                let h_lt = kernel_term!(builder, (var h_lt));
                                                let int_zero_term = kernel_term!(builder, (decl core.int_zero));
                                                let one = kernel_term!(builder, (decl core.int_one));
                                                let fd = kernel_term!(builder, (call div_ops.int_floor_div, value_term, mv));
                                                let k1 = kernel_term!(builder, (call core.int_add, step_nat, one));
                                                let k1_le_fd = kernel_term!(builder, (call order_laws.int_lt_to_add_one_le, step_nat, fd, k_lt_fd));
                                                let z_le_d = kernel_term!(builder, (call order_laws.int_lt_to_le, int_zero_term, mv, hd));
                                                let k1_d_le_fd_d = kernel_term!(builder, (call mul_laws.int_mul_le_mono_right, k1, fd, mv, z_le_d, k1_le_fd));
                                                let k1_d = kernel_term!(builder, (call core.int_mul, k1, mv));
                                                let fd_d = kernel_term!(builder, (call core.int_mul, fd, mv));
                                                let fd_d_le_x = kernel_term!(builder, (call int_floor_div_mul_le, value_term, mv, hd));
                                                let k1_d_le_x = kernel_term!(builder, (call order_laws.int_le_trans, k1_d, fd_d, value_term, k1_d_le_fd_d, fd_d_le_x));
                                                let absurd_lt = kernel_term!(builder, (call order_laws.int_lt_le_trans, value_term, k1_d, value_term, h_lt, k1_d_le_x));
                                                let absurd = kernel_term!(builder, (call order_laws.int_lt_irrefl, value_term, absurd_lt));
                                                kernel_term!(builder, (empty_eliminate (call core.int_le, fd, step_nat), absurd))
                                            },
                                        ))
            })
        }
    }?;

    Some(IntegerFloorDivLaws {
        int_floor_div_lower,
        int_floor_div_upper,
    })
}
