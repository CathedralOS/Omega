// Emits `nat_add` identities, `nat_div_rem_spec`, `int_quot_rem_eq`, remainder sign
// laws, and dividend-magnitude bounds (`DivCoreRemLaws`).

use super::*;

pub(super) struct DivCoreRemLaws {
    pub(super) nat_add_zero_right: u32,
    pub(super) nat_add_succ_right: u32,
    pub(super) nat_add_comm: u32,
    pub(super) nat_div_rem_spec: u32, // `q * d + r = a` for unary rollover `nat_div`/`nat_rem`.
    pub(super) int_quot_rem_eq: u32,  // `int_quot a b * b + int_rem a b = a` for all `a, b`.
    pub(super) int_rem_nonneg: u32,   // `0 <= a -> 0 <= int_rem a b`.
    pub(super) int_rem_nonpos: u32,   // `a <= 0 -> int_rem a b <= 0`.
    pub(super) nat_rem_le_dividend: u32,
    pub(super) int_rem_le_upper: u32,
    pub(super) int_rem_ge_lower: u32,
    pub(super) nat_div_le_dividend: u32,
    pub(super) int_quot_le_dividend: u32,
    pub(super) int_quot_lt_dividend: u32,
}

pub(super) fn emit_core_rem_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    cmp: IntegerCompareOps,
    div_ops: IntegerDivOps,
) -> Option<DivCoreRemLaws> {
    // 1. nat_add_zero_right : Π(a : Nat). Id Nat (nat_add a 0) a
    let nat_add_zero_right = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [a: nat_type] (id nat_type, (call core.nat_add, (var a), (decl core.nat_zero)), (var a)))
        := {
            let motive = (lam [a: nat_type] (id nat_type, (call core.nat_add, (var a), (decl core.nat_zero)), (var a)));
            let nat_zero_term = (refl nat_type, (decl core.nat_zero));
            let succ_case = (lam [k: nat_type, ih: (id nat_type, (call core.nat_add, (var k), (decl core.nat_zero)), (var k))]
                (cong nat_type, nat_type, (decl core.nat_succ), (call core.nat_add, (var k), (decl core.nat_zero)), (var k),
                    (var ih)));
            (lam [a: nat_type] (apply nrec, motive, nat_zero_term, succ_case, (var a)))
        }
    }?;

    // 2. nat_add_succ_right : Π(a b : Nat). Id Nat (nat_add a (S b)) (S (nat_add a b))
    let nat_add_succ_right = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        [a: nat_type, b: nat_type]
        => (id nat_type, (call core.nat_add, (var a), (call core.nat_succ, (var b))),
            (call core.nat_succ, (call core.nat_add, (var a), (var b))))
        := {
            let bb = (var b);
            let motive = (lam [k: nat_type] {
                let bb1 = (shift bb, 0, 1);
                (id nat_type, (call core.nat_add, (var k), (call core.nat_succ, bb1)),
                    (call core.nat_succ, (call core.nat_add, (var k), bb1)))
            });
            let succ_case = (lam [k: nat_type] {
                let bb1 = (shift bb, 0, 1);
                let induction_hypothesis_type = (id nat_type, (call core.nat_add, (var k), (call core.nat_succ, bb1)),
                    (call core.nat_succ, (call core.nat_add, (var k), bb1)));
                (lam [ih: induction_hypothesis_type] {
                    let bb2 = (shift bb, 0, 2);
                    (cong nat_type, nat_type, (decl core.nat_succ), (call core.nat_add, (var k), (call core.nat_succ, bb2)),
                        (call core.nat_succ, (call core.nat_add, (var k), bb2)), (var ih))
                })
            });
            (apply nrec, motive, (refl nat_type, (call core.nat_succ, bb)), succ_case, (var a))
        }
    }?;

    // 3. nat_add_comm : Π(a b : Nat). Id Nat (nat_add a b) (nat_add b a)
    let nat_add_comm = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        [a: nat_type, b: nat_type]
        => (id nat_type, (call core.nat_add, (var a), (var b)), (call core.nat_add, (var b), (var a)))
        := {
            let bb = (var b);
            let motive = (lam [k: nat_type] {
                let bb1 = (shift bb, 0, 1);
                (id nat_type, (call core.nat_add, (var k), bb1), (call core.nat_add, bb1, (var k)))
            });
            let succ_case = (lam [k: nat_type] {
                let bb1 = (shift bb, 0, 1);
                (lam [ih: (id nat_type, (call core.nat_add, (var k), bb1), (call core.nat_add, bb1, (var k)))] {
                    let bb2 = (shift bb, 0, 2);
                    let e1 = (cong nat_type, nat_type, (decl core.nat_succ), (call core.nat_add, (var k), bb2),
                        (call core.nat_add, bb2, (var k)), (var ih));
                    let e2 = (sym nat_type, (call core.nat_add, bb2, (call core.nat_succ, (var k))),
                        (call core.nat_succ, (call core.nat_add, bb2, (var k))),
                        (call nat_add_succ_right, bb2, (var k)));
                    (trans nat_type, (call core.nat_succ, (call core.nat_add, (var k), bb2)),
                        (call core.nat_succ, (call core.nat_add, bb2, (var k))),
                        (call core.nat_add, bb2, (call core.nat_succ, (var k))), e1, e2)
                })
            });
            (apply nrec, motive,
                (sym nat_type, (call core.nat_add, bb, (decl core.nat_zero)), bb, (call nat_add_zero_right, bb)),
                succ_case, (var a))
        }
    }?;

    // 4. nat_div_rem_spec : Π(a b : Nat). Id Nat (nat_add (nat_mul (nat_div a b) b) (nat_rem a b)) a
    let nat_div_rem_spec = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        [a: nat_type, b: nat_type]
        => (id nat_type,
            (call core.nat_add, (call core.nat_mul, (call div_ops.nat_div, (var a), (var b)), (var b)),
                (call div_ops.nat_rem, (var a), (var b))),
            (var a))
        := {
            let bb = (var b);
            let motive = (lam [k: nat_type] {
                let bb1 = (shift bb, 0, 1);
                (id nat_type,
                    (call core.nat_add, (call core.nat_mul, (call div_ops.nat_div, (var k), bb1), bb1),
                        (call div_ops.nat_rem, (var k), bb1)),
                    (var k))
            });
            let succ_case = (lam [k: nat_type] {
                let bb1 = (shift bb, 0, 1);
                let induction_hypothesis_type = (id nat_type,
                    (call core.nat_add, (call core.nat_mul, (call div_ops.nat_div, (var k), bb1), bb1),
                        (call div_ops.nat_rem, (var k), bb1)),
                    (var k));
                (lam [ih: induction_hypothesis_type] {
                    let step_nat = (var k);
                    let bb2 = (shift bb, 0, 2);
                    let quotient = (call div_ops.nat_div, step_nat, bb2);
                    let sr = (call core.nat_succ, (call div_ops.nat_rem, step_nat, bb2));
                    let sq = (call core.nat_succ, quotient);
                    let eq_bool = (call cmp.nat_eq_bool, sr, bb2);
                    let cm_n = (lam [_: two] nat_type);
                    let case_motive = (lam [t: two] {
                        let cm1 = (shift cm_n, 0, 1);
                        let goal = (id nat_type,
                            (call core.nat_add,
                                (call core.nat_mul, (case_two cm1, (shift quotient, 0, 1), (shift sq, 0, 1), (var t)), (shift bb2, 0, 1)),
                                (case_two cm1, (shift sr, 0, 1), (decl core.nat_zero), (var t))),
                            (call core.nat_succ, (shift step_nat, 0, 1)));
                        (arrow (id two, (shift eq_bool, 0, 1), (var t)), goal)
                    });
                    let zero_branch = (lam [_h: (id two, eq_bool, (two_zero))] {
                        let bb3 = (shift bb2, 0, 1);
                        let remainder_term = (call div_ops.nat_rem, (var k), bb3);
                        let qb = (call core.nat_mul, (call div_ops.nat_div, (var k), bb3), bb3);
                        (trans nat_type, (call core.nat_add, qb, (call core.nat_succ, remainder_term)),
                            (call core.nat_succ, (call core.nat_add, qb, remainder_term)),
                            (call core.nat_succ, (var k)), (call nat_add_succ_right, qb, remainder_term),
                            (cong nat_type, nat_type, (decl core.nat_succ), (call core.nat_add, qb, remainder_term), (var k), (var ih)))
                    });
                    let one_branch = (lam [h: (id two, eq_bool, (two_one))] {
                        let bb3 = (shift bb2, 0, 1);
                        let remainder_term = (call div_ops.nat_rem, (var k), bb3);
                        let sr = (call core.nat_succ, remainder_term);
                        let qb = (call core.nat_mul, (call div_ops.nat_div, (var k), bb3), bb3);
                        let b_plus_qb = (call core.nat_add, bb3, qb);
                        let congruence_proof_3 = (cong nat_type, nat_type, (lam [_z: nat_type] (call core.nat_add, (shift qb, 0, 1), (var _z))), bb3, sr,
                            (sym nat_type, sr, bb3, (call cmp.nat_eq_bool_true_to_eq, sr, bb3, (var h))));
                        (trans_chain nat_type, (call core.nat_add, b_plus_qb, (decl core.nat_zero)),
                            [b_plus_qb, (call nat_add_zero_right, b_plus_qb)],
                            [(call core.nat_add, qb, bb3), (call nat_add_comm, bb3, qb)],
                            [(call core.nat_add, qb, sr), congruence_proof_3],
                            [(call core.nat_succ, (call core.nat_add, qb, remainder_term)), (call nat_add_succ_right, qb, remainder_term)],
                            [(call core.nat_succ, (var k)), (cong nat_type, nat_type, (decl core.nat_succ), (call core.nat_add, qb, remainder_term), (var k), (var ih))])
                    });
                    (apply (case_two case_motive, zero_branch, one_branch, eq_bool), (refl two, eq_bool))
                })
            });
            (apply nrec, motive, (refl nat_type, (decl core.nat_zero)), succ_case, (var a))
        }
    }?;

    // 5. int_quot_rem_eq : Π(a b : Int). Id Int (int_add (int_mul (int_quot a b) b) (int_rem a b)) a
    let int_quot_rem_eq = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, b: int_type]
        => (id int_type,
            (call core.int_add, (call core.int_mul, (call div_ops.int_quot, (var a), (var b)), (var b)),
                (call div_ops.int_rem, (var a), (var b))),
            (var a))
        := {
            let bb = (var b);
            let motive_a = (lam [x: int_type] {
                let bb1 = (shift bb, 0, 1);
                (id int_type,
                    (call core.int_add, (call core.int_mul, (call div_ops.int_quot, (var x), bb1), bb1),
                        (call div_ops.int_rem, (var x), bb1)),
                    (var x))
            });
            let a_nonneg = (lam [na: nat_type] {
                let na = (var na);
                let motive_b = (lam [y: int_type] {
                    let nna = (call core.int_nonneg, (shift na, 0, 1));
                    (id int_type,
                        (call core.int_add, (call core.int_mul, (call div_ops.int_quot, nna, (var y)), (var y)),
                            (call div_ops.int_rem, nna, (var y))),
                        nna)
                });
                let b_nonneg = (lam [nb: nat_type] {
                    let na1 = (shift na, 0, 1);
                    let nb = (var nb);
                    (expr nonneg_div_rem_int(builder, core, order_laws, mul_laws, div_ops, nat_div_rem_spec, na1, nb))
                });
                let b_negsucc = (lam [nb: nat_type] {
                    let na1 = (shift na, 0, 1);
                    let snb = (call core.nat_succ, (var nb));
                    let nq = (call core.int_nonneg, (call div_ops.nat_div, na1, snb));
                    let nr = (call core.int_nonneg, (call div_ops.nat_rem, na1, snb));
                    let nsnb = (call core.int_nonneg, snb);
                    let neg_q = (call core.int_neg, nq);
                    let integer_product_0 = (call core.int_mul, neg_q, (call core.int_neg, nsnb));
                    let integer_product_3 = (call core.int_mul, nq, nsnb);
                    let congruence_proof_2 = (cong int_type, int_type, (decl core.int_neg), (call core.int_mul, neg_q, nsnb), (call core.int_neg, integer_product_3),
                        (expr int_mul_neg_left(builder, core, mul_laws, nq, nsnb)));
                    let e1 = (cong int_type, int_type, (lam [_z: int_type] (call core.int_add, (var _z), (shift nr, 0, 1))), integer_product_0, integer_product_3,
                        (trans_chain int_type, integer_product_0,
                            [(call core.int_neg, (call core.int_mul, neg_q, nsnb)), (call mul_laws.int_mul_neg_right, neg_q, nsnb)],
                            [(call core.int_neg, (call core.int_neg, (call core.int_mul, nq, nsnb))), congruence_proof_2],
                            [integer_product_3, (call order_laws.int_neg_neg, integer_product_3)]));
                    let e2 = (expr nonneg_div_rem_int(builder, core, order_laws, mul_laws, div_ops, nat_div_rem_spec, na1, snb));
                    (trans int_type, (call core.int_add, integer_product_0, nr), (call core.int_add, integer_product_3, nr), (call core.int_nonneg, na1), e1, e2)
                });
                (apply irec, motive_b, b_nonneg, b_negsucc, (shift bb, 0, 1))
            });
            let a_negsucc = (lam [na: nat_type] {
                let na = (var na);
                let motive_b = (lam [y: int_type] {
                    let nna = (call core.int_negsucc, (shift na, 0, 1));
                    (id int_type,
                        (call core.int_add, (call core.int_mul, (call div_ops.int_quot, nna, (var y)), (var y)),
                            (call div_ops.int_rem, nna, (var y))),
                        nna)
                });
                let b_nonneg = (lam [nb: nat_type] {
                    let nb = (var nb);
                    let sna = (call core.nat_succ, (shift na, 0, 1));
                    let nq = (call core.int_nonneg, (call div_ops.nat_div, sna, nb));
                    let nnb = (call core.int_nonneg, nb);
                    let nr = (call core.int_nonneg, (call div_ops.nat_rem, sna, nb));
                    let mul_pos = (call core.int_mul, nq, nnb);
                    let neg_q = (call core.int_neg, nq);
                    let neg_r = (call core.int_neg, nr);
                    let s1 = (call core.int_add, (call core.int_neg, mul_pos), neg_r);
                    let s2 = (call core.int_neg, (call core.int_add, mul_pos, nr));
                    let e1 = (cong int_type, int_type, (lam [_z: int_type] (call core.int_add, (var _z), (shift neg_r, 0, 1))),
                        (call core.int_mul, neg_q, nnb), (call core.int_neg, mul_pos),
                        (expr int_mul_neg_left(builder, core, mul_laws, nq, nnb)));
                    let congruence_proof_3 = (cong int_type, int_type, (decl core.int_neg), (call core.int_add, mul_pos, nr), (call core.int_nonneg, sna),
                        (expr nonneg_div_rem_int(builder, core, order_laws, mul_laws, div_ops, nat_div_rem_spec, sna, nb)));
                    (trans_chain int_type, (call core.int_add, (call core.int_mul, neg_q, nnb), neg_r), [s1, e1],
                        [s2, (sym int_type, s2, s1, (call order_laws.int_neg_add, mul_pos, nr))],
                        [(call core.int_neg, (call core.int_nonneg, sna)), congruence_proof_3])
                });
                let b_negsucc = (lam [nb: nat_type] {
                    let sna = (call core.nat_succ, (shift na, 0, 1));
                    let snb = (call core.nat_succ, (var nb));
                    let nq = (call core.int_nonneg, (call div_ops.nat_div, sna, snb));
                    let nsnb = (call core.int_nonneg, snb);
                    let nr = (call core.int_nonneg, (call div_ops.nat_rem, sna, snb));
                    let mul_pos = (call core.int_mul, nq, nsnb);
                    let neg_nsnb = (call core.int_neg, nsnb);
                    let neg_r = (call core.int_neg, nr);
                    let s1 = (call core.int_add, (call core.int_neg, mul_pos), neg_r);
                    let s2 = (call core.int_neg, (call core.int_add, mul_pos, nr));
                    let e1 = (cong int_type, int_type, (lam [_z: int_type] (call core.int_add, (var _z), (shift neg_r, 0, 1))),
                        (call core.int_mul, nq, neg_nsnb), (call core.int_neg, mul_pos),
                        (call mul_laws.int_mul_neg_right, nq, nsnb));
                    let congruence_proof_3 = (cong int_type, int_type, (decl core.int_neg), (call core.int_add, mul_pos, nr), (call core.int_nonneg, sna),
                        (expr nonneg_div_rem_int(builder, core, order_laws, mul_laws, div_ops, nat_div_rem_spec, sna, snb)));
                    (trans_chain int_type, (call core.int_add, (call core.int_mul, nq, neg_nsnb), neg_r), [s1, e1],
                        [s2, (sym int_type, s2, s1, (call order_laws.int_neg_add, mul_pos, nr))],
                        [(call core.int_neg, (call core.int_nonneg, sna)), congruence_proof_3])
                });
                (apply irec, motive_b, b_nonneg, b_negsucc, (shift bb, 0, 1))
            });
            (apply irec, motive_a, a_nonneg, a_negsucc, (var a))
        }
    }?;

    // 6. int_rem_nonneg : Π(a b : Int). int_le int_zero a -> int_le int_zero (int_rem a b)
    let int_rem_nonneg = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, b: int_type]
        => (arrow (call core.int_le, (decl core.int_zero), (var a)),
            (call core.int_le, (decl core.int_zero), (call div_ops.int_rem, (var a), (var b))))
        := {
            let bb = (var b);
            let motive = (lam [x: int_type]
                (arrow (call core.int_le, (decl core.int_zero), (var x)),
                    (call core.int_le, (decl core.int_zero), (call div_ops.int_rem, (var x), (shift bb, 0, 1)))));
            let nonneg = (lam [na: nat_type, _h: (call core.int_le, (decl core.int_zero), (call core.int_nonneg, (var na)))] {
                let remainder_term = (call div_ops.nat_rem, (var na), (call div_ops.int_abs_nat, (shift bb, 0, 2)));
                (expr zero_le_nonneg(builder, core, order_laws, remainder_term))
            });
            let negsucc = (lam [na: nat_type, h: (call core.int_le, (decl core.int_zero), (call core.int_negsucc, (var na)))] {
                let na = (var na);
                let hypothesis = (var h);
                let absurd = (expr zero_le_negsucc_absurd(builder, core, order_laws, na, hypothesis));
                (empty_eliminate
                    (call core.int_le, (decl core.int_zero), (call div_ops.int_rem, (call core.int_negsucc, na), (shift bb, 0, 2))),
                    absurd)
            });
            (apply irec, motive, nonneg, negsucc, (var a))
        }
    }?;

    // 7. int_rem_nonpos : Π(a b : Int). int_le a int_zero -> int_le (int_rem a b) int_zero
    let int_rem_nonpos = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, b: int_type]
        => (arrow (call core.int_le, (var a), (decl core.int_zero)),
            (call core.int_le, (call div_ops.int_rem, (var a), (var b)), (decl core.int_zero)))
        := {
            let bb = (var b);
            let motive = (lam [x: int_type]
                (arrow (call core.int_le, (var x), (decl core.int_zero)),
                    (call core.int_le, (call div_ops.int_rem, (var x), (shift bb, 0, 1)), (decl core.int_zero))));
            let nonneg = (lam [na: nat_type, h: (call core.int_le, (call core.int_nonneg, (var na)), (decl core.int_zero))] {
                let na = (var na);
                let bb2 = (shift bb, 0, 2);
                let int_zero_term = (decl core.int_zero);
                let nna = (call core.int_nonneg, na);
                let ge_z = (expr zero_le_nonneg(builder, core, order_laws, na));
                (transport int_type,
                    (lam [_x: int_type]
                        (call core.int_le, (call div_ops.int_rem, (var _x), (shift bb2, 0, 1)), (decl core.int_zero))),
                    int_zero_term, nna,
                    (sym int_type, nna, int_zero_term, (call order_laws.int_le_antisym, nna, int_zero_term, (var h), ge_z)),
                    (call order_laws.int_le_refl, int_zero_term))
            });
            let negsucc = (lam [na: nat_type, _h: (call core.int_le, (call core.int_negsucc, (var na)), (decl core.int_zero))] {
                let remainder_term = (call div_ops.nat_rem, (call core.nat_succ, (var na)), (call div_ops.int_abs_nat, (shift bb, 0, 2)));
                (expr neg_nonneg_le_zero(builder, core, order_laws, remainder_term))
            });
            (apply irec, motive, nonneg, negsucc, (var a))
        }
    }?;

    // 8. nat_rem_le_dividend : Π(a b : Nat). int_le (NonNeg (nat_rem a b)) (NonNeg a)
    let nat_rem_le_dividend = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        [a: nat_type, b: nat_type]
        => (call core.int_le, (call core.int_nonneg, (call div_ops.nat_rem, (var a), (var b))),
            (call core.int_nonneg, (var a)))
        := {
            let remainder_term = (call div_ops.nat_rem, (var a), (var b));
            let qb = (call core.nat_mul, (call div_ops.nat_div, (var a), (var b)), (var b));
            let nr = (call core.int_nonneg, remainder_term);
            let nqb = (call core.int_nonneg, qb);
            let na = (call core.int_nonneg, (var a));
            let congruence_proof_3 = (cong nat_type, int_type, (decl core.int_nonneg), (call core.nat_add, qb, remainder_term), (var a),
                (call nat_div_rem_spec, (var a), (var b)));
            (ascribe (call core.int_le, nr, na),
                (pair qb,
                    (trans_chain int_type, (call core.int_add, nr, nqb),
                        [(call core.int_add, nqb, nr), (call order_laws.int_add_comm, nr, nqb)],
                        [(call core.int_nonneg, (call core.nat_add, qb, remainder_term)), (call order_laws.int_add_nonneg_add, qb, remainder_term)],
                        [na, congruence_proof_3])))
        }
    }?;

    // 9. int_rem_le_upper : Π(a b u : Int). int_le a u -> int_le int_zero u -> int_le (int_rem a b) u
    let int_rem_le_upper = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, b: int_type, u: int_type]
        => (arrow (call core.int_le, (var a), (var u)), (call core.int_le, (decl core.int_zero), (var u)),
            (call core.int_le, (call div_ops.int_rem, (var a), (var b)), (var u)))
        := {
            let bb = (var b);
            let upper_bound = (var u);
            let motive = (lam [x: int_type] {
                let u1 = (shift upper_bound, 0, 1);
                (arrow (call core.int_le, (var x), u1), (call core.int_le, (decl core.int_zero), u1),
                    (call core.int_le, (call div_ops.int_rem, (var x), (shift bb, 0, 1)), u1))
            });
            let nonneg = (lam [na: nat_type] {
                let int_zero_term = (decl core.int_zero);
                (lam [
                    h_au: (call core.int_le, (call core.int_nonneg, (var na)), (shift upper_bound, 0, 1)),
                    _h_0u: (call core.int_le, int_zero_term, (shift upper_bound, 0, 2)),
                ] {
                    let ad = (call div_ops.int_abs_nat, (shift bb, 0, 3));
                    (call order_laws.int_le_trans, (call core.int_nonneg, (call div_ops.nat_rem, (var na), ad)),
                        (call core.int_nonneg, (var na)), (shift upper_bound, 0, 3),
                        (call nat_rem_le_dividend, (var na), ad), (var h_au))
                })
            });
            let negsucc = (lam [na: nat_type] {
                let int_zero_term = (decl core.int_zero);
                (lam [
                    _h_au: (call core.int_le, (call core.int_negsucc, (var na)), (shift upper_bound, 0, 1)),
                    h_0u: (call core.int_le, int_zero_term, (shift upper_bound, 0, 2)),
                ] {
                    let remainder_term = (call div_ops.nat_rem, (call core.nat_succ, (var na)), (call div_ops.int_abs_nat, (shift bb, 0, 3)));
                    let rem_le_0 = (expr neg_nonneg_le_zero(builder, core, order_laws, remainder_term));
                    (call order_laws.int_le_trans, (call core.int_neg, (call core.int_nonneg, remainder_term)), (decl core.int_zero),
                        (shift upper_bound, 0, 3), rem_le_0, (var h_0u))
                })
            });
            (apply irec, motive, nonneg, negsucc, (var a))
        }
    }?;

    // 10. int_rem_ge_lower : Π(a b l : Int). int_le l a -> int_le l int_zero -> int_le l (int_rem a b)
    let int_rem_ge_lower = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, b: int_type, l: int_type]
        => (arrow (call core.int_le, (var l), (var a)), (call core.int_le, (var l), (decl core.int_zero)),
            (call core.int_le, (var l), (call div_ops.int_rem, (var a), (var b))))
        := {
            let bb = (var b);
            let lower_bound = (var l);
            let motive = (lam [x: int_type] {
                let l1 = (shift lower_bound, 0, 1);
                (arrow (call core.int_le, l1, (var x)), (call core.int_le, l1, (decl core.int_zero)),
                    (call core.int_le, l1, (call div_ops.int_rem, (var x), (shift bb, 0, 1))))
            });
            let nonneg = (lam [na: nat_type] {
                let int_zero_term = (decl core.int_zero);
                (lam [
                    _h_la: (call core.int_le, (shift lower_bound, 0, 1), (call core.int_nonneg, (var na))),
                    h_l0: (call core.int_le, (shift lower_bound, 0, 2), int_zero_term),
                ] {
                    let remainder_term = (call div_ops.nat_rem, (var na), (call div_ops.int_abs_nat, (shift bb, 0, 3)));
                    let z_le_rem = (expr zero_le_nonneg(
                                                builder,
                                                core,
                                                order_laws,
                                                remainder_term,
                                            ));
                    (call order_laws.int_le_trans, (shift lower_bound, 0, 3), (decl core.int_zero),
                        (call core.int_nonneg, remainder_term), (var h_l0), z_le_rem)
                })
            });
            let negsucc = (lam [na: nat_type] {
                let int_zero_term = (decl core.int_zero);
                (lam [
                    h_la: (call core.int_le, (shift lower_bound, 0, 1), (call core.int_negsucc, (var na))),
                    _h_l0: (call core.int_le, (shift lower_bound, 0, 2), int_zero_term),
                ] {
                    let sna = (call core.nat_succ, (var na));
                    let ad = (call div_ops.int_abs_nat, (shift bb, 0, 3));
                    let nr = (call core.int_nonneg, (call div_ops.nat_rem, sna, ad));
                    let nsna = (call core.int_nonneg, sna);
                    let r_le_sna = (call nat_rem_le_dividend, sna, ad);
                    let neg_le = (expr int_neg_le_antitone(
                                                builder, core, order_laws, nr, nsna, r_le_sna,
                                            ));
                    (call order_laws.int_le_trans, (shift lower_bound, 0, 3), (call core.int_negsucc, (var na)),
                        (call core.int_neg, nr), (var h_la), neg_le)
                })
            });
            (apply irec, motive, nonneg, negsucc, (var a))
        }
    }?;

    // 11. nat_div_le_dividend : Π(a d : Nat). int_le (NonNeg (nat_div a (S d))) (NonNeg a)
    let nat_div_le_dividend = define_theorem! { arena, declarations, |builder|
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        [a: nat_type, dd: nat_type]
        => (call core.int_le, (call core.int_nonneg, (call div_ops.nat_div, (var a), (call core.nat_succ, (var dd)))),
            (call core.int_nonneg, (var a)))
        := {
            let dividend = (var a);
            let sdd = (call core.nat_succ, (var dd));
            let quotient = (call div_ops.nat_div, dividend, sdd);
            let remainder_term = (call div_ops.nat_rem, dividend, sdd);
            let qd = (call core.nat_mul, quotient, (var dd));
            let sum_term = (call core.nat_add, qd, remainder_term);
            let nq = (call core.int_nonneg, quotient);
            let ndd = (call core.int_nonneg, (var dd));
            let nsdd = (call core.int_nonneg, sdd);
            let nqd = (call core.int_nonneg, qd);
            let nr = (call core.int_nonneg, remainder_term);
            let nw = (call core.int_nonneg, sum_term);
            let na = (call core.int_nonneg, dividend);
            let s1 = (call core.int_add, nq, (call core.int_add, nqd, nr));
            let s2 = (call core.int_add, (call core.int_add, nq, nqd), nr);
            let mul_q_dd = (call core.int_mul, nq, ndd);
            let add_nr_r = (lam [_z: int_type] (call core.int_add, (var _z), (shift nr, 0, 1)));
            let e1 = (cong int_type, int_type, (lam [_z: int_type] (call core.int_add, (shift nq, 0, 1), (var _z))), nw,
                (call core.int_add, nqd, nr),
                (sym int_type, (call core.int_add, nqd, nr), nw, (call order_laws.int_add_nonneg_add, qd, remainder_term)));
            let congruence_proof_3 = (cong int_type, int_type, add_nr_r, (call core.int_add, nq, nqd), (call core.int_add, nqd, nq),
                (call order_laws.int_add_comm, nq, nqd));
            let e4 = (cong int_type, int_type, add_nr_r, (call core.int_add, nqd, nq), (call core.int_add, mul_q_dd, nq),
                (cong int_type, int_type, (lam [_z: int_type] (call core.int_add, (var _z), (shift nq, 0, 1))), nqd, mul_q_dd,
                    (sym int_type, mul_q_dd, nqd, (call mul_laws.int_mul_nonneg_nat, quotient, (var dd)))));
            let congruence_proof_5 = (cong int_type, int_type, add_nr_r, (call core.int_add, mul_q_dd, nq), (call core.int_mul, nq, nsdd),
                (sym int_type, (call core.int_mul, nq, nsdd), (call core.int_add, mul_q_dd, nq),
                    (call mul_laws.int_mul_succ_right, nq, ndd)));
            let e6 = (expr nonneg_div_rem_int(
                        builder,
                        core,
                        order_laws,
                        mul_laws,
                        div_ops,
                        nat_div_rem_spec,
                        dividend,
                        sdd,
                    ));
            (ascribe (call core.int_le, nq, na),
                (pair sum_term,
                    (trans_chain int_type, (call core.int_add, nq, nw), [s1, e1],
                        [s2, (sym int_type, s2, s1, (call order_laws.int_add_assoc, nq, nqd, nr))],
                        [(call core.int_add, (call core.int_add, nqd, nq), nr), congruence_proof_3],
                        [(call core.int_add, (call core.int_add, mul_q_dd, nq), nr), e4],
                        [(call core.int_add, (call core.int_mul, nq, nsdd), nr), congruence_proof_5], [na, e6])))
        }
    }?;

    // 12. int_quot_le_dividend : Π(a b : Int). int_le int_zero a -> int_lt int_zero b -> int_le (int_quot a b) a
    let int_quot_le_dividend = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        [a: int_type, b: int_type]
        => (arrow (call core.int_le, (decl core.int_zero), (var a)), (call core.int_lt, (decl core.int_zero), (var b)),
            (call core.int_le, (call div_ops.int_quot, (var a), (var b)), (var a)))
        := {
            let bb = (var b);
            let motive_a = (lam [x: int_type] {
                let bb1 = (shift bb, 0, 1);
                (arrow (call core.int_le, (decl core.int_zero), (var x)), (call core.int_lt, (decl core.int_zero), bb1),
                    (call core.int_le, (call div_ops.int_quot, (var x), bb1), (var x)))
            });
            let a_nonneg = (lam [na: nat_type] {
                let bb1 = (shift bb, 0, 1);
                (lam [_ha: (call core.int_le, (decl core.int_zero), (call core.int_nonneg, (var na)))] {
                    let na = (var na);
                    let motive_b = (lam [y: int_type] {
                        let nna = (call core.int_nonneg, (shift na, 0, 1));
                        (arrow (call core.int_lt, (decl core.int_zero), (var y)),
                            (call core.int_le, (call div_ops.int_quot, nna, (var y)), nna))
                    });
                    let b_nonneg = (lam [nb: nat_type] {
                        let na1 = (shift na, 0, 1);
                        let motive_nb = (lam [k: nat_type] {
                            let na2 = (shift na1, 0, 1);
                            (arrow (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (var k))),
                                (call core.int_le, (call core.int_nonneg, (call div_ops.nat_div, na2, (var k))), (call core.int_nonneg, na2)))
                        });
                        let nb_z = (lam [hb: (call core.int_lt, (decl core.int_zero), (decl core.int_zero))] {
                            let na2 = (shift na1, 0, 1);
                            let target = (call core.int_le, (call core.int_nonneg, (call div_ops.nat_div, na2, (decl core.nat_zero))),
                                (call core.int_nonneg, na2));
                            (empty_eliminate target, (call order_laws.int_lt_irrefl, (decl core.int_zero), (var hb)))
                        });
                        let nb_s = (lam [dd: nat_type] {
                            let na2 = (shift na1, 0, 1);
                            let induction_hypothesis_type = (arrow (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (var dd))),
                                (call core.int_le, (call core.int_nonneg, (call div_ops.nat_div, na2, (var dd))), (call core.int_nonneg, na2)));
                            (lam [
                                _ih: induction_hypothesis_type,
                                _hb: (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (call core.nat_succ, (var dd)))),
                            ]
                                (call nat_div_le_dividend, (shift na1, 0, 3), (var dd)))
                        });
                        (apply nrec, motive_nb, nb_z, nb_s, (var nb))
                    });
                    let b_negsucc = (lam [nb: nat_type] {
                        let na1 = (shift na, 0, 1);
                        (lam [hb: (call core.int_lt, (decl core.int_zero), (call core.int_negsucc, (var nb)))] {
                            let nb = (var nb);
                            let nnb = (call core.int_negsucc, nb);
                            let le_z = (call order_laws.int_lt_to_le, (decl core.int_zero), nnb, (var hb));
                            let absurd = (expr zero_le_negsucc_absurd(builder, core, order_laws, nb, le_z));
                            let nna = (call core.int_nonneg, (shift na1, 0, 1));
                            (empty_eliminate (call core.int_le, (call div_ops.int_quot, nna, nnb), nna), absurd)
                        })
                    });
                    (apply irec, motive_b, b_nonneg, b_negsucc, (shift bb1, 0, 1))
                })
            });
            let a_negsucc = (lam [na: nat_type] {
                let bb1 = (shift bb, 0, 1);
                let int_zero_term = (decl core.int_zero);
                (lam [
                    ha: (call core.int_le, int_zero_term, (call core.int_negsucc, (var na))),
                    _hb: (call core.int_lt, int_zero_term, (shift bb1, 0, 1)),
                ] {
                    let na = (var na);
                    let ha = (var ha);
                    let absurd = (expr zero_le_negsucc_absurd(builder, core, order_laws, na, ha));
                    let nna = (call core.int_negsucc, na);
                    (empty_eliminate (call core.int_le, (call div_ops.int_quot, nna, (shift bb1, 0, 2)), nna), absurd)
                })
            });
            (apply irec, motive_a, a_nonneg, a_negsucc, (var a))
        }
    }?;

    // 13. int_quot_lt_dividend : Π(a b : Int). int_lt int_zero a -> int_lt int_one b -> int_lt (int_quot a b) a
    let int_quot_lt_dividend = define_theorem! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        [a: int_type, b: int_type]
        => (arrow (call core.int_lt, (decl core.int_zero), (var a)), (call core.int_lt, (decl core.int_one), (var b)),
            (call core.int_lt, (call div_ops.int_quot, (var a), (var b)), (var a)))
        := {
            let bb = (var b);
            let motive_a = (lam [x: int_type] {
                let bb1 = (shift bb, 0, 1);
                (arrow (call core.int_lt, (decl core.int_zero), (var x)), (call core.int_lt, (decl core.int_one), bb1),
                    (call core.int_lt, (call div_ops.int_quot, (var x), bb1), (var x)))
            });
            let a_nonneg = (lam [na: nat_type] {
                let bb1 = (shift bb, 0, 1);
                let motive_na = (lam [k: nat_type] {
                    let bb2 = (shift bb1, 0, 1);
                    let nk = (call core.int_nonneg, (var k));
                    (arrow (call core.int_lt, (decl core.int_zero), nk), (call core.int_lt, (decl core.int_one), bb2),
                        (call core.int_lt, (call div_ops.int_quot, nk, bb2), nk))
                });
                let na_z = (lam [
                    ha: (call core.int_lt, (decl core.int_zero), (decl core.int_zero)),
                    _hb: (call core.int_lt, (decl core.int_one), (shift bb1, 0, 1)),
                ] {
                    let int_zero_term = (decl core.int_zero);
                    (empty_eliminate (call core.int_lt, (call div_ops.int_quot, int_zero_term, (shift bb1, 0, 2)), int_zero_term),
                        (call order_laws.int_lt_irrefl, int_zero_term, (var ha)))
                });
                let na_s = (lam [a0: nat_type] {
                    let bb2 = (shift bb1, 0, 1);
                    let induction_hypothesis_type = (arrow (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (var a0))),
                        (call core.int_lt, (decl core.int_one), bb2),
                        (call core.int_lt, (call div_ops.int_quot, (call core.int_nonneg, (var a0)), bb2),
                            (call core.int_nonneg, (var a0))));
                    (lam [_ih: induction_hypothesis_type] {
                        let bb3 = (shift bb1, 0, 2);
                        (lam [
                            _ha: (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (call core.nat_succ, (var a0)))),
                        ] {
                            let a0 = (var a0);
                            let motive_b = (lam [y: int_type] {
                                let nsa0 = (call core.int_nonneg, (call core.nat_succ, (shift a0, 0, 1)));
                                (arrow (call core.int_lt, (decl core.int_one), (var y)),
                                    (call core.int_lt, (call div_ops.int_quot, nsa0, (var y)), nsa0))
                            });
                            let b_nonneg = (lam [nb: nat_type] {
                                let a01 = (shift a0, 0, 1);
                                let motive_nb = (lam [m: nat_type] {
                                    let sa0 = (call core.nat_succ, (shift a01, 0, 1));
                                    (arrow (call core.int_lt, (decl core.int_one), (call core.int_nonneg, (var m))),
                                        (call core.int_lt, (call core.int_nonneg, (call div_ops.nat_div, sa0, (var m))), (call core.int_nonneg, sa0)))
                                });
                                let nb_0 = (lam [hb: (call core.int_lt, (decl core.int_one), (decl core.int_zero))] {
                                    let int_zero_term = (decl core.int_zero);
                                    let le_01 = (expr zero_le_nonneg(
                                                    builder,
                                                    core,
                                                    order_laws,
                                                    kernel_term!(builder, (call core.nat_succ, (decl core.nat_zero))),
                                                ));
                                    let absurd = (call order_laws.int_lt_irrefl, int_zero_term,
                                        (call order_laws.int_le_lt_trans, int_zero_term, (decl core.int_one), int_zero_term, le_01, (var hb)));
                                    let sa0 = (call core.nat_succ, (shift a01, 0, 1));
                                    let target = (call core.int_lt, (call core.int_nonneg, (call div_ops.nat_div, sa0, (decl core.nat_zero))),
                                        (call core.int_nonneg, sa0));
                                    (empty_eliminate target, absurd)
                                });
                                let nb_s = (lam [m1: nat_type] {
                                    let sa0 = (call core.nat_succ, (shift a01, 0, 1));
                                    let function_type_1 = (arrow (call core.int_lt, (decl core.int_one), (call core.int_nonneg, (var m1))),
                                        (call core.int_lt, (call core.int_nonneg, (call div_ops.nat_div, sa0, (var m1))), (call core.int_nonneg, sa0)));
                                    (lam [_ih1: function_type_1] {
                                        let shifted_term_03 = (shift a01, 0, 2);
                                        let motive_m1 = (lam [dd: nat_type] {
                                            let sa0 = (call core.nat_succ, (shift shifted_term_03, 0, 1));
                                            let sdd = (call core.nat_succ, (var dd));
                                            (arrow (call core.int_lt, (decl core.int_one), (call core.int_nonneg, sdd)),
                                                (call core.int_lt, (call core.int_nonneg, (call div_ops.nat_div, sa0, sdd)), (call core.int_nonneg, sa0)))
                                        });
                                        let m1_0 = (lam [hb: (call core.int_lt, (decl core.int_one), (decl core.int_one))] {
                                            let sa0 = (call core.nat_succ, (shift shifted_term_03, 0, 1));
                                            let target = (call core.int_lt,
                                                (call core.int_nonneg, (call div_ops.nat_div, sa0, (call core.nat_succ, (decl core.nat_zero)))),
                                                (call core.int_nonneg, sa0));
                                            (empty_eliminate target, (call order_laws.int_lt_irrefl, (decl core.int_one), (var hb)))
                                        });
                                        let lambda_term_1 = (lam [d2: nat_type] {
                                            let sa0 = (call core.nat_succ, (shift shifted_term_03, 0, 1));
                                            let sd2 = (call core.nat_succ, (var d2));
                                            let function_type_2 = (arrow (call core.int_lt, (decl core.int_one), (call core.int_nonneg, sd2)),
                                                (call core.int_lt, (call core.int_nonneg, (call div_ops.nat_div, sa0, sd2)), (call core.int_nonneg, sa0)));
                                            (lam [
                                                _ih2: function_type_2,
                                                _hb: (call core.int_lt, (decl core.int_one),
                                                    (call core.int_nonneg, (call core.nat_succ, (call core.nat_succ, (var d2))))),
                                            ] {
                                                let d2 = (var d2);
                                                let shifted_term_06 = (shift shifted_term_03, 0, 3);
                                                let sa0 = (call core.nat_succ, shifted_term_06);
                                                let nsa0 = (call core.int_nonneg, sa0);
                                                let ssd2 = (call core.nat_succ, (call core.nat_succ, d2));
                                                let r_val = (call div_ops.nat_rem, sa0, ssd2);
                                                let eq_base = (expr nonneg_div_rem_int(
                                                                builder,
                                                                core,
                                                                order_laws,
                                                                mul_laws,
                                                                div_ops,
                                                                nat_div_rem_spec,
                                                                sa0,
                                                                ssd2,
                                                            ));
                                                let q_motive = (lam [qv: nat_type] {
                                                    let nsa0_1 = (shift nsa0, 0, 1);
                                                    let eq_ty = (id int_type,
                                                        (call core.int_add,
                                                            (call core.int_mul, (call core.int_nonneg, (var qv)), (call core.int_nonneg, (shift ssd2, 0, 1))),
                                                            (call core.int_nonneg, (shift r_val, 0, 1))),
                                                        nsa0_1);
                                                    (arrow eq_ty, (call core.int_lt, (call core.int_nonneg, (var qv)), nsa0_1))
                                                });
                                                let q_z = (lam [
                                                    _eq: (id int_type,
                                                        (call core.int_add, (call core.int_mul, (decl core.int_zero), (call core.int_nonneg, ssd2)),
                                                            (call core.int_nonneg, r_val)),
                                                        nsa0),
                                                ] {
                                                    let shifted_term_07 = (shift shifted_term_06, 0, 1);
                                                    let int_zero_term = (decl core.int_zero);
                                                    let one = (decl core.int_one);
                                                    let na0 = (call core.int_nonneg, shifted_term_07);
                                                    let nsa0 = (call core.int_nonneg, (call core.nat_succ, shifted_term_07));
                                                    let e1 = (cong int_type, int_type,
                                                        (lam [_x: int_type]
                                                            (call core.int_add, (var _x), (shift na0, 0, 1))),
                                                        (call core.int_add, int_zero_term, one), one,
                                                        (call order_laws.int_add_zero_left, one));
                                                    (ascribe (call core.int_lt, int_zero_term, nsa0),
                                                        (pair shifted_term_07,
                                                            (trans int_type, (call core.int_add, (call core.int_add, int_zero_term, one), na0),
                                                                (call core.int_add, one, na0), nsa0, e1,
                                                                (call order_laws.int_add_nonneg_add, (call core.nat_succ, (decl core.nat_zero)), shifted_term_07))))
                                                });
                                                let q_s = (lam [q0: nat_type] {
                                                    let nsa0_1 = (shift nsa0, 0, 1);
                                                    let induction_hypothesis_type = (arrow
                                                        (id int_type,
                                                            (call core.int_add,
                                                                (call core.int_mul, (call core.int_nonneg, (var q0)), (call core.int_nonneg, (shift ssd2, 0, 1))),
                                                                (call core.int_nonneg, (shift r_val, 0, 1))),
                                                            nsa0_1),
                                                        (call core.int_lt, (call core.int_nonneg, (var q0)), nsa0_1));
                                                    (lam [_ihq: induction_hypothesis_type] {
                                                        let heq_type = (id int_type,
                                                            (call core.int_add,
                                                                (call core.int_mul, (call core.int_nonneg, (call core.nat_succ, (var q0))),
                                                                    (call core.int_nonneg, (shift ssd2, 0, 2))),
                                                                (call core.int_nonneg, (shift r_val, 0, 2))),
                                                            (shift nsa0, 0, 2));
                                                        (lam [heq: heq_type] {
                                                            let d2_3 = (shift d2, 0, 3);
                                                            let r_3 = (shift r_val, 0, 3);
                                                            let nsa0_3 = (shift nsa0, 0, 3);
                                                            let sq0 = (call core.nat_succ, (var q0));
                                                            let nq0 = (call core.int_nonneg, (var q0));
                                                            let nsq0 = (call core.int_nonneg, sq0);
                                                            let nd2 = (call core.int_nonneg, d2_3);
                                                            let nsd2 = (call core.int_nonneg, (call core.nat_succ, d2_3));
                                                            let nssd2 = (call core.int_nonneg, (call core.nat_succ, (call core.nat_succ, d2_3)));
                                                            let nr = (call core.int_nonneg, r_3);
                                                            let one = (decl core.int_one);
                                                            let qd = (call core.nat_mul, sq0, d2_3);
                                                            let nqd = (call core.int_nonneg, qd);
                                                            let qd_r = (call core.nat_add, qd, r_3);
                                                            let nqd_r = (call core.int_nonneg, qd_r);
                                                            let sum_term = (call core.nat_add, (var q0), qd_r);
                                                            let nw = (call core.int_nonneg, sum_term);
                                                            let q_plus_1 = (call core.int_add, nsq0, one);
                                                            let s1 = (call core.int_add, q_plus_1, (call core.int_add, nq0, nqd_r));
                                                            let s2 = (call core.int_add, (call core.int_add, q_plus_1, nq0), nqd_r);
                                                            let s5 = (call core.int_add, (call core.int_add, nsq0, nsq0), (call core.int_add, nqd, nr));
                                                            let s6 = (call core.int_add, (call core.int_add, (call core.int_add, nsq0, nsq0), nqd), nr);
                                                            let mul_d2 = (call core.int_mul, nsq0, nd2);
                                                            let mul_sd2 = (call core.int_mul, nsq0, nsd2);
                                                            let add_nqdr_r = (lam [_z: int_type]
                                                                (call core.int_add, (var _z), (shift nqd_r, 0, 1)));
                                                            let add_nr_r = (lam [_z: int_type]
                                                                (call core.int_add, (var _z), (shift nr, 0, 1)));
                                                            let add_nsq0_r = (lam [_z: int_type]
                                                                (call core.int_add, (var _z), (shift nsq0, 0, 1)));
                                                            let e1 = (cong int_type, int_type,
                                                                (lam [_z: int_type]
                                                                    (call core.int_add, (shift q_plus_1, 0, 1), (var _z))),
                                                                nw, (call core.int_add, nq0, nqd_r),
                                                                (sym int_type, (call core.int_add, nq0, nqd_r), nw, (call order_laws.int_add_nonneg_add, (var q0), qd_r)));
                                                            let congruence_proof_3 = (cong int_type, int_type, add_nqdr_r, (call core.int_add, q_plus_1, nq0),
                                                                (call core.int_add, nsq0, (call core.int_add, one, nq0)),
                                                                (call order_laws.int_add_assoc, nsq0, one, nq0));
                                                            let e4 = (cong int_type, int_type, add_nqdr_r, (call core.int_add, nsq0, (call core.int_add, one, nq0)),
                                                                (call core.int_add, nsq0, nsq0),
                                                                (cong int_type, int_type,
                                                                    (lam [_z: int_type]
                                                                        (call core.int_add, (shift nsq0, 0, 1), (var _z))),
                                                                    (call core.int_add, one, nq0), nsq0,
                                                                    (call order_laws.int_add_nonneg_add, (call core.nat_succ, (decl core.nat_zero)), (var q0))));
                                                            let congruence_proof_5 = (cong int_type, int_type,
                                                                (lam [_z: int_type]
                                                                    (call core.int_add, (shift (call core.int_add, nsq0, nsq0), 0, 1), (var _z))),
                                                                nqd_r, (call core.int_add, nqd, nr),
                                                                (sym int_type, (call core.int_add, nqd, nr), nqd_r, (call order_laws.int_add_nonneg_add, qd, r_3)));
                                                            let congruence_proof_7 = (cong int_type, int_type, add_nr_r, (call core.int_add, (call core.int_add, nsq0, nsq0), nqd),
                                                                (call core.int_add, nqd, (call core.int_add, nsq0, nsq0)),
                                                                (call order_laws.int_add_comm, (call core.int_add, nsq0, nsq0), nqd));
                                                            let congruence_proof_8 = (cong int_type, int_type, add_nr_r, (call core.int_add, nqd, (call core.int_add, nsq0, nsq0)),
                                                                (call core.int_add, (call core.int_add, nqd, nsq0), nsq0),
                                                                (sym int_type, (call core.int_add, (call core.int_add, nqd, nsq0), nsq0),
                                                                    (call core.int_add, nqd, (call core.int_add, nsq0, nsq0)),
                                                                    (call order_laws.int_add_assoc, nqd, nsq0, nsq0)));
                                                            let congruence_proof_9 = (cong int_type, int_type, add_nr_r, (call core.int_add, (call core.int_add, nqd, nsq0), nsq0),
                                                                (call core.int_add, (call core.int_add, mul_d2, nsq0), nsq0),
                                                                (cong int_type, int_type, add_nsq0_r, (call core.int_add, nqd, nsq0), (call core.int_add, mul_d2, nsq0),
                                                                    (cong int_type, int_type, add_nsq0_r, nqd, mul_d2,
                                                                        (sym int_type, mul_d2, nqd, (call mul_laws.int_mul_nonneg_nat, sq0, d2_3)))));
                                                            let congruence_proof_10 = (cong int_type, int_type, add_nr_r, (call core.int_add, (call core.int_add, mul_d2, nsq0), nsq0),
                                                                (call core.int_add, mul_sd2, nsq0),
                                                                (cong int_type, int_type, add_nsq0_r, (call core.int_add, mul_d2, nsq0), mul_sd2,
                                                                    (sym int_type, mul_sd2, (call core.int_add, mul_d2, nsq0), (call mul_laws.int_mul_succ_right, nsq0, nd2))));
                                                            let congruence_proof_11 = (cong int_type, int_type, add_nr_r, (call core.int_add, mul_sd2, nsq0), (call core.int_mul, nsq0, nssd2),
                                                                (sym int_type, (call core.int_mul, nsq0, nssd2), (call core.int_add, mul_sd2, nsq0),
                                                                    (call mul_laws.int_mul_succ_right, nsq0, nsd2)));
                                                            (ascribe (call core.int_lt, nsq0, nsa0_3),
                                                                (pair sum_term,
                                                                    (trans_chain int_type, (call core.int_add, q_plus_1, nw), [s1, e1],
                                                                        [s2, (sym int_type, s2, s1, (call order_laws.int_add_assoc, q_plus_1, nq0, nqd_r))],
                                                                        [(call core.int_add, (call core.int_add, nsq0, (call core.int_add, one, nq0)), nqd_r), congruence_proof_3],
                                                                        [(call core.int_add, (call core.int_add, nsq0, nsq0), nqd_r), e4],
                                                                        [s5, congruence_proof_5],
                                                                        [s6, (sym int_type, s6, s5, (call order_laws.int_add_assoc, (call core.int_add, nsq0, nsq0), nqd, nr))],
                                                                        [(call core.int_add, (call core.int_add, nqd, (call core.int_add, nsq0, nsq0)), nr), congruence_proof_7],
                                                                        [(call core.int_add, (call core.int_add, (call core.int_add, nqd, nsq0), nsq0), nr), congruence_proof_8],
                                                                        [(call core.int_add, (call core.int_add, (call core.int_add, mul_d2, nsq0), nsq0), nr), congruence_proof_9],
                                                                        [(call core.int_add, (call core.int_add, mul_sd2, nsq0), nr), congruence_proof_10],
                                                                        [(call core.int_add, (call core.int_mul, nsq0, nssd2), nr), congruence_proof_11],
                                                                        [nsa0_3, (var heq)])))
                                                        })
                                                    })
                                                });
                                                (apply (apply nrec, q_motive, q_z, q_s, (call div_ops.nat_div, sa0, ssd2)), eq_base)
                                            })
                                        });
                                        (apply nrec, motive_m1, m1_0, lambda_term_1, (var m1))
                                    })
                                });
                                (apply nrec, motive_nb, nb_0, nb_s, (var nb))
                            });
                            let b_negsucc = (lam [nb: nat_type] {
                                let a01 = (shift a0, 0, 1);
                                (lam [
                                    hb: (call core.int_lt, (decl core.int_one), (call core.int_negsucc, (var nb))),
                                ] {
                                    let nb = (var nb);
                                    let nnb = (call core.int_negsucc, nb);
                                    let le_01 = (expr zero_le_nonneg(
                                                builder,
                                                core,
                                                order_laws,
                                                kernel_term!(builder, (call core.nat_succ, (decl core.nat_zero))),
                                            ));
                                    let integer_lt_to_le_0 = (call order_laws.int_lt_to_le, (decl core.int_zero), nnb,
                                        (call order_laws.int_le_lt_trans, (decl core.int_zero), (decl core.int_one), nnb, le_01, (var hb)));
                                    let absurd = (expr zero_le_negsucc_absurd(builder, core, order_laws, nb, integer_lt_to_le_0));
                                    let nsa0 = (call core.int_nonneg, (call core.nat_succ, (shift a01, 0, 1)));
                                    (empty_eliminate (call core.int_lt, (call div_ops.int_quot, nsa0, nnb), nsa0), absurd)
                                })
                            });
                            (apply irec, motive_b, b_nonneg, b_negsucc, (shift bb3, 0, 1))
                        })
                    })
                });
                (apply nrec, motive_na, na_z, na_s, (var na))
            });
            let a_negsucc = (lam [na: nat_type] {
                let bb1 = (shift bb, 0, 1);
                (lam [
                    ha: (call core.int_lt, (decl core.int_zero), (call core.int_negsucc, (var na))),
                    _hb: (call core.int_lt, (decl core.int_one), (shift bb1, 0, 1)),
                ] {
                    let na = (var na);
                    let nna = (call core.int_negsucc, na);
                    let integer_lt_to_le_0 = (call order_laws.int_lt_to_le, (decl core.int_zero), nna, (var ha));
                    let absurd = (expr zero_le_negsucc_absurd(builder, core, order_laws, na, integer_lt_to_le_0));
                    (empty_eliminate (call core.int_lt, (call div_ops.int_quot, nna, (shift bb1, 0, 2)), nna), absurd)
                })
            });
            (apply irec, motive_a, a_nonneg, a_negsucc, (var a))
        }
    }?;
    Some(DivCoreRemLaws {
        nat_add_zero_right,
        nat_add_succ_right,
        nat_add_comm,
        nat_div_rem_spec,
        int_quot_rem_eq,
        int_rem_nonneg,
        int_rem_nonpos,
        nat_rem_le_dividend,
        int_rem_le_upper,
        int_rem_ge_lower,
        nat_div_le_dividend,
        int_quot_le_dividend,
        int_quot_lt_dividend,
    })
}
