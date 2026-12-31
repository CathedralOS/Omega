// Integer division, remainder, Euclidean wrap, and floor-division operations
// (`IntegerDivOps`) plus shared sign-discrimination and trichotomy helpers.
//
// `nat_rem` and `nat_div` are defined as structural rollover counters on the
// dividend `a` (increment `r`, reset to `0` and bump `q` whenever `S r == d`),
// avoiding subtraction or well-founded recursion in the kernel.
//
// `int_quot` and `int_rem` truncate toward zero so the remainder carries the
// dividend's sign and `int_quot a b * b + int_rem a b = a`. `int_wrap_range`
// and `int_floor_div` adjust negative remainders to Euclidean / floor semantics.
//
// Submodules:
//   - `laws.rs`: quotient/remainder identity, sign, bound, and multiple-of-divisor laws.
//   - `wrap_floor_laws.rs`: modular wrap-range and floor-division tight bound laws.

use super::*;

pub(super) fn emit_div_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    cmp: IntegerCompareOps,
) -> Option<IntegerDivOps> {
    // 1. nat_rem : Nat -> Nat -> Nat
    //    nat_rem 0 b = 0
    //    nat_rem (S a) b = CaseTwo (nat_eq_bool (S (nat_rem a b)) b) [0 => S (nat_rem a b), 1 => 0]
    let nat_rem = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        [a: nat_type, d: nat_type]
        => nat_type
        := {
            let succ_case = (lam [_k: nat_type, ih: nat_type] {
                let sih = (call core.nat_succ, (var ih));
                (case_two (lam [_: two] nat_type), sih, (decl core.nat_zero), (call cmp.nat_eq_bool, sih, (var d)))
            });
            (apply nrec, (lam [_: nat_type] nat_type), (decl core.nat_zero), succ_case, (var a))
        }
    }?;

    // 2. nat_div : Nat -> Nat -> Nat
    //    nat_div 0 b = 0
    //    nat_div (S a) b = CaseTwo (nat_eq_bool (S (nat_rem a b)) b) [0 => nat_div a b, 1 => S (nat_div a b)]
    let nat_div = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        [a: nat_type, d: nat_type]
        => nat_type
        := {
            let succ_case = (lam [k: nat_type, ih: nat_type]
                (case_two (lam [_: two] nat_type), (var ih), (call core.nat_succ, (var ih)),
                    (call cmp.nat_eq_bool, (call core.nat_succ, (call nat_rem, (var k), (var d))), (var d))));
            (apply nrec, (lam [_: nat_type] nat_type), (decl core.nat_zero), succ_case, (var a))
        }
    }?;

    // 3. int_abs_nat : Int -> Nat
    //    int_abs_nat (NonNeg k) = k
    //    int_abs_nat (NegSucc k) = S k
    let int_abs_nat = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        (arrow (decl core.int), (decl core.nat))
        := {
            let motive = (lam [_: (decl core.int)] nat_type);
            let nonneg = (lam [k: nat_type] (var k));
            let negsucc = (lam [k: nat_type] (call core.nat_succ, (var k)));
            (lam [x: (decl core.int)] (apply irec, motive, nonneg, negsucc, (var x)))
        }
    }?;

    // 4. int_quot : Int -> Int -> Int (truncating toward zero)
    //    int_quot (NonNeg a) (NonNeg b) = NonNeg (nat_div a b)
    //    int_quot (NonNeg a) (NegSucc b) = int_neg (NonNeg (nat_div a (S b)))
    //    int_quot (NegSucc a) (NonNeg b) = int_neg (NonNeg (nat_div (S a) b))
    //    int_quot (NegSucc a) (NegSucc b) = NonNeg (nat_div (S a) (S b))
    let int_quot = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, d: int_type]
        => int_type
        := {
            let a_nonneg = (lam [na: nat_type] {
                let d_negsucc = (lam [nd: nat_type]
                    (call core.int_neg, (call core.int_nonneg, (call nat_div, (var na), (call core.nat_succ, (var nd))))));
                (apply irec, (lam [_: int_type] int_type),
                    (lam [nd: nat_type] (call core.int_nonneg, (call nat_div, (var na), (var nd)))), d_negsucc,
                    (var d))
            });
            let a_negsucc = (lam [na: nat_type] {
                let d_nonneg = (lam [nd: nat_type]
                    (call core.int_neg, (call core.int_nonneg, (call nat_div, (call core.nat_succ, (var na)), (var nd)))));
                let d_negsucc = (lam [nd: nat_type]
                    (call core.int_nonneg, (call nat_div, (call core.nat_succ, (var na)), (call core.nat_succ, (var nd)))));
                (apply irec, (lam [_: int_type] int_type), d_nonneg, d_negsucc, (var d))
            });
            (apply irec, (lam [_: int_type] int_type), a_nonneg, a_negsucc, (var a))
        }
    }?;

    // 5. int_rem : Int -> Int -> Int (truncating toward zero, sign follows dividend)
    //    int_rem (NonNeg a) b = NonNeg (nat_rem a (int_abs_nat b))
    //    int_rem (NegSucc a) b = int_neg (NonNeg (nat_rem (S a) (int_abs_nat b)))
    let int_rem = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [a: int_type, d: int_type]
        => int_type
        := {
            let a_negsucc = (lam [na: nat_type]
                (call core.int_neg,
                    (call core.int_nonneg, (call nat_rem, (call core.nat_succ, (var na)), (call int_abs_nat, (var d))))));
            (apply irec, (lam [_: int_type] int_type),
                (lam [na: nat_type]
                    (call core.int_nonneg, (call nat_rem, (var na), (call int_abs_nat, (var d))))),
                a_negsucc, (var a))
        }
    }?;

    // 6. int_euc_mod_adjust : Int -> Int -> Int
    //    int_euc_mod_adjust (NonNeg k) mv = NonNeg k
    //    int_euc_mod_adjust (NegSucc k) mv = int_add (NegSucc k) mv
    let int_euc_mod_adjust = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [r: int_type, mv: int_type]
        => int_type
        := (apply irec, (lam [_: int_type] int_type), (lam [k: nat_type] (call core.int_nonneg, (var k))),
            (lam [k: nat_type] (call core.int_add, (call core.int_negsucc, (var k)), (var mv))), (var r))
    }?;

    // 7. int_wrap_range : Int -> Int -> Int -> Int
    //    int_wrap_range lo mv x = int_add lo (int_euc_mod_adjust (int_rem (int_sub x lo) mv) mv)
    let int_wrap_range = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [lo: int_type, mv: int_type, x: int_type]
        => int_type
        := (call core.int_add, (var lo),
            (call int_euc_mod_adjust, (call int_rem, (call core.int_sub, (var x), (var lo)), (var mv)), (var mv)))
    }?;

    // 8. int_floor_div : Int -> Int -> Int
    //    int_floor_div x d = case_two (int_is_nonneg (int_rem x d)) (int_sub (int_quot x d) int_one) (int_quot x d)
    let int_floor_div = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let two = (two);
        [x: int_type, d: int_type]
        => int_type
        := {
            let quotient = (call int_quot, (var x), (var d));
            (case_two (lam [_: two] int_type), (call core.int_sub, quotient, (decl core.int_one)), quotient,
                (call cmp.int_is_nonneg, (call int_rem, (var x), (var d))))
        }
    }?;

    Some(IntegerDivOps {
        nat_rem,
        nat_div,
        int_abs_nat,
        int_quot,
        int_rem,
        int_euc_mod_adjust,
        int_wrap_range,
        int_floor_div,
    })
}

/// Build `Empty` from `eq : Id Int (NonNeg a) (NegSucc b)`.
fn nonneg_ne_negsucc(
    builder: &Builder<'_>,
    core: IntegerCore,
    nonneg_nat: TermHandle,
    neg_b: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec1 = (decl_level core.int_rec, 1);
        let empty = (empty);
        let box_empty = (boxed empty);
        let is_nonneg_prop = (lam [z: int_type]
            (apply irec1, (lam [_: int_type] (type_sort 0)), (lam [_: nat_type] (two)), (lam [_: nat_type] box_empty),
                (var z)));
        (box_eliminate (lam [_bx: box_empty] empty), (lam [_e: empty] (var _e)),
            (transport int_type, is_nonneg_prop, (call core.int_nonneg, nonneg_nat), (call core.int_negsucc, neg_b), eq,
                (two_zero)))
    })
}

/// Build `Empty` from `h : int_le int_zero (NegSucc k)`.
fn zero_le_negsucc_absurd(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    magnitude_nat: TermHandle,
    nonneg_proof: TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let witness = (fst nonneg_proof);
        let nw = (call core.int_nonneg, witness);
        let add_zw = (call core.int_add, (decl core.int_zero), nw);
        let nw_eq_nk = (trans (decl core.int), nw, add_zw, (call core.int_negsucc, magnitude_nat),
            (sym (decl core.int), add_zw, nw, (call order_laws.int_add_zero_left, nw)), (snd nonneg_proof));
        (expr nonneg_ne_negsucc(builder, core, witness, magnitude_nat, nw_eq_nk))
    })
}

/// Build `int_le int_zero (NonNeg k)`.
fn zero_le_nonneg(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    magnitude_nat: TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let nk = (call core.int_nonneg, magnitude_nat);
        (ascribe (call core.int_le, (decl core.int_zero), nk),
            (pair magnitude_nat, (call order_laws.int_add_zero_left, nk)))
    })
}

/// Build `int_le (int_neg (NonNeg k)) int_zero`.
fn neg_nonneg_le_zero(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    magnitude_nat: TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let nk = (call core.int_nonneg, magnitude_nat);
        (ascribe (call core.int_le, (call core.int_neg, nk), (decl core.int_zero)),
            (pair magnitude_nat, (call order_laws.int_add_neg_left, nk)))
    })
}

/// Build `int_le (int_neg y) (int_neg x)` from `h : int_le x y`.
fn int_neg_le_antitone(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    order_proof: TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let int_zero_term = (decl core.int_zero);
        let sub_x = (call core.int_sub, int_zero_term, left_term);
        let ny = (call core.int_neg, right_term);
        let nx = (call core.int_neg, left_term);
        let multi_argument_application_1 = (call order_laws.int_le_subst_left, (call core.int_sub, int_zero_term, right_term), ny, sub_x,
            (call order_laws.int_add_zero_left, ny),
            (call order_laws.int_sub_le_antitone, int_zero_term, left_term, right_term, order_proof));
        (call order_laws.int_le_subst_right, ny, sub_x, nx, (call order_laws.int_add_zero_left, nx), multi_argument_application_1)
    })
}

/// Build `Id Int (int_mul (int_neg x) y) (int_neg (int_mul x y))`.
fn int_mul_neg_left(
    builder: &Builder<'_>,
    core: IntegerCore,
    mul_laws: IntegerMulLaws,
    left_term: TermHandle,
    right_term: TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let int_type = (decl core.int);
        let nx = (call core.int_neg, left_term);
        let congruence_proof_3 = (cong int_type, int_type, (decl core.int_neg), (call core.int_mul, right_term, left_term),
            (call core.int_mul, left_term, right_term), (call mul_laws.int_mul_comm, right_term, left_term));
        (trans_chain int_type, (call core.int_mul, nx, right_term),
            [(call core.int_mul, right_term, nx), (call mul_laws.int_mul_comm, nx, right_term)],
            [(call core.int_neg, (call core.int_mul, right_term, left_term)), (call mul_laws.int_mul_neg_right, right_term, left_term)],
            [(call core.int_neg, (call core.int_mul, left_term, right_term)), congruence_proof_3])
    })
}

/// Build `Id Int (int_add (int_mul (NonNeg (nat_div na nb)) (NonNeg nb)) (NonNeg (nat_rem na nb))) (NonNeg na)`.
fn nonneg_div_rem_int(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    div_ops: IntegerDivOps,
    nat_div_rem_spec: u32,
    na: TermHandle,
    nb: TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let int_type = (decl core.int);
        let quotient = (call div_ops.nat_div, na, nb);
        let remainder_term = (call div_ops.nat_rem, na, nb);
        let nr = (call core.int_nonneg, remainder_term);
        let mul_i = (call core.int_mul, (call core.int_nonneg, quotient), (call core.int_nonneg, nb));
        let mul_n = (call core.nat_mul, quotient, nb);
        let nmul = (call core.int_nonneg, mul_n);
        let congruence_proof_1 = (cong int_type, int_type, (lam [_x: int_type] (call core.int_add, (var _x), (shift nr, 0, 1))), mul_i, nmul,
            (call mul_laws.int_mul_nonneg_nat, quotient, nb));
        let congruence_proof_3 = (cong (decl core.nat), int_type, (decl core.int_nonneg), (call core.nat_add, mul_n, remainder_term), na,
            (call nat_div_rem_spec, na, nb));
        (trans_chain int_type, (call core.int_add, mul_i, nr), [(call core.int_add, nmul, nr), congruence_proof_1],
            [(call core.int_nonneg, (call core.nat_add, mul_n, remainder_term)), (call order_laws.int_add_nonneg_add, mul_n, remainder_term)],
            [(call core.int_nonneg, na), congruence_proof_3])
    })
}

/// Build `int_le x y` from `not_lt : int_lt y x -> Empty`, by casing on `int_sub y x`.
pub(super) fn int_le_or_lt_elim(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    target: TermHandle,
    on_le: impl FnOnce(&Builder<'_>, TermHandle) -> TermHandle,
    on_lt: impl FnOnce(&Builder<'_>, TermHandle) -> TermHandle,
) -> TermHandle {
    kernel_term!(builder, {
        let int_type = (decl core.int);
        let diff = (call core.int_sub, right_term, left_term);
        let nonneg_case = (lam [_k: (decl core.nat), _heq: (id int_type, (shift diff, 0, 1), (call core.int_nonneg, (var _k)))] {
            let x2 = (shift left_term, 0, 2);
            let y2 = (shift right_term, 0, 2);
            let diff2 = (shift diff, 0, 2);
            let nk = (call core.int_nonneg, (var _k));
            let e1 = (cong int_type, int_type, (lam [_z: int_type] (call core.int_add, (shift x2, 0, 1), (var _z))), nk, diff2,
                (sym int_type, diff2, nk, (var _heq)));
            let h_le = (ascribe (call core.int_le, x2, y2),
                (pair (var _k),
                    (trans_chain int_type, (call core.int_add, x2, nk), [(call core.int_add, x2, diff2), e1],
                        [(call core.int_add, diff2, x2), (call order_laws.int_add_comm, x2, diff2)],
                        [y2, (call order_laws.int_add_cancel_sub, y2, x2)])));
            (expr on_le(builder, h_le))
        });
        let negsucc_case = (lam [_k: (decl core.nat), _heq: (id int_type, (shift diff, 0, 1), (call core.int_negsucc, (var _k)))] {
            let x2 = (shift left_term, 0, 2);
            let y2 = (shift right_term, 0, 2);
            let diff2 = (shift diff, 0, 2);
            let one = (decl core.int_one);
            let nsk = (call core.int_nonneg, (call core.nat_succ, (var _k)));
            let nk = (call core.int_negsucc, (var _k));
            let neg_diff = (call core.int_neg, diff2);
            let neg_y = (call core.int_neg, y2);
            let neg_x = (call core.int_neg, x2);
            let neg_neg_x = (call core.int_neg, neg_x);
            let integer_sum_5 = (call core.int_add, y2, (call core.int_add, neg_y, x2));
            let integer_sum_6 = (call core.int_add, (call core.int_add, y2, neg_y), x2);
            let add_y = (lam [_z: int_type] (call core.int_add, (shift y2, 0, 1), (var _z)));
            let e2 = (cong int_type, int_type, add_y, (call core.int_add, one, (call core.int_nonneg, (var _k))), nsk,
                (call order_laws.int_add_nonneg_add, (call core.nat_succ, (decl core.nat_zero)), (var _k)));
            let e3 = (cong int_type, int_type, add_y, nsk, neg_diff,
                (cong int_type, int_type, (decl core.int_neg), nk, diff2, (sym int_type, diff2, nk, (var _heq))));
            let congruence_proof_4 = (cong int_type, int_type, add_y, neg_diff, (call core.int_add, neg_y, neg_neg_x),
                (call order_laws.int_neg_add, y2, neg_x));
            let congruence_proof_5 = (cong int_type, int_type, add_y, (call core.int_add, neg_y, neg_neg_x), (call core.int_add, neg_y, x2),
                (cong int_type, int_type, (lam [_z: int_type] (call core.int_add, (shift neg_y, 0, 1), (var _z))), neg_neg_x, x2,
                    (call order_laws.int_neg_neg, x2)));
            let congruence_proof_7 = (cong int_type, int_type, (lam [_z: int_type] (call core.int_add, (var _z), (shift x2, 0, 1))),
                (call core.int_add, y2, neg_y), (decl core.int_zero), (call order_laws.int_add_neg_right, y2));
            let h_lt = (ascribe (call core.int_lt, y2, x2),
                (pair (var _k),
                    (trans_chain int_type, (call core.int_add, (call core.int_add, y2, one), (call core.int_nonneg, (var _k))),
                        [(call core.int_add, y2, (call core.int_add, one, (call core.int_nonneg, (var _k)))), (call order_laws.int_add_assoc, y2, one, (call core.int_nonneg, (var _k)))],
                        [(call core.int_add, y2, nsk), e2], [(call core.int_add, y2, neg_diff), e3],
                        [(call core.int_add, y2, (call core.int_add, neg_y, neg_neg_x)), congruence_proof_4], [integer_sum_5, congruence_proof_5],
                        [integer_sum_6, (sym int_type, integer_sum_6, integer_sum_5, (call order_laws.int_add_assoc, y2, neg_y, x2))],
                        [(call core.int_add, (decl core.int_zero), x2), congruence_proof_7],
                        [x2, (call order_laws.int_add_zero_left, x2)])));
            (expr on_lt(builder, h_lt))
        });
        let fn_term = (apply (decl_level core.int_rec, 0),
            (lam [_d: int_type] (arrow (id int_type, (shift diff, 0, 1), (var _d)), (shift target, 0, 1))),
            nonneg_case, negsucc_case, diff);
        (apply fn_term, (refl int_type, diff))
    })
}

mod laws;
mod wrap_floor_laws;

pub(super) use laws::emit_div_laws;
pub(super) use wrap_floor_laws::{emit_floor_div_laws, emit_wrap_laws};
