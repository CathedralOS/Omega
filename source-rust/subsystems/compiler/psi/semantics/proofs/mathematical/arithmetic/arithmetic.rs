// Checked integer arithmetic, binary numeral, and IEEE-754 theory emitted inside
// the mathematical kernel with zero assumptions.
//
// Every type (`Nat`, `Int`, binary numerals, IEEE meaning), operation, and theorem
// is built directly from native inductive declarations and checked definitions.
// We emit theory layers lazily through `IntegerTheory` so small proof evidence
// records only include the declarations they cite, and we cache pre-checked
// prefixes per `IntegerTheoryTier` in `OnceLock` statics as `CheckedIntegerPrefix`.
// Each cached prefix freezes its `TermArena` into a shared `Arc<FrozenTermPrefix>`
// keyed by `prefix_id`; `verify_proof_evidence_with_assumption_count` and
// `verify_delta_proof_evidence_with_assumption_count` then check only declarations
// added after the prefix and skip walking the assumption-free frozen prefix when
// counting assumption closures, falling back to full verification on any mismatch.
//
// Scope boundary: this module owns only the static, assumption-free kernel theory
// and its prefix-verification fast path. Translating bounded proof rules and
// surface obligations into kernel terms lives in the `bounded` crate.
//
// Provenance: individual theory layers live in the sibling submodules (`core`,
// `order`, `clamp`, `compare`, `mul`, `div`, `pow2`, `bitwise`, `binary`, `ieee`,
// `ieee_arith`), and unit tests live in `tests.rs` (`mod tests`).

use std::cell::RefCell;

use crate::PlainData;
use crate::plain_data::PlainField;
use crate::signature::{Declaration, Signature};
use crate::substitution::shift;
use crate::term::{Level, Sort, Term, TermArena, TermHandle};

#[macro_use]
mod term_dsl;

mod binary;
mod bitwise;
pub use binary::{
    BinaryArithOps, BinaryDivSqrtOps, BinaryIntBridge, BinaryOps, BinaryOrderLaws, bin_int_literal,
    bin_pos_literal,
};
mod clamp;
mod compare;
mod core;
mod div;
mod ieee;
mod ieee_arith;
pub use ieee_arith::{IeeeArithOps, IeeeBasicOps, IeeeDivSqrtOps, IeeeNarrowWidenLaw};
mod mul;
mod order;
mod pow2;
#[cfg(test)]
mod tests;

/// Checked binary and base-256 numeral ranges shared by every prefix tier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CommonNumeralChains {
    pub zero: u32,
    pub one: u32,
    pub pow2_start: u32, // 2^1 through 2^64
    pub pow2_count: u32,
    pub all_ones_start: u32, // 2^2 - 1 through 2^64 - 1
    pub all_ones_count: u32,
    pub neg_pow2_start: u32, // indexed by COMMON_NEG_POW2_EXPONENTS
    pub neg_pow2_count: u32,
    pub byte_start: u32,        // byte_start + b denotes b for 0..=255
    pub neg_byte_start: u32,    // neg_byte_start + (k - 1) denotes -k for 1..=128
    pub append_byte_start: u32, // append_byte_start + b maps high to high * 256 + b
}

const COMMON_NEG_POW2_EXPONENTS: [u32; 8] = [7, 8, 15, 16, 31, 32, 63, 64];

impl CommonNumeralChains {
    fn emit(
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
        int: u32,
        int_zero: u32,
        int_double: u32,
        int_odd: u32,
        int_neg: u32,
    ) -> Option<Self> {
        let builder = Builder::new(arena);
        let integer_type = builder.c0(int);
        let zero_t = builder.c0(int_zero);
        let push_numeral = |declarations: &mut Vec<Declaration>, body| {
            push_checked_definition(declarations, integer_type, body)
        };
        let one = push_numeral(declarations, builder.app1(int_odd, zero_t))?;
        let pow2_start = u32::try_from(declarations.len()).ok()?;
        let mut previous = one;
        for _ in 1..=64 {
            previous = push_numeral(declarations, builder.app1(int_double, builder.c0(previous)))?;
        }
        let all_ones_start = u32::try_from(declarations.len()).ok()?;
        let mut previous = one;
        for _ in 2..=64 {
            previous = push_numeral(declarations, builder.app1(int_odd, builder.c0(previous)))?;
        }
        let neg_pow2_start = u32::try_from(declarations.len()).ok()?;
        for exponent in COMMON_NEG_POW2_EXPONENTS {
            let power = builder.c0(pow2_start + (exponent - 1));
            push_numeral(declarations, builder.app1(int_neg, power))?;
        }

        let byte_start = u32::try_from(declarations.len()).ok()?;
        push_numeral(declarations, zero_t)?;
        push_numeral(declarations, builder.c0(one))?;
        for byte in 2..=255 {
            let step = if byte & 1 == 0 { int_double } else { int_odd };
            push_numeral(
                declarations,
                builder.app1(step, builder.c0(byte_start + (byte >> 1))),
            )?;
        }
        let neg_byte_start = u32::try_from(declarations.len()).ok()?;
        for magnitude in 1..=128 {
            push_numeral(
                declarations,
                builder.app1(int_neg, builder.c0(byte_start + magnitude)),
            )?;
        }
        let append_byte_start = u32::try_from(declarations.len()).ok()?;
        let function_type = builder.arrow(integer_type, integer_type);
        for byte in 0..=255 {
            let body = builder.lam("high", integer_type, |builder| {
                let mut value = builder.var("high");
                // Apply the most significant bit first so bit zero is outermost.
                for bit in (0..8).rev() {
                    let step = if byte & (1 << bit) == 0 {
                        int_double
                    } else {
                        int_odd
                    };
                    value = builder.app1(step, value);
                }
                value
            });
            push_checked_definition(declarations, function_type, body)?;
        }
        Some(Self {
            zero: int_zero,
            one,
            pow2_start,
            pow2_count: all_ones_start - pow2_start,
            all_ones_start,
            all_ones_count: neg_pow2_start - all_ones_start,
            neg_pow2_start,
            neg_pow2_count: byte_start - neg_pow2_start,
            byte_start,
            neg_byte_start,
            append_byte_start,
        })
    }

    #[inline]
    pub fn lookup_double(&self, prefix: u32) -> Option<u32> {
        if prefix == self.one {
            Some(self.pow2_start)
        } else if prefix >= self.pow2_start && prefix < self.pow2_start + self.pow2_count - 1 {
            Some(prefix + 1)
        } else {
            None
        }
    }

    #[inline]
    pub fn lookup_odd(&self, prefix: u32) -> Option<u32> {
        if prefix == self.zero {
            Some(self.one)
        } else if prefix == self.one {
            Some(self.all_ones_start)
        } else if prefix >= self.all_ones_start
            && prefix < self.all_ones_start + self.all_ones_count - 1
        {
            Some(prefix + 1)
        } else {
            None
        }
    }

    #[inline]
    pub fn lookup_negate(&self, prefix: u32) -> Option<u32> {
        if prefix < self.pow2_start || prefix >= self.pow2_start + self.pow2_count {
            return None;
        }
        let exponent = prefix - self.pow2_start + 1;
        COMMON_NEG_POW2_EXPONENTS
            .iter()
            .position(|&candidate| candidate == exponent)
            .map(|slot| self.neg_pow2_start + slot as u32)
    }
}

/// Declaration indices of the base `Nat` and `Int` inductive types, arithmetic
/// operations, binary numeral constructors, and order relations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerCore {
    numerals: CommonNumeralChains,
    pub id_fn_0: u32,
    pub id_sym_0: u32,
    pub id_trans_0: u32,
    pub id_cong_0: u32,
    pub id_transport_0: u32,
    pub id_subst_left_0: u32,
    pub id_subst_right_0: u32,
    pub id_subst_both_0: u32,
    pub int_eq_sym: u32,
    pub int_eq_trans: u32,
    pub int_cong1: u32,
    pub int_cong2_left: u32,
    pub int_cong2_right: u32,
    pub int_cong2: u32,
    pub nat: u32,
    pub nat_zero: u32,
    pub nat_succ: u32,
    pub nat_rec: u32,
    pub int: u32,
    pub int_nonneg: u32,
    pub int_negsucc: u32,
    pub int_rec: u32,
    pub nat_add: u32,
    pub nat_double: u32,
    pub nat_mul: u32,
    pub int_zero: u32,
    pub int_one: u32,
    pub int_neg_one: u32,
    pub int_neg_two: u32,
    pub int_succ: u32,
    pub int_pred: u32,
    pub int_neg: u32,
    pub int_add_nat: u32,
    pub int_sub_nat: u32,
    pub int_add: u32,
    pub int_sub: u32,
    pub int_mul_nat: u32,
    pub int_mul: u32,
    pub int_double: u32,
    pub int_odd: u32,
    pub int_le: u32,
    pub int_lt: u32,
}

/// Declaration indices of checked additive, subtraction, order, numeral,
/// discreteness, and case-split theorems over [`IntegerCore`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerOrderLaws {
    pub int_eq_sym_to_le: u32,
    pub int_le_subst_left_rev: u32,
    pub int_le_subst_right_rev: u32,
    pub int_le_subst_both: u32,
    pub int_lt_subst_left_rev: u32,
    pub int_lt_subst_right_rev: u32,
    pub int_lt_subst_both: u32,
    pub int_sub_order: u32,
    pub int_add_order: u32,
    pub int_sub_antitone_eq: u32,
    /// Offset by byte - 1 for a proof of 0 < Byte[byte] (1..=255).
    pub byte_pos_start: u32,
    /// Offset by byte for a proof that AppendByte[byte] preserves positivity.
    pub int_pos_append_byte_start: u32,
    pub int_succ_pred: u32,
    pub int_pred_succ: u32,
    pub int_step_ind: u32,
    pub int_add_zero_right: u32,
    pub int_add_succ_right: u32,
    pub int_add_pred_right: u32,
    pub int_add_zero_left: u32,
    pub int_add_succ_left: u32,
    pub int_add_pred_left: u32,
    pub int_add_comm: u32,
    pub int_add_assoc: u32,
    pub int_neg_succ: u32,
    pub int_neg_pred: u32,
    pub int_neg_neg: u32,
    pub int_add_neg_right: u32,
    pub int_add_neg_left: u32,
    pub int_neg_add: u32,
    pub int_sub_zero: u32,
    pub int_sub_self_zero: u32,
    pub int_add_cancel_sub: u32,
    pub int_add_right_inv: u32,
    pub int_sub_right_inv: u32,
    pub int_add_nonneg_add: u32,
    pub int_nonneg_succ_ne_zero: u32,
    pub int_add_nonneg_succ_ne_self: u32,
    pub int_le_refl: u32,
    pub int_eq_to_le: u32,
    pub int_lt_to_le: u32,
    pub int_le_trans: u32,
    pub int_lt_trans: u32,
    pub int_lt_le_trans: u32,
    pub int_le_lt_trans: u32,
    pub int_le_subst_left: u32,
    pub int_le_subst_right: u32,
    pub int_lt_subst_left: u32,
    pub int_lt_subst_right: u32,
    pub int_lt_irrefl: u32,
    pub int_le_antisym: u32,
    pub int_lt_to_add_one_le: u32,
    pub int_add_one_le_to_lt: u32,
    pub int_add_monotone: u32,
    pub int_add_monotone_both: u32,
    pub int_sub_le_antitone: u32,
    pub int_sub_antitone: u32,
    pub int_sub_monotone_antitone: u32,
    pub int_sub_cancel_add_left: u32,
    pub int_sub_cancel_add_right: u32,
    pub int_double_zero: u32,
    pub int_negate_zero: u32,
    pub int_double_eq_add: u32,
    pub int_odd_eq_add: u32,
    pub int_even_before_odd: u32,
    pub int_odd_before_next_even: u32,
    pub int_zero_lt_one: u32,
    pub int_pos_double: u32,
    pub int_pos_odd: u32,
    pub int_double_before_double: u32,
    pub int_double_before_odd: u32,
    pub int_odd_before_odd: u32,
    pub int_negate_order: u32,
    pub int_divisor_case_split: u32,
}

/// Declaration indices of checked multiplication ring and order theorems.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerMulLaws {
    pub int_mul_zero_right: u32,
    pub int_mul_succ_right: u32,
    pub int_mul_pred_right: u32,
    pub int_mul_zero_left: u32,
    pub int_mul_one_right: u32,
    pub int_mul_one_left: u32,
    pub int_mul_distrib_add: u32,
    pub int_mul_neg_right: u32,
    pub int_mul_succ_left: u32,
    pub int_mul_pred_left: u32,
    pub int_mul_comm: u32,
    pub int_mul_distrib_add_right: u32,
    pub int_double_mul: u32,
    pub int_mul_nonneg_nat: u32,
    pub int_mul_le_mono_right: u32,
    pub int_mul_le_mono_left: u32,
    pub int_mul_monotone_pos: u32,
    pub int_mul_antitone_neg: u32,
    pub int_mul_neg_left: u32,
    pub int_mul_assoc: u32,
    pub int_mul_interval_lower: u32,
    pub int_mul_interval_upper: u32,
    pub int_mul_step_double: u32,
    pub int_mul_step_odd: u32,
    pub int_double_mul_step: u32,
}

/// Declaration indices of checked `pow2` definitions and theorems.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerPow2Laws {
    pub nat_pow2: u32,
    pub int_pow2: u32,
    pub nat_pow2_nonneg: u32,
    pub nat_pow2_le_double: u32,
    pub nat_pow2_mono: u32,
    pub nat_pow2_add: u32,
    pub int_pow2_zero: u32,
    pub int_pow2_succ: u32,
    pub int_pow2_add: u32,
    pub int_pow2_double: u32,
    pub int_pow2_odd: u32,
    pub int_pow2_double_step: u32,
    pub int_pow2_odd_step: u32,
    pub int_pow2_mono: u32,
}

/// Declaration indices of checked non-negative clamping and strict subtraction
/// monotonicity/antitonicity theorems over [`IntegerOrderLaws`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerClampLaws {
    pub int_clamp_nonneg: u32,
    pub int_clamp_nonneg_nonneg: u32,
    pub int_clamp_nonneg_of_nonneg: u32,
    pub int_clamp_nonneg_of_le_zero: u32,
    pub int_le_clamp_nonneg: u32,
    pub int_clamp_nonneg_le_of_le: u32,
    pub int_clamp_nonneg_mono: u32,
    pub int_clamp_nonneg_lt_of_lt: u32,
    pub int_clamp_range: u32,
    pub int_clamp_range_def_eq: u32,
    pub int_clamp_range_id: u32,
    pub int_clamp_range_mono: u32,
    pub int_sub_def_eq: u32,
    pub int_sub_lt_monotone_antitone_left: u32,
    pub int_sub_lt_monotone_antitone_right: u32,
    pub int_lt_to_sub_pos: u32,
}

/// Declaration indices of `Two`-valued integer comparison operators and
/// structural `int_eq_bool` soundness/completeness over [`IntegerCore`] alone.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerCompareOps {
    pub nat_eq_bool: u32,
    pub nat_eq_bool_refl: u32,
    pub nat_eq_bool_true_to_eq: u32,
    pub int_is_nonneg: u32,
    pub int_is_pos: u32,
    pub int_le_bool: u32,
    pub int_lt_bool: u32,
    pub int_eq_bool: u32,
    pub int_eq_bool_refl: u32,
    pub int_eq_bool_true_to_eq: u32,
    pub int_eq_to_eq_bool_true: u32,
}

/// Declaration indices of order-bridging biconditional soundness/completeness
/// theorems over [`IntegerOrderLaws`] and [`IntegerCompareOps`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerCompareLaws {
    pub int_le_bool_true_to_le: u32,
    pub int_le_to_le_bool_true: u32,
    pub int_le_bool_false_to_lt: u32,
    pub int_lt_to_le_bool_false: u32,
    pub int_lt_bool_true_to_lt: u32,
    pub int_lt_to_lt_bool_true: u32,
    pub int_lt_bool_false_to_le: u32,
    pub int_le_to_lt_bool_false: u32,
    pub int_eq_bool_false_to_ne: u32,
    pub int_ne_to_eq_bool_false: u32,
}

/// Declaration indices of checked `Nat`/`Int` truncating division and remainder
/// operations over [`IntegerCore`] and [`IntegerCompareOps`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerDivOps {
    pub nat_rem: u32,
    pub nat_div: u32,
    pub int_abs_nat: u32,
    pub int_quot: u32,
    pub int_rem: u32,
    pub int_euc_mod_adjust: u32,
    pub int_wrap_range: u32,
    pub int_floor_div: u32,
}

/// Declaration indices of checked division, remainder, dividend-bound, and
/// quotient-bound theorems over [`IntegerDivOps`], [`IntegerOrderLaws`], and
/// [`IntegerMulLaws`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerDivLaws {
    pub nat_add_zero_right: u32,
    pub nat_add_succ_right: u32,
    pub nat_add_comm: u32,
    pub nat_div_rem_spec: u32,
    pub int_quot_rem_eq: u32,
    pub int_rem_nonneg: u32,
    pub int_rem_nonpos: u32,
    pub nat_rem_le_dividend: u32,
    pub int_rem_le_upper: u32,
    pub int_rem_ge_lower: u32,
    pub nat_div_le_dividend: u32,
    pub int_quot_le_dividend: u32,
    pub int_quot_lt_dividend: u32,
    pub int_div_bound_nonneg: u32,
    pub int_div_bound_nonpos: u32,
    pub nat_rem_lt: u32,
    pub int_rem_lt_pos: u32,
    pub int_rem_gt_neg_pos: u32,
    pub int_rem_neg_divisor: u32,
    pub int_quot_bound_pos_upper: u32,
    pub int_quot_bound_pos_lower: u32,
    pub int_quot_bound_neg_upper: u32,
    pub int_quot_bound_neg_lower: u32,
    pub int_quot_bound_pos_upper_strict: u32,
    pub int_quot_bound_pos_lower_strict: u32,
    pub int_quot_bound_neg_upper_strict: u32,
    pub int_quot_bound_neg_lower_strict: u32,
    pub int_rem_mul_zero_pos: u32,
    pub int_rem_mul_zero_neg: u32,
}

/// Declaration indices of checked modular wrapping identity theorems over [`IntegerDivLaws`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerWrapLaws {
    pub int_rem_small: u32,
    pub int_euc_mod_adjust_of_nonneg: u32,
    pub int_wrap_range_id: u32,
}

/// Declaration indices of checked floor-division bound theorems over [`IntegerDivLaws`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerFloorDivLaws {
    pub int_floor_div_lower: u32,
    pub int_floor_div_upper: u32,
}

/// Declaration indices of checked two's-complement bitwise AND and OR
/// operations over [`IntegerCore`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerBitwiseOps {
    pub nat_lsb: u32,
    pub nat_half: u32,
    pub nat_bit_cons: u32,
    pub nat_bit_op: u32,
    pub bool_and: u32,
    pub bool_or: u32,
    pub bool_and_not: u32,
    pub nat_and: u32,
    pub nat_or: u32,
    pub nat_and_not: u32,
    pub int_and: u32,
    pub int_or: u32,
}

/// Declaration indices of checked bitwise commutativity, zero, binary-step,
/// range, and power-of-two block-splitting theorems over [`IntegerBitwiseOps`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerBitwiseLaws {
    pub int_and_comm: u32,
    pub int_or_comm: u32,
    pub int_and_zero_left: u32,
    pub int_and_zero_right: u32,
    pub int_or_zero_left: u32,
    pub int_or_zero_right: u32,
    pub int_double_nonneg: u32,
    pub int_odd_nonneg: u32,
    pub int_pow2_step: u32,
    pub int_mul_pow2_zero: u32,
    pub int_mul_pow2_step: u32,
    pub int_and_double_double: u32,
    pub int_and_double_odd: u32,
    pub int_and_odd_double: u32,
    pub int_and_odd_odd: u32,
    pub int_or_double_double: u32,
    pub int_or_double_odd: u32,
    pub int_or_odd_double: u32,
    pub int_or_odd_odd: u32,
    pub int_and_nonneg: u32,
    pub int_and_le_right: u32,
    pub int_or_ge_left: u32,
    pub int_or_ge_right: u32,
    pub int_or_lt_pow2: u32,
    pub int_and_nonneg_any_left: u32,
    pub int_and_le_right_any_left: u32,
    pub int_or_ge_left_any_left: u32,
    pub int_or_neg_le_neg_one: u32,
    pub int_or_lt_pow2_any_left: u32,
    pub int_and_split_pow2: u32,
    pub int_or_split_pow2: u32,
    pub int_sub_add_one: u32,
    pub int_sub_add_cancel_right: u32,
    pub int_succ_double: u32,
    pub int_succ_odd: u32,
    pub int_add_dd: u32,
    pub int_add_do: u32,
    pub int_add_od: u32,
    pub int_add_oo: u32,
}

/// Checked binary-numeral addition and add/sub cancellation lemmas over `IntegerOrderLaws`.
#[derive(Debug, Clone, Copy)]
pub struct IntegerBinaryAddLaws {
    pub int_sub_add_cancel_right: u32,
    pub int_succ_double: u32,
    pub int_succ_odd: u32,
    pub int_add_dd: u32,
    pub int_add_do: u32,
    pub int_add_od: u32,
    pub int_add_oo: u32,
}

/// Declaration indices of checked IEEE-754 meaning carrier, order-key
/// projection, and `Two`-valued comparison operators over [`IntegerCompareOps`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IeeeOps {
    pub ieee_meaning: u32,
    pub ieee_nan: u32,
    pub ieee_neg_inf: u32,
    pub ieee_pos_inf: u32,
    pub ieee_neg_zero: u32,
    pub ieee_finite: u32,
    pub ieee_meaning_rec: u32,
    pub ord_val: u32,
    pub ieee_to_ord: u32,
    pub ord_eq: u32,
    pub ord_lt: u32,
    pub ord_le: u32,
    pub ieee_eq: u32,
    pub ieee_lt: u32,
    pub ieee_le: u32,
}

/// Declaration indices of checked IEEE-754 meaning carrier, `Two`-valued
/// comparison relations, symmetry, transitivity, weakening, and finite-nonzero
/// identity theorems over [`IntegerCompareLaws`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IeeeOrderLaws {
    pub ieee_meaning: u32,
    pub ieee_nan: u32,
    pub ieee_neg_inf: u32,
    pub ieee_pos_inf: u32,
    pub ieee_neg_zero: u32,
    pub ieee_finite: u32,
    pub ieee_meaning_rec: u32,
    pub ieee_eq: u32,
    pub ieee_lt: u32,
    pub ieee_le: u32,
    pub ieee_eq_sym_eq: u32,
    pub ieee_eq_sym: u32,
    pub ieee_eq_trans: u32,
    pub ieee_eq_to_le: u32,
    pub ieee_lt_to_le: u32,
    pub ieee_le_trans: u32,
    pub ieee_lt_trans: u32,
    pub ieee_lt_le_trans: u32,
    pub ieee_le_lt_trans: u32,
    pub ieee_eq_nonzero_finite_to_id: u32,
}

/// Lazily-emitted checked integer theory in a caller's `(TermArena, Vec<Declaration>)`.
#[derive(Debug, Clone, Copy, Default)]
pub struct IntegerTheory {
    core: Option<IntegerCore>,
    compare_ops: Option<IntegerCompareOps>,
    div_ops: Option<IntegerDivOps>,
    bitwise_ops: Option<IntegerBitwiseOps>,
    binary_ops: Option<BinaryOps>,
    binary_order: Option<BinaryOrderLaws>,
    binary_arith: Option<BinaryArithOps>,
    binary_bridge: Option<BinaryIntBridge>,
    binary_div_sqrt: Option<BinaryDivSqrtOps>,
    ieee_ops: Option<IeeeOps>,
    ieee_basic: Option<IeeeBasicOps>,
    ieee_narrow_widen: Option<IeeeNarrowWidenLaw>,
    ieee_arith: Option<IeeeArithOps>,
    ieee_div_sqrt: Option<IeeeDivSqrtOps>,
    order: Option<IntegerOrderLaws>,
    binary_add: Option<IntegerBinaryAddLaws>,
    clamp: Option<IntegerClampLaws>,
    compare: Option<IntegerCompareLaws>,
    mul: Option<IntegerMulLaws>,
    div: Option<IntegerDivLaws>,
    wrap: Option<IntegerWrapLaws>,
    floor_div: Option<IntegerFloorDivLaws>,
    pow2: Option<IntegerPow2Laws>,
    bitwise: Option<IntegerBitwiseLaws>,
    ieee_order: Option<IeeeOrderLaws>,
}

impl IntegerTheory {
    /// All three law sets added by the standard tier.
    pub fn standard(&self) -> Option<(IntegerCompareLaws, IntegerMulLaws, IntegerPow2Laws)> {
        Some((self.compare?, self.mul?, self.pow2?))
    }

    pub fn binary_order(&self) -> Option<BinaryOrderLaws> {
        self.binary_order
    }

    pub fn binary_arith(&self) -> Option<BinaryArithOps> {
        self.binary_arith
    }

    pub fn binary_bridge(&self) -> Option<BinaryIntBridge> {
        self.binary_bridge
    }

    pub fn binary_div_sqrt(&self) -> Option<BinaryDivSqrtOps> {
        self.binary_div_sqrt
    }

    pub fn ieee_basic(&self) -> Option<IeeeBasicOps> {
        self.ieee_basic
    }

    pub fn ieee_narrow_widen(&self) -> Option<IeeeNarrowWidenLaw> {
        self.ieee_narrow_widen
    }

    pub fn ieee_arith(&self) -> Option<IeeeArithOps> {
        self.ieee_arith
    }

    pub fn ieee_div_sqrt(&self) -> Option<IeeeDivSqrtOps> {
        self.ieee_div_sqrt
    }

    pub fn order(&self) -> Option<IntegerOrderLaws> {
        self.order
    }

    pub fn binary_add(&self) -> Option<IntegerBinaryAddLaws> {
        self.binary_add
    }

    pub fn clamp(&self) -> Option<IntegerClampLaws> {
        self.clamp
    }

    pub fn compare(&self) -> Option<IntegerCompareLaws> {
        self.compare
    }

    pub fn mul(&self) -> Option<IntegerMulLaws> {
        self.mul
    }

    pub fn div(&self) -> Option<IntegerDivLaws> {
        self.div
    }

    pub fn wrap(&self) -> Option<IntegerWrapLaws> {
        self.wrap
    }

    pub fn floor_div(&self) -> Option<IntegerFloorDivLaws> {
        self.floor_div
    }

    pub fn pow2(&self) -> Option<IntegerPow2Laws> {
        self.pow2
    }

    pub fn bitwise(&self) -> Option<IntegerBitwiseLaws> {
        self.bitwise
    }

    pub fn ieee_order(&self) -> Option<IeeeOrderLaws> {
        self.ieee_order
    }

    pub fn core(&self) -> Option<IntegerCore> {
        self.core
    }

    pub fn common_numerals(&self) -> Option<CommonNumeralChains> {
        self.core.map(|core| core.numerals)
    }

    pub fn ensure_common_numerals(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<CommonNumeralChains> {
        Some(self.ensure_core(arena, declarations)?.numerals)
    }

    pub fn compare_ops(&self) -> Option<IntegerCompareOps> {
        self.compare_ops
    }

    pub fn div_ops(&self) -> Option<IntegerDivOps> {
        self.div_ops
    }

    pub fn div_laws(&self) -> Option<IntegerDivLaws> {
        self.div
    }

    pub fn bitwise_ops(&self) -> Option<IntegerBitwiseOps> {
        self.bitwise_ops
    }

    pub fn pow2_laws(&self) -> Option<IntegerPow2Laws> {
        self.pow2
    }

    pub fn clamp_laws(&self) -> Option<IntegerClampLaws> {
        self.clamp
    }

    pub fn ensure_core(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<IntegerCore> {
        if let Some(core) = self.core {
            return Some(core);
        }
        let core = core::emit_core(arena, declarations)?;
        self.core = Some(core);
        Some(core)
    }

    pub fn ensure_order_laws(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(IntegerCore, IntegerOrderLaws)> {
        let core = self.ensure_core(arena, declarations)?;
        if let Some(order_laws) = self.order {
            return Some((core, order_laws));
        }
        let order_laws = order::emit_order_laws(arena, declarations, core)?;
        self.order = Some(order_laws);
        Some((core, order_laws))
    }

    pub fn ensure_clamp_laws(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(IntegerCore, IntegerOrderLaws, IntegerClampLaws)> {
        let (core, order_laws) = self.ensure_order_laws(arena, declarations)?;
        if let Some(cl) = self.clamp {
            return Some((core, order_laws, cl));
        }
        let cl = clamp::emit_clamp_laws(arena, declarations, core, order_laws)?;
        self.clamp = Some(cl);
        Some((core, order_laws, cl))
    }

    pub fn ensure_compare_ops(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(IntegerCore, IntegerCompareOps)> {
        let core = self.ensure_core(arena, declarations)?;
        if let Some(ops) = self.compare_ops {
            return Some((core, ops));
        }
        let ops = compare::emit_compare_ops(arena, declarations, core)?;
        self.compare_ops = Some(ops);
        Some((core, ops))
    }

    pub fn ensure_compare_laws(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(
        IntegerCore,
        IntegerOrderLaws,
        IntegerCompareOps,
        IntegerCompareLaws,
    )> {
        let (_, ops) = self.ensure_compare_ops(arena, declarations)?;
        let (core, order_laws) = self.ensure_order_laws(arena, declarations)?;
        if let Some(cmp) = self.compare {
            return Some((core, order_laws, ops, cmp));
        }
        let cmp = compare::emit_compare_laws(arena, declarations, core, order_laws, ops)?;
        self.compare = Some(cmp);
        Some((core, order_laws, ops, cmp))
    }

    pub fn ensure_mul_laws(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(IntegerCore, IntegerOrderLaws, IntegerMulLaws)> {
        let (core, order_laws) = self.ensure_order_laws(arena, declarations)?;
        if let Some(mul_laws) = self.mul {
            return Some((core, order_laws, mul_laws));
        }
        let mul_laws = mul::emit_mul_laws(arena, declarations, core, order_laws)?;
        self.mul = Some(mul_laws);
        Some((core, order_laws, mul_laws))
    }

    pub fn ensure_div_ops(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(IntegerCore, IntegerDivOps)> {
        let (core, cmp) = self.ensure_compare_ops(arena, declarations)?;
        if let Some(ops) = self.div_ops {
            return Some((core, ops));
        }
        let ops = div::emit_div_ops(arena, declarations, core, cmp)?;
        self.div_ops = Some(ops);
        Some((core, ops))
    }

    pub fn ensure_div_laws(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(
        IntegerCore,
        IntegerOrderLaws,
        IntegerMulLaws,
        IntegerDivOps,
        IntegerDivLaws,
    )> {
        let (_, cmp) = self.ensure_compare_ops(arena, declarations)?;
        let (_, ops) = self.ensure_div_ops(arena, declarations)?;
        let (core, order_laws, mul_laws) = self.ensure_mul_laws(arena, declarations)?;
        if let Some(laws) = self.div {
            return Some((core, order_laws, mul_laws, ops, laws));
        }
        let laws = div::emit_div_laws(arena, declarations, core, order_laws, mul_laws, cmp, ops)?;
        self.div = Some(laws);
        Some((core, order_laws, mul_laws, ops, laws))
    }

    pub fn ensure_wrap_laws(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(IntegerCore, IntegerOrderLaws, IntegerWrapLaws)> {
        let (core, order_laws, magnitude, ops, div_laws) =
            self.ensure_div_laws(arena, declarations)?;
        if let Some(laws) = self.wrap {
            return Some((core, order_laws, laws));
        }
        let laws = div::emit_wrap_laws(
            arena,
            declarations,
            core,
            order_laws,
            magnitude,
            ops,
            div_laws,
        )?;
        self.wrap = Some(laws);
        Some((core, order_laws, laws))
    }

    pub fn ensure_floor_div_laws(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(
        IntegerCore,
        IntegerOrderLaws,
        IntegerMulLaws,
        IntegerFloorDivLaws,
    )> {
        let (_, cmp) = self.ensure_compare_ops(arena, declarations)?;
        let (core, order_laws, magnitude, ops, div_laws) =
            self.ensure_div_laws(arena, declarations)?;
        if let Some(laws) = self.floor_div {
            return Some((core, order_laws, magnitude, laws));
        }
        let laws = div::emit_floor_div_laws(
            arena,
            declarations,
            core,
            order_laws,
            magnitude,
            cmp,
            ops,
            div_laws,
        )?;
        self.floor_div = Some(laws);
        Some((core, order_laws, magnitude, laws))
    }

    pub fn ensure_binary_add_laws(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(IntegerCore, IntegerOrderLaws, IntegerBinaryAddLaws)> {
        let (core, order_laws) = self.ensure_order_laws(arena, declarations)?;
        if let Some(laws) = self.binary_add {
            return Some((core, order_laws, laws));
        }
        let laws = bitwise::emit_binary_add_laws(arena, declarations, core, order_laws)?;
        self.binary_add = Some(laws);
        Some((core, order_laws, laws))
    }

    pub fn ensure_pow2_laws(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(
        IntegerCore,
        IntegerOrderLaws,
        IntegerMulLaws,
        IntegerPow2Laws,
    )> {
        let (core, order_laws, mul_laws) = self.ensure_mul_laws(arena, declarations)?;
        if let Some(pow2_laws) = self.pow2 {
            return Some((core, order_laws, mul_laws, pow2_laws));
        }
        let pow2_laws = pow2::emit_pow2_laws(arena, declarations, core, order_laws, mul_laws)?;
        self.pow2 = Some(pow2_laws);
        Some((core, order_laws, mul_laws, pow2_laws))
    }

    pub fn ensure_bitwise_ops(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(IntegerCore, IntegerBitwiseOps)> {
        let core = self.ensure_core(arena, declarations)?;
        if let Some(ops) = self.bitwise_ops {
            return Some((core, ops));
        }
        let ops = bitwise::emit_bitwise_ops(arena, declarations, core)?;
        self.bitwise_ops = Some(ops);
        Some((core, ops))
    }

    pub fn ensure_bitwise_laws(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(
        IntegerCore,
        IntegerOrderLaws,
        IntegerMulLaws,
        IntegerPow2Laws,
        IntegerBitwiseOps,
        IntegerBitwiseLaws,
    )> {
        let (_, ops) = self.ensure_bitwise_ops(arena, declarations)?;
        let (_, _, ba) = self.ensure_binary_add_laws(arena, declarations)?;
        let (core, order_laws, magnitude, pow2_laws) =
            self.ensure_pow2_laws(arena, declarations)?;
        if let Some(laws) = self.bitwise {
            return Some((core, order_laws, magnitude, pow2_laws, ops, laws));
        }
        let laws = bitwise::emit_bitwise_laws(
            arena,
            declarations,
            core,
            order_laws,
            magnitude,
            pow2_laws,
            ops,
            ba,
        )?;
        self.bitwise = Some(laws);
        Some((core, order_laws, magnitude, pow2_laws, ops, laws))
    }

    pub fn binary_ops(&self) -> Option<BinaryOps> {
        self.binary_ops
    }

    pub fn ensure_binary_ops(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<BinaryOps> {
        if let Some(ops) = self.binary_ops {
            return Some(ops);
        }
        let ops = binary::emit_binary_ops(arena, declarations)?;
        self.binary_ops = Some(ops);
        Some(ops)
    }

    pub fn ensure_binary_order_laws(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(BinaryOps, BinaryOrderLaws)> {
        let ops = self.ensure_binary_ops(arena, declarations)?;
        if let Some(laws) = self.binary_order {
            return Some((ops, laws));
        }
        let laws = binary::emit_binary_order_laws(arena, declarations, ops)?;
        self.binary_order = Some(laws);
        Some((ops, laws))
    }

    pub fn ensure_binary_arith_ops(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(BinaryOps, BinaryArithOps)> {
        let ops = self.ensure_binary_ops(arena, declarations)?;
        if let Some(arith) = self.binary_arith {
            return Some((ops, arith));
        }
        let arith = binary::emit_binary_arith_ops(arena, declarations, ops)?;
        self.binary_arith = Some(arith);
        Some((ops, arith))
    }

    pub fn ensure_binary_int_bridge(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(IntegerCore, BinaryOps, BinaryArithOps, BinaryIntBridge)> {
        let core = self.ensure_core(arena, declarations)?;
        let (ops, arith) = self.ensure_binary_arith_ops(arena, declarations)?;
        if let Some(bridge) = self.binary_bridge {
            return Some((core, ops, arith, bridge));
        }
        let bridge = binary::emit_binary_int_bridge(arena, declarations, core, ops, arith)?;
        self.binary_bridge = Some(bridge);
        Some((core, ops, arith, bridge))
    }

    pub fn ensure_binary_div_sqrt_ops(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(BinaryOps, BinaryArithOps, BinaryIntBridge, BinaryDivSqrtOps)> {
        let (core, order_laws, mul_laws) = self.ensure_mul_laws(arena, declarations)?;
        let (_, cmp) = self.ensure_compare_ops(arena, declarations)?;
        let (_, _, ba) = self.ensure_binary_add_laws(arena, declarations)?;
        let (_, ops, arith, bridge) = self.ensure_binary_int_bridge(arena, declarations)?;
        if let Some(bds) = self.binary_div_sqrt {
            return Some((ops, arith, bridge, bds));
        }
        let bds = binary::emit_binary_div_sqrt_ops(
            arena,
            declarations,
            core,
            order_laws,
            mul_laws,
            cmp,
            ba,
            ops,
            arith,
            bridge,
        )?;
        self.binary_div_sqrt = Some(bds);
        Some((ops, arith, bridge, bds))
    }

    pub fn ieee_ops(&self) -> Option<IeeeOps> {
        self.ieee_ops
    }

    pub fn ensure_ieee_ops(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(BinaryOps, IeeeOps)> {
        let bin = self.ensure_binary_ops(arena, declarations)?;
        if let Some(ops) = self.ieee_ops {
            return Some((bin, ops));
        }
        let ops = ieee::emit_ieee_ops(arena, declarations, bin)?;
        self.ieee_ops = Some(ops);
        Some((bin, ops))
    }

    pub fn ensure_ieee_order_laws(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(BinaryOps, BinaryOrderLaws, IeeeOrderLaws)> {
        let (bin, ops) = self.ensure_ieee_ops(arena, declarations)?;
        let (_, bl) = self.ensure_binary_order_laws(arena, declarations)?;
        if let Some(laws) = self.ieee_order {
            return Some((bin, bl, laws));
        }
        let laws = ieee::emit_ieee_order_laws(arena, declarations, bin, bl, ops)?;
        self.ieee_order = Some(laws);
        Some((bin, bl, laws))
    }

    pub fn ensure_ieee_basic_ops(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(BinaryOps, BinaryArithOps, IeeeOps, IeeeBasicOps)> {
        let (bin, ops) = self.ensure_ieee_ops(arena, declarations)?;
        let (_, arith) = self.ensure_binary_arith_ops(arena, declarations)?;
        if let Some(basic) = self.ieee_basic {
            return Some((bin, arith, ops, basic));
        }
        let basic = ieee_arith::emit_ieee_basic_ops(arena, declarations, bin, arith, ops)?;
        self.ieee_basic = Some(basic);
        Some((bin, arith, ops, basic))
    }

    pub fn ensure_ieee_narrow_widen_law(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(
        BinaryOps,
        BinaryArithOps,
        IeeeOps,
        IeeeBasicOps,
        IeeeNarrowWidenLaw,
    )> {
        let (bin, arith, ops, basic) = self.ensure_ieee_basic_ops(arena, declarations)?;
        if let Some(law) = self.ieee_narrow_widen {
            return Some((bin, arith, ops, basic, law));
        }
        let law =
            ieee_arith::emit_ieee_narrow_widen_law(arena, declarations, bin, arith, ops, basic)?;
        self.ieee_narrow_widen = Some(law);
        Some((bin, arith, ops, basic, law))
    }

    pub fn ensure_ieee_arith_ops(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(
        BinaryOps,
        BinaryArithOps,
        IeeeOps,
        IeeeBasicOps,
        IeeeArithOps,
    )> {
        let (bin, arith, ops, basic) = self.ensure_ieee_basic_ops(arena, declarations)?;
        if let Some(ia) = self.ieee_arith {
            return Some((bin, arith, ops, basic, ia));
        }
        let ia = ieee_arith::emit_ieee_arith_ops(arena, declarations, bin, arith, ops, basic)?;
        self.ieee_arith = Some(ia);
        Some((bin, arith, ops, basic, ia))
    }

    pub fn ensure_ieee_div_sqrt_ops(
        &mut self,
        arena: &mut TermArena,
        declarations: &mut Vec<Declaration>,
    ) -> Option<(
        BinaryOps,
        BinaryArithOps,
        BinaryDivSqrtOps,
        IeeeOps,
        IeeeBasicOps,
        IeeeArithOps,
        IeeeDivSqrtOps,
    )> {
        let (bin, arith, _, bds) = self.ensure_binary_div_sqrt_ops(arena, declarations)?;
        let (_, _, ops, basic, ia) = self.ensure_ieee_arith_ops(arena, declarations)?;
        if let Some(ids) = self.ieee_div_sqrt {
            return Some((bin, arith, bds, ops, basic, ia, ids));
        }
        let ids = ieee_arith::emit_ieee_div_sqrt_ops(
            arena,
            declarations,
            bin,
            arith,
            bds,
            ops,
            basic,
            ia,
        )?;
        self.ieee_div_sqrt = Some(ids);
        Some((bin, arith, bds, ops, basic, ia, ids))
    }
}

/// Pre-checked slices of the zero-assumption integer arithmetic theory.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum IntegerTheoryTier {
    /// Base `Nat`, `Int`, arithmetic operators, numerals, and `<`/`<=`.
    Core,
    /// `Core` plus additive group, subtraction, order, clamp, binary-add, and discreteness theorems.
    Order,
    /// `Order` plus comparison, multiplication, and power-of-two theorems.
    Standard,
    /// `Standard` plus division, remainder, wrapping, and floor-division theorems.
    Div,
    /// `Div` plus bitwise operator and law theorems (shared with `DivBitwise` so
    /// bitwise laws are kernel-checked at most once per process).
    Bitwise,
    /// `Div` plus bitwise operator and law theorems for proof evidence records using both.
    DivBitwise,
    /// `Core` plus the binary integer bridge, checked IEEE-754 arithmetic, and
    /// the widening-narrowing roundtrip theorem.
    IeeeArith,
    /// `Bitwise` plus checked binary and IEEE-754 division, square root, and
    /// the widening-narrowing roundtrip theorem.
    IeeeDivSqrt,
}

/// A kernel-verified prefix of [`IntegerTheory`] sealed to its own append-only
/// [`TermArena`] identity.
///
/// Only this module can construct a `CheckedIntegerPrefix`, and every
/// declaration in it is verified by `check_signature` or `extend_signature`
/// with zero assumptions. Callers start a proof evidence record from [`Self::instantiate`]
/// and verify the completed proof evidence with [`Self::verify_proof_evidence`],
/// which checks only the declarations after the verified prefix plus the
/// proof evidence's own judgment (falling back to full verification if the arena
/// or prefix signature differs in any way).
pub struct CheckedIntegerPrefix {
    frozen: std::sync::Arc<crate::term::FrozenTermPrefix>, // Immutable arena backing shared by every delta `TermArena`.
    prefix_id: u64, // Non-zero identity tying an arena's frozen base to this exact checked prefix.
    signature: Signature,
    theory: IntegerTheory,
    assumption_free_closed: bool, // True only when every prefix decl is assumption-free and all frozen constants stay within `signature.len()`.
}

impl CheckedIntegerPrefix {
    /// Borrow the backing storage of a process-wide checked tier without cloning it.
    pub fn frozen_prefix(&'static self) -> &'static crate::term::FrozenTermPrefix {
        &self.frozen
    }

    /// Returns the kernel-verified static prefix for `tier`, built and checked
    /// once per process on first demand.
    pub fn get(tier: IntegerTheoryTier) -> &'static Self {
        match tier {
            IntegerTheoryTier::Core => checked_core_prefix(),
            IntegerTheoryTier::Order => checked_order_prefix(),
            IntegerTheoryTier::Standard => checked_standard_prefix(),
            IntegerTheoryTier::Div => checked_div_prefix(),
            IntegerTheoryTier::Bitwise | IntegerTheoryTier::DivBitwise => {
                // Share one prefix across both tiers so bitwise laws are kernel-checked at most once per process.
                checked_div_bitwise_prefix()
            }
            IntegerTheoryTier::IeeeArith => checked_ieee_arith_prefix(),
            IntegerTheoryTier::IeeeDivSqrt => checked_ieee_div_sqrt_prefix(),
        }
    }

    /// Resets `arena` in place to share this immutable verified prefix while
    /// preserving `arena`'s allocated local buffers.
    pub fn reset_arena(&self, arena: &mut TermArena) {
        arena.reset_to_frozen_prefix(std::sync::Arc::clone(&self.frozen));
    }

    #[inline]
    pub fn theory(&self) -> IntegerTheory {
        self.theory
    }

    #[inline]
    pub fn signature_declarations(&self) -> &[Declaration] {
        self.signature.declarations()
    }

    #[inline]
    pub fn signature_len(&self) -> usize {
        self.signature.len()
    }

    #[inline]
    pub fn frozen_term_count(&self) -> usize {
        self.frozen.len() as usize
    }

    /// Approximate heap footprint of this checked prefix's frozen term arena
    /// and signature table, used to enforce worker schema-cache byte budgets.
    #[inline]
    pub fn estimated_bytes(&self) -> usize {
        self.frozen.len() as usize * 48 + self.signature.len() * std::mem::size_of::<Declaration>()
    }

    /// Extends this verified assumption-free prefix with closed, non-assumption
    /// ordinary definitions (`Declaration::definition(0, ty, body)`) living in
    /// `arena`, checking every appended declaration strictly through
    /// `check_signature_extension_delta_with_scratch` and sealing the extended
    /// arena into an immutable `FrozenTermPrefix`.
    ///
    /// Fails closed if `self` is not assumption-free closed, if `arena` does
    /// not share `self`'s append-only prefix identity, if any declaration is an
    /// assumption / non-ordinary / universe-polymorphic / out-of-arena handle,
    /// if the kernel rejects any declaration, or if any frozen constant escapes
    /// the extended signature.
    pub fn extend_checked_definitions(
        &self,
        mut arena: TermArena,
        extra_declarations: &[Declaration],
        budget: &mut crate::Budget,
    ) -> Result<Self, crate::CoreError> {
        if !self.assumption_free_closed
            || self.prefix_id == 0
            || arena.prefix_id() != self.prefix_id
            || !arena.is_all_valid_and_interned()
        {
            return Err(crate::CoreError::DummyTerm);
        }
        if extra_declarations.is_empty() {
            return Ok(Self {
                frozen: std::sync::Arc::clone(&self.frozen),
                prefix_id: self.prefix_id,
                signature: self.signature.clone(),
                theory: self.theory,
                assumption_free_closed: true,
            });
        }
        for declaration in extra_declarations {
            if !matches!(declaration.kind, crate::DeclarationKind::Ordinary)
                || declaration.level_arity != 0
            {
                return Err(crate::CoreError::DummyTerm);
            }
            let Some(body) = declaration.body else {
                return Err(crate::CoreError::DummyTerm);
            };
            arena
                .try_node(declaration.ty)
                .ok_or(crate::CoreError::DummyTerm)?;
            arena.try_node(body).ok_or(crate::CoreError::DummyTerm)?;
        }
        let flat_signature = {
            let mut pooled = crate::typing::VerifyScratch::acquire(&arena);
            let scratch = pooled.get_mut();
            let delta_buffer = std::mem::take(&mut scratch.delta_declarations);
            let delta_signature = self
                .signature
                .fork_delta_reusing(delta_buffer, extra_declarations.len());
            let checked = crate::signature::check_signature_extension_delta_with_scratch(
                &mut arena,
                delta_signature,
                extra_declarations,
                budget,
                scratch,
            )
            .map_err(|failure| failure.error)?;
            let roots = extra_declarations
                .iter()
                .flat_map(|decl| [decl.ty, decl.body.expect("checked body")]);
            let assumption_count =
                crate::signature::declaration_assumption_closure_count_beyond_prefix_delta_with_scratch(
                    &arena,
                    extra_declarations,
                    roots,
                    self.frozen.len(),
                    self.signature.len(),
                    scratch,
                );
            if assumption_count != 0 {
                scratch.delta_declarations = checked.reclaim_delta_declarations();
                return Err(crate::CoreError::DummyTerm);
            }
            let flat = checked.prefix(checked.len());
            scratch.delta_declarations = checked.reclaim_delta_declarations();
            flat
        };
        let frozen = arena.into_frozen_prefix();
        if !frozen.all_constants_below(flat_signature.len()) {
            return Err(crate::CoreError::DummyTerm);
        }
        let prefix_id = frozen.prefix_id();
        Ok(Self {
            frozen,
            prefix_id,
            signature: flat_signature,
            theory: self.theory,
            assumption_free_closed: true,
        })
    }

    /// Instantiates a fresh delta `TermArena` backed by the immutable verified
    /// prefix (O(1) shared base without cloning the prefix's term or intern
    /// tables), along with the prefix declaration list and theory index map.
    pub fn instantiate(&self) -> (TermArena, Vec<Declaration>, IntegerTheory) {
        let mut declarations = Vec::with_capacity(self.signature.len() + 64);
        declarations.extend_from_slice(self.signature.declarations());
        (
            TermArena::from_frozen_prefix(std::sync::Arc::clone(&self.frozen)),
            declarations,
            self.theory,
        )
    }

    /// Verifies `proof_evidence` in `arena`, skipping re-verification of the
    /// already-checked prefix declarations when `arena` still carries this
    /// prefix's append-only identity and `proof_evidence.signature` begins with
    /// the exact verified prefix declarations. Any mismatch falls back to full
    /// `verify_mathematical_proof_evidence`.
    pub fn verify_proof_evidence(
        &self,
        arena: &mut TermArena,
        proof_evidence: &crate::MathematicalProofEvidence,
        budget: &mut crate::Budget,
    ) -> Result<(), crate::CoreError> {
        self.verify_proof_evidence_with_assumption_count(arena, proof_evidence, budget)
            .map(|_| ())
    }

    /// Like [`Self::verify_proof_evidence`], returning the exact count of
    /// assumption declarations reachable from the proof evidence's roots without
    /// re-walking the assumption-free frozen prefix.
    pub fn verify_proof_evidence_with_assumption_count(
        &self,
        arena: &mut TermArena,
        proof_evidence: &crate::MathematicalProofEvidence,
        budget: &mut crate::Budget,
    ) -> Result<usize, crate::CoreError> {
        let prefix_len = self.signature.len();
        if self.prefix_id == 0
            || arena.prefix_id() != self.prefix_id
            || !arena.is_all_valid_and_interned()
            || proof_evidence.signature.len() < prefix_len
            || proof_evidence.signature[..prefix_len] != *self.signature.declarations()
        {
            crate::verify_mathematical_proof_evidence(arena, proof_evidence, budget)?;
            return Ok(crate::proof_evidence_assumption_closure_count(
                arena,
                proof_evidence,
            ));
        }
        for declaration in &proof_evidence.signature[prefix_len..] {
            arena
                .try_node(declaration.ty)
                .ok_or(crate::CoreError::DummyTerm)?;
            if let Some(body) = declaration.body {
                arena.try_node(body).ok_or(crate::CoreError::DummyTerm)?;
            }
        }
        let mut pooled = crate::typing::VerifyScratch::acquire(arena);
        let scratch = pooled.get_mut();
        if proof_evidence.signature.len() == prefix_len {
            crate::proof_evidence::verify_proof_evidence_judgment(
                arena,
                self.signature.clone(),
                crate::proof_evidence::ProofEvidenceScratch::Pooled(scratch),
                crate::proof_evidence::ProofEvidenceJudgment::from_evidence(proof_evidence),
                budget,
            )?;
        } else {
            let delta_buffer = std::mem::take(&mut scratch.delta_declarations);
            let delta_signature = self
                .signature
                .fork_delta_reusing(delta_buffer, proof_evidence.signature.len() - prefix_len);
            let signature = crate::signature::check_signature_extension_with_scratch(
                arena,
                delta_signature,
                &proof_evidence.signature,
                prefix_len,
                budget,
                scratch,
            )
            .map_err(|failure| failure.error)?;
            let returned_signature = crate::proof_evidence::verify_proof_evidence_judgment(
                arena,
                signature,
                crate::proof_evidence::ProofEvidenceScratch::Pooled(scratch),
                crate::proof_evidence::ProofEvidenceJudgment::from_evidence(proof_evidence),
                budget,
            )?;
            scratch.delta_declarations = returned_signature.reclaim_delta_declarations();
        }
        Ok(self.assumption_closure_count_checked(arena, proof_evidence))
    }

    /// Verifies a proof evidence record whose signature is strictly this
    /// verified prefix followed by `extra_declarations`, avoiding copying or
    /// comparing the prefix declaration slice on every obligation.
    pub fn verify_delta_proof_evidence_with_assumption_count(
        &self,
        arena: &mut TermArena,
        extra_declarations: &[Declaration],
        level_arity: u32,
        context: &[TermHandle],
        term: TermHandle,
        expected: TermHandle,
        budget: &mut crate::Budget,
    ) -> Result<usize, crate::CoreError> {
        if self.prefix_id == 0
            || arena.prefix_id() != self.prefix_id
            || !arena.is_all_valid_and_interned()
        {
            let mut signature = Vec::with_capacity(self.signature.len() + extra_declarations.len());
            signature.extend_from_slice(self.signature.declarations());
            signature.extend_from_slice(extra_declarations);
            let evidence = crate::MathematicalProofEvidence {
                signature,
                level_arity,
                context: context.to_vec(),
                term,
                expected,
            };
            crate::verify_mathematical_proof_evidence(arena, &evidence, budget)?;
            return Ok(crate::proof_evidence_assumption_closure_count(
                arena, &evidence,
            ));
        }
        for declaration in extra_declarations {
            arena
                .try_node(declaration.ty)
                .ok_or(crate::CoreError::DummyTerm)?;
            if let Some(body) = declaration.body {
                arena.try_node(body).ok_or(crate::CoreError::DummyTerm)?;
            }
        }
        let mut pooled = crate::typing::VerifyScratch::acquire(arena);
        let scratch = pooled.get_mut();
        let delta_buffer = std::mem::take(&mut scratch.delta_declarations);
        let delta_signature = self
            .signature
            .fork_delta_reusing(delta_buffer, extra_declarations.len());
        let signature = if extra_declarations.is_empty() {
            delta_signature
        } else {
            crate::signature::check_signature_extension_delta_with_scratch(
                arena,
                delta_signature,
                extra_declarations,
                budget,
                scratch,
            )
            .map_err(|failure| failure.error)?
        };
        let returned_signature = crate::proof_evidence::verify_proof_evidence_judgment(
            arena,
            signature,
            crate::proof_evidence::ProofEvidenceScratch::Pooled(scratch),
            crate::proof_evidence::ProofEvidenceJudgment {
                level_arity,
                context_bindings: context,
                term,
                expected,
            },
            budget,
        )?;
        scratch.delta_declarations = returned_signature.reclaim_delta_declarations();
        if !self.assumption_free_closed {
            let mut signature = Vec::with_capacity(self.signature.len() + extra_declarations.len());
            signature.extend_from_slice(self.signature.declarations());
            signature.extend_from_slice(extra_declarations);
            let evidence = crate::MathematicalProofEvidence {
                signature,
                level_arity,
                context: context.to_vec(),
                term,
                expected,
            };
            return Ok(crate::proof_evidence_assumption_closure_count(
                arena, &evidence,
            ));
        }
        let roots = context.iter().copied().chain([term, expected]);
        Ok(
            crate::signature::declaration_assumption_closure_count_beyond_prefix_delta_with_scratch(
                arena,
                extra_declarations,
                roots,
                self.frozen.len(),
                self.signature.len(),
                scratch,
            ),
        )
    }

    /// Counts reachable assumption declarations in `proof_evidence`, skipping the
    /// verified assumption-free frozen prefix when `arena` and `proof_evidence`
    /// still match this prefix.
    pub fn proof_evidence_assumption_closure_count(
        &self,
        arena: &TermArena,
        proof_evidence: &crate::MathematicalProofEvidence,
    ) -> usize {
        let prefix_len = self.signature.len();
        if self.assumption_free_closed
            && self.prefix_id != 0
            && arena.prefix_id() == self.prefix_id
            && arena.is_all_valid_and_interned()
            && proof_evidence.signature.len() >= prefix_len
            && proof_evidence.signature[..prefix_len] == *self.signature.declarations()
        {
            return self.assumption_closure_count_checked(arena, proof_evidence);
        }
        crate::proof_evidence_assumption_closure_count(arena, proof_evidence)
    }

    fn assumption_closure_count_checked(
        &self,
        arena: &TermArena,
        proof_evidence: &crate::MathematicalProofEvidence,
    ) -> usize {
        if !self.assumption_free_closed {
            return crate::proof_evidence_assumption_closure_count(arena, proof_evidence);
        }
        let roots = proof_evidence
            .context
            .iter()
            .copied()
            .chain([proof_evidence.term, proof_evidence.expected]);
        crate::signature::declaration_assumption_closure_count_beyond_prefix(
            arena,
            &proof_evidence.signature,
            roots,
            self.frozen.len(),
            self.signature.len(),
        )
    }

    fn seal_frozen(
        frozen: std::sync::Arc<crate::term::FrozenTermPrefix>,
        signature: Signature,
        theory: IntegerTheory,
    ) -> Self {
        let prefix_id = frozen.prefix_id();
        let assumption_free_closed = signature
            .declarations()
            .iter()
            .all(|decl| !decl.is_assumption())
            && frozen.all_constants_below(signature.len());
        Self {
            frozen,
            prefix_id,
            signature,
            theory,
            assumption_free_closed,
        }
    }

    fn seal(arena: TermArena, signature: Signature, theory: IntegerTheory) -> Self {
        Self::seal_frozen(arena.into_frozen_prefix(), signature, theory)
    }

    fn build_stages(
        stages: impl FnOnce(
            &mut IntegerTheory,
            &mut TermArena,
            &mut Vec<Declaration>,
            &mut Signature,
            &mut crate::typing::VerifyScratch,
        ),
    ) -> Self {
        let mut arena = TermArena::new();
        let mut declarations = Vec::with_capacity(256);
        let mut theory = IntegerTheory::default();
        let mut signature = Signature::new();
        {
            let mut pooled = crate::typing::VerifyScratch::acquire(&arena);
            let scratch = pooled.get_mut();
            stages(
                &mut theory,
                &mut arena,
                &mut declarations,
                &mut signature,
                scratch,
            );
        }
        Self::seal(arena, signature, theory)
    }

    fn extend_stages(
        base: &Self,
        stages: impl FnOnce(
            &mut IntegerTheory,
            &mut TermArena,
            &mut Vec<Declaration>,
            &mut Signature,
            &mut crate::typing::VerifyScratch,
        ),
    ) -> Self {
        let (mut arena, mut declarations, mut theory) = base.instantiate();
        let mut signature = base.signature.clone();
        {
            let mut pooled = crate::typing::VerifyScratch::acquire(&arena);
            let scratch = pooled.get_mut();
            stages(
                &mut theory,
                &mut arena,
                &mut declarations,
                &mut signature,
                scratch,
            );
        }
        Self::seal(arena, signature, theory)
    }
}

fn check_prefix_stage(
    theory: &mut IntegerTheory,
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    signature: &mut Signature,
    scratch: &mut crate::typing::VerifyScratch,
    emit: impl FnOnce(&mut IntegerTheory, &mut TermArena, &mut Vec<Declaration>),
) {
    let start = declarations.len();
    emit(theory, arena, declarations);
    let mut budget = crate::Budget::new(crate::DEFAULT_CONVERSION_STEPS);
    let checked = std::mem::replace(signature, Signature::new());
    *signature = crate::signature::check_signature_extension_with_scratch(
        arena,
        checked,
        declarations,
        start,
        &mut budget,
        scratch,
    )
    .expect("static integer arithmetic theory extension must check in kernel");
}

fn emit_core_stage(
    theory: &mut IntegerTheory,
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
) {
    theory
        .ensure_common_numerals(arena, declarations)
        .expect("emit common binary numeral chains");
}

fn emit_order_stage(
    theory: &mut IntegerTheory,
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
) {
    theory
        .ensure_order_laws(arena, declarations)
        .expect("emit integer order laws");
    theory
        .ensure_clamp_laws(arena, declarations)
        .expect("emit integer clamp laws");
    theory
        .ensure_binary_add_laws(arena, declarations)
        .expect("emit integer binary add laws");
}

fn emit_standard_stage(
    theory: &mut IntegerTheory,
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
) {
    theory
        .ensure_compare_laws(arena, declarations)
        .expect("emit integer compare laws");
    theory
        .ensure_mul_laws(arena, declarations)
        .expect("emit integer mul laws");
    theory
        .ensure_pow2_laws(arena, declarations)
        .expect("emit integer pow2 laws");
}

static CORE_PREFIX: std::sync::OnceLock<CheckedIntegerPrefix> = std::sync::OnceLock::new();
static ORDER_PREFIX: std::sync::OnceLock<CheckedIntegerPrefix> = std::sync::OnceLock::new();
static STANDARD_PREFIX: std::sync::OnceLock<CheckedIntegerPrefix> = std::sync::OnceLock::new();
static DIV_PREFIX: std::sync::OnceLock<CheckedIntegerPrefix> = std::sync::OnceLock::new();

fn emit_div_stage(
    theory: &mut IntegerTheory,
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
) {
    theory
        .ensure_div_laws(arena, declarations)
        .expect("emit integer div laws");
    theory
        .ensure_wrap_laws(arena, declarations)
        .expect("emit integer wrap laws");
    theory
        .ensure_floor_div_laws(arena, declarations)
        .expect("emit integer floor div laws");
}

fn checked_core_prefix() -> &'static CheckedIntegerPrefix {
    CORE_PREFIX.get_or_init(|| {
        CheckedIntegerPrefix::build_stages(|theory, arena, declarations, signature, scratch| {
            check_prefix_stage(
                theory,
                arena,
                declarations,
                signature,
                scratch,
                emit_core_stage,
            );
        })
    })
}

fn checked_order_prefix() -> &'static CheckedIntegerPrefix {
    ORDER_PREFIX.get_or_init(|| {
        CheckedIntegerPrefix::extend_stages(
            checked_core_prefix(),
            |theory, arena, declarations, signature, scratch| {
                check_prefix_stage(
                    theory,
                    arena,
                    declarations,
                    signature,
                    scratch,
                    emit_order_stage,
                );
            },
        )
    })
}

fn checked_standard_prefix() -> &'static CheckedIntegerPrefix {
    STANDARD_PREFIX.get_or_init(|| {
        CheckedIntegerPrefix::extend_stages(
            checked_order_prefix(),
            |theory, arena, declarations, signature, scratch| {
                check_prefix_stage(
                    theory,
                    arena,
                    declarations,
                    signature,
                    scratch,
                    emit_standard_stage,
                );
            },
        )
    })
}

fn checked_div_prefix() -> &'static CheckedIntegerPrefix {
    DIV_PREFIX.get_or_init(|| {
        CheckedIntegerPrefix::extend_stages(
            checked_standard_prefix(),
            |theory, arena, declarations, signature, scratch| {
                check_prefix_stage(
                    theory,
                    arena,
                    declarations,
                    signature,
                    scratch,
                    emit_div_stage,
                );
            },
        )
    })
}

fn checked_div_bitwise_prefix() -> &'static CheckedIntegerPrefix {
    static PREFIX: std::sync::OnceLock<CheckedIntegerPrefix> = std::sync::OnceLock::new();
    PREFIX.get_or_init(|| {
        CheckedIntegerPrefix::extend_stages(
            checked_div_prefix(),
            |theory, arena, declarations, signature, scratch| {
                check_prefix_stage(
                    theory,
                    arena,
                    declarations,
                    signature,
                    scratch,
                    |theory, arena, declarations| {
                        theory
                            .ensure_bitwise_laws(arena, declarations)
                            .expect("emit integer bitwise laws");
                    },
                );
            },
        )
    })
}

fn checked_ieee_arith_prefix() -> &'static CheckedIntegerPrefix {
    static PREFIX: std::sync::OnceLock<CheckedIntegerPrefix> = std::sync::OnceLock::new();
    PREFIX.get_or_init(|| {
        CheckedIntegerPrefix::extend_stages(
            checked_standard_prefix(),
            |theory, arena, declarations, signature, scratch| {
                check_prefix_stage(
                    theory,
                    arena,
                    declarations,
                    signature,
                    scratch,
                    |theory, arena, declarations| {
                        theory
                            .ensure_ieee_order_laws(arena, declarations)
                            .expect("emit ieee order laws");
                        theory
                            .ensure_binary_int_bridge(arena, declarations)
                            .expect("emit binary int bridge");
                        theory
                            .ensure_ieee_arith_ops(arena, declarations)
                            .expect("emit ieee arith ops");
                    },
                );
                check_prefix_stage(
                    theory,
                    arena,
                    declarations,
                    signature,
                    scratch,
                    |theory, arena, declarations| {
                        theory
                            .ensure_ieee_narrow_widen_law(arena, declarations)
                            .expect("emit ieee narrow widen law");
                    },
                );
            },
        )
    })
}

fn checked_ieee_div_sqrt_prefix() -> &'static CheckedIntegerPrefix {
    static PREFIX: std::sync::OnceLock<CheckedIntegerPrefix> = std::sync::OnceLock::new();
    PREFIX.get_or_init(|| {
        CheckedIntegerPrefix::extend_stages(
            checked_div_bitwise_prefix(),
            |theory, arena, declarations, signature, scratch| {
                check_prefix_stage(
                    theory,
                    arena,
                    declarations,
                    signature,
                    scratch,
                    |theory, arena, declarations| {
                        theory
                            .ensure_ieee_order_laws(arena, declarations)
                            .expect("emit ieee order laws");
                        theory
                            .ensure_binary_int_bridge(arena, declarations)
                            .expect("emit binary int bridge");
                        theory
                            .ensure_binary_div_sqrt_ops(arena, declarations)
                            .expect("emit binary div/sqrt ops");
                    },
                );
                check_prefix_stage(
                    theory,
                    arena,
                    declarations,
                    signature,
                    scratch,
                    |theory, arena, declarations| {
                        theory
                            .ensure_ieee_arith_ops(arena, declarations)
                            .expect("emit ieee arith ops");
                        theory
                            .ensure_ieee_narrow_widen_law(arena, declarations)
                            .expect("emit ieee narrow widen law");
                    },
                );
                check_prefix_stage(
                    theory,
                    arena,
                    declarations,
                    signature,
                    scratch,
                    |theory, arena, declarations| {
                        theory
                            .ensure_ieee_div_sqrt_ops(arena, declarations)
                            .expect("emit ieee div/sqrt ops");
                    },
                );
            },
        )
    })
}

/// Named-binder term builder over `TermArena` for readable, de-Bruijn-safe proof construction.
/// Uses interior mutability so nested proof expressions like `b.sym(..., b.app2(...))` compose naturally.
pub(super) struct Builder<'a> {
    arena: RefCell<&'a mut TermArena>, // Borrowed only inside leaf helpers so nested closure calls never overlap borrows.
    scope: RefCell<Vec<&'static str>>, // Active binder names from outermost to innermost; de Bruijn index is `len - 1 - pos`.
}

impl<'a> Builder<'a> {
    pub(super) fn new(arena: &'a mut TermArena) -> Self {
        Self {
            arena: RefCell::new(arena),
            scope: RefCell::new(Vec::new()),
        }
    }

    // Keep the arena borrow and cleanup for an unconsumed term in one place.
    // Inlining this into every proof constructor duplicates both paths for
    // each nested expression in the generated arithmetic definitions.
    #[inline(never)]
    fn insert(&self, term: Term) -> TermHandle {
        self.arena.borrow_mut().insert(term)
    }

    fn shift(&self, term: TermHandle, cutoff: u32, amount: u32) -> TermHandle {
        shift(*self.arena.borrow_mut(), term, cutoff, amount)
    }

    pub(super) fn var(&self, name: &str) -> TermHandle {
        let de_bruijn_index = {
            let scope = self.scope.borrow();
            let binder_position = scope
                .iter()
                .rposition(|&entry| entry == name)
                .unwrap_or_else(|| panic!("unbound variable `{name}` in scope {:?}", *scope));
            (scope.len() - 1 - binder_position) as u32
        };
        self.insert(Term::Variable(de_bruijn_index))
    }

    pub(super) fn c0(&self, declaration: u32) -> TermHandle {
        self.insert(Term::Constant {
            declaration,
            levels: Vec::new(),
        })
    }

    pub(super) fn c_level(&self, declaration: u32, level: u32) -> TermHandle {
        self.insert(Term::Constant {
            declaration,
            levels: vec![Level::Constant(level)],
        })
    }

    pub(super) fn type_n(&self, universe_level: u32) -> TermHandle {
        self.insert(Term::Sort(Sort::Type(Level::Constant(universe_level))))
    }

    pub(super) fn empty(&self) -> TermHandle {
        self.insert(Term::Empty)
    }

    pub(super) fn empty_eliminate(&self, ty: TermHandle, scrutinee: TermHandle) -> TermHandle {
        self.insert(Term::EmptyEliminate { ty, scrutinee })
    }

    pub(super) fn boxed(&self, ty: TermHandle) -> TermHandle {
        self.insert(Term::Box { ty })
    }

    pub(super) fn box_eliminate(
        &self,
        motive: TermHandle,
        body: TermHandle,
        scrutinee: TermHandle,
    ) -> TermHandle {
        self.insert(Term::BoxEliminate {
            motive,
            body,
            scrutinee,
        })
    }

    pub(super) fn two(&self) -> TermHandle {
        self.insert(Term::Two)
    }

    pub(super) fn two_zero(&self) -> TermHandle {
        self.insert(Term::TwoZero)
    }

    pub(super) fn two_one(&self) -> TermHandle {
        self.insert(Term::TwoOne)
    }

    pub(super) fn case_two(
        &self,
        motive: TermHandle,
        zero_branch: TermHandle,
        one_branch: TermHandle,
        scrutinee: TermHandle,
    ) -> TermHandle {
        self.insert(Term::CaseTwo {
            motive,
            zero_branch,
            one_branch,
            scrutinee,
        })
    }

    // Share scope mutations across all flat and macro-generated proof constructors.
    #[inline(never)]
    pub(super) fn enter_binder(&self, name: &'static str) {
        self.scope.borrow_mut().push(name);
    }

    #[inline(never)]
    fn finish_binder(&self, term: Term) -> TermHandle {
        self.scope.borrow_mut().pop();
        self.insert(term)
    }

    #[inline(never)]
    pub(super) fn finish_pi(&self, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        self.finish_binder(Term::Pi { domain, codomain })
    }

    #[inline(never)]
    pub(super) fn finish_lambda(&self, domain: TermHandle, body: TermHandle) -> TermHandle {
        self.finish_binder(Term::Lambda { domain, body })
    }

    #[inline(never)]
    pub(super) fn finish_sigma(&self, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        self.finish_binder(Term::Sigma { domain, codomain })
    }

    #[inline(never)]
    pub(super) fn finish_pi_and_lambda(
        &self,
        domain: TermHandle,
        codomain: TermHandle,
        body: TermHandle,
    ) -> (TermHandle, TermHandle) {
        self.scope.borrow_mut().pop();
        let mut arena = self.arena.borrow_mut();
        let pi_term = arena.insert(Term::Pi { domain, codomain });
        let lambda_term = arena.insert(Term::Lambda { domain, body });
        (pi_term, lambda_term)
    }

    #[inline(always)]
    pub(super) fn assert_empty_scope(&self) {
        debug_assert!(self.scope.borrow().is_empty());
    }

    pub(super) fn pi(
        &self,
        name: &'static str,
        domain: TermHandle,
        build_codomain: impl FnOnce(&Self) -> TermHandle,
    ) -> TermHandle {
        self.enter_binder(name);
        let codomain = build_codomain(self);
        self.finish_binder(Term::Pi { domain, codomain })
    }

    pub(super) fn arrow(&self, domain: TermHandle, codomain: TermHandle) -> TermHandle {
        let shifted = self.shift(codomain, 0, 1);
        self.insert(Term::Pi {
            domain,
            codomain: shifted,
        })
    }

    pub(super) fn lam(
        &self,
        name: &'static str,
        domain: TermHandle,
        build_body: impl FnOnce(&Self) -> TermHandle,
    ) -> TermHandle {
        self.enter_binder(name);
        let body = build_body(self);
        self.finish_binder(Term::Lambda { domain, body })
    }

    pub(super) fn sigma(
        &self,
        name: &'static str,
        domain: TermHandle,
        build_codomain: impl FnOnce(&Self) -> TermHandle,
    ) -> TermHandle {
        self.enter_binder(name);
        let codomain = build_codomain(self);
        self.finish_binder(Term::Sigma { domain, codomain })
    }

    pub(super) fn pair(&self, first: TermHandle, second: TermHandle) -> TermHandle {
        self.insert(Term::Pair { first, second })
    }

    /// `(λ (x : ty). x) term`: checks `term` against `ty` and infers `ty`.
    pub(super) fn ascribe(&self, type_term: TermHandle, term: TermHandle) -> TermHandle {
        let id_fn = self.lam("_asc", type_term, |builder| builder.var("_asc"));
        self.apps(id_fn, &[term])
    }

    pub(super) fn fst(&self, pair: TermHandle) -> TermHandle {
        self.insert(Term::Fst { pair })
    }

    pub(super) fn snd(&self, pair: TermHandle) -> TermHandle {
        self.insert(Term::Snd { pair })
    }

    pub(super) fn apps(&self, head: TermHandle, arguments: &[TermHandle]) -> TermHandle {
        self.arena.borrow_mut().apply_arguments(head, arguments)
    }

    pub(super) fn app_decl(&self, declaration: u32, arguments: &[TermHandle]) -> TermHandle {
        let head = self.c0(declaration);
        self.apps(head, arguments)
    }

    pub(super) fn app1(&self, declaration: u32, argument: TermHandle) -> TermHandle {
        let head = self.c0(declaration);
        self.insert(Term::Apply {
            function: head,
            argument,
        })
    }

    pub(super) fn app2(
        &self,
        declaration: u32,
        first_argument: TermHandle,
        second_argument: TermHandle,
    ) -> TermHandle {
        let head = self.c0(declaration);
        self.arena
            .borrow_mut()
            .apply_binary(head, first_argument, second_argument)
    }

    pub(super) fn id(&self, ty: TermHandle, left: TermHandle, right: TermHandle) -> TermHandle {
        self.insert(Term::Id { ty, left, right })
    }

    pub(super) fn refl(&self, ty: TermHandle, value: TermHandle) -> TermHandle {
        self.insert(Term::Refl { ty, value })
    }

    pub(super) fn id_eliminate(
        &self,
        motive: TermHandle,
        base: TermHandle,
        endpoint: TermHandle,
        proof: TermHandle,
    ) -> TermHandle {
        self.insert(Term::IdEliminate {
            motive,
            base,
            endpoint,
            proof,
        })
    }

    /// `sym : Id ty a b -> Id ty b a`.
    pub(super) fn sym(
        &self,
        type_term: TermHandle,
        left_term: TermHandle,
        right_term: TermHandle,
        eq: TermHandle,
    ) -> TermHandle {
        let motive = self.lam("_sym_x", type_term, |builder| {
            let ty1 = builder.shift(type_term, 0, 1);
            let shifted_term_1 = builder.shift(left_term, 0, 1);
            let bound_term = builder.var("_sym_x");
            let dom = builder.id(ty1, shifted_term_1, bound_term);
            builder.lam("_sym_p", dom, |builder| {
                let ty2 = builder.shift(type_term, 0, 2);
                let a2 = builder.shift(left_term, 0, 2);
                let bound_term = builder.var("_sym_x");
                builder.id(ty2, bound_term, a2)
            })
        });
        let base = self.refl(type_term, left_term);
        self.id_eliminate(motive, base, right_term, eq)
    }

    /// `trans : Id ty a b -> Id ty b c -> Id ty a c`.
    pub(super) fn trans(
        &self,
        type_term: TermHandle,
        first_term: TermHandle,
        second_term: TermHandle,
        third_term: TermHandle,
        eq_ab: TermHandle,
        eq_bc: TermHandle,
    ) -> TermHandle {
        let motive = self.lam("_tr_x", type_term, |builder| {
            let ty1 = builder.shift(type_term, 0, 1);
            let shifted_term_1 = builder.shift(second_term, 0, 1);
            let bound_term = builder.var("_tr_x");
            let dom = builder.id(ty1, shifted_term_1, bound_term);
            builder.lam("_tr_p", dom, |builder| {
                let ty2 = builder.shift(type_term, 0, 2);
                let a2 = builder.shift(first_term, 0, 2);
                let bound_term = builder.var("_tr_x");
                builder.id(ty2, a2, bound_term)
            })
        });
        self.id_eliminate(motive, eq_ab, third_term, eq_bc)
    }

    /// Chain of identity transitivity steps: `[(next_endpoint, eq_step), ...]`.
    pub(super) fn trans_chain(
        &self,
        type_term: TermHandle,
        start: TermHandle,
        steps: &[(TermHandle, TermHandle)],
    ) -> TermHandle {
        let mut iter = steps.iter();
        let &(mut current, mut accumulated) = iter.next().expect("nonempty transitivity chain");
        for &(next, step) in iter {
            accumulated = self.trans(type_term, start, current, next, accumulated, step);
            current = next;
        }
        accumulated
    }

    /// `cong f : Id arg_ty from to -> Id res_ty (f from) (f to)`.
    pub(super) fn cong(
        &self,
        argument_type: TermHandle,
        result_type: TermHandle,
        f_fn: TermHandle,
        from: TermHandle,
        to: TermHandle,
        eq: TermHandle,
    ) -> TermHandle {
        let f_from = self.apps(f_fn, &[from]);
        let motive = self.lam("_cg_x", argument_type, |builder| {
            let arg_ty1 = builder.shift(argument_type, 0, 1);
            let shifted_term_1 = builder.shift(from, 0, 1);
            let bound_term = builder.var("_cg_x");
            let dom = builder.id(arg_ty1, shifted_term_1, bound_term);
            builder.lam("_cg_p", dom, |builder| {
                let shifted_result_type = builder.shift(result_type, 0, 2);
                let f_from2 = builder.shift(f_from, 0, 2);
                let f_fn2 = builder.shift(f_fn, 0, 2);
                let bound_term = builder.var("_cg_x");
                let fx = builder.apps(f_fn2, &[bound_term]);
                builder.id(shifted_result_type, f_from2, fx)
            })
        });
        let base = self.refl(result_type, f_from);
        self.id_eliminate(motive, base, to, eq)
    }

    /// Transport `value : P from` along `eq : Id ty from to` to `P to`.
    pub(super) fn transport(
        &self,
        type_term: TermHandle,
        pred: TermHandle,
        from: TermHandle,
        to: TermHandle,
        eq: TermHandle,
        value: TermHandle,
    ) -> TermHandle {
        let motive = self.lam("_tp_x", type_term, |builder| {
            let ty1 = builder.shift(type_term, 0, 1);
            let shifted_term_1 = builder.shift(from, 0, 1);
            let bound_term = builder.var("_tp_x");
            let dom = builder.id(ty1, shifted_term_1, bound_term);
            builder.lam("_tp_p", dom, |builder| {
                let shifted_term_2 = builder.shift(pred, 0, 2);
                let bound_term = builder.var("_tp_x");
                builder.apps(shifted_term_2, &[bound_term])
            })
        });
        self.id_eliminate(motive, value, to, eq)
    }

    /// Tagged sum `Σ(b : Two). caseTwo (λ_. Type 0) zero one b`, matching `bounded_denotation`.
    pub(super) fn tagged_sum(&self, zero: TermHandle, one: TermHandle) -> TermHandle {
        let two = self.two();
        let t0 = self.type_n(0);
        let motive = self.lam("_ts_b", two, |_| t0);
        self.sigma("_ts_tag", two, |builder| {
            let tag = builder.var("_ts_tag");
            let z1 = builder.shift(zero, 0, 1);
            let o1 = builder.shift(one, 0, 1);
            let m1 = builder.shift(motive, 0, 1);
            builder.case_two(m1, z1, o1, tag)
        })
    }

    /// Discriminates `Id Two Zero One` (`left_is_one == false`) or `Id Two One Zero` (`left_is_one == true`) into any `goal`.
    pub(super) fn two_disc(
        &self,
        left_is_one: bool,
        goal: TermHandle,
        equality_proof: TermHandle,
    ) -> TermHandle {
        let two = self.two();
        let zero_bit = self.two_zero();
        let one_bit = self.two_one();
        let (left, right) = if left_is_one {
            (one_bit, zero_bit)
        } else {
            (zero_bit, one_bit)
        };
        let motive = self.lam("_two_disc_w", two, |builder| {
            let witness = builder.var("_two_disc_w");
            builder.lam("_two_disc_p", builder.id(two, left, witness), |builder| {
                let witness = builder.var("_two_disc_w");
                let shifted_goal = builder.shift(goal, 0, 2);
                let self_id = builder.id(two, left, left);
                let branch_motive = builder.lam("_two_disc_b", two, |builder| builder.type_n(0));
                let (zero_branch, one_branch) = if left_is_one {
                    (shifted_goal, self_id)
                } else {
                    (self_id, shifted_goal)
                };
                builder.case_two(branch_motive, zero_branch, one_branch, witness)
            })
        });
        self.id_eliminate(motive, self.refl(two, left), right, equality_proof)
    }
}

pub(super) fn push_checked_definition(
    declarations: &mut Vec<Declaration>,
    ty: TermHandle,
    body: TermHandle,
) -> Option<u32> {
    let declaration_index = u32::try_from(declarations.len()).ok()?;
    declarations.push(Declaration::definition(0, ty, body));
    Some(declaration_index)
}

pub(super) fn push_inductive(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    shape: PlainData,
) -> Option<u32> {
    let first = u32::try_from(declarations.len()).ok()?;
    let decls = shape.declarations(arena, first);
    u32::try_from(declarations.len() + decls.len()).ok()?;
    declarations.extend(decls);
    Some(first)
}

pub(super) fn plain_nat_shape() -> PlainData {
    PlainData::recursive(vec![0, 1]).expect("Nat has Zero and Succ")
}

pub(super) fn plain_int_shape(nat_term: TermHandle) -> PlainData {
    PlainData::new(vec![
        vec![PlainField::Payload(nat_term)],
        vec![PlainField::Payload(nat_term)],
    ])
    .expect("Int has NonNeg and NegSucc")
}
