// Entry point for arithmetic bound proofs in the checked mathematical kernel:
// direct binary (`+`, `-`), saturating, non-wrapping additive, and exact
// definition bounds, together with closed clamp and wrap numeral helpers.
//
// `BINARY_BOUND_SPECS` parameterizes exact addition (monotone in both operands)
// and exact subtraction (antitone in the right operand) over one shared
// `binary_bound_chain` / `binary_bound_order` pipeline. Closed clamp and wrap
// equalities (`clamp_nonneg_numeral_eq`, `clamp_range_numeral_eq`,
// `wrap_range_numeral_eq`) evaluate endpoints via `BigInt` binary lemmas and
// bound-variable definitions so kernel WHNF never unfolds unary `Nat` recursion
// or closed `int_rem` on wide numerals.
//
// Scope boundary: this file owns direct binary/saturating/wrapping bounds and
// shared clamp/wrap helpers. Multi-step chains live in `bounds/chain.rs` and
// `bounds/chain_parse.rs`, correlated remainder/add/mul bounds in
// `bounds/correlated_rem.rs`, shifts/mul/quot in `bounds/shift_mul_quot.rs`, and
// cast/order translation in `bounds/order_cast.rs`.

use super::*;

// ============================================================================
// Parameterized arithmetic bounds, casts, order translation & forbidden roots
// ============================================================================

pub(super) struct BinaryBoundSpec {
    pub(super) op: BinaryOp,
    pub(super) target: TermMatcher,
    pub(super) is_target_math: fn(&IntegerMathTerm) -> bool,
    pub(super) right_antitone: bool, // True for subtraction, where a lower bound needs the right operand's upper bound.
    pub(super) monotone_law: CoreLaw,
}

pub(super) const BINARY_BOUND_SPECS: [BinaryBoundSpec; 2] = [
    BinaryBoundSpec {
        op: BinaryOp::Add,
        target: exact_integer_add,
        is_target_math: is_math_add,
        right_antitone: false,
        monotone_law: CoreLaw::AddMonotoneBoth,
    },
    BinaryBoundSpec {
        op: BinaryOp::Sub,
        target: exact_integer_subtract,
        is_target_math: is_math_subtract,
        right_antitone: true,
        monotone_law: CoreLaw::SubMonotoneAntitone,
    },
];

pub(super) struct BinaryBoundChain {
    pub(super) left_ep: ScalarTerm,
    pub(super) right_ep: ScalarTerm,
    pub(super) left_ep_t: TermHandle,
    pub(super) right_ep_t: TermHandle,
    pub(super) left_t: TermHandle,
    pub(super) right_t: TermHandle,
    pub(super) bound_op: TermHandle,
    pub(super) operand_op: TermHandle,
    pub(super) left_ord: TermHandle,
    pub(super) right_ord: TermHandle,
}

/// Count consecutive low `1` bits in the magnitude of a nonnegative `BigInt`.
fn big_trailing_ones(value: &BigInt) -> usize {
    let mut count = 0usize;
    for &word in value.magnitude_words() {
        let ones = word.trailing_ones() as usize;
        count += ones;
        if ones < u64::BITS as usize {
            break;
        }
    }
    count
}

/// Count nonzero digits in the Non-Adjacent Form (NAF) of `n`'s magnitude.
/// This estimates the addition count of `rem_eval_mul_applied_big_inner` when
/// runs of consecutive `1` bits are collapsed via `(n + 1) * b = r + b`.
fn big_naf_weight(integer: &BigInt) -> usize {
    let words = integer.magnitude_words();
    if words.is_empty() {
        return 0;
    }
    let total_bits = integer.bit_length();
    let bit_at = |bit_index: usize| -> u8 {
        let word_index = bit_index / 64;
        if word_index >= words.len() {
            0
        } else {
            ((words[word_index] >> (bit_index % 64)) & 1) as u8
        }
    };
    let mut weight = 0usize;
    let mut carry = 0u8;
    let mut bit_index = 0usize;
    while bit_index < total_bits || carry != 0 {
        let bit_with_carry = bit_at(bit_index) + carry;
        if bit_with_carry == 0 || bit_with_carry == 2 {
            carry = bit_with_carry >> 1;
        } else {
            weight += 1;
            carry = bit_at(bit_index + 1);
        }
        bit_index += 1;
    }
    weight
}

impl Denotation {
    pub(super) fn bound_endpoint(
        &mut self,
        op: &ScalarTerm,
        prop: &Proposition,
        ev: TermHandle,
        lower: bool,
        ity: &IntegerType,
    ) -> Result<Option<(ScalarTerm, TermHandle)>, BoundedDenotationError> {
        if op.integer_big().is_some() {
            if prop != &Proposition::Truth {
                return Ok(None);
            }
            let operand_term = self.fixed_scalar_term(op)?;
            return Ok(Some((op.clone(), self.le_refl(operand_term)?)));
        }
        match prop {
            Proposition::Truth if op.scalar_type() == ScalarType::Integer(*ity) => {
                self.carrier_bound(op, lower, ity).map(Some)
            }
            Proposition::Equal(left_term, right_term) => {
                let literal = if left_term == op {
                    right_term
                } else if right_term == op {
                    left_term
                } else {
                    return Ok(None);
                };
                if !matches!(literal.integer_big(), Some((operand_term, _)) if operand_term == *ity)
                {
                    return Ok(None);
                }
                let (ot, lt) = (
                    self.fixed_scalar_term(op)?,
                    self.fixed_scalar_term(literal)?,
                );
                let (wf, wt) = if lower { (lt, ot) } else { (ot, lt) };
                let Some(eq) = self.directed_prop_eq(prop, ev, wf, wt)? else {
                    return Ok(None);
                };
                self.le_of_eq(wf, wt, eq)
                    .map(|order_proof| Some((literal.clone(), order_proof)))
            }
            Proposition::LessOrEqual(left_term, right_term) if left_term != right_term => {
                let bd = if right_term == op && lower {
                    left_term
                } else if left_term == op && !lower {
                    right_term
                } else {
                    return Ok(None);
                };
                if !matches!(bd.integer_big(), Some((operand_term, _)) if operand_term == *ity) {
                    return Ok(None);
                }
                Ok(Some((bd.clone(), ev)))
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => Ok(None),
        }
    }

    pub(super) fn binary_bound_chain(
        &mut self,
        spec: &BinaryBoundSpec,
        l: (&ScalarTerm, &Proposition, TermHandle),
        r: (&ScalarTerm, &Proposition, TermHandle),
        lower: bool,
        ity: &IntegerType,
    ) -> Result<Option<BinaryBoundChain>, BoundedDenotationError> {
        let r_lower = if spec.right_antitone { !lower } else { lower };
        let (Some((left_ep, left_ord)), Some((right_ep, right_ord))) = (
            self.bound_endpoint(l.0, l.1, l.2, lower, ity)?,
            self.bound_endpoint(r.0, r.1, r.2, r_lower, ity)?,
        ) else {
            return Ok(None);
        };
        let (left_ep_t, right_ep_t, left_t, right_t) = (
            self.fixed_scalar_term(&left_ep)?,
            self.fixed_scalar_term(&right_ep)?,
            self.fixed_scalar_term(l.0)?,
            self.fixed_scalar_term(r.0)?,
        );
        let (bound_op, operand_op) = (
            self.binary_terms(spec.op, left_ep_t, right_ep_t)?,
            self.binary_terms(spec.op, left_t, right_t)?,
        );
        Ok(Some(BinaryBoundChain {
            left_ep,
            right_ep,
            left_ep_t,
            right_ep_t,
            left_t,
            right_t,
            bound_op,
            operand_op,
            left_ord,
            right_ord,
        }))
    }

    pub(super) fn binary_bound_order(
        &mut self,
        spec: &BinaryBoundSpec,
        lower: bool,
        binary_bound_chain: &BinaryBoundChain,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let arguments = if lower {
            [
                binary_bound_chain.left_ep_t,
                binary_bound_chain.left_t,
                binary_bound_chain.right_ep_t,
                binary_bound_chain.right_t,
                binary_bound_chain.left_ord,
                binary_bound_chain.right_ord,
            ]
        } else {
            [
                binary_bound_chain.left_t,
                binary_bound_chain.left_ep_t,
                binary_bound_chain.right_t,
                binary_bound_chain.right_ep_t,
                binary_bound_chain.left_ord,
                binary_bound_chain.right_ord,
            ]
        };
        self.law(spec.monotone_law, &arguments)
    }

    pub(super) fn direct_binary_bound_evidence(
        &mut self,
        spec: &BinaryBoundSpec,
        prem: &Proposition,
        ev: TermHandle,
        integer_affine_witness: &IntegerAffineWitness,
        concl: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::Conjunction(bs) = prem else {
            return Ok(None);
        };
        let [lb, rb] = bs.as_slice() else {
            return Ok(None);
        };
        let Some((ty, left_term, right_term)) = (spec.target)(&integer_affine_witness.target)
        else {
            return Ok(None);
        };
        if !ty.is_computational()
            || integer_affine_witness.root != *left_term
            || !integer_affine_witness.definition_axioms.is_empty()
            || !integer_affine_witness.literal_axioms.is_empty()
        {
            return Ok(None);
        }
        let Some((lower, bd, result_term)) = math_less_or_equal_sides(concl, spec.is_target_math)
        else {
            return Ok(None);
        };
        let Some(bv) = eval_closed_math(bd)? else {
            return Ok(None);
        };
        let (le, re) = (self.fst(ev), self.snd(ev));
        let Some(chain) =
            self.binary_bound_chain(spec, (left_term, lb, le), (right_term, rb, re), lower, ty)?
        else {
            return Ok(None);
        };
        let rt = self.math_term(result_term)?;
        if !self.arena.structurally_equal(rt, chain.operand_op) {
            return Ok(None);
        }
        let ord = self.binary_bound_order(spec, lower, &chain)?;
        let (Some((_, lv)), Some((_, rv))) =
            (chain.left_ep.integer_big(), chain.right_ep.integer_big())
        else {
            return Ok(None);
        };
        let bt = self.math_term(bd)?;
        let Some(eq) = self.numeral_binary_equation_big(
            spec.op,
            lv,
            rv,
            bv,
            chain.left_ep_t,
            chain.right_ep_t,
            bt,
        )?
        else {
            return Ok(None);
        };
        self.ord_subst(false, lower, chain.bound_op, bt, chain.operand_op, eq, ord)
            .map(Some)
    }

    /// Prove `Id Int (int_clamp_nonneg x_t) clamped_t` for an arbitrary `BigInt` numeral
    /// without unfolding unary `Nat` recursion.
    pub(super) fn clamp_nonneg_numeral_eq(
        &mut self,
        big_int: &BigInt,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let (_, _, clamp) = self.integer_clamp_laws()?;
        let x_t = self.math_literal(big_int.clone())?;
        let zero = BigInt::zero();
        if !big_int.is_negative() {
            let Some(bound_proof) = self.big_le_numeral(&zero, big_int)? else {
                return Ok(None);
            };
            let head = self.constant(clamp.int_clamp_nonneg_of_nonneg);
            let eq = self.arena.apply_arguments(head, &[x_t, bound_proof]);
            Ok(Some((big_int.clone(), x_t, eq)))
        } else {
            let z_t = self.binary_term(false, 0)?;
            let Some(bound_proof) = self.big_le_numeral(big_int, &zero)? else {
                return Ok(None);
            };
            let head = self.constant(clamp.int_clamp_nonneg_of_le_zero);
            let eq = self.arena.apply_arguments(head, &[x_t, bound_proof]);
            Ok(Some((zero, z_t, eq)))
        }
    }

    /// Prove `Id Int (int_clamp_range lo_t hi_t x_t) clamped_t` for arbitrary `BigInt` numerals.
    pub(super) fn clamp_range_numeral_eq(
        &mut self,
        lo: &BigInt,
        hi: &BigInt,
        big_int: &BigInt,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        let (core, _, clamp) = self.integer_clamp_laws()?;
        let lo_t = self.math_literal(lo.clone())?;
        let hi_t = self.math_literal(hi.clone())?;
        let x_t = self.math_literal(big_int.clone())?;
        if big_int >= lo && big_int <= hi {
            let Some(lo_le_x) = self.big_le_numeral(lo, big_int)? else {
                return Ok(None);
            };
            let Some(x_le_hi) = self.big_le_numeral(big_int, hi)? else {
                return Ok(None);
            };
            let id_fn = self.constant(clamp.int_clamp_range_id);
            let eq = self
                .arena
                .apply_arguments(id_fn, &[lo_t, hi_t, x_t, lo_le_x, x_le_hi]);
            return Ok(Some((big_int.clone(), x_t, eq)));
        }
        let int = self.constant(core.int);
        let add_fn = self.constant(core.int_add);
        let sub_fn = self.constant(core.int_sub);
        let clamp_fn = self.constant(clamp.int_clamp_nonneg);

        // Step 1: x - lo == d1
        let d1 = big_int.sub(lo);
        let d1_t = self.math_literal(d1.clone())?;
        let x_sub_lo = self.binary_terms(BinaryOp::Sub, x_t, lo_t)?;
        let eq1 = self.rem_eval_sub_big(big_int, lo)?;

        // Step 2: int_clamp_nonneg (x - lo) == m1
        let Some((m1, m1_t, eq2_raw)) = self.clamp_nonneg_numeral_eq(&d1)? else {
            return Ok(None);
        };
        let cx_lo = self.app(clamp_fn, x_sub_lo);
        let cd1 = self.app(clamp_fn, d1_t);
        let eq2_congr = self.source_congruence(clamp_fn, x_sub_lo, d1_t, eq1)?;
        let eq2 = self.transitivity(int, cx_lo, cd1, m1_t, eq2_congr, eq2_raw);

        // Step 3: lo + int_clamp_nonneg (x - lo) == a1
        let a1 = lo.add(&m1);
        let a1_t = self.math_literal(a1.clone())?;
        let add_lo_fn = self.app(add_fn, lo_t);
        let ax = self.app(add_lo_fn, cx_lo);
        let am1 = self.app(add_lo_fn, m1_t);
        let eq3_congr = self.source_congruence(add_lo_fn, cx_lo, m1_t, eq2)?;
        let eq3_raw = self.rem_eval_add_big(lo, &m1)?;
        let eq3 = self.transitivity(int, ax, am1, a1_t, eq3_congr, eq3_raw);

        // Step 4: hi - (lo + int_clamp_nonneg (x - lo)) == d2
        let d2 = hi.sub(&a1);
        let d2_t = self.math_literal(d2.clone())?;
        let sub_hi_fn = self.app(sub_fn, hi_t);
        let hx = self.app(sub_hi_fn, ax);
        let ha1 = self.app(sub_hi_fn, a1_t);
        let eq4_congr = self.source_congruence(sub_hi_fn, ax, a1_t, eq3)?;
        let eq4_raw = self.rem_eval_sub_big(hi, &a1)?;
        let eq4 = self.transitivity(int, hx, ha1, d2_t, eq4_congr, eq4_raw);

        // Step 5: int_clamp_nonneg (hi - ...) == m2
        let Some((m2, m2_t, eq5_raw)) = self.clamp_nonneg_numeral_eq(&d2)? else {
            return Ok(None);
        };
        let chx = self.app(clamp_fn, hx);
        let cd2 = self.app(clamp_fn, d2_t);
        let eq5_congr = self.source_congruence(clamp_fn, hx, d2_t, eq4)?;
        let eq5 = self.transitivity(int, chx, cd2, m2_t, eq5_congr, eq5_raw);

        // Step 6: hi - int_clamp_nonneg (...) == clamped_value, bridged from int_clamp_range lo hi x
        // via int_clamp_range_def_eq so conversion never unfolds closed numerals.
        let clamped_value = hi.sub(&m2);
        let clamped_term = self.math_literal(clamped_value.clone())?;
        let expanded_clamp_term = self.app(sub_hi_fn, chx);
        let hm2 = self.app(sub_hi_fn, m2_t);
        let eq6_congr = self.source_congruence(sub_hi_fn, chx, m2_t, eq5)?;
        let eq6_raw = self.rem_eval_sub_big(hi, &m2)?;
        let eq6 = self.transitivity(
            int,
            expanded_clamp_term,
            hm2,
            clamped_term,
            eq6_congr,
            eq6_raw,
        );
        let clamped_x = self.clamp_range_term(lo_t, hi_t, x_t)?;
        let def_eq_head = self.constant(clamp.int_clamp_range_def_eq);
        let clamp_expansion_evidence = self.arena.apply_arguments(def_eq_head, &[lo_t, hi_t, x_t]);
        let clamp_result_evidence = self.transitivity(
            int,
            clamped_x,
            expanded_clamp_term,
            clamped_term,
            clamp_expansion_evidence,
            eq6,
        );
        Ok(Some((clamped_value, clamped_term, clamp_result_evidence)))
    }

    /// Derive `L <= sat_op(a, b)` or `sat_op(a, b) <= U` for `BoundRoute::DirectAdd` /
    /// `BoundRoute::DirectSubtract` on `SaturatingIntegerAdd` and `SaturatingIntegerSubtract`.
    pub(super) fn direct_saturating_binary_bound_evidence(
        &mut self,
        prem: &Proposition,
        ev: TermHandle,
        integer_affine_witness: &IntegerAffineWitness,
        concl: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::Conjunction(bs) = prem else {
            return Ok(None);
        };
        let [lb, rb] = bs.as_slice() else {
            return Ok(None);
        };
        let (spec, ty, left_term, right_term, is_unsigned_sub) =
            match &integer_affine_witness.target {
                ScalarTerm::SaturatingIntegerAdd {
                    scalar_type,
                    left,
                    right,
                } => (
                    &BINARY_BOUND_SPECS[0],
                    *scalar_type,
                    left.as_ref(),
                    right.as_ref(),
                    false,
                ),
                ScalarTerm::SaturatingIntegerSubtract {
                    scalar_type,
                    left,
                    right,
                } => (
                    &BINARY_BOUND_SPECS[1],
                    *scalar_type,
                    left.as_ref(),
                    right.as_ref(),
                    scalar_type.sign() == IntegerSign::Unsigned,
                ),
                ScalarTerm::DeclarationApplication { .. }
                | ScalarTerm::Application { .. }
                | ScalarTerm::StructuralRead { .. }
                | ScalarTerm::IeeeFloatLiteral(_)
                | ScalarTerm::Value { .. }
                | ScalarTerm::BooleanField { .. }
                | ScalarTerm::IntegerField { .. }
                | ScalarTerm::IeeeFloatField { .. }
                | ScalarTerm::ViewExtent { .. }
                | ScalarTerm::Boolean(_)
                | ScalarTerm::BooleanNot { .. }
                | ScalarTerm::BooleanEqual { .. }
                | ScalarTerm::IntegerEqual { .. }
                | ScalarTerm::IntegerLessThan { .. }
                | ScalarTerm::IntegerLessOrEqual { .. }
                | ScalarTerm::IntegerBitwiseAnd { .. }
                | ScalarTerm::IntegerBitwiseNot { .. }
                | ScalarTerm::IntegerWiden { .. }
                | ScalarTerm::IntegerExactCast { .. }
                | ScalarTerm::IntegerBitwiseOr { .. }
                | ScalarTerm::IntegerBitwiseXor { .. }
                | ScalarTerm::WrappingIntegerShiftLeft { .. }
                | ScalarTerm::WrappingIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerShiftLeft { .. }
                | ScalarTerm::ExactIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerAdd { .. }
                | ScalarTerm::ExactIntegerSubtract { .. }
                | ScalarTerm::ExactIntegerMultiply { .. }
                | ScalarTerm::ExactIntegerDivide { .. }
                | ScalarTerm::ExactIntegerRemainder { .. }
                | ScalarTerm::WrappingIntegerDivide { .. }
                | ScalarTerm::WrappingIntegerRemainder { .. }
                | ScalarTerm::SaturatingIntegerDivide { .. }
                | ScalarTerm::SaturatingIntegerRemainder { .. }
                | ScalarTerm::Integer { .. }
                | ScalarTerm::WrappingIntegerAdd { .. }
                | ScalarTerm::WrappingIntegerSubtract { .. }
                | ScalarTerm::WrappingIntegerMultiply { .. }
                | ScalarTerm::SaturatingIntegerMultiply { .. }
                | ScalarTerm::ByteSequencePredicate { .. }
                | ScalarTerm::WideInteger { .. }
                | ScalarTerm::IeeeFloatBits { .. } => return Ok(None),
            };
        if !ty.is_computational()
            || ty.bits().is_none()
            || integer_affine_witness.root != *left_term
            || !integer_affine_witness.definition_axioms.is_empty()
            || !integer_affine_witness.literal_axioms.is_empty()
        {
            return Ok(None);
        }
        let (lower, g_val, g_t) = match concl {
            Proposition::LessOrEqual(lhs, rhs) if rhs == &integer_affine_witness.target => {
                let Some((actual, literal_value)) = lhs.integer_big() else {
                    return Ok(None);
                };
                if actual != ty {
                    return Ok(None);
                }
                (true, literal_value, self.fixed_scalar_term(lhs)?)
            }
            Proposition::LessOrEqual(lhs, rhs) if lhs == &integer_affine_witness.target => {
                let Some((actual, literal_value)) = rhs.integer_big() else {
                    return Ok(None);
                };
                if actual != ty {
                    return Ok(None);
                }
                (false, literal_value, self.fixed_scalar_term(rhs)?)
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return Ok(None),
        };
        let (le, re) = (self.fst(ev), self.snd(ev));
        let Some(chain) =
            self.binary_bound_chain(spec, (left_term, lb, le), (right_term, rb, re), lower, &ty)?
        else {
            return Ok(None);
        };
        let (Some((_, lv)), Some((_, rv))) =
            (chain.left_ep.integer_big(), chain.right_ep.integer_big())
        else {
            return Ok(None);
        };
        let Some(raw_val) = (match spec.op {
            BinaryOp::Add => Some(lv.add(&rv)),
            BinaryOp::Sub => Some(lv.sub(&rv)),
            _ => None,
        }) else {
            return Ok(None);
        };
        // Pre-check that the clamped numeral matches `g_val` before building
        // arithmetic/clamp proof terms.
        let sat_range = if is_unsigned_sub {
            let expected = if raw_val.is_negative() {
                BigInt::zero()
            } else {
                raw_val.clone()
            };
            if expected != g_val {
                return Ok(None);
            }
            None
        } else {
            let (Some(min_bound), Some(max_bound)) = (ty.minimum_big(), ty.maximum_big()) else {
                return Ok(None);
            };
            let expected = if raw_val < min_bound {
                &min_bound
            } else if raw_val > max_bound {
                &max_bound
            } else {
                &raw_val
            };
            if expected != &g_val {
                return Ok(None);
            }
            Some((min_bound, max_bound))
        };
        let ord = self.binary_bound_order(spec, lower, &chain)?;
        let eq_raw = match spec.op {
            BinaryOp::Add => self.rem_eval_add_big(&lv, &rv)?,
            BinaryOp::Sub => self.rem_eval_sub_big(&lv, &rv)?,
            _ => unreachable!(),
        };
        let raw_t = self.math_literal(raw_val.clone())?;
        let ord_raw = self.ord_subst(
            false,
            lower,
            chain.bound_op,
            raw_t,
            chain.operand_op,
            eq_raw,
            ord,
        )?;
        let (_, _, clamp) = self.integer_clamp_laws()?;
        if let Some((min_bound, max_bound)) = sat_range {
            let lo_t = self.math_literal(min_bound.clone())?;
            let hi_t = self.math_literal(max_bound.clone())?;
            let mono = self.constant(clamp.int_clamp_range_mono);
            let clamped_raw = self.clamp_range_term(lo_t, hi_t, raw_t)?;
            let clamped_op = self.clamp_range_term(lo_t, hi_t, chain.operand_op)?;
            let mono_ev = if lower {
                self.arena
                    .apply_arguments(mono, &[lo_t, hi_t, raw_t, chain.operand_op, ord_raw])
            } else {
                self.arena
                    .apply_arguments(mono, &[lo_t, hi_t, chain.operand_op, raw_t, ord_raw])
            };
            let Some((clamped_val, clamped_t, eq_clamp)) =
                self.clamp_range_numeral_eq(&min_bound, &max_bound, &raw_val)?
            else {
                return Ok(None);
            };
            if clamped_val != g_val || !self.arena.structurally_equal(clamped_t, g_t) {
                return Ok(None);
            }
            self.ord_subst(
                false,
                lower,
                clamped_raw,
                g_t,
                clamped_op,
                eq_clamp,
                mono_ev,
            )
            .map(Some)
        } else {
            let mono = self.constant(clamp.int_clamp_nonneg_mono);
            let clamped_raw = self.clamp_nonneg_term(raw_t)?;
            let clamped_op = self.clamp_nonneg_term(chain.operand_op)?;
            let mono_ev = if lower {
                self.arena
                    .apply_arguments(mono, &[raw_t, chain.operand_op, ord_raw])
            } else {
                self.arena
                    .apply_arguments(mono, &[chain.operand_op, raw_t, ord_raw])
            };
            let Some((clamped_val, clamped_t, eq_clamp)) =
                self.clamp_nonneg_numeral_eq(&raw_val)?
            else {
                return Ok(None);
            };
            if clamped_val != g_val || !self.arena.structurally_equal(clamped_t, g_t) {
                return Ok(None);
            }
            self.ord_subst(
                false,
                lower,
                clamped_raw,
                g_t,
                clamped_op,
                eq_clamp,
                mono_ev,
            )
            .map(Some)
        }
    }

    /// Prove `Id Int (int_wrap_range lo modulus raw) raw` when `min_le_raw : min_t <= raw`
    /// and `raw_le_max : raw <= max_t` keep `raw` strictly within `[lo, lo + modulus)`.
    fn wrap_range_identity(
        &mut self,
        value_type: IntegerType,
        raw: TermHandle,
        minimum_value: &BigInt,
        min_t: TermHandle,
        min_le_raw: TermHandle,
        maximum_value: &BigInt,
        max_t: TermHandle,
        raw_le_max: TermHandle,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let (Some(min_bound), Some(max_bound)) =
            (value_type.minimum_big(), value_type.maximum_big())
        else {
            return Ok(None);
        };
        if minimum_value < &min_bound || maximum_value > &max_bound {
            return Ok(None);
        }
        let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
        let hi_plus_1 = min_bound.add(&modulus);
        let lo_t = self.math_literal(min_bound.clone())?;
        let mod_t = self.math_literal(modulus.clone())?;
        let hi1_t = self.math_literal(hi_plus_1.clone())?;
        let lom_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
        let (core, order, wrap_laws) = self.integer_wrap_laws()?;
        let int = self.constant(core.int);

        let Some(lo_le_min) = self.big_le_numeral(&min_bound, minimum_value)? else {
            return Ok(None);
        };
        let lo_le_raw = self.ord_trans(false, false, lo_t, min_t, raw, lo_le_min, min_le_raw)?;

        let Some(max_lt_hi1) = self.big_lt_numeral(maximum_value, &hi_plus_1)? else {
            return Ok(None);
        };
        let lom_eq = self.rem_eval_add_big(&min_bound, &modulus)?;
        let reversed_lower_bound_plus_modulus = self.symmetry(int, lom_t, hi1_t, lom_eq);
        let max_lt_lom = self.ord_subst(
            true,
            false,
            hi1_t,
            lom_t,
            max_t,
            reversed_lower_bound_plus_modulus,
            max_lt_hi1,
        )?;
        let le_lt_trans = self.constant(order.int_le_lt_trans);
        let raw_lt_lom = self
            .arena
            .apply_arguments(le_lt_trans, &[raw, max_t, lom_t, raw_le_max, max_lt_lom]);

        let wrapped = self.wrap_range_term(lo_t, mod_t, raw)?;
        let id_head = self.constant(wrap_laws.int_wrap_range_id);
        let wrap_eq = self
            .arena
            .apply_arguments(id_head, &[lo_t, mod_t, raw, lo_le_raw, raw_lt_lom]);
        Ok(Some((wrapped, wrap_eq)))
    }

    /// Prove `Id Int (int_wrap_range lo modulus x) wrapped` for arbitrary `BigInt` numerals.
    pub(super) fn wrap_range_numeral_eq(
        &mut self,
        lo: &BigInt,
        modulus: &BigInt,
        index_var: &BigInt,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        if modulus.is_negative() || modulus.is_zero() {
            return Ok(None);
        }
        let hi_plus_1 = lo.add(modulus);
        if index_var >= lo && index_var < &hi_plus_1 {
            let lo_t = self.math_literal(lo.clone())?;
            let mod_t = self.math_literal(modulus.clone())?;
            let x_t = self.math_literal(index_var.clone())?;
            let (core, _, wrap_laws) = self.integer_wrap_laws()?;
            let int = self.constant(core.int);
            let Some(lo_le_x) = self.big_le_numeral(lo, index_var)? else {
                return Ok(None);
            };
            let Some(x_lt_hi1) = self.big_lt_numeral(index_var, &hi_plus_1)? else {
                return Ok(None);
            };
            let hi1_t = self.math_literal(hi_plus_1)?;
            let lom_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
            let lom_eq = self.rem_eval_add_big(lo, modulus)?;
            let reversed_lower_bound_plus_modulus = self.symmetry(int, lom_t, hi1_t, lom_eq);
            let x_lt_lom = self.ord_subst(
                true,
                false,
                hi1_t,
                lom_t,
                x_t,
                reversed_lower_bound_plus_modulus,
                x_lt_hi1,
            )?;
            let id_head = self.constant(wrap_laws.int_wrap_range_id);
            let eq = self
                .arena
                .apply_arguments(id_head, &[lo_t, mod_t, x_t, lo_le_x, x_lt_lom]);
            return Ok(Some((index_var.clone(), x_t, eq)));
        }
        let diff = index_var.sub(lo);
        if !closed_predicates::PredicateBudget::admits_literal_bits(diff.bit_length()) {
            return Ok(None);
        }
        let lo_t = self.math_literal(lo.clone())?;
        let mod_t = self.math_literal(modulus.clone())?;
        let x_t = self.math_literal(index_var.clone())?;
        let diff_t = self.math_literal(diff.clone())?;
        let Some(sub_eq) =
            self.derive_closed_binary_eq(BinaryOp::Sub, index_var, lo, &diff, x_t, lo_t, diff_t)?
        else {
            return Ok(None);
        };
        let Some((rem_trunc, rem_t, rem_eq)) =
            self.prove_closed_int_rem(&diff, modulus, diff_t, mod_t)?
        else {
            return Ok(None);
        };
        let (core, div_ops) = self.integer_div_ops()?;
        let (_, _, wrap_laws) = self.integer_wrap_laws()?;
        let int = self.constant(core.int);
        let add_fn = self.constant(core.int_add);
        let sub_fn = self.constant(core.int_sub);
        let rem_fn = self.constant(div_ops.int_rem);
        let adj_fn = self.constant(div_ops.int_euc_mod_adjust);
        let wrap_fn = self.constant(div_ops.int_wrap_range);
        let sub_t = self.binary_terms(BinaryOp::Sub, x_t, lo_t)?;
        let rem_sub_t = self.arena.apply_binary(rem_fn, sub_t, mod_t);
        let rem_diff_t = self.arena.apply_binary(rem_fn, diff_t, mod_t);
        // Unfold `int_wrap_range` under bound variables so WHNF stops at stuck
        // `lo` instead of reducing closed `int_rem` on large numerals.
        let wrap_def_eq = {
            let v_lo = self.var(2);
            let v_mv = self.var(1);
            let v_x = self.var(0);
            let w_v = self.arena.apply_arguments(wrap_fn, &[v_lo, v_mv, v_x]);
            let s_v = self.arena.apply_binary(sub_fn, v_x, v_lo);
            let r_v = self.arena.apply_binary(rem_fn, s_v, v_mv);
            let a_v = self.arena.apply_binary(adj_fn, r_v, v_mv);
            let rhs_v = self.arena.apply_binary(add_fn, v_lo, a_v);
            let eq_ty = self.id(int, w_v, rhs_v);
            let refl_v = self.refl(int, w_v);
            let inner = self.lam(int, refl_v);
            let mid = self.lam(int, inner);
            let outer = self.lam(int, mid);
            let pi_inner = self.pi(int, eq_ty);
            let pi_mid = self.pi(int, pi_inner);
            let pi_outer = self.pi(int, pi_mid);
            let declaration_position = self.position()?;
            self.declarations
                .push(Declaration::definition(0, pi_outer, outer));
            let head = self.constant(declaration_position);
            self.arena.apply_arguments(head, &[lo_t, mod_t, x_t])
        };
        // Transport `int_sub x lo = diff` into `int_rem (_) mod_t` and compose with `rem_eq`.
        let step_rem_sub = {
            let shifted_lhs = shift(&mut self.arena, rem_sub_t, 0, 2);
            let shifted_mod = shift(&mut self.arena, mod_t, 0, 2);
            let v1 = self.var(1);
            let right_operand = self.arena.apply_binary(rem_fn, v1, shifted_mod);
            let body = self.id(int, shifted_lhs, right_operand);
            let base = self.refl(int, rem_sub_t);
            self.id_elim(int, sub_t, diff_t, sub_eq, base, body)
        };
        let full_rem_eq =
            self.transitivity(int, rem_sub_t, rem_diff_t, rem_t, step_rem_sub, rem_eq);
        // Transport `int_rem (int_sub x lo) mod_t = rem_t` into `int_add lo (int_euc_mod_adjust (_) mod_t)`.
        let wrap_t = self.wrap_range_term(lo_t, mod_t, x_t)?;
        let adj_rem_t = self.arena.apply_binary(adj_fn, rem_t, mod_t);
        let add_adj_t = self.arena.apply_binary(add_fn, lo_t, adj_rem_t);
        let step_wrap = {
            let shifted_wrap = shift(&mut self.arena, wrap_t, 0, 2);
            let shifted_lo = shift(&mut self.arena, lo_t, 0, 2);
            let shifted_mod = shift(&mut self.arena, mod_t, 0, 2);
            let v1 = self.var(1);
            let adj_v1 = self.arena.apply_binary(adj_fn, v1, shifted_mod);
            let right_operand = self.arena.apply_binary(add_fn, shifted_lo, adj_v1);
            let body = self.id(int, shifted_wrap, right_operand);
            self.id_elim(int, rem_sub_t, rem_t, full_rem_eq, wrap_def_eq, body)
        };
        let (adjusted_rem, r_t, adj_eq) = if !rem_trunc.is_negative() {
            let Some(zero_le_rem) = self.big_le_numeral(&BigInt::zero(), &rem_trunc)? else {
                return Ok(None);
            };
            let head = self.constant(wrap_laws.int_euc_mod_adjust_of_nonneg);
            let eq = self
                .arena
                .apply_arguments(head, &[rem_t, mod_t, zero_le_rem]);
            (rem_trunc, rem_t, eq)
        } else {
            // `int_euc_mod_adjust (NegSucc k) mv = int_add (NegSucc k) mv` via
            // bound `(k, mv)` so WHNF never unfolds `int_add`.
            let adjusted_rem = rem_trunc.add(modulus);
            if !closed_predicates::PredicateBudget::admits_literal_bits(adjusted_rem.bit_length()) {
                return Ok(None);
            }
            let r_t = self.math_literal(adjusted_rem.clone())?;
            // Prove `Π(r mv : Int). int_lt r 0 -> Id Int (int_euc_mod_adjust r mv) (int_add r mv)`
            // via `int_rec` so WHNF never unfolds `int_add` on closed numerals.
            let (_, order, _) = self.integer_wrap_laws()?;
            let Some(rem_lt_zero) = self.big_lt_numeral(&rem_trunc, &BigInt::zero())? else {
                return Ok(None);
            };
            let adj_def_eq = {
                let nat = self.constant(core.nat);
                let zero = self.constant(core.int_zero);
                let nonneg = self.constant(core.int_nonneg);
                let negsucc = self.constant(core.int_negsucc);
                let lt_fn = self.constant(core.int_lt);
                let irec0 = self.arena.insert(Term::Constant {
                    declaration: core.int_rec,
                    levels: vec![mathematical_kernel::Level::Constant(0)],
                });
                let add_zero_left = self.constant(order.int_add_zero_left);
                let le_lt_trans = self.constant(order.int_le_lt_trans);
                let lt_irrefl = self.constant(order.int_lt_irrefl);
                // Under `(r, mv)`:
                // motive : λx. int_lt x 0 -> Id Int (int_euc_mod_adjust x mv) (int_add x mv)
                let motive = {
                    let index_var = self.var(0);
                    let mv = self.var(1);
                    let lt_x_0 = self.arena.apply_binary(lt_fn, index_var, zero);
                    let adj_x = self.arena.apply_binary(adj_fn, index_var, mv);
                    let add_x = self.arena.apply_binary(add_fn, index_var, mv);
                    let eq_x = self.id(int, adj_x, add_x);
                    let eq_x_shifted = shift(&mut self.arena, eq_x, 0, 1);
                    let arrow_type = self.pi(lt_x_0, eq_x_shifted);
                    self.lam(int, arrow_type)
                };
                // nonneg : λk. λh : int_lt (NonNeg k) 0. empty_elim target (int_lt_irrefl 0 (int_le_lt_trans 0 (NonNeg k) 0 (k, int_add_zero_left (NonNeg k)) h))
                let nonneg_branch = {
                    let nat_var = self.var(1);
                    let hyp_var = self.var(0);
                    let mv = self.var(2);
                    let nk = self.app(nonneg, nat_var);
                    let z_plus_nk_eq = self.app(add_zero_left, nk);
                    let z_le_nk = self.pair(nat_var, z_plus_nk_eq);
                    let z_lt_z = self
                        .arena
                        .apply_arguments(le_lt_trans, &[zero, nk, zero, z_le_nk, hyp_var]);
                    let absurd = self.arena.apply_binary(lt_irrefl, zero, z_lt_z);
                    let adj_nk = self.arena.apply_binary(adj_fn, nk, mv);
                    let add_nk = self.arena.apply_binary(add_fn, nk, mv);
                    let target = self.id(int, adj_nk, add_nk);
                    let body = self.empty_elim(target, absurd);
                    let k0 = self.var(0);
                    let nk0 = self.app(nonneg, k0);
                    let h_ty = self.arena.apply_binary(lt_fn, nk0, zero);
                    let lam_h = self.lam(h_ty, body);
                    self.lam(nat, lam_h)
                };
                // negsucc : λk. λ_h : int_lt (NegSucc k) 0. Refl (int_add (NegSucc k) mv)
                let negsucc_branch = {
                    let nat_var = self.var(1);
                    let mv = self.var(2);
                    let nk = self.app(negsucc, nat_var);
                    let add_nk = self.arena.apply_binary(add_fn, nk, mv);
                    let body = self.refl(int, add_nk);
                    let k0 = self.var(0);
                    let nk0 = self.app(negsucc, k0);
                    let h_ty = self.arena.apply_binary(lt_fn, nk0, zero);
                    let lam_h = self.lam(h_ty, body);
                    self.lam(nat, lam_h)
                };
                let r_v = self.var(1);
                let applied_rec = self
                    .arena
                    .apply_arguments(irec0, &[motive, nonneg_branch, negsucc_branch, r_v]);
                let lam_mv = self.lam(int, applied_rec);
                let lam_r = self.lam(int, lam_mv);
                // Type: Π(r mv : Int). int_lt r 0 -> Id Int (int_euc_mod_adjust r mv) (int_add r mv)
                let value_type = {
                    let r_v = self.var(1);
                    let mv_v = self.var(0);
                    let lt_r_0 = self.arena.apply_binary(lt_fn, r_v, zero);
                    let adj_r = self.arena.apply_binary(adj_fn, r_v, mv_v);
                    let add_r = self.arena.apply_binary(add_fn, r_v, mv_v);
                    let eq_r = self.id(int, adj_r, add_r);
                    let eq_r_shifted = shift(&mut self.arena, eq_r, 0, 1);
                    let arrow_type = self.pi(lt_r_0, eq_r_shifted);
                    let pi_mv = self.pi(int, arrow_type);
                    self.pi(int, pi_mv)
                };
                let declaration_position = self.position()?;
                self.declarations
                    .push(Declaration::definition(0, value_type, lam_r));
                let head = self.constant(declaration_position);
                self.arena
                    .apply_arguments(head, &[rem_t, mod_t, rem_lt_zero])
            };
            let add_rem_mod = self.arena.apply_binary(add_fn, rem_t, mod_t);
            let add_eq = self.rem_eval_add_big(&rem_trunc, modulus)?;
            let eq = self.transitivity(int, adj_rem_t, add_rem_mod, r_t, adj_def_eq, add_eq);
            (adjusted_rem, r_t, eq)
        };
        let add_r_t = self.arena.apply_binary(add_fn, lo_t, r_t);
        let step_adj = {
            let shifted_lhs = shift(&mut self.arena, add_adj_t, 0, 2);
            let shifted_lo = shift(&mut self.arena, lo_t, 0, 2);
            let v1 = self.var(1);
            let right_operand = self.arena.apply_binary(add_fn, shifted_lo, v1);
            let body = self.id(int, shifted_lhs, right_operand);
            let base = self.refl(int, add_adj_t);
            self.id_elim(int, adj_rem_t, r_t, adj_eq, base, body)
        };
        let step_to_add_r = self.transitivity(int, wrap_t, add_adj_t, add_r_t, step_wrap, step_adj);
        let wrapped_value = lo.add(&adjusted_rem);
        if !closed_predicates::PredicateBudget::admits_literal_bits(wrapped_value.bit_length()) {
            return Ok(None);
        }
        let wrapped_term = self.math_literal(wrapped_value.clone())?;
        let Some(final_add_eq) = self.derive_closed_binary_eq(
            BinaryOp::Add,
            lo,
            &adjusted_rem,
            &wrapped_value,
            lo_t,
            r_t,
            wrapped_term,
        )?
        else {
            return Ok(None);
        };
        let evidence = self.transitivity(
            int,
            wrap_t,
            add_r_t,
            wrapped_term,
            step_to_add_r,
            final_add_eq,
        );
        Ok(Some((wrapped_value, wrapped_term, evidence)))
    }

    /// Derive `L <= wrap_op(a, b)` or `wrap_op(a, b) <= U` for
    /// `BoundRoute::DirectWrappingAdditive` (`WrappingIntegerAdd` and `WrappingIntegerSubtract`)
    /// when all four corner bounds keep the exact result within the carrier without wrapping.
    pub(super) fn direct_wrapping_additive_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !witness.definition_axioms.is_empty() || !witness.literal_axioms.is_empty() {
            return Ok(None);
        }
        let (ty, left, right, subtract) = match &witness.target {
            ScalarTerm::WrappingIntegerAdd {
                scalar_type,
                left,
                right,
            } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                (*scalar_type, left.as_ref(), right.as_ref(), false)
            }
            ScalarTerm::WrappingIntegerSubtract {
                scalar_type,
                left,
                right,
            } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                (*scalar_type, left.as_ref(), right.as_ref(), true)
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => return Ok(None),
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [p0, p1, p2, p3] = parts.as_slice() else {
            return Ok(None);
        };
        let (lower, g_val, g_t, goal_wrap_t) = match goal {
            Proposition::LessOrEqual(lhs, rhs) if rhs == &witness.target => {
                let Some((actual, literal_value)) = lhs.integer_big() else {
                    return Ok(None);
                };
                if actual != ty {
                    return Ok(None);
                }
                (
                    true,
                    literal_value,
                    self.fixed_scalar_term(lhs)?,
                    self.fixed_scalar_term(rhs)?,
                )
            }
            Proposition::LessOrEqual(lhs, rhs) if lhs == &witness.target => {
                let Some((actual, literal_value)) = rhs.integer_big() else {
                    return Ok(None);
                };
                if actual != ty {
                    return Ok(None);
                }
                (
                    false,
                    literal_value,
                    self.fixed_scalar_term(rhs)?,
                    self.fixed_scalar_term(lhs)?,
                )
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return Ok(None),
        };
        let e0 = self.fst(root_ev);
        let t1 = self.snd(root_ev);
        let e1 = self.fst(t1);
        let t2 = self.snd(t1);
        let e2 = self.fst(t2);
        let e3 = self.snd(t2);
        let ((lp_lo, le_lo), (lp_hi, le_hi), (rp_lo, re_lo), (rp_hi, re_hi)) = if lower {
            ((p0, e0), (p1, e1), (p2, e2), (p3, e3))
        } else {
            ((p1, e1), (p0, e0), (p3, e3), (p2, e2))
        };
        let (
            Some((left_lo, left_lo_t, left_lo_ev)),
            Some((left_hi, left_hi_t, left_hi_ev)),
            Some((right_lo, right_lo_t, right_lo_ev)),
            Some((right_hi, right_hi_t, right_hi_ev)),
        ) = (
            self.four_corner_endpoint(left, lp_lo, le_lo, true, &ty)?,
            self.four_corner_endpoint(left, lp_hi, le_hi, false, &ty)?,
            self.four_corner_endpoint(right, rp_lo, re_lo, true, &ty)?,
            self.four_corner_endpoint(right, rp_hi, re_hi, false, &ty)?,
        )
        else {
            return Ok(None);
        };
        let (minimum_value, maximum_value) = if subtract {
            (left_lo.sub(&right_hi), left_hi.sub(&right_lo))
        } else {
            (left_lo.add(&right_lo), left_hi.add(&right_hi))
        };
        let (Some(min_bound), Some(max_bound)) = (ty.minimum_big(), ty.maximum_big()) else {
            return Ok(None);
        };
        if minimum_value < min_bound || maximum_value > max_bound {
            return Ok(None);
        }
        if (lower && minimum_value != g_val) || (!lower && maximum_value != g_val) {
            return Ok(None);
        }
        let (core, order) = self.ensure_integer_order_laws()?;
        let int = self.constant(core.int);
        let left_term = self.fixed_scalar_term(left)?;
        let right_term = self.fixed_scalar_term(right)?;
        let (raw, min_t, min_le_raw, max_t, raw_le_max) = if subtract {
            let raw = self.binary_terms(BinaryOp::Sub, left_term, right_term)?;
            let mono = self.constant(order.int_sub_monotone_antitone);
            let min_t = self.math_literal(minimum_value.clone())?;
            let min_op = self.binary_terms(BinaryOp::Sub, left_lo_t, right_hi_t)?;
            let min_ord = self.arena.apply_arguments(
                mono,
                &[
                    left_lo_t,
                    left_term,
                    right_hi_t,
                    right_term,
                    left_lo_ev,
                    right_hi_ev,
                ],
            );
            let min_eq = self.rem_eval_sub_big(&left_lo, &right_hi)?;
            let min_le_raw = self.ord_subst(false, true, min_op, min_t, raw, min_eq, min_ord)?;

            let max_t = self.math_literal(maximum_value.clone())?;
            let max_op = self.binary_terms(BinaryOp::Sub, left_hi_t, right_lo_t)?;
            let max_ord = self.arena.apply_arguments(
                mono,
                &[
                    left_term,
                    left_hi_t,
                    right_term,
                    right_lo_t,
                    left_hi_ev,
                    right_lo_ev,
                ],
            );
            let max_eq = self.rem_eval_sub_big(&left_hi, &right_lo)?;
            let raw_le_max = self.ord_subst(false, false, max_op, max_t, raw, max_eq, max_ord)?;
            (raw, min_t, min_le_raw, max_t, raw_le_max)
        } else {
            let raw = self.binary_terms(BinaryOp::Add, left_term, right_term)?;
            let mono = self.constant(order.int_add_monotone_both);
            let min_t = self.math_literal(minimum_value.clone())?;
            let min_op = self.binary_terms(BinaryOp::Add, left_lo_t, right_lo_t)?;
            let min_ord = self.arena.apply_arguments(
                mono,
                &[
                    left_lo_t,
                    left_term,
                    right_lo_t,
                    right_term,
                    left_lo_ev,
                    right_lo_ev,
                ],
            );
            let min_eq = self.rem_eval_add_big(&left_lo, &right_lo)?;
            let min_le_raw = self.ord_subst(false, true, min_op, min_t, raw, min_eq, min_ord)?;

            let max_t = self.math_literal(maximum_value.clone())?;
            let max_op = self.binary_terms(BinaryOp::Add, left_hi_t, right_hi_t)?;
            let max_ord = self.arena.apply_arguments(
                mono,
                &[
                    left_term,
                    left_hi_t,
                    right_term,
                    right_hi_t,
                    left_hi_ev,
                    right_hi_ev,
                ],
            );
            let max_eq = self.rem_eval_add_big(&left_hi, &right_hi)?;
            let raw_le_max = self.ord_subst(false, false, max_op, max_t, raw, max_eq, max_ord)?;
            (raw, min_t, min_le_raw, max_t, raw_le_max)
        };
        let Some((wrapped, wrap_eq)) = self.wrap_range_identity(
            ty,
            raw,
            &minimum_value,
            min_t,
            min_le_raw,
            &maximum_value,
            max_t,
            raw_le_max,
        )?
        else {
            return Ok(None);
        };
        if !self.arena.structurally_equal(goal_wrap_t, wrapped) {
            return Ok(None);
        }
        let reversed_wrap_equality = self.symmetry(int, wrapped, raw, wrap_eq);
        if lower {
            if !self.arena.structurally_equal(min_t, g_t) {
                return Ok(None);
            }
            self.ord_subst(
                false,
                false,
                raw,
                wrapped,
                g_t,
                reversed_wrap_equality,
                min_le_raw,
            )
            .map(Some)
        } else {
            if !self.arena.structurally_equal(max_t, g_t) {
                return Ok(None);
            }
            self.ord_subst(
                false,
                true,
                raw,
                wrapped,
                g_t,
                reversed_wrap_equality,
                raw_le_max,
            )
            .map(Some)
        }
    }

    pub(super) fn exact_binary_definition_bound_evidence(
        &mut self,
        spec: &BinaryBoundSpec,
        lb: &Proposition,
        lev: TermHandle,
        rb: &Proposition,
        rev: TermHandle,
        def: &Proposition,
        dev: TermHandle,
        concl: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::LessOrEqual(cl, cr) = concl else {
            return Ok(None);
        };
        let (lit, out, lower, bv) = if let Some((_, bv)) = cl.integer_big() {
            (cl, cr, true, bv)
        } else if let Some((_, bv)) = cr.integer_big() {
            (cr, cl, false, bv)
        } else {
            return Ok(None);
        };
        let (dout, expr, (ty, left_term, right_term)) = match def {
            Proposition::Equal(eq_left, eq_right)
                if matches!(eq_left, ScalarTerm::Value { .. }) =>
            {
                let Some(parts) = (spec.target)(eq_right) else {
                    return Ok(None);
                };
                (eq_left, eq_right, parts)
            }
            Proposition::Equal(eq_left, eq_right)
                if matches!(eq_right, ScalarTerm::Value { .. }) =>
            {
                let Some(parts) = (spec.target)(eq_left) else {
                    return Ok(None);
                };
                (eq_right, eq_left, parts)
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return Ok(None),
        };
        if !ty.is_computational() || dout != out || out.scalar_type() != ScalarType::Integer(*ty) {
            return Ok(None);
        }
        let Some(chain) =
            self.binary_bound_chain(spec, (left_term, lb, lev), (right_term, rb, rev), lower, ty)?
        else {
            return Ok(None);
        };
        let ord = self.binary_bound_order(spec, lower, &chain)?;
        let (ot, et) = (self.fixed_scalar_term(out)?, self.fixed_scalar_term(expr)?);
        let res_eq = if self.arena.structurally_equal(et, chain.operand_op) {
            let Some(eq) = self.directed_prop_eq(def, dev, chain.operand_op, ot)? else {
                return Ok(None);
            };
            eq
        } else {
            let (Some((_, lv)), Some((_, rv)), Some((_, ev))) = (
                left_term.integer_big(),
                right_term.integer_big(),
                expr.integer_big(),
            ) else {
                return Ok(None);
            };
            let Some(br) = self.numeral_binary_equation_big(
                spec.op,
                lv,
                rv,
                ev,
                chain.left_t,
                chain.right_t,
                et,
            )?
            else {
                return Ok(None);
            };
            let Some(fwd) = self.directed_prop_eq(def, dev, et, ot)? else {
                return Ok(None);
            };
            let int = self.integer_constant()?;
            self.transitivity(int, chain.operand_op, et, ot, br, fwd)
        };
        let ord = self.ord_subst(
            false,
            !lower,
            chain.operand_op,
            ot,
            chain.bound_op,
            res_eq,
            ord,
        )?;
        let (Some((_, lv)), Some((_, rv))) =
            (chain.left_ep.integer_big(), chain.right_ep.integer_big())
        else {
            return Ok(None);
        };
        let lt = self.fixed_scalar_term(lit)?;
        let Some(eq) = self.numeral_binary_equation_big(
            spec.op,
            lv,
            rv,
            bv,
            chain.left_ep_t,
            chain.right_ep_t,
            lt,
        )?
        else {
            return Ok(None);
        };
        self.ord_subst(false, lower, chain.bound_op, lt, ot, eq, ord)
            .map(Some)
    }

    pub(super) fn substitute_endpoint_order(
        &mut self,
        left_side: bool,
        eq: Option<(TermHandle, &Proposition)>,
        old: TermHandle,
        new: TermHandle,
        other: TermHandle,
        ord: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some((ev, prop)) = eq else {
            return Ok(Some(ord));
        };
        let Some(dir) = self.directed_prop_eq(prop, ev, old, new)? else {
            return Ok(None);
        };
        self.ord_subst(false, left_side, old, new, other, dir, ord)
            .map(Some)
    }
}

#[path = "bounds/chain.rs"]
mod chain;
#[path = "bounds/chain_parse.rs"]
mod chain_parse;
#[path = "bounds/correlated_rem.rs"]
mod correlated_rem;
#[path = "bounds/order_cast.rs"]
mod order_cast;
#[path = "bounds/shift_mul_quot.rs"]
mod shift_mul_quot;
#[cfg(test)]
#[path = "bounds/tests.rs"]
mod tests;
