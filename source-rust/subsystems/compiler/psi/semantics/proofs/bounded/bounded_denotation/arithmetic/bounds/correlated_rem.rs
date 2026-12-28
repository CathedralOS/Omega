// Derives correlated add/sub/multiply bounds, quotient-at-most-dividend and
// remainder-within-dividend bounds, four-corner remainder bounds, and
// `O(bit_length)` `BigInt` binary arithmetic/order proofs in the checked kernel.

use std::borrow::Cow;

use crate::bounded_denotation::vocabulary::fixed_magnitude;

use super::*;

fn integer_values_equal(left_operand: IntegerValue, right_operand: IntegerValue) -> bool {
    match (left_operand, right_operand) {
        (IntegerValue::Signed(left_value), IntegerValue::Signed(right_value)) => {
            left_value == right_value
        }
        (IntegerValue::Unsigned(left_value), IntegerValue::Unsigned(right_value)) => {
            left_value == right_value
        }
        (IntegerValue::Signed(left_value), IntegerValue::Unsigned(right_value))
        | (IntegerValue::Unsigned(right_value), IntegerValue::Signed(left_value)) => {
            left_value >= 0 && (left_value as u128) == right_value
        }
    }
}

fn u128_naf_weight(magnitude: u128) -> usize {
    if magnitude == 0 {
        return 0;
    }
    let total_bits = (u128::BITS - magnitude.leading_zeros()) as usize;
    let mut weight = 0usize;
    let mut carry = 0u8;
    let mut bit_index = 0usize;
    while bit_index < total_bits || carry != 0 {
        let bit = if bit_index < 128 {
            ((magnitude >> bit_index) & 1) as u8
        } else {
            0
        };
        let bit_with_carry = bit + carry;
        if bit_with_carry == 0 || bit_with_carry == 2 {
            carry = bit_with_carry >> 1;
        } else {
            weight += 1;
            carry = if bit_index + 1 < 128 {
                ((magnitude >> (bit_index + 1)) & 1) as u8
            } else {
                0
            };
        }
        bit_index += 1;
    }
    weight
}

impl Denotation {
    pub(in crate::bounded_denotation) fn correlated_add_sub_bound_evidence(
        &mut self,
        is_add: bool,
        prem: &Proposition,
        mut ev: TermHandle,
        integer_affine_witness: &IntegerAffineWitness,
        concl: &Proposition,
        defs: &[(Proposition, TermHandle)],
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some((ty, left_term, right_term)) = (if is_add {
            exact_integer_add(&integer_affine_witness.target)
        } else {
            exact_integer_subtract(&integer_affine_witness.target)
        }) else {
            return Ok(None);
        };
        if !ty.is_computational() {
            return Ok(None);
        }
        let Some((lower, bd, em)) = math_less_or_equal_sides(
            concl,
            if is_add {
                is_math_add
            } else {
                is_math_subtract
            },
        ) else {
            return Ok(None);
        };
        let (bv, ev_v) = (eval_closed_math(bd)?, eval_closed_math(em)?);
        if let (Some(bv), Some(ev_v)) = (&bv, &ev_v) {
            let (gl, gr, lv, rv) = if lower {
                (bd, em, bv, ev_v)
            } else {
                (em, bd, ev_v, bv)
            };
            return match lv.cmp(rv) {
                Ordering::Less => {
                    if let Some(strict_order) = self.big_lt_numeral(lv, rv)? {
                        let (lt, rt) = (self.math_term(gl)?, self.math_term(gr)?);
                        self.le_of_lt(lt, rt, strict_order).map(Some)
                    } else {
                        Ok(None)
                    }
                }
                Ordering::Equal => {
                    let (lt, rt, int) = (
                        self.math_term(gl)?,
                        self.math_term(gr)?,
                        self.integer_constant()?,
                    );
                    let rf = self.refl(int, lt);
                    self.le_of_eq(lt, rt, rf).map(Some)
                }
                Ordering::Greater => {
                    let Proposition::LessOrEqual(pl, pr) = prem else {
                        return Ok(None);
                    };
                    let (Some((_, plv)), Some((_, prv))) = (pl.integer_big(), pr.integer_big())
                    else {
                        return Ok(None);
                    };
                    let Some(strict_order) = self.big_lt_numeral(&prv, &plv)? else {
                        return Ok(None);
                    };
                    let (plt, prt) = (self.fixed_scalar_term(pl)?, self.fixed_scalar_term(pr)?);
                    let loop_ev = self.ord_trans(true, false, prt, plt, prt, strict_order, ev)?;
                    let absurd = self.irreflexive(prt, loop_ev)?;
                    let ty = self.denote(concl)?;
                    Ok(Some(self.empty_elim(ty, absurd)))
                }
            };
        }
        if ev_v.is_some() && !is_add {
            return Ok(None);
        }
        let Some((rexpr, req)) = affine_witness_root_expression(integer_affine_witness, defs)
        else {
            return Ok(None);
        };
        let Some((ity, ep, sib)) = (if is_add {
            exact_integer_subtract(rexpr)
        } else {
            exact_integer_add(rexpr)
        }) else {
            return Ok(None);
        };
        if ity != ty
            || sib != right_term
            || prem != &affine_root_premise(integer_affine_witness, lower, left_term)
        {
            return Ok(None);
        }
        let (epeq, eplit): (_, Cow<'_, ScalarTerm>) = if is_add {
            if integer_affine_witness
                .literal_axioms
                .first()
                .copied()
                .flatten()
                .is_some()
            {
                let Some((other, ev, prop)) =
                    crate::bounded_denotation::vocabulary::affine_equality_for(defs, ep)
                else {
                    return Ok(None);
                };
                (Some((ev, prop)), Cow::Borrowed(other))
            } else {
                (None, Cow::Borrowed(ep))
            }
        } else {
            let Some((epeq, eplit)) = affine_carrier_endpoint_equality(*ty, lower, ep, defs) else {
                return Ok(None);
            };
            (epeq, Cow::Owned(eplit))
        };
        let (lt, rt, ept, rext, roott) = (
            self.fixed_scalar_term(left_term)?,
            self.fixed_scalar_term(right_term)?,
            self.fixed_scalar_term(ep)?,
            self.fixed_scalar_term(rexpr)?,
            self.fixed_scalar_term(&integer_affine_witness.root)?,
        );
        let Some(step) = self.substitute_endpoint_order(lower, req, roott, rext, lt, ev)? else {
            return Ok(None);
        };
        ev = step;
        let (ord, swapped) = if is_add {
            let (sum, canc) = (
                self.binary_terms(BinaryOp::Add, lt, rt)?,
                self.binary_terms(BinaryOp::Add, rext, rt)?,
            );
            let arguments = if lower {
                [rext, lt, rt, ev]
            } else {
                [lt, rext, rt, ev]
            };
            let ord = self.law(CoreLaw::AddMonotone, &arguments)?;
            let eq = if let Some((_, dv)) = rexpr.integer_big() {
                let (Some((_, rv)), Some((_, evv))) = (sib.integer_big(), ep.integer_big()) else {
                    return Ok(None);
                };
                let Some(add_eq) =
                    self.numeral_binary_equation_big(BinaryOp::Add, dv, rv, evv, rext, rt, ept)?
                else {
                    return Ok(None);
                };
                add_eq
            } else {
                self.law(CoreLaw::AddCancelSub, &[ept, rt])?
            };
            (self.ord_subst(false, lower, canc, ept, sum, eq, ord)?, sum)
        } else {
            let sum = self.binary_terms(BinaryOp::Add, ept, rt)?;
            if !self.arena.structurally_equal(rext, sum) {
                let (Some((_, evv)), Some((_, av)), Some((_, tv))) = (
                    ep.integer_big(),
                    right_term.integer_big(),
                    rexpr.integer_big(),
                ) else {
                    return Ok(None);
                };
                let Some(eq) =
                    self.numeral_binary_equation_big(BinaryOp::Add, evv, av, tv, ept, rt, rext)?
                else {
                    return Ok(None);
                };
                let int = self.integer_constant()?;
                let eq = self.symmetry(int, sum, rext, eq);
                ev = self.ord_subst(false, lower, rext, sum, lt, eq, ev)?;
            }
            let law = if lower {
                CoreLaw::SubCancelAddLeft
            } else {
                CoreLaw::SubCancelAddRight
            };
            (
                self.law(law, &[ept, lt, rt, ev])?,
                self.binary_terms(BinaryOp::Sub, lt, rt)?,
            )
        };
        let litt = self.fixed_scalar_term(&eplit)?;
        let expected_bd = self.math_term(bd)?;
        if !self.arena.structurally_equal(litt, expected_bd) {
            return Ok(None);
        }
        let Some(mut result_proof) =
            self.substitute_endpoint_order(lower, epeq, ept, litt, swapped, ord)?
        else {
            return Ok(None);
        };
        if let Some(em_v) = &ev_v {
            let em_t = self.math_term(em)?;
            if !self.arena.structurally_equal(swapped, em_t) {
                let (Some((_, lv)), Some((_, rv))) =
                    (left_term.integer_big(), right_term.integer_big())
                else {
                    return Ok(None);
                };
                let Some(eq) = self.numeral_binary_equation_big(
                    BinaryOp::Add,
                    lv,
                    rv,
                    em_v.clone(),
                    lt,
                    rt,
                    em_t,
                )?
                else {
                    return Ok(None);
                };
                result_proof =
                    self.ord_subst(false, !lower, swapped, em_t, litt, eq, result_proof)?;
            }
        }
        Ok(Some(result_proof))
    }

    pub(in crate::bounded_denotation) fn correlated_multiply_bound_evidence(
        &mut self,
        prem: &Proposition,
        ev: TermHandle,
        integer_affine_witness: &IntegerAffineWitness,
        concl: &Proposition,
        defs: &[(Proposition, TermHandle)],
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ScalarTerm::ExactIntegerMultiply {
            scalar_type: ty,
            left: left_term,
            right: right_term,
        } = &integer_affine_witness.target
        else {
            return Ok(None);
        };
        if !ty.is_computational() {
            return Ok(None);
        }
        let Some((lower, bd, prod)) = math_less_or_equal_sides(concl, is_math_multiply) else {
            return Ok(None);
        };
        let IntegerMathTerm::IntegerLiteral(blit) = bd else {
            return Ok(None);
        };
        let Some(epv) = (if lower {
            ty.minimum_value()
        } else {
            ty.maximum_value()
        }) else {
            return Ok(None);
        };
        if !math_literal_value(*blit).is_some_and(|lit_val| integer_values_equal(lit_val, epv)) {
            return Ok(None);
        }
        let Proposition::Conjunction(parts) = prem else {
            return Ok(None);
        };
        let [sign_p, bd_p] = parts.as_slice() else {
            return Ok(None);
        };
        let (positive, negative) = match sign_p {
            Proposition::LessOrEqual(lhs, rhs) if rhs == right_term.as_ref() => {
                (lhs.integer_value() == Some((*ty, ty.one())), false)
            }
            Proposition::LessOrEqual(lhs, rhs) if lhs == right_term.as_ref() => (
                false,
                ty.sign() == IntegerSign::Signed
                    && rhs.integer_value() == Some((*ty, IntegerValue::Signed(-2))),
            ),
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
            | Proposition::ModelSpecificWritten { .. } => (false, false),
        };
        if (!positive && !negative)
            || bd_p != &affine_root_premise(integer_affine_witness, lower == positive, left_term)
        {
            return Ok(None);
        }
        let Some((expr, deq)) = affine_witness_root_expression(integer_affine_witness, defs) else {
            return Ok(None);
        };
        let ScalarTerm::ExactIntegerDivide {
            scalar_type: dty,
            left: ep,
            right: div,
        } = expr
        else {
            return Ok(None);
        };
        if dty != ty || div != right_term {
            return Ok(None);
        }
        let Some((epeq, eplit)) = affine_carrier_endpoint_equality(*ty, lower, ep, defs) else {
            return Ok(None);
        };
        let (lt, rt, ept, et, bt, litt, roott) = (
            self.fixed_scalar_term(left_term)?,
            self.fixed_scalar_term(right_term)?,
            self.fixed_scalar_term(ep)?,
            self.fixed_scalar_term(expr)?,
            self.math_term(bd)?,
            self.fixed_scalar_term(&eplit)?,
            self.fixed_scalar_term(&integer_affine_witness.root)?,
        );
        let (pt, op_prod) = (
            self.math_term(prod)?,
            self.binary_terms(BinaryOp::Mul, lt, rt)?,
        );
        if !self.arena.structurally_equal(bt, litt) || !self.arena.structurally_equal(pt, op_prod) {
            return Ok(None);
        }
        let (sign, bev) = (self.fst(ev), self.snd(ev));
        let Some(bev) =
            self.substitute_endpoint_order(lower == positive, deq, roott, et, lt, bev)?
        else {
            return Ok(None);
        };
        let zero = self.binary_term(false, 0)?;
        let sign_t = if positive {
            sign
        } else {
            let (m1, m2, step_order) = (
                self.binary_term(true, 1)?,
                self.binary_term(true, 2)?,
                self.literal_order(IntegerValue::Signed(-2), IntegerValue::Signed(-1))?,
            );
            let step = self.le_of_lt(m2, m1, step_order)?;
            self.ord_trans(false, false, rt, m2, m1, sign, step)?
        };
        let Some(num) = (if lower {
            self.integer_le_numeral(epv, IntegerValue::Unsigned(0))
        } else {
            self.integer_le_numeral(IntegerValue::Unsigned(0), epv)
        })?
        else {
            return Ok(None);
        };
        let Some(eside) = self.substitute_endpoint_order(lower, epeq, litt, ept, zero, num)? else {
            return Ok(None);
        };
        let (_, _, _, _, div_laws) = self.integer_div_laws()?;
        let res_head = self.constant(if lower {
            div_laws.int_div_bound_nonpos
        } else {
            div_laws.int_div_bound_nonneg
        });
        let result_proof = self.arena.apply_arguments(res_head, &[ept, rt, eside]);
        let (first_side, second_side) = if lower == positive {
            (et, lt)
        } else {
            (lt, et)
        };
        let mono = self.law(
            if positive {
                CoreLaw::MulMonotonePos
            } else {
                CoreLaw::MulAntitoneNeg
            },
            &[first_side, second_side, rt, bev, sign_t],
        )?;
        let eprod = self.binary_terms(BinaryOp::Mul, et, rt)?;
        let comb = if lower {
            self.ord_trans(false, false, ept, eprod, op_prod, result_proof, mono)?
        } else {
            self.ord_trans(false, false, op_prod, eprod, ept, mono, result_proof)?
        };
        self.substitute_endpoint_order(lower, epeq, ept, litt, op_prod, comb)
    }

    /// Derive `result <= dividend` or `result < dividend` from the checked
    /// `IntegerDivLaws` theorems (`int_quot_le_dividend` / `int_quot_lt_dividend`)
    /// without a provisional rule instance.
    pub(in crate::bounded_denotation) fn quotient_at_most_dividend_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let [(Proposition::Equal(result, expr), def_eq)] = defs else {
            return Ok(None);
        };
        let ScalarTerm::ExactIntegerDivide {
            scalar_type: ty,
            left: dividend,
            right: divisor,
        } = expr
        else {
            return Ok(None);
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [dividend_bound, divisor_bound] = parts.as_slice() else {
            return Ok(None);
        };
        Ok(match (dividend_bound, divisor_bound, goal) {
            (
                Proposition::LessOrEqual(lower, num),
                Proposition::LessThan(zero_term, den),
                Proposition::LessOrEqual(goal_result, goal_dividend),
            ) if num == dividend.as_ref()
                && den == divisor.as_ref()
                && goal_result == result
                && goal_dividend == dividend.as_ref() =>
            {
                let Some((_, lower_value)) = lower.integer_big() else {
                    return Ok(None);
                };
                if lower != zero_term && lower_value.is_negative() {
                    return Ok(None);
                }
                let (int, dividend_term, divisor_term, result_term, quot) = (
                    self.integer_constant()?,
                    self.fixed_scalar_term(dividend)?,
                    self.fixed_scalar_term(divisor)?,
                    self.fixed_scalar_term(result)?,
                    self.fixed_scalar_term(expr)?,
                );
                let reversed_definition = self.symmetry(int, result_term, quot, *def_eq);
                let (ev1, ev2) = (self.fst(root_ev), self.snd(root_ev));
                let (_, _, _, _, div_laws) = self.integer_div_laws()?;
                let h_0_le_a = if lower == zero_term {
                    ev1
                } else {
                    let zero_term_val = self.fixed_scalar_term(zero_term)?;
                    let lt_term = self.fixed_scalar_term(lower)?;
                    let zero_val = BigInt::zero();
                    let Some(z_le_l) = self.big_le_numeral(&zero_val, &lower_value)? else {
                        return Ok(None);
                    };
                    self.ord_trans(
                        false,
                        false,
                        zero_term_val,
                        lt_term,
                        dividend_term,
                        z_le_l,
                        ev1,
                    )?
                };
                let head = self.constant(div_laws.int_quot_le_dividend);
                let raw = self
                    .arena
                    .apply_arguments(head, &[dividend_term, divisor_term, h_0_le_a, ev2]);
                let _ = ty;
                Some(self.ord_subst(
                    false,
                    true,
                    quot,
                    result_term,
                    dividend_term,
                    reversed_definition,
                    raw,
                )?)
            }
            (
                Proposition::LessThan(_, num),
                Proposition::LessThan(_, den),
                Proposition::LessThan(goal_result, goal_dividend),
            ) if num == dividend.as_ref()
                && den == divisor.as_ref()
                && goal_result == result
                && goal_dividend == dividend.as_ref() =>
            {
                let (int, dividend_term, divisor_term, result_term, quot) = (
                    self.integer_constant()?,
                    self.fixed_scalar_term(dividend)?,
                    self.fixed_scalar_term(divisor)?,
                    self.fixed_scalar_term(result)?,
                    self.fixed_scalar_term(expr)?,
                );
                let reversed_definition = self.symmetry(int, result_term, quot, *def_eq);
                let (ev1, ev2) = (self.fst(root_ev), self.snd(root_ev));
                let (_, _, _, _, div_laws) = self.integer_div_laws()?;
                let head = self.constant(div_laws.int_quot_lt_dividend);
                let raw = self
                    .arena
                    .apply_arguments(head, &[dividend_term, divisor_term, ev1, ev2]);
                Some(self.ord_subst(
                    true,
                    true,
                    quot,
                    result_term,
                    dividend_term,
                    reversed_definition,
                    raw,
                )?)
            }
            _ => None,
        })
    }

    /// Derive `result <= max(U, 0)` or `min(L, 0) <= result` from the checked
    /// `IntegerDivLaws` theorems (`int_rem_le_upper` / `int_rem_ge_lower`)
    /// without a provisional rule instance.
    pub(in crate::bounded_denotation) fn remainder_within_dividend_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let [(Proposition::Equal(result, expr), def_eq)] = defs else {
            return Ok(None);
        };
        let (ScalarTerm::ExactIntegerRemainder {
            left: dividend,
            right: divisor,
            ..
        }
        | ScalarTerm::WrappingIntegerRemainder {
            left: dividend,
            right: divisor,
            ..
        }
        | ScalarTerm::SaturatingIntegerRemainder {
            left: dividend,
            right: divisor,
            ..
        }) = expr
        else {
            return Ok(None);
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [Proposition::LessOrEqual(bl, br), _] = parts.as_slice() else {
            return Ok(None);
        };
        let Proposition::LessOrEqual(gl, gr) = goal else {
            return Ok(None);
        };
        if bl == dividend.as_ref() && gl == result {
            // Upper bound: dividend <= U  ==>  result <= U' where U' = max(U, 0).
            let (Some((_, uv)), Some((_, gv))) = (br.integer_big(), gr.integer_big()) else {
                return Ok(None);
            };
            if gv.is_negative() || (br != gr && uv > gv) {
                return Ok(None);
            }
            let (int, dividend_term, divisor_term, result_term, remainder_term) = (
                self.integer_constant()?,
                self.fixed_scalar_term(dividend)?,
                self.fixed_scalar_term(divisor)?,
                self.fixed_scalar_term(result)?,
                self.fixed_scalar_term(expr)?,
            );
            let reversed_definition = self.symmetry(int, result_term, remainder_term, *def_eq);
            let ev_div = self.fst(root_ev);
            let (_, _, _, _, div_laws) = self.integer_div_laws()?;
            let g_term = self.fixed_scalar_term(gr)?;
            let h_a_g = if br == gr {
                ev_div
            } else {
                let u_term = self.fixed_scalar_term(br)?;
                let Some(u_le_g) = self.big_le_numeral(&uv, &gv)? else {
                    return Ok(None);
                };
                self.ord_trans(false, false, dividend_term, u_term, g_term, ev_div, u_le_g)?
            };
            let zero_val = BigInt::zero();
            let Some(h_0_g) = self.big_le_numeral(&zero_val, &gv)? else {
                return Ok(None);
            };
            let head = self.constant(div_laws.int_rem_le_upper);
            let raw = self
                .arena
                .apply_arguments(head, &[dividend_term, divisor_term, g_term, h_a_g, h_0_g]);
            return Ok(Some(self.ord_subst(
                false,
                true,
                remainder_term,
                result_term,
                g_term,
                reversed_definition,
                raw,
            )?));
        }
        if br == dividend.as_ref() && gr == result {
            // Lower bound: L <= dividend  ==>  L' <= result where L' = min(L, 0).
            let (Some((_, lv)), Some((_, gv))) = (bl.integer_big(), gl.integer_big()) else {
                return Ok(None);
            };
            if (!gv.is_negative() && !gv.is_zero()) || (bl != gl && gv > lv) {
                return Ok(None);
            }
            let (int, dividend_term, divisor_term, result_term, remainder_term) = (
                self.integer_constant()?,
                self.fixed_scalar_term(dividend)?,
                self.fixed_scalar_term(divisor)?,
                self.fixed_scalar_term(result)?,
                self.fixed_scalar_term(expr)?,
            );
            let reversed_definition = self.symmetry(int, result_term, remainder_term, *def_eq);
            let ev_div = self.fst(root_ev);
            let (_, _, _, _, div_laws) = self.integer_div_laws()?;
            let g_term = self.fixed_scalar_term(gl)?;
            let h_g_a = if bl == gl {
                ev_div
            } else {
                let l_term = self.fixed_scalar_term(bl)?;
                let Some(g_le_l) = self.big_le_numeral(&gv, &lv)? else {
                    return Ok(None);
                };
                self.ord_trans(false, false, g_term, l_term, dividend_term, g_le_l, ev_div)?
            };
            let zero_val = BigInt::zero();
            let Some(h_g_0) = self.big_le_numeral(&gv, &zero_val)? else {
                return Ok(None);
            };
            let head = self.constant(div_laws.int_rem_ge_lower);
            let raw = self
                .arena
                .apply_arguments(head, &[dividend_term, divisor_term, g_term, h_g_a, h_g_0]);
            return Ok(Some(self.ord_subst(
                false,
                false,
                remainder_term,
                result_term,
                g_term,
                reversed_definition,
                raw,
            )?));
        }
        Ok(None)
    }

    /// Derive `int_neg y <= int_neg x` from `x <= y` using checked `IntegerOrderLaws`.
    pub(super) fn int_neg_le_antitone(
        &mut self,
        x: TermHandle,
        y: TermHandle,
        x_le_y: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order, clamp) = self.integer_clamp_laws()?;
        let int = self.constant(core.int);
        let zero = self.constant(core.int_zero);
        let z_le_z = self.le_refl(zero)?;
        let sub_mono = self.constant(order.int_sub_monotone_antitone);
        let sub_le = self
            .arena
            .apply_arguments(sub_mono, &[zero, zero, y, x, z_le_z, x_le_y]);
        let neg_fn = self.constant(core.int_neg);
        let neg_x = self.app(neg_fn, x);
        let neg_y = self.app(neg_fn, y);
        let sub_zy = self.binary_terms(BinaryOp::Sub, zero, y)?;
        let sub_zx = self.binary_terms(BinaryOp::Sub, zero, x)?;
        let add_zy = self.binary_terms(BinaryOp::Add, zero, neg_y)?;
        let add_zx = self.binary_terms(BinaryOp::Add, zero, neg_x)?;
        let sub_def = self.constant(clamp.int_sub_def_eq);
        let sub_def_y = self.arena.apply_binary(sub_def, zero, y);
        let sub_def_x = self.arena.apply_binary(sub_def, zero, x);
        let add_z_l = self.constant(order.int_add_zero_left);
        let add_y_eq = self.app(add_z_l, neg_y);
        let add_x_eq = self.app(add_z_l, neg_x);
        let eq_y = self.transitivity(int, sub_zy, add_zy, neg_y, sub_def_y, add_y_eq);
        let eq_x = self.transitivity(int, sub_zx, add_zx, neg_x, sub_def_x, add_x_eq);
        let s1 = self.ord_subst(false, true, sub_zy, neg_y, sub_zx, eq_y, sub_le)?;
        self.ord_subst(false, false, sub_zx, neg_x, neg_y, eq_x, s1)
    }

    /// Prove `lo < hi` for arbitrary-precision `BigInt` numerals without assumptions.
    pub(in crate::bounded_denotation) fn big_lt_numeral(
        &mut self,
        lo: &BigInt,
        hi: &BigInt,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if lo >= hi {
            return Ok(None);
        }
        if let (Some(lower_value), Some(upper_value)) = (integer_value_of(lo), integer_value_of(hi))
        {
            return self.literal_order(lower_value, upper_value).map(Some);
        }
        if !lo.is_negative() {
            return self.positive_order_big(lo, hi).map(Some);
        }
        let (core, order) = self.ensure_integer_order_laws()?;
        let neg_ord = self.constant(order.int_negate_order);
        if hi.is_zero() {
            let zero = self.binary_term(false, 0)?;
            let neg_fn = self.constant(core.int_neg);
            let neg_zero = self.constant(order.int_negate_zero);
            let lower_magnitude = lo.abs();
            let lower_magnitude_term = self.math_literal(lower_magnitude.clone())?;
            let zero_less_than_magnitude = self.zero_less_than_positive_big(&lower_magnitude)?;
            let negated_order_evidence = self.arena.apply_arguments(
                neg_ord,
                &[zero, lower_magnitude_term, zero_less_than_magnitude],
            );
            let negated_magnitude = self.app(neg_fn, lower_magnitude_term);
            let negated_zero = self.app(neg_fn, zero);
            return self
                .ord_subst(
                    true,
                    false,
                    negated_zero,
                    zero,
                    negated_magnitude,
                    neg_zero,
                    negated_order_evidence,
                )
                .map(Some);
        }
        if !hi.is_negative() {
            let zero = self.binary_term(false, 0)?;
            let zero_value = BigInt::zero();
            let Some(lower_less_than_zero) = self.big_lt_numeral(lo, &zero_value)? else {
                return Ok(None);
            };
            let zero_less_than_upper = self.zero_less_than_positive_big(hi)?;
            let lower_term = self.math_literal(lo.clone())?;
            let upper_term = self.math_literal(hi.clone())?;
            return self
                .ord_trans(
                    true,
                    true,
                    lower_term,
                    zero,
                    upper_term,
                    lower_less_than_zero,
                    zero_less_than_upper,
                )
                .map(Some);
        }
        let hi_abs = hi.abs();
        let lo_abs = lo.abs();
        let hi_abs_t = self.math_literal(hi_abs.clone())?;
        let lo_abs_t = self.math_literal(lo_abs.clone())?;
        let absolute_order_evidence = self.positive_order_big(&hi_abs, &lo_abs)?;
        Ok(Some(self.arena.apply_arguments(
            neg_ord,
            &[hi_abs_t, lo_abs_t, absolute_order_evidence],
        )))
    }

    /// Prove `lo <= hi` for arbitrary-precision `BigInt` numerals without assumptions.
    pub(super) fn big_le_numeral(
        &mut self,
        lo: &BigInt,
        hi: &BigInt,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if lo > hi {
            return Ok(None);
        }
        let lt = self.math_literal(lo.clone())?;
        if lo == hi {
            return self.le_refl(lt).map(Some);
        }
        let ht = self.math_literal(hi.clone())?;
        let Some(strict) = self.big_lt_numeral(lo, hi)? else {
            return Ok(None);
        };
        self.le_of_lt(lt, ht, strict).map(Some)
    }

    /// Prove `Id Int (int_add (int_neg applied(k)) int_one) target` where `k >= 1`
    /// and `target` denotes `-(k - 1)`, with zero assumptions.
    pub(super) fn rem_neg_plus_one_eq(
        &mut self,
        big_int: &BigInt,
        neg_k_t: TermHandle,
        target: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        let int = self.constant(core.int);
        let one = self.constant(core.int_one);
        if !big_int.is_negative() && big_int.bit_length() == 1 {
            let add_neg_l = self.constant(order.int_add_neg_left);
            return Ok(self.app(add_neg_l, one));
        }
        let (m_app, k_app, eq_m1) = if let Some((false, k_u128)) = fixed_magnitude(big_int) {
            self.rem_succ_applied_u128_inner(k_u128 - 1)?
        } else {
            let predecessor = big_int.sub(&BigInt::from_u64(1));
            self.rem_succ_applied_big_inner(&predecessor)?
        };
        let m_plus_1 = self.binary_terms(BinaryOp::Add, m_app, one)?;
        let sym_m1 = self.symmetry(int, m_plus_1, k_app, eq_m1);
        let neg_fn = self.constant(core.int_neg);
        let neg_k_app = self.app(neg_fn, k_app);
        let neg_m_app = self.app(neg_fn, m_app);
        let neg_one = self.app(neg_fn, one);
        let neg_m1 = self.app(neg_fn, m_plus_1);
        let e1 = {
            let shifted_l = shift(&mut self.arena, neg_k_app, 0, 2);
            let v1 = self.var(1);
            let neg_v1 = self.app(neg_fn, v1);
            let body = self.id(int, shifted_l, neg_v1);
            let base = self.refl(int, neg_k_app);
            self.id_elim(int, k_app, m_plus_1, sym_m1, base, body)
        };
        let neg_add = self.constant(order.int_neg_add);
        let e2 = self.arena.apply_binary(neg_add, m_app, one);
        let neg_m_plus_neg1 = self.binary_terms(BinaryOp::Add, neg_m_app, neg_one)?;
        let neg_k_eq = self.transitivity(int, neg_k_app, neg_m1, neg_m_plus_neg1, e1, e2);
        let add_fn = self.constant(core.int_add);
        let s0 = self.binary_terms(BinaryOp::Add, neg_k_app, one)?;
        let s1 = self.binary_terms(BinaryOp::Add, neg_m_plus_neg1, one)?;
        let neg1_plus_1 = self.binary_terms(BinaryOp::Add, neg_one, one)?;
        let s2 = self.binary_terms(BinaryOp::Add, neg_m_app, neg1_plus_1)?;
        let zero = self.constant(core.int_zero);
        let s3 = self.binary_terms(BinaryOp::Add, neg_m_app, zero)?;
        let c01 = {
            let shifted_l = shift(&mut self.arena, s0, 0, 2);
            let v1 = self.var(1);
            let v1_plus_one = self.arena.apply_binary(add_fn, v1, one);
            let body = self.id(int, shifted_l, v1_plus_one);
            let base = self.refl(int, s0);
            self.id_elim(int, neg_k_app, neg_m_plus_neg1, neg_k_eq, base, body)
        };
        let assoc = self.constant(order.int_add_assoc);
        let c12 = self
            .arena
            .apply_arguments(assoc, &[neg_m_app, neg_one, one]);
        let add_neg_l = self.constant(order.int_add_neg_left);
        let neg1_eq_0 = self.app(add_neg_l, one);
        let c23 = {
            let shifted_l = shift(&mut self.arena, s2, 0, 2);
            let shifted_nm = shift(&mut self.arena, neg_m_app, 0, 2);
            let v1 = self.var(1);
            let nm_plus_v1 = self.arena.apply_binary(add_fn, shifted_nm, v1);
            let body = self.id(int, shifted_l, nm_plus_v1);
            let base = self.refl(int, s2);
            self.id_elim(int, neg1_plus_1, zero, neg1_eq_0, base, body)
        };
        let add_z_r = self.constant(order.int_add_zero_right);
        let c34 = self.app(add_z_r, neg_m_app);
        let t1 = self.transitivity(int, s0, s1, s2, c01, c12);
        let t2 = self.transitivity(int, s0, s2, s3, t1, c23);
        let result_proof = self.transitivity(int, s0, s3, neg_m_app, t2, c34);
        let _ = (neg_k_t, target);
        Ok(result_proof)
    }

    /// Derive `rem < divisor` for `BoundRoute::Remainder` (`CorrelatedUnsignedRemainder`
    /// and `CorrelatedSignedRemainder`) using checked `IntegerDivLaws::int_rem_lt_pos`.
    pub(in crate::bounded_denotation) fn correlated_remainder_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Proposition::LessThan(g_target, g_divisor) = goal else {
            return Ok(None);
        };
        if g_target != &witness.target || g_divisor != &witness.root {
            return Ok(None);
        }
        let Some((integer_type, dividend, divisor, def_info)) = (match (&witness.target, defs) {
            (
                ScalarTerm::ExactIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::WrappingIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::SaturatingIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                },
                [],
            ) if right.as_ref() == &witness.root => {
                Some((*scalar_type, left.as_ref(), right.as_ref(), None))
            }
            (_, [(def_prop, def_ev)]) => {
                let Proposition::Equal(result, expr) = def_prop else {
                    return Ok(None);
                };
                if result != &witness.target {
                    return Ok(None);
                }
                let (ScalarTerm::ExactIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::WrappingIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::SaturatingIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                }) = expr
                else {
                    return Ok(None);
                };
                if right.as_ref() != &witness.root {
                    return Ok(None);
                }
                Some((
                    *scalar_type,
                    left.as_ref(),
                    right.as_ref(),
                    Some((def_prop, *def_ev, expr)),
                ))
            }
            _ => None,
        }) else {
            return Ok(None);
        };
        let Some((divisor_prop, divisor_ev)) = (match (integer_type.sign(), root_bound) {
            (IntegerSign::Unsigned, prop) => Some((prop, root_ev)),
            (IntegerSign::Signed, Proposition::Conjunction(parts)) => {
                let [_, divisor_pos] = parts.as_slice() else {
                    return Ok(None);
                };
                Some((divisor_pos, self.snd(root_ev)))
            }
            _ => None,
        }) else {
            return Ok(None);
        };
        let (divisor_strict, lower, lv) = match divisor_prop {
            Proposition::LessThan(lower, divisor_term) if divisor_term == divisor => {
                let Some((ty, lv)) = lower.integer_big() else {
                    return Ok(None);
                };
                if ty != integer_type || lv.is_negative() {
                    return Ok(None);
                }
                (true, lower, lv)
            }
            Proposition::LessOrEqual(lower, divisor_term) if divisor_term == divisor => {
                let Some((ty, lv)) = lower.integer_big() else {
                    return Ok(None);
                };
                if ty != integer_type || lv.is_negative() || lv.is_zero() {
                    return Ok(None);
                }
                (false, lower, lv)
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
        let (core, _, _, _, div_laws) = self.integer_div_laws()?;
        let zero = self.constant(core.int_zero);
        let dividend_term = self.fixed_scalar_term(dividend)?;
        let divisor_term = self.fixed_scalar_term(divisor)?;
        let positive_divisor_evidence = if divisor_strict {
            if lv.is_zero() {
                divisor_ev
            } else {
                let lt = self.fixed_scalar_term(lower)?;
                let Some(z_le_l) = self.big_le_numeral(&BigInt::zero(), &lv)? else {
                    return Ok(None);
                };
                self.ord_trans(false, true, zero, lt, divisor_term, z_le_l, divisor_ev)?
            }
        } else {
            let lt = self.fixed_scalar_term(lower)?;
            let Some(z_lt_l) = self.big_lt_numeral(&BigInt::zero(), &lv)? else {
                return Ok(None);
            };
            self.ord_trans(true, false, zero, lt, divisor_term, z_lt_l, divisor_ev)?
        };
        let remainder_lt_divisor_function = self.constant(div_laws.int_rem_lt_pos);
        let remainder_bound_evidence = self.arena.apply_arguments(
            remainder_lt_divisor_function,
            &[dividend_term, divisor_term, positive_divisor_evidence],
        );
        if let Some((def_prop, def_ev, expr)) = def_info {
            let rem_t = self.fixed_scalar_term(expr)?;
            let target_t = self.fixed_scalar_term(&witness.target)?;
            let Some(rem_eq_target) = self.directed_prop_eq(def_prop, def_ev, rem_t, target_t)?
            else {
                return Ok(None);
            };
            Ok(Some(self.ord_subst(
                true,
                true,
                rem_t,
                target_t,
                divisor_term,
                rem_eq_target,
                remainder_bound_evidence,
            )?))
        } else {
            Ok(Some(remainder_bound_evidence))
        }
    }

    pub(super) fn four_corner_endpoint(
        &mut self,
        operand: &ScalarTerm,
        prop: &Proposition,
        ev: TermHandle,
        lower: bool,
        ity: &IntegerType,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle)>, BoundedDenotationError> {
        if let Some((ty, literal_value)) = operand.integer_big() {
            if ty != *ity || prop != &Proposition::Truth {
                return Ok(None);
            }
            let operand_term = self.fixed_scalar_term(operand)?;
            return Ok(Some((
                literal_value,
                operand_term,
                self.le_refl(operand_term)?,
            )));
        }
        match prop {
            Proposition::Truth if operand.scalar_type() == ScalarType::Integer(*ity) => {
                let (ep, ord) = self.carrier_bound(operand, lower, ity)?;
                let Some((_, literal_value)) = ep.integer_big() else {
                    return Ok(None);
                };
                let operand_term = self.fixed_scalar_term(&ep)?;
                Ok(Some((literal_value, operand_term, ord)))
            }
            Proposition::Equal(left_term, right_term) => {
                let literal = if left_term == operand {
                    right_term
                } else if right_term == operand {
                    left_term
                } else {
                    return Ok(None);
                };
                let Some((ty, literal_value)) = literal.integer_big() else {
                    return Ok(None);
                };
                if ty != *ity {
                    return Ok(None);
                }
                let (ot, lt) = (
                    self.fixed_scalar_term(operand)?,
                    self.fixed_scalar_term(literal)?,
                );
                let (wf, wt) = if lower { (lt, ot) } else { (ot, lt) };
                let Some(eq) = self.directed_prop_eq(prop, ev, wf, wt)? else {
                    return Ok(None);
                };
                Ok(Some((literal_value, lt, self.le_of_eq(wf, wt, eq)?)))
            }
            Proposition::LessOrEqual(left_term, right_term) if left_term != right_term => {
                let bd = if right_term == operand && lower {
                    left_term
                } else if left_term == operand && !lower {
                    right_term
                } else {
                    return Ok(None);
                };
                let Some((ty, literal_value)) = bd.integer_big() else {
                    return Ok(None);
                };
                if ty != *ity {
                    return Ok(None);
                }
                let operand_term = self.fixed_scalar_term(bd)?;
                Ok(Some((literal_value, operand_term, ev)))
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

    /// Derive `L <= a % b` or `a % b <= U` for `BoundRoute::DirectDivision`
    /// (`ExactIntegerRemainder`) from four corner bounds using checked `IntegerDivLaws`.
    pub(in crate::bounded_denotation) fn direct_remainder_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !defs.is_empty() {
            return Ok(None);
        }
        let (ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerRemainder {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerRemainder {
            scalar_type,
            left,
            right,
        }) = &witness.target
        else {
            return Ok(None);
        };
        let Proposition::Conjunction(parts) = root_bound else {
            return Ok(None);
        };
        let [p0, p1, p2, p3] = parts.as_slice() else {
            return Ok(None);
        };
        let (lower, g_lit) = match goal {
            Proposition::LessOrEqual(lit, target) if target == &witness.target => (true, lit),
            Proposition::LessOrEqual(target, lit) if target == &witness.target => (false, lit),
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
        let Some((g_ty, g_val)) = g_lit.integer_big() else {
            return Ok(None);
        };
        if g_ty != *scalar_type {
            return Ok(None);
        }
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
            self.four_corner_endpoint(left, lp_lo, le_lo, true, scalar_type)?,
            self.four_corner_endpoint(left, lp_hi, le_hi, false, scalar_type)?,
            self.four_corner_endpoint(right, rp_lo, re_lo, true, scalar_type)?,
            self.four_corner_endpoint(right, rp_hi, re_hi, false, scalar_type)?,
        )
        else {
            return Ok(None);
        };
        let zero_big = BigInt::zero();
        let right_pos = if right_lo > zero_big {
            true
        } else if right_hi.is_negative() {
            false
        } else {
            return Ok(None);
        };

        let (core, order, _, _, div_laws) = self.integer_div_laws()?;
        let int = self.constant(core.int);
        let zero = self.constant(core.int_zero);
        let one = self.constant(core.int_one);
        let neg_fn = self.constant(core.int_neg);
        let dividend_term = self.fixed_scalar_term(left)?;
        let divisor_term = self.fixed_scalar_term(right)?;
        let remainder_term = self.fixed_scalar_term(&witness.target)?;
        let g_t = self.fixed_scalar_term(g_lit)?;

        if lower {
            // Subcase L1: non-negative dividend => `0 <= a % b`.
            if !left_lo.is_negative() && g_val.is_zero() {
                let zero_le_a = if left_lo.is_zero() {
                    left_lo_ev
                } else {
                    let Some(z_le_lo) = self.big_le_numeral(&zero_big, &left_lo)? else {
                        return Ok(None);
                    };
                    self.ord_trans(
                        false,
                        false,
                        zero,
                        left_lo_t,
                        dividend_term,
                        z_le_lo,
                        left_lo_ev,
                    )?
                };
                let head = self.constant(div_laws.int_rem_nonneg);
                return Ok(Some(
                    self.arena
                        .apply_arguments(head, &[dividend_term, divisor_term, zero_le_a]),
                ));
            }
            // Subcase L2: negative dividend tighter than divisor bound => `left_lo <= a % b`.
            if left_lo.is_negative() && g_val == left_lo {
                let Some(lo_le_z) = self.big_le_numeral(&left_lo, &zero_big)? else {
                    return Ok(None);
                };
                let head = self.constant(div_laws.int_rem_ge_lower);
                return Ok(Some(self.arena.apply_arguments(
                    head,
                    &[dividend_term, divisor_term, left_lo_t, left_lo_ev, lo_le_z],
                )));
            }
            // Subcase L3: divisor-capped lower bound `-(max(|right_lo|, |right_hi|) - 1) <= a % b`.
            let (bound_lt_rem, bound_t, bound_mag_u128) = if right_pos {
                let Some(z_lt_rlo) = self.big_lt_numeral(&zero_big, &right_lo)? else {
                    return Ok(None);
                };
                let z_lt_b = self.ord_trans(
                    true,
                    false,
                    zero,
                    right_lo_t,
                    divisor_term,
                    z_lt_rlo,
                    right_lo_ev,
                )?;
                let gt_fn = self.constant(div_laws.int_rem_gt_neg_pos);
                let neg_b_lt_rem = self
                    .arena
                    .apply_arguments(gt_fn, &[dividend_term, divisor_term, z_lt_b]);
                let neg_rhi_le_neg_b =
                    self.int_neg_le_antitone(divisor_term, right_hi_t, right_hi_ev)?;
                let neg_b = self.app(neg_fn, divisor_term);
                let neg_rhi = self.app(neg_fn, right_hi_t);
                let lt_rem = self.ord_trans(
                    false,
                    true,
                    neg_rhi,
                    neg_b,
                    remainder_term,
                    neg_rhi_le_neg_b,
                    neg_b_lt_rem,
                )?;
                (lt_rem, neg_rhi, right_hi.clone())
            } else {
                let Some(rhi_lt_z) = self.big_lt_numeral(&right_hi, &zero_big)? else {
                    return Ok(None);
                };
                let b_lt_z = self.ord_trans(
                    false,
                    true,
                    divisor_term,
                    right_hi_t,
                    zero,
                    right_hi_ev,
                    rhi_lt_z,
                )?;
                let neg_ord = self.constant(order.int_negate_order);
                let neg_z_lt_neg_b = self
                    .arena
                    .apply_arguments(neg_ord, &[divisor_term, zero, b_lt_z]);
                let neg_z = self.app(neg_fn, zero);
                let neg_b = self.app(neg_fn, divisor_term);
                let neg_zero_eq = self.constant(order.int_negate_zero);
                let z_lt_neg_b =
                    self.ord_subst(true, true, neg_z, zero, neg_b, neg_zero_eq, neg_z_lt_neg_b)?;
                let gt_fn = self.constant(div_laws.int_rem_gt_neg_pos);
                let raw = self
                    .arena
                    .apply_arguments(gt_fn, &[dividend_term, neg_b, z_lt_neg_b]);
                let neg_neg_b = self.app(neg_fn, neg_b);
                let rem_neg_b = self.int_rem_terms(dividend_term, neg_b)?;
                let neg_neg_fn = self.constant(order.int_neg_neg);
                let nn_eq = self.app(neg_neg_fn, divisor_term);
                let s1 =
                    self.ord_subst(true, true, neg_neg_b, divisor_term, rem_neg_b, nn_eq, raw)?;
                let rem_neg_div_fn = self.constant(div_laws.int_rem_neg_divisor);
                let rem_eq = self
                    .arena
                    .apply_binary(rem_neg_div_fn, dividend_term, divisor_term);
                let b_lt_rem = self.ord_subst(
                    true,
                    false,
                    rem_neg_b,
                    remainder_term,
                    divisor_term,
                    rem_eq,
                    s1,
                )?;
                let lt_rem = self.ord_trans(
                    false,
                    true,
                    right_lo_t,
                    divisor_term,
                    remainder_term,
                    right_lo_ev,
                    b_lt_rem,
                )?;
                (lt_rem, right_lo_t, right_lo.abs())
            };
            let to_add1 = self.constant(order.int_lt_to_add_one_le);
            let add1_le_rem = self
                .arena
                .apply_arguments(to_add1, &[bound_t, remainder_term, bound_lt_rem]);
            let bound_plus_1 = self.binary_terms(BinaryOp::Add, bound_t, one)?;
            let eq_g = self.rem_neg_plus_one_eq(&bound_mag_u128, bound_t, g_t)?;
            Ok(Some(self.ord_subst(
                false,
                true,
                bound_plus_1,
                g_t,
                remainder_term,
                eq_g,
                add1_le_rem,
            )?))
        } else {
            // Subcase U1: non-positive dividend => `a % b <= 0`.
            if left_hi <= zero_big && g_val.is_zero() {
                let a_le_zero = if left_hi.is_zero() {
                    left_hi_ev
                } else {
                    let Some(hi_le_z) = self.big_le_numeral(&left_hi, &zero_big)? else {
                        return Ok(None);
                    };
                    self.ord_trans(
                        false,
                        false,
                        dividend_term,
                        left_hi_t,
                        zero,
                        left_hi_ev,
                        hi_le_z,
                    )?
                };
                let head = self.constant(div_laws.int_rem_nonpos);
                return Ok(Some(
                    self.arena
                        .apply_arguments(head, &[dividend_term, divisor_term, a_le_zero]),
                ));
            }
            // Subcase U2: positive dividend tighter than divisor bound => `a % b <= left_hi`.
            if left_hi > zero_big && g_val == left_hi {
                let Some(z_le_hi) = self.big_le_numeral(&zero_big, &left_hi)? else {
                    return Ok(None);
                };
                let head = self.constant(div_laws.int_rem_le_upper);
                return Ok(Some(self.arena.apply_arguments(
                    head,
                    &[dividend_term, divisor_term, left_hi_t, left_hi_ev, z_le_hi],
                )));
            }
            // Subcase U3: divisor-capped upper bound `a % b <= max(|right_lo|, |right_hi|) - 1`.
            if g_val.is_negative() {
                return Ok(None);
            }
            let (rem_lt_cap, cap_t) = if right_pos {
                let Some(z_lt_rlo) = self.big_lt_numeral(&zero_big, &right_lo)? else {
                    return Ok(None);
                };
                let z_lt_b = self.ord_trans(
                    true,
                    false,
                    zero,
                    right_lo_t,
                    divisor_term,
                    z_lt_rlo,
                    right_lo_ev,
                )?;
                let lt_fn = self.constant(div_laws.int_rem_lt_pos);
                let rem_lt_b = self
                    .arena
                    .apply_arguments(lt_fn, &[dividend_term, divisor_term, z_lt_b]);
                let rem_lt_rhi = self.ord_trans(
                    true,
                    false,
                    remainder_term,
                    divisor_term,
                    right_hi_t,
                    rem_lt_b,
                    right_hi_ev,
                )?;
                (rem_lt_rhi, right_hi_t)
            } else {
                let Some(rhi_lt_z) = self.big_lt_numeral(&right_hi, &zero_big)? else {
                    return Ok(None);
                };
                let b_lt_z = self.ord_trans(
                    false,
                    true,
                    divisor_term,
                    right_hi_t,
                    zero,
                    right_hi_ev,
                    rhi_lt_z,
                )?;
                let neg_ord = self.constant(order.int_negate_order);
                let neg_z_lt_neg_b = self
                    .arena
                    .apply_arguments(neg_ord, &[divisor_term, zero, b_lt_z]);
                let neg_z = self.app(neg_fn, zero);
                let neg_b = self.app(neg_fn, divisor_term);
                let neg_zero_eq = self.constant(order.int_negate_zero);
                let z_lt_neg_b =
                    self.ord_subst(true, true, neg_z, zero, neg_b, neg_zero_eq, neg_z_lt_neg_b)?;
                let lt_fn = self.constant(div_laws.int_rem_lt_pos);
                let raw = self
                    .arena
                    .apply_arguments(lt_fn, &[dividend_term, neg_b, z_lt_neg_b]);
                let rem_neg_b = self.int_rem_terms(dividend_term, neg_b)?;
                let rem_neg_div_fn = self.constant(div_laws.int_rem_neg_divisor);
                let rem_eq = self
                    .arena
                    .apply_binary(rem_neg_div_fn, dividend_term, divisor_term);
                let rem_lt_neg_b =
                    self.ord_subst(true, true, rem_neg_b, remainder_term, neg_b, rem_eq, raw)?;
                let neg_b_le_neg_rlo =
                    self.int_neg_le_antitone(right_lo_t, divisor_term, right_lo_ev)?;
                let neg_rlo = self.app(neg_fn, right_lo_t);
                let rem_lt_neg_rlo = self.ord_trans(
                    true,
                    false,
                    remainder_term,
                    neg_b,
                    neg_rlo,
                    rem_lt_neg_b,
                    neg_b_le_neg_rlo,
                )?;
                // `right_lo = int_neg |right_lo|`, so `int_neg right_lo = |right_lo|`.
                let abs_rlo = self.math_literal(right_lo.abs())?;
                let neg_neg_fn = self.constant(order.int_neg_neg);
                let nn_eq = self.app(neg_neg_fn, abs_rlo);
                let rem_lt_abs = self.ord_subst(
                    true,
                    false,
                    neg_rlo,
                    abs_rlo,
                    remainder_term,
                    nn_eq,
                    rem_lt_neg_rlo,
                )?;
                (rem_lt_abs, abs_rlo)
            };
            let (_, _, bw_laws) = self.integer_binary_add_laws()?;
            let to_add1 = self.constant(order.int_lt_to_add_one_le);
            let rem1_le_cap = self
                .arena
                .apply_arguments(to_add1, &[remainder_term, cap_t, rem_lt_cap]);
            let rem1 = self.binary_terms(BinaryOp::Add, remainder_term, one)?;
            let (g_app, cap_app, g1_eq_cap) = self.rem_succ_applied_big_inner(&g_val)?;
            let g_plus_1 = self.binary_terms(BinaryOp::Add, g_app, one)?;
            let cap_eq_g1 = self.symmetry(int, g_plus_1, cap_app, g1_eq_cap);
            let rem1_le_g1 =
                self.ord_subst(false, false, cap_t, g_plus_1, rem1, cap_eq_g1, rem1_le_cap)?;
            let cancel_r = self.constant(order.int_sub_cancel_add_right);
            let rem1_sub1_le_g = self
                .arena
                .apply_arguments(cancel_r, &[g_app, rem1, one, rem1_le_g1]);
            let rem1_sub1 = self.binary_terms(BinaryOp::Sub, rem1, one)?;
            let sub_cancel = self.constant(bw_laws.int_sub_add_cancel_right);
            let eq_rem = self.arena.apply_binary(sub_cancel, remainder_term, one);
            Ok(Some(self.ord_subst(
                false,
                true,
                rem1_sub1,
                remainder_term,
                g_t,
                eq_rem,
                rem1_sub1_le_g,
            )?))
        }
    }

    /// Build `int_double`/`int_odd` applications directly for any `u128`.
    fn rem_applied_u128(&mut self, mag: u128) -> Result<TermHandle, BoundedDenotationError> {
        let (core, _) = self.integer_bitwise_ops()?;
        let mut current = self.binary_term(false, 0)?;
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        let bits = u128::BITS - mag.leading_zeros();
        for bit in (0..bits).rev() {
            current = self.app(if (mag >> bit) & 1 != 0 { odd } else { dbl }, current);
        }
        Ok(current)
    }

    /// Build `int_double`/`int_odd` applications directly for any nonnegative `BigInt`.
    pub(super) fn rem_applied_big(
        &mut self,
        mag: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if let Some((false, literal_value)) = fixed_magnitude(mag) {
            return self.rem_applied_u128(literal_value);
        }
        let (core, _) = self.integer_bitwise_ops()?;
        let mut current = self.binary_term(false, 0)?;
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        for bit in magnitude_bits(mag) {
            current = self.app(if bit { odd } else { dbl }, current);
        }
        Ok(current)
    }

    /// Congruence for a binary integer operation on one operand:
    /// given `eq : Id Int from to`, prove `Id Int (op fixed from) (op fixed to)`
    /// (when `fixed_left`) or `Id Int (op from fixed) (op to fixed)` otherwise.
    pub(super) fn cong_int_binary(
        &mut self,
        operation: BinaryOp,
        fixed_left: bool,
        fixed: TermHandle,
        from: TermHandle,
        to: TermHandle,
        eq: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, _) = self.integer_bitwise_ops()?;
        let int = self.constant(core.int);
        let f_from = if fixed_left {
            self.binary_terms(operation, fixed, from)?
        } else {
            self.binary_terms(operation, from, fixed)?
        };
        let shifted_f_from = shift(&mut self.arena, f_from, 0, 2);
        let shifted_fixed = shift(&mut self.arena, fixed, 0, 2);
        let v1 = self.var(1);
        let f_v1 = if fixed_left {
            self.binary_terms(operation, shifted_fixed, v1)?
        } else {
            self.binary_terms(operation, v1, shifted_fixed)?
        };
        let body = self.id(int, shifted_f_from, f_v1);
        let base = self.refl(int, f_from);
        Ok(self.id_elim(int, from, to, eq, base, body))
    }

    /// Zero-`BigInt` `u128` fast path for `rem_succ_applied_big_inner`.
    fn rem_succ_applied_u128_inner(
        &mut self,
        n: u128,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        if n == 0 {
            let zero = self.binary_term(false, 0)?;
            let one_t = self.app(odd, zero);
            let eq_dx = self.constant(order.int_double_zero);
            let eq_ox = self.refl(int, one_t);
            let head = self.constant(bw_laws.int_succ_double);
            let proof = self
                .arena
                .apply_arguments(head, &[zero, zero, one_t, eq_dx, eq_ox]);
            return Ok((zero, one_t, proof));
        }
        let half = n >> 1;
        if n & 1 == 0 {
            let h_t = self.rem_applied_u128(half)?;
            let n_t = self.app(dbl, h_t);
            let next_t = self.app(odd, h_t);
            let eq_dx = self.refl(int, n_t);
            let eq_ox = self.refl(int, next_t);
            let head = self.constant(bw_laws.int_succ_double);
            let proof = self
                .arena
                .apply_arguments(head, &[h_t, n_t, next_t, eq_dx, eq_ox]);
            Ok((n_t, next_t, proof))
        } else {
            let (h_t, h1_t, eq_h1) = self.rem_succ_applied_u128_inner(half)?;
            let n_t = self.app(odd, h_t);
            let next_t = self.app(dbl, h1_t);
            let eq_ox = self.refl(int, n_t);
            let eq_ds = self.refl(int, next_t);
            let head = self.constant(bw_laws.int_succ_odd);
            let proof = self
                .arena
                .apply_arguments(head, &[h_t, h1_t, n_t, next_t, eq_ox, eq_h1, eq_ds]);
            Ok((n_t, next_t, proof))
        }
    }

    /// Prove `Id Int (int_add applied(n) int_one) applied(n + 1)` and return
    /// `(applied(n), applied(n + 1), proof)` in O(bit_length(n)) term steps.
    pub(super) fn rem_succ_applied_big_inner(
        &mut self,
        big_int: &BigInt,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        if let Some((false, literal_value)) = fixed_magnitude(big_int) {
            return self.rem_succ_applied_u128_inner(literal_value);
        }
        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        if big_int.is_zero() {
            let zero = self.binary_term(false, 0)?;
            let one_t = self.app(odd, zero);
            let eq_dx = self.constant(order.int_double_zero);
            let eq_ox = self.refl(int, one_t);
            let head = self.constant(bw_laws.int_succ_double);
            let proof = self
                .arena
                .apply_arguments(head, &[zero, zero, one_t, eq_dx, eq_ox]);
            return Ok((zero, one_t, proof));
        }
        let two = BigInt::from_u64(2);
        let (half, remainder) = big_int.div_rem(&two).expect("divide by 2");
        if remainder.is_zero() {
            let h_t = self.rem_applied_big(&half)?;
            let n_t = self.app(dbl, h_t);
            let next_t = self.app(odd, h_t);
            let eq_dx = self.refl(int, n_t);
            let eq_ox = self.refl(int, next_t);
            let head = self.constant(bw_laws.int_succ_double);
            let proof = self
                .arena
                .apply_arguments(head, &[h_t, n_t, next_t, eq_dx, eq_ox]);
            Ok((n_t, next_t, proof))
        } else {
            let (h_t, h1_t, eq_h1) = self.rem_succ_applied_big_inner(&half)?;
            let n_t = self.app(odd, h_t);
            let next_t = self.app(dbl, h1_t);
            let eq_ox = self.refl(int, n_t);
            let eq_ds = self.refl(int, next_t);
            let head = self.constant(bw_laws.int_succ_odd);
            let proof = self
                .arena
                .apply_arguments(head, &[h_t, h1_t, n_t, next_t, eq_ox, eq_h1, eq_ds]);
            Ok((n_t, next_t, proof))
        }
    }

    /// Prove `Id Int (int_add applied(n) int_one) applied(n + 1)` for any nonnegative `BigInt`.
    pub(super) fn rem_succ_applied_big(
        &mut self,
        big_int: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        Ok(self.rem_succ_applied_big_inner(big_int)?.2)
    }

    /// Zero-`BigInt` `u128` fast path for `rem_eval_add_applied_big_inner`.
    fn rem_eval_add_applied_u128_inner(
        &mut self,
        a: u128,
        b: u128,
    ) -> Result<(TermHandle, TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        if a == 0 {
            let a_t = self.binary_term(false, 0)?;
            let b_t = self.rem_applied_u128(b)?;
            let head = self.constant(order.int_add_zero_left);
            let proof = self.app(head, b_t);
            return Ok((a_t, b_t, b_t, proof));
        }
        if b == 0 {
            let a_t = self.rem_applied_u128(a)?;
            let b_t = self.binary_term(false, 0)?;
            let head = self.constant(order.int_add_zero_right);
            let proof = self.app(head, a_t);
            return Ok((a_t, b_t, a_t, proof));
        }
        let ah = a >> 1;
        let ra_zero = a & 1 == 0;
        let bh = b >> 1;
        let rb_zero = b & 1 == 0;
        let (ah_t, bh_t, sh_t, eq_sh) = self.rem_eval_add_applied_u128_inner(ah, bh)?;
        let a_t = self.app(if ra_zero { dbl } else { odd }, ah_t);
        let b_t = self.app(if rb_zero { dbl } else { odd }, bh_t);
        let eq_a = self.refl(int, a_t);
        let eq_b = self.refl(int, b_t);
        match (ra_zero, rb_zero) {
            (true, true) => {
                let s_t = self.app(dbl, sh_t);
                let eq_s = self.refl(int, s_t);
                let head = self.constant(bw_laws.int_add_dd);
                let proof = self.arena.apply_arguments(
                    head,
                    &[a_t, b_t, s_t, ah_t, bh_t, sh_t, eq_a, eq_b, eq_s, eq_sh],
                );
                Ok((a_t, b_t, s_t, proof))
            }
            (true, false) => {
                let s_t = self.app(odd, sh_t);
                let eq_s = self.refl(int, s_t);
                let head = self.constant(bw_laws.int_add_do);
                let proof = self.arena.apply_arguments(
                    head,
                    &[a_t, b_t, s_t, ah_t, bh_t, sh_t, eq_a, eq_b, eq_s, eq_sh],
                );
                Ok((a_t, b_t, s_t, proof))
            }
            (false, true) => {
                let s_t = self.app(odd, sh_t);
                let eq_s = self.refl(int, s_t);
                let head = self.constant(bw_laws.int_add_od);
                let proof = self.arena.apply_arguments(
                    head,
                    &[a_t, b_t, s_t, ah_t, bh_t, sh_t, eq_a, eq_b, eq_s, eq_sh],
                );
                Ok((a_t, b_t, s_t, proof))
            }
            (false, false) => {
                let sh = ah + bh;
                let (_, sh1_t, eq_sh1) = self.rem_succ_applied_u128_inner(sh)?;
                let s_t = self.app(dbl, sh1_t);
                let eq_s = self.refl(int, s_t);
                let head = self.constant(bw_laws.int_add_oo);
                let proof = self.arena.apply_arguments(
                    head,
                    &[
                        a_t, b_t, s_t, ah_t, bh_t, sh_t, sh1_t, eq_a, eq_b, eq_s, eq_sh, eq_sh1,
                    ],
                );
                Ok((a_t, b_t, s_t, proof))
            }
        }
    }

    /// Prove `Id Int (int_add applied(a) applied(b)) applied(a + b)` and return
    /// `(applied(a), applied(b), applied(a + b), proof)` in O(bit_length) term steps.
    pub(super) fn rem_eval_add_applied_big_inner(
        &mut self,
        a: &BigInt,
        b: &BigInt,
    ) -> Result<(TermHandle, TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        if let (Some((false, av)), Some((false, bv))) = (fixed_magnitude(a), fixed_magnitude(b)) {
            return self.rem_eval_add_applied_u128_inner(av, bv);
        }
        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        if a.is_zero() {
            let a_t = self.binary_term(false, 0)?;
            let b_t = self.rem_applied_big(b)?;
            let head = self.constant(order.int_add_zero_left);
            let proof = self.app(head, b_t);
            return Ok((a_t, b_t, b_t, proof));
        }
        if b.is_zero() {
            let a_t = self.rem_applied_big(a)?;
            let b_t = self.binary_term(false, 0)?;
            let head = self.constant(order.int_add_zero_right);
            let proof = self.app(head, a_t);
            return Ok((a_t, b_t, a_t, proof));
        }
        let two = BigInt::from_u64(2);
        let (ah, ra) = a.div_rem(&two).expect("divide by 2");
        let (bh, rb) = b.div_rem(&two).expect("divide by 2");
        let (ah_t, bh_t, sh_t, eq_sh) = self.rem_eval_add_applied_big_inner(&ah, &bh)?;
        let a_t = self.app(if ra.is_zero() { dbl } else { odd }, ah_t);
        let b_t = self.app(if rb.is_zero() { dbl } else { odd }, bh_t);
        let eq_a = self.refl(int, a_t);
        let eq_b = self.refl(int, b_t);
        match (ra.is_zero(), rb.is_zero()) {
            (true, true) => {
                let s_t = self.app(dbl, sh_t);
                let eq_s = self.refl(int, s_t);
                let head = self.constant(bw_laws.int_add_dd);
                let proof = self.arena.apply_arguments(
                    head,
                    &[a_t, b_t, s_t, ah_t, bh_t, sh_t, eq_a, eq_b, eq_s, eq_sh],
                );
                Ok((a_t, b_t, s_t, proof))
            }
            (true, false) => {
                let s_t = self.app(odd, sh_t);
                let eq_s = self.refl(int, s_t);
                let head = self.constant(bw_laws.int_add_do);
                let proof = self.arena.apply_arguments(
                    head,
                    &[a_t, b_t, s_t, ah_t, bh_t, sh_t, eq_a, eq_b, eq_s, eq_sh],
                );
                Ok((a_t, b_t, s_t, proof))
            }
            (false, true) => {
                let s_t = self.app(odd, sh_t);
                let eq_s = self.refl(int, s_t);
                let head = self.constant(bw_laws.int_add_od);
                let proof = self.arena.apply_arguments(
                    head,
                    &[a_t, b_t, s_t, ah_t, bh_t, sh_t, eq_a, eq_b, eq_s, eq_sh],
                );
                Ok((a_t, b_t, s_t, proof))
            }
            (false, false) => {
                let sh = ah.add(&bh);
                let (_, sh1_t, eq_sh1) = self.rem_succ_applied_big_inner(&sh)?;
                let s_t = self.app(dbl, sh1_t);
                let eq_s = self.refl(int, s_t);
                let head = self.constant(bw_laws.int_add_oo);
                let proof = self.arena.apply_arguments(
                    head,
                    &[
                        a_t, b_t, s_t, ah_t, bh_t, sh_t, sh1_t, eq_a, eq_b, eq_s, eq_sh, eq_sh1,
                    ],
                );
                Ok((a_t, b_t, s_t, proof))
            }
        }
    }

    /// Prove `Id Int (int_add applied(a) applied(b)) applied(a + b)` for nonnegative `BigInt`s.
    pub(super) fn rem_eval_add_applied_big(
        &mut self,
        a: &BigInt,
        b: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        Ok(self.rem_eval_add_applied_big_inner(a, b)?.3)
    }

    /// Zero-`BigInt` `u128` fast path for `rem_eval_mul_applied_big_inner` when
    /// `(a + 1) * b` and `(b + 1) * a` both fit in `u128`.
    fn rem_eval_mul_applied_u128_inner(
        &mut self,
        a: u128,
        b: u128,
        b_t: TermHandle,
        can_swap: bool,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        let (core, _, mul_laws) = self.ensure_integer_mul_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        if a == 0 {
            let zero = self.binary_term(false, 0)?;
            let head = self.constant(mul_laws.int_mul_zero_left);
            let proof = self.app(head, b_t);
            return Ok((zero, zero, proof));
        }
        if b == 0 {
            let a_t = self.rem_applied_u128(a)?;
            let zero = self.binary_term(false, 0)?;
            let head = self.constant(mul_laws.int_mul_zero_right);
            let proof = self.app(head, a_t);
            return Ok((a_t, zero, proof));
        }
        if a == 1 {
            let zero = self.binary_term(false, 0)?;
            let a_t = self.app(odd, zero);
            let head = self.constant(mul_laws.int_mul_one_left);
            let proof = self.app(head, b_t);
            return Ok((a_t, b_t, proof));
        }
        if b == 1 {
            let a_t = self.rem_applied_u128(a)?;
            let head = self.constant(mul_laws.int_mul_one_right);
            let proof = self.app(head, a_t);
            return Ok((a_t, a_t, proof));
        }
        if can_swap {
            let weight_a = u128_naf_weight(a);
            let weight_b = u128_naf_weight(b);
            let bits_a = u128::BITS - a.leading_zeros();
            let bits_b = u128::BITS - b.leading_zeros();
            if weight_a > weight_b || (weight_a == weight_b && bits_a > bits_b) {
                let a_t = self.rem_applied_u128(a)?;
                let (_, r_t, swapped) = self.rem_eval_mul_applied_u128_inner(b, a, a_t, false)?;
                let ab_t = self.binary_terms(BinaryOp::Mul, a_t, b_t)?;
                let ba_t = self.binary_terms(BinaryOp::Mul, b_t, a_t)?;
                let comm_fn = self.constant(mul_laws.int_mul_comm);
                let comm = self.arena.apply_binary(comm_fn, a_t, b_t);
                let proof = self.transitivity(int, ab_t, ba_t, r_t, comm, swapped);
                return Ok((a_t, r_t, proof));
            }
        }
        if a.trailing_ones() >= 3 {
            let (a_t, a1_t, eq_succ) = self.rem_succ_applied_u128_inner(a)?;
            let a1 = a + 1;
            let (_, r1_t, eq_a1b) = self.rem_eval_mul_applied_u128_inner(a1, b, b_t, false)?;
            let product = a * b;
            let (r_t, _, _, eq_rb) = self.rem_eval_add_applied_u128_inner(product, b)?;
            let one = self.constant(core.int_one);
            let ab_t = self.binary_terms(BinaryOp::Mul, a_t, b_t)?;
            let one_b_t = self.binary_terms(BinaryOp::Mul, one, b_t)?;
            let a_plus_1_t = self.binary_terms(BinaryOp::Add, a_t, one)?;
            let a_plus_1_b_t = self.binary_terms(BinaryOp::Mul, a_plus_1_t, b_t)?;
            let a1_b_t = self.binary_terms(BinaryOp::Mul, a1_t, b_t)?;
            let ab_plus_b = self.binary_terms(BinaryOp::Add, ab_t, b_t)?;
            let ab_plus_one_b = self.binary_terms(BinaryOp::Add, ab_t, one_b_t)?;
            let r_plus_b = self.binary_terms(BinaryOp::Add, r_t, b_t)?;

            let one_left = self.constant(mul_laws.int_mul_one_left);
            let eq_1b = self.app(one_left, b_t);
            let sym_1b = self.symmetry(int, one_b_t, b_t, eq_1b);
            let e1 = self.cong_int_binary(BinaryOp::Add, true, ab_t, b_t, one_b_t, sym_1b)?;
            let distrib_fn = self.constant(mul_laws.int_mul_distrib_add_right);
            let distrib = self.arena.apply_arguments(distrib_fn, &[a_t, one, b_t]);
            let e2 = self.symmetry(int, a_plus_1_b_t, ab_plus_one_b, distrib);
            let e3 = self.cong_int_binary(BinaryOp::Mul, false, b_t, a_plus_1_t, a1_t, eq_succ)?;
            let sym_rb = self.symmetry(int, r_plus_b, r1_t, eq_rb);
            let e4 = self.transitivity(int, a1_b_t, r1_t, r_plus_b, eq_a1b, sym_rb);
            let t12 = self.transitivity(int, ab_plus_b, ab_plus_one_b, a_plus_1_b_t, e1, e2);
            let t123 = self.transitivity(int, ab_plus_b, a_plus_1_b_t, a1_b_t, t12, e3);
            let e_add = self.transitivity(int, ab_plus_b, a1_b_t, r_plus_b, t123, e4);

            let (_, _, bw_laws) = self.integer_binary_add_laws()?;
            let sub_cancel = self.constant(bw_laws.int_sub_add_cancel_right);
            let sub_ab = self.binary_terms(BinaryOp::Sub, ab_plus_b, b_t)?;
            let sub_r = self.binary_terms(BinaryOp::Sub, r_plus_b, b_t)?;
            let cancel_l = self.arena.apply_binary(sub_cancel, ab_t, b_t);
            let reversed_left_cancellation = self.symmetry(int, sub_ab, ab_t, cancel_l);
            let sub_cong =
                self.cong_int_binary(BinaryOp::Sub, false, b_t, ab_plus_b, r_plus_b, e_add)?;
            let cancel_r = self.arena.apply_binary(sub_cancel, r_t, b_t);
            let p1 = self.transitivity(
                int,
                ab_t,
                sub_ab,
                sub_r,
                reversed_left_cancellation,
                sub_cong,
            );
            let proof = self.transitivity(int, ab_t, sub_r, r_t, p1, cancel_r);
            return Ok((a_t, r_t, proof));
        }
        let ah = a >> 1;
        let (ah_t, rh_t, eh) = self.rem_eval_mul_applied_u128_inner(ah, b, b_t, false)?;
        if a & 1 == 0 {
            let a_t = self.app(dbl, ah_t);
            let r_t = self.app(dbl, rh_t);
            let ea = self.refl(int, a_t);
            let er = self.refl(int, r_t);
            let head = self.constant(mul_laws.int_mul_step_double);
            let proof = self
                .arena
                .apply_arguments(head, &[a_t, b_t, r_t, ah_t, rh_t, ea, er, eh]);
            Ok((a_t, r_t, proof))
        } else {
            let a_t = self.app(odd, ah_t);
            let drh = (ah * b) << 1;
            let drh_t = self.app(dbl, rh_t);
            let ea = self.refl(int, a_t);
            let ed = self.refl(int, drh_t);
            let (_, _, r_t, er) = self.rem_eval_add_applied_u128_inner(drh, b)?;
            let head = self.constant(mul_laws.int_mul_step_odd);
            let proof = self
                .arena
                .apply_arguments(head, &[a_t, b_t, r_t, ah_t, rh_t, drh_t, ea, ed, eh, er]);
            Ok((a_t, r_t, proof))
        }
    }

    /// Prove `Id Int (int_mul applied(a) b_t) applied(a * b)` and return
    /// `(applied(a), applied(a * b), proof)` for nonnegative `BigInt`s, using
    /// unit laws and Non-Adjacent Form (`a + 1` on runs of >= 3 trailing `1` bits)
    /// to avoid O(bit_length) additions on bounds such as `2^63 - 1`.
    pub(super) fn rem_eval_mul_applied_big_inner(
        &mut self,
        a: &BigInt,
        b: &BigInt,
        b_t: TermHandle,
        can_swap: bool,
    ) -> Result<(TermHandle, TermHandle, TermHandle), BoundedDenotationError> {
        if let (Some((false, av)), Some((false, bv))) = (fixed_magnitude(a), fixed_magnitude(b))
            && av
                .checked_add(1)
                .and_then(|a1| a1.checked_mul(bv))
                .is_some()
            && (!can_swap
                || bv
                    .checked_add(1)
                    .and_then(|b1| b1.checked_mul(av))
                    .is_some())
        {
            return self.rem_eval_mul_applied_u128_inner(av, bv, b_t, can_swap);
        }
        let (core, _, mul_laws) = self.ensure_integer_mul_laws()?;
        let int = self.constant(core.int);
        let dbl = self.constant(core.int_double);
        let odd = self.constant(core.int_odd);
        if a.is_zero() {
            let zero = self.binary_term(false, 0)?;
            let head = self.constant(mul_laws.int_mul_zero_left);
            let proof = self.app(head, b_t);
            return Ok((zero, zero, proof));
        }
        if b.is_zero() {
            let a_t = self.rem_applied_big(a)?;
            let zero = self.binary_term(false, 0)?;
            let head = self.constant(mul_laws.int_mul_zero_right);
            let proof = self.app(head, a_t);
            return Ok((a_t, zero, proof));
        }
        if a.bit_length() == 1 {
            let zero = self.binary_term(false, 0)?;
            let a_t = self.app(odd, zero);
            let head = self.constant(mul_laws.int_mul_one_left);
            let proof = self.app(head, b_t);
            return Ok((a_t, b_t, proof));
        }
        if b.bit_length() == 1 {
            let a_t = self.rem_applied_big(a)?;
            let head = self.constant(mul_laws.int_mul_one_right);
            let proof = self.app(head, a_t);
            return Ok((a_t, a_t, proof));
        }
        if can_swap {
            let weight_a = big_naf_weight(a);
            let weight_b = big_naf_weight(b);
            if weight_a > weight_b || (weight_a == weight_b && a.bit_length() > b.bit_length()) {
                let a_t = self.rem_applied_big(a)?;
                let (_, r_t, swapped) = self.rem_eval_mul_applied_big_inner(b, a, a_t, false)?;
                let ab_t = self.binary_terms(BinaryOp::Mul, a_t, b_t)?;
                let ba_t = self.binary_terms(BinaryOp::Mul, b_t, a_t)?;
                let comm_fn = self.constant(mul_laws.int_mul_comm);
                let comm = self.arena.apply_binary(comm_fn, a_t, b_t);
                let proof = self.transitivity(int, ab_t, ba_t, r_t, comm, swapped);
                return Ok((a_t, r_t, proof));
            }
        }
        // Collapse runs of >= 3 trailing `1` bits via `(a + 1) * b = r + b`:
        // `a + 1` is divisible by `2^k` (`k >= 3`), so the recursive call
        // strips all `k` bits via `int_mul_step_double` without additions.
        if big_trailing_ones(a) >= 3 {
            let (a_t, a1_t, eq_succ) = self.rem_succ_applied_big_inner(a)?;
            let a1 = a.add(&BigInt::from_u64(1));
            let (_, r1_t, eq_a1b) = self.rem_eval_mul_applied_big_inner(&a1, b, b_t, false)?;
            let product = a.mul(b);
            let (r_t, _, _, eq_rb) = self.rem_eval_add_applied_big_inner(&product, b)?;
            let one = self.constant(core.int_one);
            let ab_t = self.binary_terms(BinaryOp::Mul, a_t, b_t)?;
            let one_b_t = self.binary_terms(BinaryOp::Mul, one, b_t)?;
            let a_plus_1_t = self.binary_terms(BinaryOp::Add, a_t, one)?;
            let a_plus_1_b_t = self.binary_terms(BinaryOp::Mul, a_plus_1_t, b_t)?;
            let a1_b_t = self.binary_terms(BinaryOp::Mul, a1_t, b_t)?;
            let ab_plus_b = self.binary_terms(BinaryOp::Add, ab_t, b_t)?;
            let ab_plus_one_b = self.binary_terms(BinaryOp::Add, ab_t, one_b_t)?;
            let r_plus_b = self.binary_terms(BinaryOp::Add, r_t, b_t)?;

            let one_left = self.constant(mul_laws.int_mul_one_left);
            let eq_1b = self.app(one_left, b_t);
            let sym_1b = self.symmetry(int, one_b_t, b_t, eq_1b);
            let e1 = self.cong_int_binary(BinaryOp::Add, true, ab_t, b_t, one_b_t, sym_1b)?;
            let distrib_fn = self.constant(mul_laws.int_mul_distrib_add_right);
            let distrib = self.arena.apply_arguments(distrib_fn, &[a_t, one, b_t]);
            let e2 = self.symmetry(int, a_plus_1_b_t, ab_plus_one_b, distrib);
            let e3 = self.cong_int_binary(BinaryOp::Mul, false, b_t, a_plus_1_t, a1_t, eq_succ)?;
            let sym_rb = self.symmetry(int, r_plus_b, r1_t, eq_rb);
            let e4 = self.transitivity(int, a1_b_t, r1_t, r_plus_b, eq_a1b, sym_rb);
            let t12 = self.transitivity(int, ab_plus_b, ab_plus_one_b, a_plus_1_b_t, e1, e2);
            let t123 = self.transitivity(int, ab_plus_b, a_plus_1_b_t, a1_b_t, t12, e3);
            let e_add = self.transitivity(int, ab_plus_b, a1_b_t, r_plus_b, t123, e4);

            let (_, _, bw_laws) = self.integer_binary_add_laws()?;
            let sub_cancel = self.constant(bw_laws.int_sub_add_cancel_right);
            let sub_ab = self.binary_terms(BinaryOp::Sub, ab_plus_b, b_t)?;
            let sub_r = self.binary_terms(BinaryOp::Sub, r_plus_b, b_t)?;
            let cancel_l = self.arena.apply_binary(sub_cancel, ab_t, b_t);
            let reversed_left_cancellation = self.symmetry(int, sub_ab, ab_t, cancel_l);
            let sub_cong =
                self.cong_int_binary(BinaryOp::Sub, false, b_t, ab_plus_b, r_plus_b, e_add)?;
            let cancel_r = self.arena.apply_binary(sub_cancel, r_t, b_t);
            let p1 = self.transitivity(
                int,
                ab_t,
                sub_ab,
                sub_r,
                reversed_left_cancellation,
                sub_cong,
            );
            let proof = self.transitivity(int, ab_t, sub_r, r_t, p1, cancel_r);
            return Ok((a_t, r_t, proof));
        }
        let two = BigInt::from_u64(2);
        let (ah, ra) = a.div_rem(&two).expect("divide by 2");
        let (ah_t, rh_t, eh) = self.rem_eval_mul_applied_big_inner(&ah, b, b_t, false)?;
        if ra.is_zero() {
            let a_t = self.app(dbl, ah_t);
            let r_t = self.app(dbl, rh_t);
            let ea = self.refl(int, a_t);
            let er = self.refl(int, r_t);
            let head = self.constant(mul_laws.int_mul_step_double);
            let proof = self
                .arena
                .apply_arguments(head, &[a_t, b_t, r_t, ah_t, rh_t, ea, er, eh]);
            Ok((a_t, r_t, proof))
        } else {
            let a_t = self.app(odd, ah_t);
            let drh = ah.mul(b).mul(&two);
            let drh_t = self.app(dbl, rh_t);
            let ea = self.refl(int, a_t);
            let ed = self.refl(int, drh_t);
            let (_, _, r_t, er) = self.rem_eval_add_applied_big_inner(&drh, b)?;
            let head = self.constant(mul_laws.int_mul_step_odd);
            let proof = self
                .arena
                .apply_arguments(head, &[a_t, b_t, r_t, ah_t, rh_t, drh_t, ea, ed, eh, er]);
            Ok((a_t, r_t, proof))
        }
    }

    /// Prove `Id Int (int_mul a_term b_term) r_term` for arbitrary signed `BigInt`s without assumptions.
    pub(in crate::bounded_denotation) fn rem_eval_mul_big(
        &mut self,
        a: &BigInt,
        b: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order, mul_laws) = self.ensure_integer_mul_laws()?;
        let int = self.constant(core.int);
        let neg_fn = self.constant(core.int_neg);
        if a.is_negative() && b.is_zero() {
            let a_app = self.rem_applied_big(&a.abs())?;
            let neg_a = self.app(neg_fn, a_app);
            let head = self.constant(mul_laws.int_mul_zero_right);
            return Ok(self.app(head, neg_a));
        }
        let b_abs = b.abs();
        let b_app = self.rem_applied_big(&b_abs)?;
        if b.is_negative() && a.is_zero() {
            let neg_b = self.app(neg_fn, b_app);
            let head = self.constant(mul_laws.int_mul_zero_left);
            return Ok(self.app(head, neg_b));
        }
        let a_abs = a.abs();
        let (a_app, r_app, pos_eq) =
            self.rem_eval_mul_applied_big_inner(&a_abs, &b_abs, b_app, true)?;
        if !a.is_negative() && !b.is_negative() {
            return Ok(pos_eq);
        }
        let ab_pos = self.binary_terms(BinaryOp::Mul, a_app, b_app)?;
        match (a.is_negative(), b.is_negative()) {
            (false, false) => unreachable!(),
            (true, false) => {
                let neg_a = self.app(neg_fn, a_app);
                let s0 = self.binary_terms(BinaryOp::Mul, neg_a, b_app)?;
                let s1 = self.app(neg_fn, ab_pos);
                let s2 = self.app(neg_fn, r_app);
                let mul_neg_l = self.constant(mul_laws.int_mul_neg_left);
                let e1 = self.arena.apply_binary(mul_neg_l, a_app, b_app);
                let e2 = {
                    let shifted = shift(&mut self.arena, s1, 0, 2);
                    let v1 = self.var(1);
                    let nv1 = self.app(neg_fn, v1);
                    let body = self.id(int, shifted, nv1);
                    let base = self.refl(int, s1);
                    self.id_elim(int, ab_pos, r_app, pos_eq, base, body)
                };
                Ok(self.transitivity(int, s0, s1, s2, e1, e2))
            }
            (false, true) => {
                let neg_b = self.app(neg_fn, b_app);
                let s0 = self.binary_terms(BinaryOp::Mul, a_app, neg_b)?;
                let s1 = self.app(neg_fn, ab_pos);
                let s2 = self.app(neg_fn, r_app);
                let mul_neg_r = self.constant(mul_laws.int_mul_neg_right);
                let e1 = self.arena.apply_binary(mul_neg_r, a_app, b_app);
                let e2 = {
                    let shifted = shift(&mut self.arena, s1, 0, 2);
                    let v1 = self.var(1);
                    let nv1 = self.app(neg_fn, v1);
                    let body = self.id(int, shifted, nv1);
                    let base = self.refl(int, s1);
                    self.id_elim(int, ab_pos, r_app, pos_eq, base, body)
                };
                Ok(self.transitivity(int, s0, s1, s2, e1, e2))
            }
            (true, true) => {
                let neg_a = self.app(neg_fn, a_app);
                let neg_b = self.app(neg_fn, b_app);
                let a_nb = self.binary_terms(BinaryOp::Mul, a_app, neg_b)?;
                let neg_ab = self.app(neg_fn, ab_pos);
                let s0 = self.binary_terms(BinaryOp::Mul, neg_a, neg_b)?;
                let s1 = self.app(neg_fn, a_nb);
                let s2 = self.app(neg_fn, neg_ab);
                let mul_neg_l = self.constant(mul_laws.int_mul_neg_left);
                let e1 = self.arena.apply_binary(mul_neg_l, a_app, neg_b);
                let mul_neg_r = self.constant(mul_laws.int_mul_neg_right);
                let inner = self.arena.apply_binary(mul_neg_r, a_app, b_app);
                let e2 = {
                    let shifted = shift(&mut self.arena, s1, 0, 2);
                    let v1 = self.var(1);
                    let nv1 = self.app(neg_fn, v1);
                    let body = self.id(int, shifted, nv1);
                    let base = self.refl(int, s1);
                    self.id_elim(int, a_nb, neg_ab, inner, base, body)
                };
                let neg_neg = self.constant(order.int_neg_neg);
                let e3 = self.app(neg_neg, ab_pos);
                let t12 = self.transitivity(int, s0, s1, s2, e1, e2);
                let t34 = self.transitivity(int, s2, ab_pos, r_app, e3, pos_eq);
                Ok(self.transitivity(int, s0, s2, r_app, t12, t34))
            }
        }
    }

    /// Prove `Id Int (int_sub applied_signed(c) int_one) applied_signed(c - 1)` for `c <= 0`.
    pub(super) fn rem_nonpos_sub_one_eq(
        &mut self,
        big_int: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        let int = self.constant(core.int);
        let one = self.constant(core.int_one);
        let neg_fn = self.constant(core.int_neg);
        let neg_one = self.app(neg_fn, one);
        if big_int.is_zero() {
            let head = self.constant(order.int_add_zero_left);
            return Ok(self.app(head, neg_one));
        }
        let (k_app, k1_app, succ_eq) = if let Some((_, k_u128)) = fixed_magnitude(big_int) {
            self.rem_succ_applied_u128_inner(k_u128)?
        } else {
            let magnitude = big_int.abs();
            self.rem_succ_applied_big_inner(&magnitude)?
        };
        let neg_k = self.app(neg_fn, k_app);
        let k_plus_1 = self.binary_terms(BinaryOp::Add, k_app, one)?;
        let s0 = self.binary_terms(BinaryOp::Add, neg_k, neg_one)?;
        let s1 = self.app(neg_fn, k_plus_1);
        let s2 = self.app(neg_fn, k1_app);
        let neg_add_fn = self.constant(order.int_neg_add);
        let neg_add_app = self.arena.apply_binary(neg_add_fn, k_app, one);
        let e1 = self.symmetry(int, s1, s0, neg_add_app);
        let e2 = {
            let shifted = shift(&mut self.arena, s1, 0, 2);
            let v1 = self.var(1);
            let nv1 = self.app(neg_fn, v1);
            let body = self.id(int, shifted, nv1);
            let base = self.refl(int, s1);
            self.id_elim(int, k_plus_1, k1_app, succ_eq, base, body)
        };
        Ok(self.transitivity(int, s0, s1, s2, e1, e2))
    }

    /// Derive `c * y <= c * x` from `x <= y` and `c <= -1`.
    pub(super) fn int_mul_le_anti_left(
        &mut self,
        c: TermHandle,
        x: TermHandle,
        y: TermHandle,
        x_le_y: TermHandle,
        c_le_neg1: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (_, _, mul_laws) = self.ensure_integer_mul_laws()?;
        let anti_fn = self.constant(mul_laws.int_mul_antitone_neg);
        let yc_le_xc = self
            .arena
            .apply_arguments(anti_fn, &[x, y, c, x_le_y, c_le_neg1]);
        let comm_fn = self.constant(mul_laws.int_mul_comm);
        let yc = self.binary_terms(BinaryOp::Mul, y, c)?;
        let cy = self.binary_terms(BinaryOp::Mul, c, y)?;
        let xc = self.binary_terms(BinaryOp::Mul, x, c)?;
        let cx = self.binary_terms(BinaryOp::Mul, c, x)?;
        let comm_yc = self.arena.apply_binary(comm_fn, y, c);
        let comm_xc = self.arena.apply_binary(comm_fn, x, c);
        let s1 = self.ord_subst(false, true, yc, cy, xc, comm_yc, yc_le_xc)?;
        self.ord_subst(false, false, xc, cx, cy, comm_xc, s1)
    }
}
