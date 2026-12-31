// Parses an `IntegerAffineWitness` definition chain into canonical `ParsedStep`
// operations paired with kernel equality proofs linking each normalized
// expression (including inverse exact and wrapping additions) to the next scalar.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum DivPolicy {
    Exact,
    SignedWrap,
    SignedSat,
}

pub(super) enum ChainOp {
    Add(BigInt),
    Sub(BigInt),
    Mul(BigInt),
    Div {
        divisor: BigInt,
        policy: DivPolicy,
    },
    Rem(BigInt),
    BitAnd(BigInt),
    BitOr(BigInt),
    SaturatingAdd(BigInt),
    SaturatingSubUnsigned(BigInt),
    SaturatingSubSigned(BigInt),
    WrappingAdd {
        raw_val: BigInt,
        is_sub: bool,
        operand: ScalarTerm,
    },
    WrappingAddBackward {
        val: BigInt,
        operand: ScalarTerm,
    },
    ShiftLeft(u32),
    ShiftRight(u32),
}

pub(super) struct ParsedStep {
    pub(super) op: ChainOp,
    pub(super) next: ScalarTerm,
    /// `Id Int canonical_expr_t next_t` (with literal substituted & operand normalized).
    pub(super) eq_expr_next: TermHandle,
}

impl Denotation {
    fn resolve_chain_literal(
        &mut self,
        sibling: &ScalarTerm,
        expected_ty: IntegerType,
        opt_lit: Option<&(Proposition, TermHandle)>,
    ) -> Result<Option<(BigInt, TermHandle, TermHandle, Option<TermHandle>)>, BoundedDenotationError>
    {
        if let Some((literal_type, literal_value)) = sibling.integer_big() {
            if literal_type != expected_ty || opt_lit.is_some() {
                return Ok(None);
            }
            let sibling_term = self.fixed_scalar_term(sibling)?;
            return Ok(Some((literal_value, sibling_term, sibling_term, None)));
        }
        let Some((literal_prop, literal_ev)) = opt_lit else {
            return Ok(None);
        };
        let Proposition::Equal(left, right) = literal_prop else {
            return Ok(None);
        };
        let literal_operand = if left == sibling {
            right
        } else if right == sibling {
            left
        } else {
            return Ok(None);
        };
        let Some((literal_type, literal_value)) = literal_operand.integer_big() else {
            return Ok(None);
        };
        if literal_type != expected_ty {
            return Ok(None);
        }
        let sibling_term = self.fixed_scalar_term(sibling)?;
        let literal_term = self.fixed_scalar_term(literal_operand)?;
        let Some(sibling_eq_lit) =
            self.directed_prop_eq(literal_prop, *literal_ev, sibling_term, literal_term)?
        else {
            return Ok(None);
        };
        Ok(Some((
            literal_value,
            literal_term,
            sibling_term,
            Some(sibling_eq_lit),
        )))
    }

    #[allow(clippy::too_many_arguments)]
    fn subst_chain_rhs(
        &mut self,
        int: TermHandle,
        op_fn: TermHandle,
        base_t: TermHandle,
        swapped: bool,
        lit_t: TermHandle,
        sibling_t: TermHandle,
        eq_var_lit: Option<TermHandle>,
        comm_law: Option<u32>,
    ) -> (TermHandle, TermHandle, TermHandle) {
        let canon = self.arena.apply_binary(op_fn, base_t, lit_t);
        let (with_lit_t, with_lit_eq) = if swapped {
            let swapped_lit = self.arena.apply_binary(op_fn, lit_t, base_t);
            let comm_eq = self.app_const2(comm_law.expect("commutative op"), base_t, lit_t);
            (swapped_lit, comm_eq)
        } else {
            (canon, self.refl(int, canon))
        };
        let expr_t = if swapped {
            self.arena.apply_binary(op_fn, sibling_t, base_t)
        } else {
            self.arena.apply_binary(op_fn, base_t, sibling_t)
        };
        let Some(eq_var_lit) = eq_var_lit else {
            return (canon, expr_t, with_lit_eq);
        };
        let sym_lit = self.symmetry(int, sibling_t, lit_t, eq_var_lit);
        let cong_eq =
            self.cong_binary_side(int, op_fn, !swapped, base_t, lit_t, sibling_t, sym_lit);
        let full_eq = self.transitivity(int, canon, with_lit_t, expr_t, with_lit_eq, cong_eq);
        (canon, expr_t, full_eq)
    }

    fn apply_wrap_range_congr(
        &mut self,
        int: TermHandle,
        integer_type: IntegerType,
        inner_canon: TermHandle,
        expr_inner: TermHandle,
        eq_inner: TermHandle,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let (Some(min_bound), Some(max_bound)) =
            (integer_type.minimum_big(), integer_type.maximum_big())
        else {
            return Ok(None);
        };
        let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
        let lo_t = self.math_literal(min_bound)?;
        let mod_t = self.math_literal(modulus)?;
        let (_, div_ops) = self.integer_div_ops()?;
        let wrap_lo_mod = self.app_const2(div_ops.int_wrap_range, lo_t, mod_t);
        let canon = self.app(wrap_lo_mod, inner_canon);
        let eq = self.cong_unary(int, wrap_lo_mod, inner_canon, expr_inner, eq_inner);
        Ok(Some((canon, eq)))
    }

    fn apply_clamp_range_congr(
        &mut self,
        int: TermHandle,
        integer_type: IntegerType,
        inner_canon: TermHandle,
        expr_inner: TermHandle,
        eq_inner: TermHandle,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let (Some(min_bound), Some(max_bound)) =
            (integer_type.minimum_big(), integer_type.maximum_big())
        else {
            return Ok(None);
        };
        let lo_t = self.math_literal(min_bound)?;
        let hi_t = self.math_literal(max_bound)?;
        let (_, _, clamp_laws) = self.integer_clamp_laws()?;
        let clamp_lo_hi = self.app_const2(clamp_laws.int_clamp_range, lo_t, hi_t);
        let canon = self.app(clamp_lo_hi, inner_canon);
        let eq = self.cong_unary(int, clamp_lo_hi, inner_canon, expr_inner, eq_inner);
        Ok(Some((canon, eq)))
    }

    fn match_commutative_sibling<'a>(
        left: &'a ScalarTerm,
        right: &'a ScalarTerm,
        current: &ScalarTerm,
    ) -> Option<(bool, &'a ScalarTerm)> {
        if left == current {
            Some((false, right))
        } else if right == current {
            Some((true, left))
        } else {
            None
        }
    }

    fn parse_chain_expr(
        &mut self,
        integer_type: IntegerType,
        expr: &ScalarTerm,
        current: &ScalarTerm,
        opt_lit: Option<&(Proposition, TermHandle)>,
    ) -> Result<Option<(ChainOp, TermHandle, TermHandle)>, BoundedDenotationError> {
        if matches!(
            expr,
            ScalarTerm::Value { .. } | ScalarTerm::Integer { .. } | ScalarTerm::Boolean(_)
        ) {
            return Ok(None);
        }
        let (core, order) = self.ensure_integer_order_laws()?;
        let int = self.constant(core.int);
        let cur_t = self.fixed_scalar_term(current)?;

        if let ScalarTerm::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } = expr
            && *scalar_type == integer_type
        {
            let Some((swapped, sibling)) = Self::match_commutative_sibling(left, right, current)
            else {
                return Ok(None);
            };
            let Some((val, lit_t, sib_t, eq_vl)) =
                self.resolve_chain_literal(sibling, integer_type, opt_lit)?
            else {
                return Ok(None);
            };
            let op_fn = self.constant(core.int_add);
            let (canon, _, eq) = self.subst_chain_rhs(
                int,
                op_fn,
                cur_t,
                swapped,
                lit_t,
                sib_t,
                eq_vl,
                Some(order.int_add_comm),
            );
            return Ok(Some((ChainOp::Add(val), canon, eq)));
        }
        if let ScalarTerm::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } = expr
            && *scalar_type == integer_type
            && left.as_ref() == current
        {
            let Some((val, lit_t, sib_t, eq_vl)) =
                self.resolve_chain_literal(right, integer_type, opt_lit)?
            else {
                return Ok(None);
            };
            let op_fn = self.constant(core.int_sub);
            let (canon, _, eq) =
                self.subst_chain_rhs(int, op_fn, cur_t, false, lit_t, sib_t, eq_vl, None);
            return Ok(Some((ChainOp::Sub(val), canon, eq)));
        }
        if let ScalarTerm::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        } = expr
            && *scalar_type == integer_type
        {
            let Some((swapped, sibling)) = Self::match_commutative_sibling(left, right, current)
            else {
                return Ok(None);
            };
            let Some((val, lit_t, sib_t, eq_vl)) =
                self.resolve_chain_literal(sibling, integer_type, opt_lit)?
            else {
                return Ok(None);
            };
            let (_, _, mul_laws) = self.ensure_integer_mul_laws()?;
            let op_fn = self.constant(core.int_mul);
            let (canon, _, eq) = self.subst_chain_rhs(
                int,
                op_fn,
                cur_t,
                swapped,
                lit_t,
                sib_t,
                eq_vl,
                Some(mul_laws.int_mul_comm),
            );
            return Ok(Some((ChainOp::Mul(val), canon, eq)));
        }
        if let ScalarTerm::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::WrappingIntegerDivide {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::SaturatingIntegerDivide {
            scalar_type,
            left,
            right,
        } = expr
            && *scalar_type == integer_type
            && left.as_ref() == current
        {
            let Some((divisor, lit_t, sib_t, eq_vl)) =
                self.resolve_chain_literal(right, integer_type, opt_lit)?
            else {
                return Ok(None);
            };
            if divisor.is_zero() {
                return Ok(None);
            }
            let policy = if matches!(expr, ScalarTerm::ExactIntegerDivide { .. })
                || integer_type.sign() == IntegerSign::Unsigned
            {
                DivPolicy::Exact
            } else if integer_type.bits().is_none() || divisor.to_i64() == Some(-1) {
                return Ok(None);
            } else if matches!(expr, ScalarTerm::WrappingIntegerDivide { .. }) {
                DivPolicy::SignedWrap
            } else {
                DivPolicy::SignedSat
            };
            let (_, div_ops) = self.integer_div_ops()?;
            let op_fn = self.constant(div_ops.int_quot);
            let (inner_canon, expr_inner, eq_inner) =
                self.subst_chain_rhs(int, op_fn, cur_t, false, lit_t, sib_t, eq_vl, None);
            let Some((canon, eq)) = (match policy {
                DivPolicy::Exact => Some((inner_canon, eq_inner)),
                DivPolicy::SignedWrap => self.apply_wrap_range_congr(
                    int,
                    integer_type,
                    inner_canon,
                    expr_inner,
                    eq_inner,
                )?,
                DivPolicy::SignedSat => self.apply_clamp_range_congr(
                    int,
                    integer_type,
                    inner_canon,
                    expr_inner,
                    eq_inner,
                )?,
            }) else {
                return Ok(None);
            };
            return Ok(Some((ChainOp::Div { divisor, policy }, canon, eq)));
        }
        if let ScalarTerm::ExactIntegerRemainder {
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
        } = expr
            && *scalar_type == integer_type
            && left.as_ref() == current
        {
            let Some((divisor, lit_t, sib_t, eq_vl)) =
                self.resolve_chain_literal(right, integer_type, opt_lit)?
            else {
                return Ok(None);
            };
            if divisor.is_zero() {
                return Ok(None);
            }
            let (_, div_ops) = self.integer_div_ops()?;
            let op_fn = self.constant(div_ops.int_rem);
            let (canon, _, eq) =
                self.subst_chain_rhs(int, op_fn, cur_t, false, lit_t, sib_t, eq_vl, None);
            return Ok(Some((ChainOp::Rem(divisor), canon, eq)));
        }
        if let ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        }
        | ScalarTerm::IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        } = expr
            && *scalar_type == integer_type
        {
            let is_and = matches!(expr, ScalarTerm::IntegerBitwiseAnd { .. });
            let Some((swapped, sibling)) = Self::match_commutative_sibling(left, right, current)
            else {
                return Ok(None);
            };
            let Some((mask, lit_t, sib_t, eq_vl)) =
                self.resolve_chain_literal(sibling, integer_type, opt_lit)?
            else {
                return Ok(None);
            };
            if mask.is_negative() {
                return Ok(None);
            }
            let (_, _, _, _, bw_ops, bw_laws) = self.integer_bitwise_laws()?;
            let (op_decl, comm_decl) = if is_and {
                (bw_ops.int_and, bw_laws.int_and_comm)
            } else {
                (bw_ops.int_or, bw_laws.int_or_comm)
            };
            let op_fn = self.constant(op_decl);
            let (canon, _, eq) = self.subst_chain_rhs(
                int,
                op_fn,
                cur_t,
                swapped,
                lit_t,
                sib_t,
                eq_vl,
                Some(comm_decl),
            );
            let op = if is_and {
                ChainOp::BitAnd(mask)
            } else {
                ChainOp::BitOr(mask)
            };
            return Ok(Some((op, canon, eq)));
        }
        if let ScalarTerm::SaturatingIntegerAdd {
            scalar_type,
            left,
            right,
        } = expr
            && *scalar_type == integer_type
            && integer_type.bits().is_some()
        {
            let Some((swapped, sibling)) = Self::match_commutative_sibling(left, right, current)
            else {
                return Ok(None);
            };
            let Some((val, lit_t, sib_t, eq_vl)) =
                self.resolve_chain_literal(sibling, integer_type, opt_lit)?
            else {
                return Ok(None);
            };
            let op_fn = self.constant(core.int_add);
            let (inner_canon, expr_inner, eq_inner) = self.subst_chain_rhs(
                int,
                op_fn,
                cur_t,
                swapped,
                lit_t,
                sib_t,
                eq_vl,
                Some(order.int_add_comm),
            );
            let Some((canon, eq)) =
                self.apply_clamp_range_congr(int, integer_type, inner_canon, expr_inner, eq_inner)?
            else {
                return Ok(None);
            };
            return Ok(Some((ChainOp::SaturatingAdd(val), canon, eq)));
        }
        if let ScalarTerm::SaturatingIntegerSubtract {
            scalar_type,
            left,
            right,
        } = expr
            && *scalar_type == integer_type
            && integer_type.bits().is_some()
            && left.as_ref() == current
        {
            let Some((val, lit_t, sib_t, eq_vl)) =
                self.resolve_chain_literal(right, integer_type, opt_lit)?
            else {
                return Ok(None);
            };
            let op_fn = self.constant(core.int_sub);
            let (inner_canon, expr_inner, eq_inner) =
                self.subst_chain_rhs(int, op_fn, cur_t, false, lit_t, sib_t, eq_vl, None);
            if integer_type.sign() == IntegerSign::Unsigned {
                let (_, _, clamp_laws) = self.integer_clamp_laws()?;
                let clamp_fn = self.constant(clamp_laws.int_clamp_nonneg);
                let canon = self.app(clamp_fn, inner_canon);
                let eq = self.cong_unary(int, clamp_fn, inner_canon, expr_inner, eq_inner);
                return Ok(Some((ChainOp::SaturatingSubUnsigned(val), canon, eq)));
            }
            let Some((canon, eq)) =
                self.apply_clamp_range_congr(int, integer_type, inner_canon, expr_inner, eq_inner)?
            else {
                return Ok(None);
            };
            return Ok(Some((ChainOp::SaturatingSubSigned(val), canon, eq)));
        }
        if let ScalarTerm::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        } = expr
            && *scalar_type == integer_type
            && integer_type.bits().is_some()
        {
            let Some((swapped, sibling)) = Self::match_commutative_sibling(left, right, current)
            else {
                return Ok(None);
            };
            let Some((raw_val, lit_t, sib_t, eq_vl)) =
                self.resolve_chain_literal(sibling, integer_type, opt_lit)?
            else {
                return Ok(None);
            };
            let op_fn = self.constant(core.int_add);
            let (inner_canon, expr_inner, eq_inner) = self.subst_chain_rhs(
                int,
                op_fn,
                cur_t,
                swapped,
                lit_t,
                sib_t,
                eq_vl,
                Some(order.int_add_comm),
            );
            let Some((canon, eq)) =
                self.apply_wrap_range_congr(int, integer_type, inner_canon, expr_inner, eq_inner)?
            else {
                return Ok(None);
            };
            return Ok(Some((
                ChainOp::WrappingAdd {
                    raw_val,
                    is_sub: false,
                    operand: current.clone(),
                },
                canon,
                eq,
            )));
        }
        if let ScalarTerm::WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        } = expr
            && *scalar_type == integer_type
            && integer_type.bits().is_some()
            && left.as_ref() == current
        {
            let Some((raw_val, lit_t, sib_t, eq_vl)) =
                self.resolve_chain_literal(right, integer_type, opt_lit)?
            else {
                return Ok(None);
            };
            let op_fn = self.constant(core.int_sub);
            let (inner_canon, expr_inner, eq_inner) =
                self.subst_chain_rhs(int, op_fn, cur_t, false, lit_t, sib_t, eq_vl, None);
            let Some((canon, eq)) =
                self.apply_wrap_range_congr(int, integer_type, inner_canon, expr_inner, eq_inner)?
            else {
                return Ok(None);
            };
            return Ok(Some((
                ChainOp::WrappingAdd {
                    raw_val,
                    is_sub: true,
                    operand: current.clone(),
                },
                canon,
                eq,
            )));
        }
        if let ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        }
        | ScalarTerm::ExactIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        } = expr
            && *value_type == integer_type
            && value.as_ref() == current
        {
            let is_left = matches!(expr, ScalarTerm::ExactIntegerShiftLeft { .. });
            let Some(bits) = integer_type.bits() else {
                return Ok(None);
            };
            let Some((count_val, lit_t, cnt_t, eq_vl)) =
                self.resolve_chain_literal(count, *count_type, opt_lit)?
            else {
                return Ok(None);
            };
            let Some(count_u32) = count_val
                .to_u64()
                .and_then(|value| u32::try_from(value).ok())
            else {
                return Ok(None);
            };
            if count_u32 >= u32::from(bits) {
                return Ok(None);
            }
            let (_, _, _, pow2) = self.ensure_integer_pow2_laws()?;
            let pow2_fn = self.constant(pow2.int_pow2);
            let pow_lit = self.pow2_term(lit_t)?;
            let op_fn = if is_left {
                self.constant(core.int_mul)
            } else {
                let (_, div_ops) = self.integer_div_ops()?;
                self.constant(div_ops.int_floor_div)
            };
            let canon = self.arena.apply_binary(op_fn, cur_t, pow_lit);
            let eq = if let Some(eq_vl) = eq_vl {
                let sym_lit = self.symmetry(int, cnt_t, lit_t, eq_vl);
                let shifted_c = shift(&mut self.arena, canon, 0, 2);
                let shifted_cur = shift(&mut self.arena, cur_t, 0, 2);
                let v1 = self.var(1);
                let pv1 = self.app(pow2_fn, v1);
                let rhs = self.arena.apply_binary(op_fn, shifted_cur, pv1);
                let body = self.id(int, shifted_c, rhs);
                let base = self.refl(int, canon);
                self.id_eliminate(int, lit_t, cnt_t, sym_lit, base, body)
            } else {
                self.refl(int, canon)
            };
            let chain_op = if is_left {
                ChainOp::ShiftLeft(count_u32)
            } else {
                ChainOp::ShiftRight(count_u32)
            };
            return Ok(Some((chain_op, canon, eq)));
        }
        Ok(None)
    }

    pub(super) fn parse_chain_steps(
        &mut self,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
    ) -> Result<Option<(IntegerType, Vec<ParsedStep>)>, BoundedDenotationError> {
        let Some(integer_type) = witness.root.scalar_type().as_integer() else {
            return Ok(None);
        };
        if !integer_type.is_computational()
            || witness.definition_axioms.len() != witness.literal_axioms.len()
        {
            return Ok(None);
        }
        let expected_defs =
            witness.definition_axioms.len() + witness.literal_axioms.iter().flatten().count();
        if defs.len() != expected_defs {
            return Ok(None);
        }

        // Parse each definition step in order (including inverse exact and wrapping add).
        let mut parsed = Vec::with_capacity(witness.definition_axioms.len() + 1);
        let mut current: &ScalarTerm = &witness.root;
        let (core, order) = self.ensure_integer_order_laws()?;
        let int = self.constant(core.int);
        let mut evidence_index = 0;

        for literal_axiom in &witness.literal_axioms {
            let opt_lit = if literal_axiom.is_some() {
                let evidence = &defs[evidence_index];
                evidence_index += 1;
                Some(evidence)
            } else {
                None
            };
            let (def_prop, def_ev) = &defs[evidence_index];
            evidence_index += 1;
            let Proposition::Equal(lhs, right_operand) = def_prop else {
                return Ok(None);
            };
            let mut found: Option<(&ScalarTerm, ParsedStep)> = None;
            for (candidate_next_value, candidate_expression) in
                [(lhs, right_operand), (right_operand, lhs)]
            {
                if matches!(candidate_next_value, ScalarTerm::Value { .. })
                    && candidate_next_value.scalar_type() == ScalarType::Integer(integer_type)
                    && let Some((chain_op, canon_t, eq_canon_expr)) =
                        self.parse_chain_expr(integer_type, candidate_expression, current, opt_lit)?
                {
                    let expr_t = self.fixed_scalar_term(candidate_expression)?;
                    let next_t = self.fixed_scalar_term(candidate_next_value)?;
                    let Some(eq_expr_next) =
                        self.directed_prop_eq(def_prop, *def_ev, expr_t, next_t)?
                    else {
                        return Ok(None);
                    };
                    let full_eq = self.transitivity(
                        int,
                        canon_t,
                        expr_t,
                        next_t,
                        eq_canon_expr,
                        eq_expr_next,
                    );
                    found = Some((
                        candidate_next_value,
                        ParsedStep {
                            op: chain_op,
                            next: candidate_next_value.clone(),
                            eq_expr_next: full_eq,
                        },
                    ));
                    break;
                }
                // Inverse exact or wrapping add: `current = next + c` / `wrap_add(next, c)`.
                let inv_operands = if candidate_next_value == current {
                    if let ScalarTerm::ExactIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } = candidate_expression
                        && *scalar_type == integer_type
                    {
                        Some((false, left.as_ref(), right.as_ref()))
                    } else if let ScalarTerm::WrappingIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } = candidate_expression
                        && *scalar_type == integer_type
                        && integer_type.bits().is_some()
                    {
                        Some((true, left.as_ref(), right.as_ref()))
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some((is_wrapping, left, right)) = inv_operands {
                    for (cand_op, sibling, swapped) in [(left, right, false), (right, left, true)] {
                        if !matches!(cand_op, ScalarTerm::Value { .. }) {
                            continue;
                        }
                        let Some((literal_value, lit_t, sib_t, eq_vl)) =
                            self.resolve_chain_literal(sibling, integer_type, opt_lit)?
                        else {
                            continue;
                        };
                        let add_fn = self.constant(core.int_add);
                        let cur_t = self.fixed_scalar_term(current)?;
                        let expr_t = self.fixed_scalar_term(candidate_expression)?;
                        let next_t = self.fixed_scalar_term(cand_op)?;
                        let (inner_canon, expr_inner, eq_inner) = self.subst_chain_rhs(
                            int,
                            add_fn,
                            next_t,
                            swapped,
                            lit_t,
                            sib_t,
                            eq_vl,
                            Some(order.int_add_comm),
                        );
                        if is_wrapping {
                            let Some(expr_eq_cur) =
                                self.directed_prop_eq(def_prop, *def_ev, expr_t, cur_t)?
                            else {
                                return Ok(None);
                            };
                            let Some((wrap_canon, eq_wrap_expression)) = self
                                .apply_wrap_range_congr(
                                    int,
                                    integer_type,
                                    inner_canon,
                                    expr_inner,
                                    eq_inner,
                                )?
                            else {
                                return Ok(None);
                            };
                            let full_eq = self.transitivity(
                                int,
                                wrap_canon,
                                expr_t,
                                cur_t,
                                eq_wrap_expression,
                                expr_eq_cur,
                            );
                            found = Some((
                                cand_op,
                                ParsedStep {
                                    op: ChainOp::WrappingAddBackward {
                                        val: literal_value,
                                        operand: cand_op.clone(),
                                    },
                                    next: cand_op.clone(),
                                    eq_expr_next: full_eq,
                                },
                            ));
                        } else {
                            let (_, _, bw_laws) = self.integer_binary_add_laws()?;
                            let Some(cur_eq_expr) =
                                self.directed_prop_eq(def_prop, *def_ev, cur_t, expr_t)?
                            else {
                                return Ok(None);
                            };
                            let expr_eq_canon =
                                self.symmetry(int, inner_canon, expr_inner, eq_inner);
                            let cur_eq_npl = self.transitivity(
                                int,
                                cur_t,
                                expr_t,
                                inner_canon,
                                cur_eq_expr,
                                expr_eq_canon,
                            );
                            let cur_sub_lit = self.binary_terms(BinaryOp::Sub, cur_t, lit_t)?;
                            let npl_sub_lit =
                                self.binary_terms(BinaryOp::Sub, inner_canon, lit_t)?;
                            let e1 = self.cong_binary_decl_side(
                                int,
                                core.int_sub,
                                false,
                                lit_t,
                                cur_t,
                                inner_canon,
                                cur_eq_npl,
                            );
                            let e2 =
                                self.app_const2(bw_laws.int_sub_add_cancel_right, next_t, lit_t);
                            let full_eq =
                                self.transitivity(int, cur_sub_lit, npl_sub_lit, next_t, e1, e2);
                            found = Some((
                                cand_op,
                                ParsedStep {
                                    op: ChainOp::Sub(literal_value),
                                    next: cand_op.clone(),
                                    eq_expr_next: full_eq,
                                },
                            ));
                        }
                        break;
                    }
                    if found.is_some() {
                        break;
                    }
                }
            }
            let Some((next_ref, step)) = found else {
                return Ok(None);
            };
            current = next_ref;
            parsed.push(step);
        }
        if current != &witness.target {
            let Some((chain_op, _, eq_canon_expr)) =
                self.parse_chain_expr(integer_type, &witness.target, current, None)?
            else {
                return Ok(None);
            };
            parsed.push(ParsedStep {
                op: chain_op,
                next: witness.target.clone(),
                eq_expr_next: eq_canon_expr,
            });
        }
        if parsed.is_empty() {
            return Ok(None);
        }
        Ok(Some((integer_type, parsed)))
    }
}
