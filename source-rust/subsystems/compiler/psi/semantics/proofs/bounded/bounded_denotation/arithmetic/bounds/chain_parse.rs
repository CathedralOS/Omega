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
    pub(super) fn parse_chain_steps(
        &mut self,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
    ) -> Result<Option<(IntegerType, Vec<ParsedStep>)>, BoundedDenotationError> {
        let Some(ity) = witness.root.scalar_type().as_integer() else {
            return Ok(None);
        };
        if !ity.is_computational()
            || witness.definition_axioms.len() != witness.literal_axioms.len()
        {
            return Ok(None);
        }

        let expected_defs =
            witness.definition_axioms.len() + witness.literal_axioms.iter().flatten().count();
        if defs.len() != expected_defs {
            return Ok(None);
        }

        // Helper closure-free parser for one `(expr, opt_lit)` against `current`.
        // Returns `Some((op, canon_t, eq_canon_to_expr))` where `canon_t` has `current` on the left and literal on the right.
        let parse_expr = |this: &mut Self,
                          expr: &ScalarTerm,
                          current: &ScalarTerm,
                          opt_lit: Option<&(Proposition, TermHandle)>|
         -> Result<
            Option<(ChainOp, TermHandle, TermHandle)>,
            BoundedDenotationError,
        > {
            if matches!(
                expr,
                ScalarTerm::Value { .. } | ScalarTerm::Integer { .. } | ScalarTerm::Boolean(_)
            ) {
                return Ok(None);
            }
            let resolve_literal = |this: &mut Self,
                                   sibling: &ScalarTerm,
                                   opt_lit: Option<&(Proposition, TermHandle)>|
             -> Result<
                Option<(BigInt, TermHandle, TermHandle, Option<TermHandle>)>,
                BoundedDenotationError,
            > {
                if let Some((literal_type, literal_value)) = sibling.integer_big() {
                    if literal_type != ity || opt_lit.is_some() {
                        return Ok(None);
                    }
                    let sibling_term = this.fixed_scalar_term(sibling)?;
                    return Ok(Some((literal_value, sibling_term, sibling_term, None)));
                }
                let Some((literal_proposition, literal_evidence)) = opt_lit else {
                    return Ok(None);
                };
                let Proposition::Equal(left, right) = literal_proposition else {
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
                if literal_type != ity {
                    return Ok(None);
                }
                let sibling_term = this.fixed_scalar_term(sibling)?;
                let literal_term = this.fixed_scalar_term(literal_operand)?;
                let Some(sibling_equals_literal) = this.directed_prop_eq(
                    literal_proposition,
                    *literal_evidence,
                    sibling_term,
                    literal_term,
                )?
                else {
                    return Ok(None);
                };
                Ok(Some((
                    literal_value,
                    literal_term,
                    sibling_term,
                    Some(sibling_equals_literal),
                )))
            };

            let (core, order) = this.ensure_integer_order_laws()?;
            let int = this.constant(core.int);
            let cur_t = this.fixed_scalar_term(current)?;

            // Build `(canon, Id Int (op_fn cur_t lit_t) expr_t)` given optional swap + optional landed literal eq.
            let subst_rhs = |this: &mut Self,
                             op_fn: TermHandle,
                             swapped: bool,
                             lit_t: TermHandle,
                             sibling_t: TermHandle,
                             eq_var_lit: Option<TermHandle>,
                             comm_law: Option<u32>|
             -> (TermHandle, TermHandle) {
                let canon = this.arena.apply_binary(op_fn, cur_t, lit_t);
                let with_lit = if swapped {
                    let swapped_lit = this.arena.apply_binary(op_fn, lit_t, cur_t);
                    let comm_fn = this.constant(comm_law.expect("commutative op"));
                    let comm_eq = this.arena.apply_binary(comm_fn, cur_t, lit_t);
                    (swapped_lit, comm_eq)
                } else {
                    (canon, this.refl(int, canon))
                };
                let Some(eq_var_lit) = eq_var_lit else {
                    return (canon, with_lit.1);
                };
                let sym_lit = this.symmetry(int, sibling_t, lit_t, eq_var_lit);
                let expr_t = if swapped {
                    this.arena.apply_binary(op_fn, sibling_t, cur_t)
                } else {
                    this.arena.apply_binary(op_fn, cur_t, sibling_t)
                };
                let e_lit = {
                    let shifted_l = shift(&mut this.arena, with_lit.0, 0, 2);
                    let shifted_c = shift(&mut this.arena, cur_t, 0, 2);
                    let v1 = this.var(1);
                    let right_operand = if swapped {
                        this.arena.apply_binary(op_fn, v1, shifted_c)
                    } else {
                        this.arena.apply_binary(op_fn, shifted_c, v1)
                    };
                    let body = this.id(int, shifted_l, right_operand);
                    let base = this.refl(int, with_lit.0);
                    this.id_elim(int, lit_t, sibling_t, sym_lit, base, body)
                };
                (
                    canon,
                    this.transitivity(int, canon, with_lit.0, expr_t, with_lit.1, e_lit),
                )
            };

            match expr {
                ScalarTerm::ExactIntegerAdd {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity => {
                    let (swapped, sibling) = if left.as_ref() == current {
                        (false, right)
                    } else if right.as_ref() == current {
                        (true, left)
                    } else {
                        return Ok(None);
                    };
                    let Some((literal_value, lit_t, sib_t, eq_vl)) =
                        resolve_literal(this, sibling, opt_lit)?
                    else {
                        return Ok(None);
                    };
                    let op_fn = this.constant(core.int_add);
                    let (canon, eq) = subst_rhs(
                        this,
                        op_fn,
                        swapped,
                        lit_t,
                        sib_t,
                        eq_vl,
                        Some(order.int_add_comm),
                    );
                    Ok(Some((ChainOp::Add(literal_value), canon, eq)))
                }
                ScalarTerm::ExactIntegerSubtract {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity && left.as_ref() == current => {
                    let Some((literal_value, lit_t, sib_t, eq_vl)) =
                        resolve_literal(this, right, opt_lit)?
                    else {
                        return Ok(None);
                    };
                    let op_fn = this.constant(core.int_sub);
                    let (canon, eq) = subst_rhs(this, op_fn, false, lit_t, sib_t, eq_vl, None);
                    Ok(Some((ChainOp::Sub(literal_value), canon, eq)))
                }
                ScalarTerm::ExactIntegerMultiply {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity => {
                    let (swapped, sibling) = if left.as_ref() == current {
                        (false, right)
                    } else if right.as_ref() == current {
                        (true, left)
                    } else {
                        return Ok(None);
                    };
                    let Some((literal_value, lit_t, sib_t, eq_vl)) =
                        resolve_literal(this, sibling, opt_lit)?
                    else {
                        return Ok(None);
                    };
                    let (_, _, mul_laws) = this.ensure_integer_mul_laws()?;
                    let op_fn = this.constant(core.int_mul);
                    let (canon, eq) = subst_rhs(
                        this,
                        op_fn,
                        swapped,
                        lit_t,
                        sib_t,
                        eq_vl,
                        Some(mul_laws.int_mul_comm),
                    );
                    Ok(Some((ChainOp::Mul(literal_value), canon, eq)))
                }
                ScalarTerm::ExactIntegerDivide {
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
                } if *scalar_type == ity && left.as_ref() == current => {
                    let Some((literal_value, lit_t, sib_t, eq_vl)) =
                        resolve_literal(this, right, opt_lit)?
                    else {
                        return Ok(None);
                    };
                    if literal_value.is_zero() {
                        return Ok(None);
                    }
                    let policy = if matches!(expr, ScalarTerm::ExactIntegerDivide { .. })
                        || ity.sign() == IntegerSign::Unsigned
                    {
                        DivPolicy::Exact
                    } else if ity.bits().is_none() || literal_value.to_i64() == Some(-1) {
                        return Ok(None);
                    } else if matches!(expr, ScalarTerm::WrappingIntegerDivide { .. }) {
                        DivPolicy::SignedWrap
                    } else {
                        DivPolicy::SignedSat
                    };
                    let (_, div_ops) = this.integer_div_ops()?;
                    let op_fn = this.constant(div_ops.int_quot);
                    let (inner_canon, eq_inner) =
                        subst_rhs(this, op_fn, false, lit_t, sib_t, eq_vl, None);
                    let (canon, eq) = match policy {
                        DivPolicy::Exact => (inner_canon, eq_inner),
                        DivPolicy::SignedWrap => {
                            let (Some(min_bound), Some(max_bound)) =
                                (ity.minimum_big(), ity.maximum_big())
                            else {
                                return Ok(None);
                            };
                            let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                            let lo_t = this.math_literal(min_bound)?;
                            let mod_t = this.math_literal(modulus)?;
                            let wrap_fn = this.constant(div_ops.int_wrap_range);
                            let canon = this
                                .arena
                                .apply_arguments(wrap_fn, &[lo_t, mod_t, inner_canon]);
                            let expression_inner = this.arena.apply_binary(op_fn, cur_t, sib_t);
                            let eq = {
                                let shifted_c = shift(&mut this.arena, canon, 0, 2);
                                let shifted_lo = shift(&mut this.arena, lo_t, 0, 2);
                                let shifted_mod = shift(&mut this.arena, mod_t, 0, 2);
                                let v1 = this.var(1);
                                let right_operand = this
                                    .arena
                                    .apply_arguments(wrap_fn, &[shifted_lo, shifted_mod, v1]);
                                let body = this.id(int, shifted_c, right_operand);
                                let base = this.refl(int, canon);
                                this.id_elim(
                                    int,
                                    inner_canon,
                                    expression_inner,
                                    eq_inner,
                                    base,
                                    body,
                                )
                            };
                            (canon, eq)
                        }
                        DivPolicy::SignedSat => {
                            let (Some(min_bound), Some(max_bound)) =
                                (ity.minimum_big(), ity.maximum_big())
                            else {
                                return Ok(None);
                            };
                            let lo_t = this.math_literal(min_bound)?;
                            let hi_t = this.math_literal(max_bound)?;
                            let (_, _, clamp_laws) = this.integer_clamp_laws()?;
                            let clamp_fn = this.constant(clamp_laws.int_clamp_range);
                            let canon = this
                                .arena
                                .apply_arguments(clamp_fn, &[lo_t, hi_t, inner_canon]);
                            let expression_inner = this.arena.apply_binary(op_fn, cur_t, sib_t);
                            let eq = {
                                let shifted_c = shift(&mut this.arena, canon, 0, 2);
                                let shifted_lo = shift(&mut this.arena, lo_t, 0, 2);
                                let shifted_hi = shift(&mut this.arena, hi_t, 0, 2);
                                let v1 = this.var(1);
                                let right_operand = this
                                    .arena
                                    .apply_arguments(clamp_fn, &[shifted_lo, shifted_hi, v1]);
                                let body = this.id(int, shifted_c, right_operand);
                                let base = this.refl(int, canon);
                                this.id_elim(
                                    int,
                                    inner_canon,
                                    expression_inner,
                                    eq_inner,
                                    base,
                                    body,
                                )
                            };
                            (canon, eq)
                        }
                    };
                    Ok(Some((
                        ChainOp::Div {
                            divisor: literal_value,
                            policy,
                        },
                        canon,
                        eq,
                    )))
                }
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
                } if *scalar_type == ity && left.as_ref() == current => {
                    let Some((literal_value, lit_t, sib_t, eq_vl)) =
                        resolve_literal(this, right, opt_lit)?
                    else {
                        return Ok(None);
                    };
                    if literal_value.is_zero() {
                        return Ok(None);
                    }
                    let (_, div_ops) = this.integer_div_ops()?;
                    let op_fn = this.constant(div_ops.int_rem);
                    let (canon, eq) = subst_rhs(this, op_fn, false, lit_t, sib_t, eq_vl, None);
                    Ok(Some((ChainOp::Rem(literal_value), canon, eq)))
                }
                ScalarTerm::IntegerBitwiseAnd {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity => {
                    let (swapped, sibling) = if left.as_ref() == current {
                        (false, right)
                    } else if right.as_ref() == current {
                        (true, left)
                    } else {
                        return Ok(None);
                    };
                    let Some((literal_value, lit_t, sib_t, eq_vl)) =
                        resolve_literal(this, sibling, opt_lit)?
                    else {
                        return Ok(None);
                    };
                    if literal_value.is_negative() {
                        return Ok(None);
                    }
                    let (_, _, _, _, bw_ops, bw_laws) = this.integer_bitwise_laws()?;
                    let op_fn = this.constant(bw_ops.int_and);
                    let (canon, eq) = subst_rhs(
                        this,
                        op_fn,
                        swapped,
                        lit_t,
                        sib_t,
                        eq_vl,
                        Some(bw_laws.int_and_comm),
                    );
                    Ok(Some((ChainOp::BitAnd(literal_value), canon, eq)))
                }
                ScalarTerm::IntegerBitwiseOr {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity => {
                    let (swapped, sibling) = if left.as_ref() == current {
                        (false, right)
                    } else if right.as_ref() == current {
                        (true, left)
                    } else {
                        return Ok(None);
                    };
                    let Some((literal_value, lit_t, sib_t, eq_vl)) =
                        resolve_literal(this, sibling, opt_lit)?
                    else {
                        return Ok(None);
                    };
                    if literal_value.is_negative() {
                        return Ok(None);
                    }
                    let (_, _, _, _, bw_ops, bw_laws) = this.integer_bitwise_laws()?;
                    let op_fn = this.constant(bw_ops.int_or);
                    let (canon, eq) = subst_rhs(
                        this,
                        op_fn,
                        swapped,
                        lit_t,
                        sib_t,
                        eq_vl,
                        Some(bw_laws.int_or_comm),
                    );
                    Ok(Some((ChainOp::BitOr(literal_value), canon, eq)))
                }
                ScalarTerm::SaturatingIntegerAdd {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity && ity.bits().is_some() => {
                    let (swapped, sibling) = if left.as_ref() == current {
                        (false, right)
                    } else if right.as_ref() == current {
                        (true, left)
                    } else {
                        return Ok(None);
                    };
                    let (Some(min_bound), Some(max_bound)) = (ity.minimum_big(), ity.maximum_big())
                    else {
                        return Ok(None);
                    };
                    let Some((literal_value, lit_t, sib_t, eq_vl)) =
                        resolve_literal(this, sibling, opt_lit)?
                    else {
                        return Ok(None);
                    };
                    let op_fn = this.constant(core.int_add);
                    let (inner_canon, eq_inner) = subst_rhs(
                        this,
                        op_fn,
                        swapped,
                        lit_t,
                        sib_t,
                        eq_vl,
                        Some(order.int_add_comm),
                    );
                    let lo_t = this.math_literal(min_bound)?;
                    let hi_t = this.math_literal(max_bound)?;
                    let (_, _, clamp_laws) = this.integer_clamp_laws()?;
                    let clamp_fn = this.constant(clamp_laws.int_clamp_range);
                    let canon = this
                        .arena
                        .apply_arguments(clamp_fn, &[lo_t, hi_t, inner_canon]);
                    let expression_inner = if swapped {
                        this.arena.apply_binary(op_fn, sib_t, cur_t)
                    } else {
                        this.arena.apply_binary(op_fn, cur_t, sib_t)
                    };
                    let eq = {
                        let shifted_c = shift(&mut this.arena, canon, 0, 2);
                        let shifted_lo = shift(&mut this.arena, lo_t, 0, 2);
                        let shifted_hi = shift(&mut this.arena, hi_t, 0, 2);
                        let v1 = this.var(1);
                        let right_operand = this
                            .arena
                            .apply_arguments(clamp_fn, &[shifted_lo, shifted_hi, v1]);
                        let body = this.id(int, shifted_c, right_operand);
                        let base = this.refl(int, canon);
                        this.id_elim(int, inner_canon, expression_inner, eq_inner, base, body)
                    };
                    Ok(Some((ChainOp::SaturatingAdd(literal_value), canon, eq)))
                }
                ScalarTerm::SaturatingIntegerSubtract {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity && ity.bits().is_some() && left.as_ref() == current => {
                    let Some((literal_value, lit_t, sib_t, eq_vl)) =
                        resolve_literal(this, right, opt_lit)?
                    else {
                        return Ok(None);
                    };
                    let op_fn = this.constant(core.int_sub);
                    let (inner_canon, eq_inner) =
                        subst_rhs(this, op_fn, false, lit_t, sib_t, eq_vl, None);
                    let expression_inner = this.arena.apply_binary(op_fn, cur_t, sib_t);
                    let (_, _, clamp_laws) = this.integer_clamp_laws()?;
                    if ity.sign() == IntegerSign::Unsigned {
                        let clamp_fn = this.constant(clamp_laws.int_clamp_nonneg);
                        let canon = this.app(clamp_fn, inner_canon);
                        let eq = {
                            let shifted_c = shift(&mut this.arena, canon, 0, 2);
                            let v1 = this.var(1);
                            let right_operand = this.app(clamp_fn, v1);
                            let body = this.id(int, shifted_c, right_operand);
                            let base = this.refl(int, canon);
                            this.id_elim(int, inner_canon, expression_inner, eq_inner, base, body)
                        };
                        Ok(Some((
                            ChainOp::SaturatingSubUnsigned(literal_value),
                            canon,
                            eq,
                        )))
                    } else {
                        let (Some(min_bound), Some(max_bound)) =
                            (ity.minimum_big(), ity.maximum_big())
                        else {
                            return Ok(None);
                        };
                        let lo_t = this.math_literal(min_bound)?;
                        let hi_t = this.math_literal(max_bound)?;
                        let clamp_fn = this.constant(clamp_laws.int_clamp_range);
                        let canon = this
                            .arena
                            .apply_arguments(clamp_fn, &[lo_t, hi_t, inner_canon]);
                        let eq = {
                            let shifted_c = shift(&mut this.arena, canon, 0, 2);
                            let shifted_lo = shift(&mut this.arena, lo_t, 0, 2);
                            let shifted_hi = shift(&mut this.arena, hi_t, 0, 2);
                            let v1 = this.var(1);
                            let right_operand = this
                                .arena
                                .apply_arguments(clamp_fn, &[shifted_lo, shifted_hi, v1]);
                            let body = this.id(int, shifted_c, right_operand);
                            let base = this.refl(int, canon);
                            this.id_elim(int, inner_canon, expression_inner, eq_inner, base, body)
                        };
                        Ok(Some((
                            ChainOp::SaturatingSubSigned(literal_value),
                            canon,
                            eq,
                        )))
                    }
                }
                ScalarTerm::WrappingIntegerAdd {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity && ity.bits().is_some() => {
                    let (swapped, sibling) = if left.as_ref() == current {
                        (false, right)
                    } else if right.as_ref() == current {
                        (true, left)
                    } else {
                        return Ok(None);
                    };
                    let (Some(min_bound), Some(max_bound)) = (ity.minimum_big(), ity.maximum_big())
                    else {
                        return Ok(None);
                    };
                    let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                    let Some((literal_value, lit_t, sib_t, eq_vl)) =
                        resolve_literal(this, sibling, opt_lit)?
                    else {
                        return Ok(None);
                    };
                    let op_fn = this.constant(core.int_add);
                    let (inner_canon, eq_inner) = subst_rhs(
                        this,
                        op_fn,
                        swapped,
                        lit_t,
                        sib_t,
                        eq_vl,
                        Some(order.int_add_comm),
                    );
                    let lo_t = this.math_literal(min_bound)?;
                    let mod_t = this.math_literal(modulus)?;
                    let (_, div_ops) = this.integer_div_ops()?;
                    let wrap_fn = this.constant(div_ops.int_wrap_range);
                    let canon = this
                        .arena
                        .apply_arguments(wrap_fn, &[lo_t, mod_t, inner_canon]);
                    let expression_inner = if swapped {
                        this.arena.apply_binary(op_fn, sib_t, cur_t)
                    } else {
                        this.arena.apply_binary(op_fn, cur_t, sib_t)
                    };
                    let eq = {
                        let shifted_c = shift(&mut this.arena, canon, 0, 2);
                        let shifted_lo = shift(&mut this.arena, lo_t, 0, 2);
                        let shifted_mod = shift(&mut this.arena, mod_t, 0, 2);
                        let v1 = this.var(1);
                        let right_operand = this
                            .arena
                            .apply_arguments(wrap_fn, &[shifted_lo, shifted_mod, v1]);
                        let body = this.id(int, shifted_c, right_operand);
                        let base = this.refl(int, canon);
                        this.id_elim(int, inner_canon, expression_inner, eq_inner, base, body)
                    };
                    Ok(Some((
                        ChainOp::WrappingAdd {
                            raw_val: literal_value,
                            is_sub: false,
                            operand: current.clone(),
                        },
                        canon,
                        eq,
                    )))
                }
                ScalarTerm::WrappingIntegerSubtract {
                    scalar_type,
                    left,
                    right,
                } if *scalar_type == ity && ity.bits().is_some() && left.as_ref() == current => {
                    let (Some(min_bound), Some(max_bound)) = (ity.minimum_big(), ity.maximum_big())
                    else {
                        return Ok(None);
                    };
                    let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                    let Some((literal_value, lit_t, sib_t, eq_vl)) =
                        resolve_literal(this, right, opt_lit)?
                    else {
                        return Ok(None);
                    };
                    let op_fn = this.constant(core.int_sub);
                    let (inner_canon, eq_inner) =
                        subst_rhs(this, op_fn, false, lit_t, sib_t, eq_vl, None);
                    let lo_t = this.math_literal(min_bound)?;
                    let mod_t = this.math_literal(modulus)?;
                    let (_, div_ops) = this.integer_div_ops()?;
                    let wrap_fn = this.constant(div_ops.int_wrap_range);
                    let canon = this
                        .arena
                        .apply_arguments(wrap_fn, &[lo_t, mod_t, inner_canon]);
                    let expression_inner = this.arena.apply_binary(op_fn, cur_t, sib_t);
                    let eq = {
                        let shifted_c = shift(&mut this.arena, canon, 0, 2);
                        let shifted_lo = shift(&mut this.arena, lo_t, 0, 2);
                        let shifted_mod = shift(&mut this.arena, mod_t, 0, 2);
                        let v1 = this.var(1);
                        let right_operand = this
                            .arena
                            .apply_arguments(wrap_fn, &[shifted_lo, shifted_mod, v1]);
                        let body = this.id(int, shifted_c, right_operand);
                        let base = this.refl(int, canon);
                        this.id_elim(int, inner_canon, expression_inner, eq_inner, base, body)
                    };
                    Ok(Some((
                        ChainOp::WrappingAdd {
                            raw_val: literal_value,
                            is_sub: true,
                            operand: current.clone(),
                        },
                        canon,
                        eq,
                    )))
                }
                ScalarTerm::ExactIntegerShiftLeft {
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
                } if *value_type == ity && value.as_ref() == current => {
                    let is_left = matches!(expr, ScalarTerm::ExactIntegerShiftLeft { .. });
                    let Some(bits) = ity.bits() else {
                        return Ok(None);
                    };
                    let (count_val, lit_t, eq_vl) = if let Some((ty, literal_value)) =
                        count.integer_big()
                    {
                        if ty != *count_type || opt_lit.is_some() {
                            return Ok(None);
                        }
                        (literal_value, this.fixed_scalar_term(count)?, None)
                    } else if let Some((lit_prop, lit_ev)) = opt_lit
                        && let Proposition::Equal(eq_left, eq_right) = lit_prop
                    {
                        let lit_term = if eq_left == count.as_ref() {
                            eq_right
                        } else if eq_right == count.as_ref() {
                            eq_left
                        } else {
                            return Ok(None);
                        };
                        let Some((ty, literal_value)) = lit_term.integer_big() else {
                            return Ok(None);
                        };
                        if ty != *count_type {
                            return Ok(None);
                        }
                        let vt = this.fixed_scalar_term(count)?;
                        let ltt = this.fixed_scalar_term(lit_term)?;
                        let Some(eq_vl) = this.directed_prop_eq(lit_prop, *lit_ev, vt, ltt)? else {
                            return Ok(None);
                        };
                        (literal_value, ltt, Some(eq_vl))
                    } else {
                        return Ok(None);
                    };
                    let Some(c_u64) = count_val.to_u64() else {
                        return Ok(None);
                    };
                    let Ok(c_u32) = u32::try_from(c_u64) else {
                        return Ok(None);
                    };
                    if c_u32 >= u32::from(bits) {
                        return Ok(None);
                    }
                    let (_, _, _, pow2) = this.ensure_integer_pow2_laws()?;
                    let pow2_fn = this.constant(pow2.int_pow2);
                    let pow_lit = this.pow2_term(lit_t)?;
                    let op_fn = if is_left {
                        this.constant(core.int_mul)
                    } else {
                        let (_, div_ops) = this.integer_div_ops()?;
                        this.constant(div_ops.int_floor_div)
                    };
                    let canon = this.arena.apply_binary(op_fn, cur_t, pow_lit);
                    let eq = if let Some(eq_vl) = eq_vl {
                        let cnt_t = this.fixed_scalar_term(count)?;
                        let sym_lit = this.symmetry(int, cnt_t, lit_t, eq_vl);
                        let shifted_c = shift(&mut this.arena, canon, 0, 2);
                        let shifted_cur = shift(&mut this.arena, cur_t, 0, 2);
                        let v1 = this.var(1);
                        let pv1 = this.app(pow2_fn, v1);
                        let right_operand = this.arena.apply_binary(op_fn, shifted_cur, pv1);
                        let body = this.id(int, shifted_c, right_operand);
                        let base = this.refl(int, canon);
                        this.id_elim(int, lit_t, cnt_t, sym_lit, base, body)
                    } else {
                        this.refl(int, canon)
                    };
                    let chain_op = if is_left {
                        ChainOp::ShiftLeft(c_u32)
                    } else {
                        ChainOp::ShiftRight(c_u32)
                    };
                    Ok(Some((chain_op, canon, eq)))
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
                | ScalarTerm::IeeeFloatBits { .. } => Ok(None),
            }
        };

        // Parse each definition step in order (including inverse exact add `cur = next + c`).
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
                    && candidate_next_value.scalar_type() == ScalarType::Integer(ity)
                    && let Some((chain_op, canon_t, eq_canon_expr)) =
                        parse_expr(self, candidate_expression, current, opt_lit)?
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
                // Inverse exact add: `current = next + c` (or `c + next`) => `next = current - c`.
                if candidate_next_value == current
                    && let ScalarTerm::ExactIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } = candidate_expression
                    && *scalar_type == ity
                {
                    for (cand_op, sibling, swapped) in [(left, right, false), (right, left, true)] {
                        if !matches!(cand_op.as_ref(), ScalarTerm::Value { .. }) {
                            continue;
                        }
                        let lit_info = if let Some((ty, literal_value)) = sibling.integer_big() {
                            if ty != ity || opt_lit.is_some() {
                                None
                            } else {
                                let st = self.fixed_scalar_term(sibling)?;
                                Some((literal_value, st, st, None))
                            }
                        } else if let Some((lp, lev)) = opt_lit
                            && let Proposition::Equal(eq_left, eq_right) = lp
                        {
                            let lt = if eq_left == sibling.as_ref() {
                                Some(eq_right)
                            } else if eq_right == sibling.as_ref() {
                                Some(eq_left)
                            } else {
                                None
                            };
                            if let Some(lt) = lt
                                && let Some((ty, literal_value)) = lt.integer_big()
                                && ty == ity
                            {
                                let vt = self.fixed_scalar_term(sibling)?;
                                let ltt = self.fixed_scalar_term(lt)?;
                                self.directed_prop_eq(lp, *lev, vt, ltt)?
                                    .map(|eq_proof| (literal_value, ltt, vt, Some(eq_proof)))
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        if let Some((literal_value, lit_t, sib_t, eq_vl)) = lit_info {
                            // Prove `Id Int (int_sub cur_t lit_t) next_t`:
                            // cur_t = expr_t = next_t + lit_t => cur_t - lit_t = (next_t + lit_t) - lit_t = next_t.
                            let (_, _, bw_laws) = self.integer_binary_add_laws()?;
                            let add_fn = self.constant(core.int_add);
                            let sub_fn = self.constant(core.int_sub);
                            let cur_t = self.fixed_scalar_term(current)?;
                            let expr_t = self.fixed_scalar_term(candidate_expression)?;
                            let next_t = self.fixed_scalar_term(cand_op)?;
                            let Some(cur_eq_expr) =
                                self.directed_prop_eq(def_prop, *def_ev, cur_t, expr_t)?
                            else {
                                return Ok(None);
                            };
                            let expression_literal_t = if swapped {
                                self.binary_terms(BinaryOp::Add, lit_t, next_t)?
                            } else {
                                self.binary_terms(BinaryOp::Add, next_t, lit_t)?
                            };
                            let cur_eq_el = if let Some(eq_vl) = eq_vl {
                                let e_sub = {
                                    let shifted_l = shift(&mut self.arena, expr_t, 0, 2);
                                    let shifted_n = shift(&mut self.arena, next_t, 0, 2);
                                    let v1 = self.var(1);
                                    let right_operand = if swapped {
                                        self.arena.apply_binary(add_fn, v1, shifted_n)
                                    } else {
                                        self.arena.apply_binary(add_fn, shifted_n, v1)
                                    };
                                    let body = self.id(int, shifted_l, right_operand);
                                    let base = self.refl(int, expr_t);
                                    self.id_elim(int, sib_t, lit_t, eq_vl, base, body)
                                };
                                self.transitivity(
                                    int,
                                    cur_t,
                                    expr_t,
                                    expression_literal_t,
                                    cur_eq_expr,
                                    e_sub,
                                )
                            } else {
                                cur_eq_expr
                            };
                            let next_plus_lit = self.binary_terms(BinaryOp::Add, next_t, lit_t)?;
                            let cur_eq_npl = if swapped {
                                let comm_fn = self.constant(order.int_add_comm);
                                let comm = self.arena.apply_binary(comm_fn, lit_t, next_t);
                                self.transitivity(
                                    int,
                                    cur_t,
                                    expression_literal_t,
                                    next_plus_lit,
                                    cur_eq_el,
                                    comm,
                                )
                            } else {
                                cur_eq_el
                            };
                            let cur_sub_lit = self.binary_terms(BinaryOp::Sub, cur_t, lit_t)?;
                            let npl_sub_lit =
                                self.binary_terms(BinaryOp::Sub, next_plus_lit, lit_t)?;
                            let e1 = {
                                let shifted_l = shift(&mut self.arena, cur_sub_lit, 0, 2);
                                let shifted_lit = shift(&mut self.arena, lit_t, 0, 2);
                                let v1 = self.var(1);
                                let v1_sub = self.arena.apply_binary(sub_fn, v1, shifted_lit);
                                let body = self.id(int, shifted_l, v1_sub);
                                let base = self.refl(int, cur_sub_lit);
                                self.id_elim(int, cur_t, next_plus_lit, cur_eq_npl, base, body)
                            };
                            let cancel_fn = self.constant(bw_laws.int_sub_add_cancel_right);
                            let e2 = self.arena.apply_binary(cancel_fn, next_t, lit_t);
                            let full_eq =
                                self.transitivity(int, cur_sub_lit, npl_sub_lit, next_t, e1, e2);
                            found = Some((
                                cand_op.as_ref(),
                                ParsedStep {
                                    op: ChainOp::Sub(literal_value),
                                    next: cand_op.as_ref().clone(),
                                    eq_expr_next: full_eq,
                                },
                            ));
                            break;
                        }
                    }
                    if found.is_some() {
                        break;
                    }
                }
                // Inverse wrapping add: `current = wrap_add(next, c)` (or `wrap_add(c, next)`).
                if candidate_next_value == current
                    && let ScalarTerm::WrappingIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } = candidate_expression
                    && *scalar_type == ity
                    && ity.bits().is_some()
                    && let (Some(min_bound), Some(max_bound)) =
                        (ity.minimum_big(), ity.maximum_big())
                {
                    let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                    for (cand_op, sibling, swapped) in [(left, right, false), (right, left, true)] {
                        if !matches!(cand_op.as_ref(), ScalarTerm::Value { .. }) {
                            continue;
                        }
                        let lit_info = if let Some((ty, literal_value)) = sibling.integer_big() {
                            if ty != ity || opt_lit.is_some() {
                                None
                            } else {
                                let st = self.fixed_scalar_term(sibling)?;
                                Some((literal_value, st, st, None))
                            }
                        } else if let Some((lp, lev)) = opt_lit
                            && let Proposition::Equal(eq_left, eq_right) = lp
                        {
                            let lt = if eq_left == sibling.as_ref() {
                                Some(eq_right)
                            } else if eq_right == sibling.as_ref() {
                                Some(eq_left)
                            } else {
                                None
                            };
                            if let Some(lt) = lt
                                && let Some((ty, literal_value)) = lt.integer_big()
                                && ty == ity
                            {
                                let vt = self.fixed_scalar_term(sibling)?;
                                let ltt = self.fixed_scalar_term(lt)?;
                                self.directed_prop_eq(lp, *lev, vt, ltt)?
                                    .map(|eq_proof| (literal_value, ltt, vt, Some(eq_proof)))
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        if let Some((literal_value, lit_t, sib_t, eq_vl)) = lit_info {
                            // Build `Id Int (int_wrap_range lo mod (next_t + lit_t)) cur_t`.
                            let add_fn = self.constant(core.int_add);
                            let cur_t = self.fixed_scalar_term(current)?;
                            let expr_t = self.fixed_scalar_term(candidate_expression)?;
                            let next_t = self.fixed_scalar_term(cand_op)?;
                            let Some(expr_eq_cur) =
                                self.directed_prop_eq(def_prop, *def_ev, expr_t, cur_t)?
                            else {
                                return Ok(None);
                            };
                            let inner_canon = self.binary_terms(BinaryOp::Add, next_t, lit_t)?;
                            let with_lit = if swapped {
                                let swapped_lit =
                                    self.binary_terms(BinaryOp::Add, lit_t, next_t)?;
                                let comm_fn = self.constant(order.int_add_comm);
                                let comm_eq = self.arena.apply_binary(comm_fn, next_t, lit_t);
                                (swapped_lit, comm_eq)
                            } else {
                                (inner_canon, self.refl(int, inner_canon))
                            };
                            let expression_inner = if swapped {
                                self.binary_terms(BinaryOp::Add, sib_t, next_t)?
                            } else {
                                self.binary_terms(BinaryOp::Add, next_t, sib_t)?
                            };
                            let eq_inner = if let Some(eq_vl) = eq_vl {
                                let sym_lit = self.symmetry(int, sib_t, lit_t, eq_vl);
                                let e_lit = {
                                    let shifted_l = shift(&mut self.arena, with_lit.0, 0, 2);
                                    let shifted_n = shift(&mut self.arena, next_t, 0, 2);
                                    let v1 = self.var(1);
                                    let right_operand = if swapped {
                                        self.arena.apply_binary(add_fn, v1, shifted_n)
                                    } else {
                                        self.arena.apply_binary(add_fn, shifted_n, v1)
                                    };
                                    let body = self.id(int, shifted_l, right_operand);
                                    let base = self.refl(int, with_lit.0);
                                    self.id_elim(int, lit_t, sib_t, sym_lit, base, body)
                                };
                                self.transitivity(
                                    int,
                                    inner_canon,
                                    with_lit.0,
                                    expression_inner,
                                    with_lit.1,
                                    e_lit,
                                )
                            } else {
                                with_lit.1
                            };
                            let lo_t = self.math_literal(min_bound)?;
                            let mod_t = self.math_literal(modulus)?;
                            let (_, div_ops) = self.integer_div_ops()?;
                            let wrap_fn = self.constant(div_ops.int_wrap_range);
                            let wrap_canon = self
                                .arena
                                .apply_arguments(wrap_fn, &[lo_t, mod_t, inner_canon]);
                            let eq_wrap_expression = {
                                let shifted_c = shift(&mut self.arena, wrap_canon, 0, 2);
                                let shifted_lo = shift(&mut self.arena, lo_t, 0, 2);
                                let shifted_mod = shift(&mut self.arena, mod_t, 0, 2);
                                let v1 = self.var(1);
                                let right_operand = self
                                    .arena
                                    .apply_arguments(wrap_fn, &[shifted_lo, shifted_mod, v1]);
                                let body = self.id(int, shifted_c, right_operand);
                                let base = self.refl(int, wrap_canon);
                                self.id_elim(
                                    int,
                                    inner_canon,
                                    expression_inner,
                                    eq_inner,
                                    base,
                                    body,
                                )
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
                                cand_op.as_ref(),
                                ParsedStep {
                                    op: ChainOp::WrappingAddBackward {
                                        val: literal_value,
                                        operand: cand_op.as_ref().clone(),
                                    },
                                    next: cand_op.as_ref().clone(),
                                    eq_expr_next: full_eq,
                                },
                            ));
                            break;
                        }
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
                parse_expr(self, &witness.target, current, None)?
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
        Ok(Some((ity, parsed)))
    }
}
