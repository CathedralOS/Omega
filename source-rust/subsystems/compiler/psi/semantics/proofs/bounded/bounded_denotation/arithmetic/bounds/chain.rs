// Derives multi-step `BoundRoute::Chain`, `Truth`-rooted, and relative-translation
// bounds across exact, saturating, wrapping, division, remainder, shift, and
// bitwise steps directly in the checked mathematical kernel.

use super::chain_parse::{ChainOp, DivPolicy};
use super::*;

impl Denotation {
    /// Derive a `BoundRoute::Chain` (or `Truth`-rooted or relative-translation) bound
    /// composed of exact, saturating, wrapping, and bitwise steps directly in the checked
    /// mathematical kernel without rule assumptions.
    pub(in crate::bounded_denotation) fn chain_bound_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let Some((ity, parsed)) = self.parse_chain_steps(witness, defs)? else {
            return Ok(None);
        };
        // Peek the primary root bound before unpacking conjunctions or loading laws.
        let main_root_bound = match root_bound {
            Proposition::Conjunction(parts) if !parts.is_empty() => &parts[0],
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
            | Proposition::ModelSpecificWritten { .. } => root_bound,
        };

        // Branch R: Relative translation (`root <= root` => `root < target` or `target < root`).
        if let Proposition::LessOrEqual(rl, rr) = main_root_bound
            && rl == &witness.root
            && rr == &witness.root
            && matches!(goal, Proposition::LessThan(..))
        {
            let goal_root_lt_target = match goal {
                Proposition::LessThan(gl, gr) if gl == &witness.root && gr == &witness.target => {
                    true
                }
                Proposition::LessThan(gl, gr) if gl == &witness.target && gr == &witness.root => {
                    false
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
            if parsed.iter().any(|step| {
                !matches!(
                    step.op,
                    ChainOp::Add(_)
                        | ChainOp::Sub(_)
                        | ChainOp::WrappingAdd { .. }
                        | ChainOp::WrappingAddBackward { .. }
                )
            }) {
                return Ok(None);
            }
            let (core, order, bw_laws) = self.integer_binary_add_laws()?;
            let int = self.constant(core.int);
            let add_fn = self.constant(core.int_add);
            let sub_fn = self.constant(core.int_sub);
            let extra_evidences: Vec<(&Proposition, TermHandle)> = match root_bound {
                Proposition::Conjunction(parts) if parts.len() >= 2 => {
                    let mut rest = self.snd(root_ev);
                    let mut extras = Vec::with_capacity(parts.len() - 1);
                    for (part_index, part) in parts.iter().enumerate().skip(1) {
                        if part_index + 1 < parts.len() {
                            extras.push((part, self.fst(rest)));
                            rest = self.snd(rest);
                        } else {
                            extras.push((part, rest));
                        }
                    }
                    extras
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
                | Proposition::ModelSpecificWritten { .. } => Vec::new(),
            };
            let root_t = self.fixed_scalar_term(&witness.root)?;
            let mut disp = BigInt::zero();
            let mut d_t = self.constant(core.int_zero);
            let mut cur_t = root_t;
            let add_z_r = self.constant(order.int_add_zero_right);
            let mut eq_disp = self.app(add_z_r, root_t);
            let assoc_fn = self.constant(order.int_add_assoc);
            let neg_fn = self.constant(core.int_neg);
            for step in &parsed {
                let next_t = self.fixed_scalar_term(&step.next)?;
                let (delta, is_sub, step_eq): (&BigInt, bool, TermHandle) = match &step.op {
                    ChainOp::Add(delta_value) => (delta_value, false, step.eq_expr_next),
                    ChainOp::Sub(delta_value) => (delta_value, true, step.eq_expr_next),
                    ChainOp::WrappingAdd {
                        raw_val,
                        is_sub,
                        operand,
                    } => {
                        let Some(wrap_eq) = self.prove_wrap_no_wrap_eq(
                            ity,
                            operand,
                            raw_val,
                            *is_sub,
                            &extra_evidences,
                            None,
                        )?
                        else {
                            return Ok(None);
                        };
                        let (Some(min_bound), Some(max_bound)) =
                            (ity.minimum_big(), ity.maximum_big())
                        else {
                            return Ok(None);
                        };
                        let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(min_bound)?;
                        let mod_t = self.math_literal(modulus)?;
                        let raw_t = self.math_literal(raw_val.clone())?;
                        let exact_t = self.binary_terms(
                            if *is_sub {
                                BinaryOp::Sub
                            } else {
                                BinaryOp::Add
                            },
                            cur_t,
                            raw_t,
                        )?;
                        let wrap_t = self.wrap_range_term(lo_t, mod_t, exact_t)?;
                        let reversed_wrap_equality = self.symmetry(int, wrap_t, exact_t, wrap_eq);
                        let exact_eq_next = self.transitivity(
                            int,
                            exact_t,
                            wrap_t,
                            next_t,
                            reversed_wrap_equality,
                            step.eq_expr_next,
                        );
                        (raw_val, *is_sub, exact_eq_next)
                    }
                    ChainOp::WrappingAddBackward {
                        val: value_term,
                        operand,
                    } => {
                        let Some(wrap_eq) = self.prove_wrap_no_wrap_eq(
                            ity,
                            operand,
                            value_term,
                            false,
                            &extra_evidences,
                            None,
                        )?
                        else {
                            return Ok(None);
                        };
                        let (Some(min_bound), Some(max_bound)) =
                            (ity.minimum_big(), ity.maximum_big())
                        else {
                            return Ok(None);
                        };
                        let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(min_bound)?;
                        let mod_t = self.math_literal(modulus)?;
                        let c_t = self.math_literal(value_term.clone())?;
                        let next_plus_c = self.binary_terms(BinaryOp::Add, next_t, c_t)?;
                        let wrap_t = self.wrap_range_term(lo_t, mod_t, next_plus_c)?;
                        let cur_eq_wrap = self.symmetry(int, wrap_t, cur_t, step.eq_expr_next);
                        let cur_eq_npc = self.transitivity(
                            int,
                            cur_t,
                            wrap_t,
                            next_plus_c,
                            cur_eq_wrap,
                            wrap_eq,
                        );
                        let cur_sub_c = self.binary_terms(BinaryOp::Sub, cur_t, c_t)?;
                        let npc_sub_c = self.binary_terms(BinaryOp::Sub, next_plus_c, c_t)?;
                        let e1 = {
                            let shifted_l = shift(&mut self.arena, cur_sub_c, 0, 2);
                            let shifted_c = shift(&mut self.arena, c_t, 0, 2);
                            let v1 = self.var(1);
                            let v1_sub = self.arena.apply_binary(sub_fn, v1, shifted_c);
                            let body = self.id(int, shifted_l, v1_sub);
                            let base = self.refl(int, cur_sub_c);
                            self.id_elim(int, cur_t, next_plus_c, cur_eq_npc, base, body)
                        };
                        let cancel_fn = self.constant(bw_laws.int_sub_add_cancel_right);
                        let e2 = self.arena.apply_binary(cancel_fn, next_t, c_t);
                        let eq_sub = self.transitivity(int, cur_sub_c, npc_sub_c, next_t, e1, e2);
                        (value_term, true, eq_sub)
                    }
                    ChainOp::Mul(_)
                    | ChainOp::Div { .. }
                    | ChainOp::Rem(_)
                    | ChainOp::BitAnd(_)
                    | ChainOp::BitOr(_)
                    | ChainOp::SaturatingAdd(_)
                    | ChainOp::SaturatingSubUnsigned(_)
                    | ChainOp::SaturatingSubSigned(_)
                    | ChainOp::ShiftLeft(_)
                    | ChainOp::ShiftRight(_) => return Ok(None),
                };
                let c_t = self.math_literal(delta.clone())?;
                let new_disp = if is_sub {
                    disp.sub(delta)
                } else {
                    disp.add(delta)
                };
                let new_d_t = self.math_literal(new_disp.clone())?;
                let r_plus_d = self.binary_terms(BinaryOp::Add, root_t, d_t)?;
                let right_add = if is_sub { self.app(neg_fn, c_t) } else { c_t };
                let s0 = self.binary_terms(BinaryOp::Add, root_t, new_d_t)?;
                let d_op_c = self.binary_terms(BinaryOp::Add, d_t, right_add)?;
                let s1 = self.binary_terms(BinaryOp::Add, root_t, d_op_c)?;
                let s2 = self.binary_terms(BinaryOp::Add, r_plus_d, right_add)?;
                let s3 = self.binary_terms(BinaryOp::Add, cur_t, right_add)?;
                let lit_eq = if is_sub {
                    self.rem_eval_sub_big(&disp, delta)?
                } else {
                    self.rem_eval_add_big(&disp, delta)?
                };
                let reversed_literal_equality = self.symmetry(int, d_op_c, new_d_t, lit_eq);
                let e01 = {
                    let shifted_l = shift(&mut self.arena, s0, 0, 2);
                    let shifted_r = shift(&mut self.arena, root_t, 0, 2);
                    let v1 = self.var(1);
                    let r_v1 = self.arena.apply_binary(add_fn, shifted_r, v1);
                    let body = self.id(int, shifted_l, r_v1);
                    let base = self.refl(int, s0);
                    self.id_elim(int, new_d_t, d_op_c, reversed_literal_equality, base, body)
                };
                let assoc_app = self
                    .arena
                    .apply_arguments(assoc_fn, &[root_t, d_t, right_add]);
                let e12 = self.symmetry(int, s2, s1, assoc_app);
                let e23 = {
                    let shifted_l = shift(&mut self.arena, s2, 0, 2);
                    let shifted_rc = shift(&mut self.arena, right_add, 0, 2);
                    let v1 = self.var(1);
                    let v1_rc = self.arena.apply_binary(add_fn, v1, shifted_rc);
                    let body = self.id(int, shifted_l, v1_rc);
                    let base = self.refl(int, s2);
                    self.id_elim(int, r_plus_d, cur_t, eq_disp, base, body)
                };
                let t1 = self.transitivity(int, s0, s1, s2, e01, e12);
                let t2 = self.transitivity(int, s0, s2, s3, t1, e23);
                eq_disp = self.transitivity(int, s0, s3, next_t, t2, step_eq);
                disp = new_disp;
                d_t = new_d_t;
                cur_t = next_t;
            }
            let zero_big = BigInt::zero();
            if goal_root_lt_target && disp > zero_big {
                let zero = self.constant(core.int_zero);
                let one = self.constant(core.int_one);
                let r_plus_disp = self.binary_terms(BinaryOp::Add, root_t, d_t)?;
                let mono = self.constant(order.int_add_monotone_both);
                let to_add1 = self.constant(order.int_lt_to_add_one_le);
                let to_lt = self.constant(order.int_add_one_le_to_lt);
                let Some(z_lt_d) = self.big_lt_numeral(&zero_big, &disp)? else {
                    return Ok(None);
                };
                let z1_le_d = self.arena.apply_arguments(to_add1, &[zero, d_t, z_lt_d]);
                let z1 = self.binary_terms(BinaryOp::Add, zero, one)?;
                let add_z_l = self.constant(order.int_add_zero_left);
                let z1_eq_1 = self.app(add_z_l, one);
                let one_le_d = self.ord_subst(false, true, z1, one, d_t, z1_eq_1, z1_le_d)?;
                let r_le_r = self.le_refl(root_t)?;
                let r1_le_rd = self
                    .arena
                    .apply_arguments(mono, &[root_t, root_t, one, d_t, r_le_r, one_le_d]);
                let r_lt_rd = self
                    .arena
                    .apply_arguments(to_lt, &[root_t, r_plus_disp, r1_le_rd]);
                return Ok(Some(self.ord_subst(
                    true,
                    false,
                    r_plus_disp,
                    cur_t,
                    root_t,
                    eq_disp,
                    r_lt_rd,
                )?));
            }
            if !goal_root_lt_target && disp.is_negative() {
                let zero = self.constant(core.int_zero);
                let one = self.constant(core.int_one);
                let r_plus_disp = self.binary_terms(BinaryOp::Add, root_t, d_t)?;
                let mono = self.constant(order.int_add_monotone_both);
                let to_add1 = self.constant(order.int_lt_to_add_one_le);
                let to_lt = self.constant(order.int_add_one_le_to_lt);
                let Some(d_lt_z) = self.big_lt_numeral(&disp, &zero_big)? else {
                    return Ok(None);
                };
                let d1_le_z = self.arena.apply_arguments(to_add1, &[d_t, zero, d_lt_z]);
                let d1 = self.binary_terms(BinaryOp::Add, d_t, one)?;
                let r_le_r = self.le_refl(root_t)?;
                let rd1_le_rz = self
                    .arena
                    .apply_arguments(mono, &[root_t, root_t, d1, zero, r_le_r, d1_le_z]);
                let r_d1 = self.binary_terms(BinaryOp::Add, root_t, d1)?;
                let rd_1 = self.binary_terms(BinaryOp::Add, r_plus_disp, one)?;
                let rz = self.binary_terms(BinaryOp::Add, root_t, zero)?;
                let assoc_app = self.arena.apply_arguments(assoc_fn, &[root_t, d_t, one]);
                let reversed_associativity = self.symmetry(int, rd_1, r_d1, assoc_app);
                let s1 = self.ord_subst(
                    false,
                    true,
                    r_d1,
                    rd_1,
                    rz,
                    reversed_associativity,
                    rd1_le_rz,
                )?;
                let rz_eq_r = self.app(add_z_r, root_t);
                let rd1_le_r = self.ord_subst(false, false, rz, root_t, rd_1, rz_eq_r, s1)?;
                let rd_lt_r = self
                    .arena
                    .apply_arguments(to_lt, &[r_plus_disp, root_t, rd1_le_r]);
                return Ok(Some(self.ord_subst(
                    true,
                    true,
                    r_plus_disp,
                    cur_t,
                    root_t,
                    eq_disp,
                    rd_lt_r,
                )?));
            }
            return Ok(None);
        }

        // Branch C: Endpoint chain (`LessOrEqual` or `LessThan` against a typed literal).
        let (goal_strict, goal_lower, goal_lit) = match goal {
            Proposition::LessOrEqual(left_term, right_term) if right_term == &witness.target => {
                (false, true, left_term)
            }
            Proposition::LessOrEqual(left_term, right_term) if left_term == &witness.target => {
                (false, false, right_term)
            }
            Proposition::LessThan(left_term, right_term) if right_term == &witness.target => {
                (true, true, left_term)
            }
            Proposition::LessThan(left_term, right_term) if left_term == &witness.target => {
                (true, false, right_term)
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
        let Some((g_ty, g_val)) = goal_lit.integer_big() else {
            return Ok(None);
        };
        if g_ty != ity {
            return Ok(None);
        }
        if parsed.last().map_or(&witness.root, |step| &step.next) != &witness.target {
            return Ok(None);
        }

        let is_truth_root = *main_root_bound == Proposition::Truth;
        let reversals = parsed
            .iter()
            .filter(|step| match &step.op {
                ChainOp::Mul(operand_value)
                | ChainOp::Div {
                    divisor: operand_value,
                    ..
                } => operand_value.is_negative(),
                ChainOp::Add(_)
                | ChainOp::Sub(_)
                | ChainOp::Rem(_)
                | ChainOp::BitAnd(_)
                | ChainOp::BitOr(_)
                | ChainOp::SaturatingAdd(_)
                | ChainOp::SaturatingSubUnsigned(_)
                | ChainOp::SaturatingSubSigned(_)
                | ChainOp::WrappingAdd { .. }
                | ChainOp::WrappingAddBackward { .. }
                | ChainOp::ShiftLeft(_)
                | ChainOp::ShiftRight(_) => false,
            })
            .count();
        // Each negative multiplier or divisor flips lower <-> upper bounds, so the
        // starting direction at `witness.root` must differ from `goal_lower` iff
        // the chain contains an odd number of sign-reversing steps.
        let flips_parity = reversals % 2 == 1;
        let parsed_root = if is_truth_root {
            None
        } else {
            let (rb_strict, rl, rr) = match main_root_bound {
                Proposition::LessOrEqual(left_term, right_term) => (false, left_term, right_term),
                Proposition::LessThan(left_term, right_term) => (true, left_term, right_term),
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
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
            let (bound_lit, lower) = if rr == &witness.root {
                (rl, true)
            } else if rl == &witness.root {
                (rr, false)
            } else {
                return Ok(None);
            };
            if (lower ^ flips_parity) != goal_lower {
                return Ok(None);
            }
            if rb_strict
                && parsed.iter().any(|step| {
                    !matches!(
                        step.op,
                        ChainOp::Add(_)
                            | ChainOp::Sub(_)
                            | ChainOp::WrappingAdd { .. }
                            | ChainOp::WrappingAddBackward { .. }
                    )
                })
            {
                return Ok(None);
            }
            let Some((b_ty, b_val)) = bound_lit.integer_big() else {
                return Ok(None);
            };
            if b_ty != ity {
                return Ok(None);
            }
            Some((b_val, lower, rb_strict))
        };

        let (core, order, bw_laws) = self.integer_binary_add_laws()?;
        let int = self.constant(core.int);
        let (main_root_ev, extra_evidences): (TermHandle, Vec<(&Proposition, TermHandle)>) =
            match root_bound {
                Proposition::Conjunction(parts) if parts.len() == 1 => (root_ev, Vec::new()),
                Proposition::Conjunction(parts) if parts.len() >= 2 => {
                    let main_ev = self.fst(root_ev);
                    let mut rest = self.snd(root_ev);
                    let mut extras = Vec::with_capacity(parts.len() - 1);
                    for (part_index, part) in parts.iter().enumerate().skip(1) {
                        if part_index + 1 < parts.len() {
                            extras.push((part, self.fst(rest)));
                            rest = self.snd(rest);
                        } else {
                            extras.push((part, rest));
                        }
                    }
                    (main_ev, extras)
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
                | Proposition::ModelSpecificWritten { .. } => (root_ev, Vec::new()),
            };

        let (mut cur_val, mut cur_lower, strict, mut cur_ev) =
            if let Some((b_val, lower, rb_strict)) = parsed_root {
                (b_val, lower, rb_strict, main_root_ev)
            } else {
                let start_lower = goal_lower ^ flips_parity;
                let (ep, ord) = self.carrier_bound(&witness.root, start_lower, &ity)?;
                let Some((_, endpoint_value)) = ep.integer_big() else {
                    return Ok(None);
                };
                (endpoint_value, start_lower, false, ord)
            };

        let zero_big = BigInt::zero();
        let one_big = BigInt::from_i64(1);
        let zero = self.constant(core.int_zero);
        let one = self.constant(core.int_one);
        let neg_fn = self.constant(core.int_neg);
        let mut cur_term = witness.root.clone();
        let mut cur_t = self.fixed_scalar_term(&cur_term)?;

        for step in parsed {
            if is_truth_root
                && matches!(step.op, ChainOp::Div { .. })
                && matches!(cur_term, ScalarTerm::Value { .. })
            {
                let (ep, ord) = self.carrier_bound(&cur_term, cur_lower, &ity)?;
                let Some((_, endpoint_value)) = ep.integer_big() else {
                    return Ok(None);
                };
                cur_val = endpoint_value;
                cur_ev = ord;
            }
            let next_t = self.fixed_scalar_term(&step.next)?;
            let cur_val_t = self.math_literal(cur_val.clone())?;
            match step.op {
                ChainOp::Add(constant_value) => {
                    let c_t = self.math_literal(constant_value.clone())?;
                    let next_val = cur_val.add(&constant_value);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Add, cur_t, c_t)?;
                    let val_op = self.binary_terms(BinaryOp::Add, cur_val_t, c_t)?;
                    let ord_raw = if strict {
                        if cur_lower {
                            self.int_add_lt_mono_right(cur_val_t, cur_t, c_t, cur_ev)?
                        } else {
                            self.int_add_lt_mono_right(cur_t, cur_val_t, c_t, cur_ev)?
                        }
                    } else {
                        let mono = self.constant(order.int_add_monotone_both);
                        let c_le_c = self.le_refl(c_t)?;
                        if cur_lower {
                            self.arena.apply_arguments(
                                mono,
                                &[cur_val_t, cur_t, c_t, c_t, cur_ev, c_le_c],
                            )
                        } else {
                            self.arena.apply_arguments(
                                mono,
                                &[cur_t, cur_val_t, c_t, c_t, cur_ev, c_le_c],
                            )
                        }
                    };
                    let val_eq = self.rem_eval_add_big(&cur_val, &constant_value)?;
                    let s1 = self.ord_subst(
                        strict, cur_lower, val_op, next_val_t, cur_op, val_eq, ord_raw,
                    )?;
                    cur_ev = self.ord_subst(
                        strict,
                        !cur_lower,
                        cur_op,
                        next_t,
                        next_val_t,
                        step.eq_expr_next,
                        s1,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::Sub(constant_value) => {
                    let c_t = self.math_literal(constant_value.clone())?;
                    let neg_c = self.app(neg_fn, c_t);
                    let next_val = cur_val.sub(&constant_value);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Sub, cur_t, c_t)?;
                    let val_op = self.binary_terms(BinaryOp::Sub, cur_val_t, c_t)?;
                    let ord_raw = if strict {
                        if cur_lower {
                            self.int_add_lt_mono_right(cur_val_t, cur_t, neg_c, cur_ev)?
                        } else {
                            self.int_add_lt_mono_right(cur_t, cur_val_t, neg_c, cur_ev)?
                        }
                    } else {
                        let mono = self.constant(order.int_sub_monotone_antitone);
                        let c_le_c = self.le_refl(c_t)?;
                        if cur_lower {
                            self.arena.apply_arguments(
                                mono,
                                &[cur_val_t, cur_t, c_t, c_t, cur_ev, c_le_c],
                            )
                        } else {
                            self.arena.apply_arguments(
                                mono,
                                &[cur_t, cur_val_t, c_t, c_t, cur_ev, c_le_c],
                            )
                        }
                    };
                    let val_eq = self.rem_eval_sub_big(&cur_val, &constant_value)?;
                    let s1 = self.ord_subst(
                        strict, cur_lower, val_op, next_val_t, cur_op, val_eq, ord_raw,
                    )?;
                    cur_ev = self.ord_subst(
                        strict,
                        !cur_lower,
                        cur_op,
                        next_t,
                        next_val_t,
                        step.eq_expr_next,
                        s1,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::Mul(constant_value) => {
                    let (_, _, mul_laws) = self.ensure_integer_mul_laws()?;
                    if strict {
                        return Ok(None);
                    }
                    let c_t = self.math_literal(constant_value.clone())?;
                    let next_val = cur_val.mul(&constant_value);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Mul, cur_t, c_t)?;
                    if constant_value.is_zero() {
                        let zero_r = self.constant(mul_laws.int_mul_zero_right);
                        let cur_eq_z = self.app(zero_r, cur_t);
                        let sym_z = self.symmetry(int, cur_op, zero, cur_eq_z);
                        let z_eq_next =
                            self.transitivity(int, zero, cur_op, next_t, sym_z, step.eq_expr_next);
                        let z_le_z = self.le_refl(zero)?;
                        cur_ev = self
                            .ord_subst(false, !cur_lower, zero, next_t, zero, z_eq_next, z_le_z)?;
                        cur_val = zero_big.clone();
                    } else if !constant_value.is_negative() {
                        let Some(z_le_c) = self.big_le_numeral(&zero_big, &constant_value)? else {
                            return Ok(None);
                        };
                        let mono_r = self.constant(mul_laws.int_mul_le_mono_right);
                        let val_op = self.binary_terms(BinaryOp::Mul, cur_val_t, c_t)?;
                        let ord_raw = if cur_lower {
                            self.arena
                                .apply_arguments(mono_r, &[cur_val_t, cur_t, c_t, z_le_c, cur_ev])
                        } else {
                            self.arena
                                .apply_arguments(mono_r, &[cur_t, cur_val_t, c_t, z_le_c, cur_ev])
                        };
                        let val_eq = self.rem_eval_mul_big(&cur_val, &constant_value)?;
                        let s1 = self.ord_subst(
                            false, cur_lower, val_op, next_val_t, cur_op, val_eq, ord_raw,
                        )?;
                        cur_ev = self.ord_subst(
                            false,
                            !cur_lower,
                            cur_op,
                            next_t,
                            next_val_t,
                            step.eq_expr_next,
                            s1,
                        )?;
                        cur_val = next_val;
                    } else {
                        let neg_one_big = BigInt::from_i64(-1);
                        let Some(c_le_n1) = self.big_le_numeral(&constant_value, &neg_one_big)?
                        else {
                            return Ok(None);
                        };
                        let anti = self.constant(mul_laws.int_mul_antitone_neg);
                        let val_op = self.binary_terms(BinaryOp::Mul, cur_val_t, c_t)?;
                        let ord_raw = if cur_lower {
                            self.arena
                                .apply_arguments(anti, &[cur_val_t, cur_t, c_t, cur_ev, c_le_n1])
                        } else {
                            self.arena
                                .apply_arguments(anti, &[cur_t, cur_val_t, c_t, cur_ev, c_le_n1])
                        };
                        let next_lower = !cur_lower;
                        let val_eq = self.rem_eval_mul_big(&cur_val, &constant_value)?;
                        let s1 = self.ord_subst(
                            false, next_lower, val_op, next_val_t, cur_op, val_eq, ord_raw,
                        )?;
                        cur_ev = self.ord_subst(
                            false,
                            !next_lower,
                            cur_op,
                            next_t,
                            next_val_t,
                            step.eq_expr_next,
                            s1,
                        )?;
                        cur_lower = next_lower;
                        cur_val = next_val;
                    }
                }
                ChainOp::Div {
                    divisor: constant_value,
                    policy,
                } => {
                    if strict {
                        return Ok(None);
                    }
                    let Some((q_val, next_lower, raw)) = self.quot_const_bound_evidence(
                        cur_t,
                        &cur_val,
                        cur_lower,
                        cur_ev,
                        &constant_value,
                    )?
                    else {
                        return Ok(None);
                    };
                    let c_t = self.math_literal(constant_value.clone())?;
                    let q_t = self.math_literal(q_val.clone())?;
                    let quot_t = self.int_quot_terms(cur_t, c_t)?;
                    match policy {
                        DivPolicy::Exact => {
                            cur_ev = self.ord_subst(
                                false,
                                !next_lower,
                                quot_t,
                                next_t,
                                q_t,
                                step.eq_expr_next,
                                raw,
                            )?;
                            cur_lower = next_lower;
                            cur_val = q_val;
                        }
                        DivPolicy::SignedSat => {
                            let (Some(min_bound), Some(max_bound)) =
                                (ity.minimum_big(), ity.maximum_big())
                            else {
                                return Ok(None);
                            };
                            let (_, _, clamp_laws) = self.integer_clamp_laws()?;
                            let lo_t = self.math_literal(min_bound.clone())?;
                            let hi_t = self.math_literal(max_bound.clone())?;
                            let mono_clamp = self.constant(clamp_laws.int_clamp_range_mono);
                            let clamped_ord = if next_lower {
                                self.arena
                                    .apply_arguments(mono_clamp, &[lo_t, hi_t, q_t, quot_t, raw])
                            } else {
                                self.arena
                                    .apply_arguments(mono_clamp, &[lo_t, hi_t, quot_t, q_t, raw])
                            };
                            let Some((clamped_val, clamped_t, clamped_eq)) =
                                self.clamp_range_numeral_eq(&min_bound, &max_bound, &q_val)?
                            else {
                                return Ok(None);
                            };
                            let clamp_fn = self.constant(clamp_laws.int_clamp_range);
                            let clamp_q_t =
                                self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, q_t]);
                            let clamp_cur_t =
                                self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, quot_t]);
                            let s2 = self.ord_subst(
                                false,
                                next_lower,
                                clamp_q_t,
                                clamped_t,
                                clamp_cur_t,
                                clamped_eq,
                                clamped_ord,
                            )?;
                            cur_ev = self.ord_subst(
                                false,
                                !next_lower,
                                clamp_cur_t,
                                next_t,
                                clamped_t,
                                step.eq_expr_next,
                                s2,
                            )?;
                            cur_lower = next_lower;
                            cur_val = clamped_val;
                        }
                        DivPolicy::SignedWrap => {
                            let (Some(min_bound), Some(max_bound)) =
                                (ity.minimum_big(), ity.maximum_big())
                            else {
                                return Ok(None);
                            };
                            let (_, _, wrap_laws) = self.integer_wrap_laws()?;
                            let lo_t = self.math_literal(min_bound.clone())?;
                            let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                            let mod_t = self.math_literal(modulus.clone())?;
                            let (_, lo_le_cur) = self.carrier_bound(&cur_term, true, &ity)?;
                            let (_, cur_le_hi) = self.carrier_bound(&cur_term, false, &ity)?;
                            let Some((b1_val, b1_lower, b1_ev)) = self.quot_const_bound_evidence(
                                cur_t,
                                &min_bound,
                                true,
                                lo_le_cur,
                                &constant_value,
                            )?
                            else {
                                return Ok(None);
                            };
                            let Some((b2_val, b2_lower, b2_ev)) = self.quot_const_bound_evidence(
                                cur_t,
                                &max_bound,
                                false,
                                cur_le_hi,
                                &constant_value,
                            )?
                            else {
                                return Ok(None);
                            };
                            let Some(((q_lo_val, q_lo_ev), (q_hi_val, q_hi_ev))) =
                                (match (b1_lower, b2_lower) {
                                    (true, false) => Some(((b1_val, b1_ev), (b2_val, b2_ev))),
                                    (false, true) => Some(((b2_val, b2_ev), (b1_val, b1_ev))),
                                    (true, true) | (false, false) => None,
                                })
                            else {
                                return Ok(None);
                            };
                            let q_lo_t = self.math_literal(q_lo_val.clone())?;
                            let q_hi_t = self.math_literal(q_hi_val.clone())?;
                            let Some(lo_le_qlo) = self.big_le_numeral(&min_bound, &q_lo_val)?
                            else {
                                return Ok(None);
                            };
                            let lo_le_q = self.ord_trans(
                                false, false, lo_t, q_lo_t, quot_t, lo_le_qlo, q_lo_ev,
                            )?;
                            let lom_val = min_bound.add(&modulus);
                            let lom_lit_t = self.math_literal(lom_val.clone())?;
                            let lom_expr_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
                            let lom_eq = self.rem_eval_add_big(&min_bound, &modulus)?;
                            let reversed_lower_bound_plus_modulus =
                                self.symmetry(int, lom_expr_t, lom_lit_t, lom_eq);
                            let Some(qhi_lt_lom_lit) = self.big_lt_numeral(&q_hi_val, &lom_val)?
                            else {
                                return Ok(None);
                            };
                            let qhi_lt_lom = self.ord_subst(
                                true,
                                false,
                                lom_lit_t,
                                lom_expr_t,
                                q_hi_t,
                                reversed_lower_bound_plus_modulus,
                                qhi_lt_lom_lit,
                            )?;
                            let q_lt_lom = self.ord_trans(
                                false, true, quot_t, q_hi_t, lom_expr_t, q_hi_ev, qhi_lt_lom,
                            )?;
                            let wrap_id = self.constant(wrap_laws.int_wrap_range_id);
                            let wrap_eq = self.arena.apply_arguments(
                                wrap_id,
                                &[lo_t, mod_t, quot_t, lo_le_q, q_lt_lom],
                            );
                            let wrap_t = self.wrap_range_term(lo_t, mod_t, quot_t)?;
                            let reversed_wrap_equality =
                                self.symmetry(int, wrap_t, quot_t, wrap_eq);
                            let full_eq = self.transitivity(
                                int,
                                quot_t,
                                wrap_t,
                                next_t,
                                reversed_wrap_equality,
                                step.eq_expr_next,
                            );
                            cur_ev = self.ord_subst(
                                false,
                                !next_lower,
                                quot_t,
                                next_t,
                                q_t,
                                full_eq,
                                raw,
                            )?;
                            cur_lower = next_lower;
                            cur_val = q_val;
                        }
                    }
                }
                ChainOp::Rem(constant_value) => {
                    let (_, _, _, _, div_laws) = self.integer_div_laws()?;
                    if strict {
                        return Ok(None);
                    }
                    let c_t = self.math_literal(constant_value.clone())?;
                    let rem_t = self.int_rem_terms(cur_t, c_t)?;
                    let c_abs = constant_value.abs();
                    let max_mag = c_abs.sub(&one_big);
                    let (next_val, raw) = if cur_lower {
                        if ity.sign() == IntegerSign::Signed && cur_val.is_negative() {
                            let target_val = max_mag.negate();
                            let target_t = self.math_literal(target_val.clone())?;
                            let (neg_cap_lt_rem, neg_cap_t) = if !constant_value.is_negative() {
                                let Some(z_lt_c) =
                                    self.big_lt_numeral(&zero_big, &constant_value)?
                                else {
                                    return Ok(None);
                                };
                                let gt_fn = self.constant(div_laws.int_rem_gt_neg_pos);
                                let ev = self.arena.apply_arguments(gt_fn, &[cur_t, c_t, z_lt_c]);
                                (ev, self.app(neg_fn, c_t))
                            } else {
                                let Some(z_lt_abs) = self.big_lt_numeral(&zero_big, &c_abs)? else {
                                    return Ok(None);
                                };
                                let neg_c = self.app(neg_fn, c_t);
                                let abs_t = self.math_literal(c_abs.clone())?;
                                let neg_neg = self.constant(order.int_neg_neg);
                                let nn_eq = self.app(neg_neg, abs_t);
                                let sym_nn = self.symmetry(int, neg_c, abs_t, nn_eq);
                                let z_lt_nc = self
                                    .ord_subst(true, false, abs_t, neg_c, zero, sym_nn, z_lt_abs)?;
                                let gt_fn = self.constant(div_laws.int_rem_gt_neg_pos);
                                let raw_gt =
                                    self.arena.apply_arguments(gt_fn, &[cur_t, neg_c, z_lt_nc]);
                                let rem_nc = self.int_rem_terms(cur_t, neg_c)?;
                                let rem_neg_div = self.constant(div_laws.int_rem_neg_divisor);
                                let rem_eq = self.arena.apply_binary(rem_neg_div, cur_t, c_t);
                                let neg_nc = self.app(neg_fn, neg_c);
                                let s1 = self.ord_subst(
                                    true, false, rem_nc, rem_t, neg_nc, rem_eq, raw_gt,
                                )?;
                                let nn_c = self.app(neg_neg, c_t);
                                let ev =
                                    self.ord_subst(true, true, neg_nc, c_t, rem_t, nn_c, s1)?;
                                (ev, c_t)
                            };
                            let to_add1 = self.constant(order.int_lt_to_add_one_le);
                            let add1_le = self
                                .arena
                                .apply_arguments(to_add1, &[neg_cap_t, rem_t, neg_cap_lt_rem]);
                            let cap_p1 = self.binary_terms(BinaryOp::Add, neg_cap_t, one)?;
                            let eq_t = self.rem_neg_plus_one_eq(&c_abs, neg_cap_t, target_t)?;
                            let ev = self
                                .ord_subst(false, true, cap_p1, target_t, rem_t, eq_t, add1_le)?;
                            (target_val, ev)
                        } else {
                            let z_le_cur = if cur_val.is_zero() {
                                cur_ev
                            } else {
                                let Some(z_le_v) = self.big_le_numeral(&zero_big, &cur_val)? else {
                                    return Ok(None);
                                };
                                self.ord_trans(
                                    false, false, zero, cur_val_t, cur_t, z_le_v, cur_ev,
                                )?
                            };
                            let head = self.constant(div_laws.int_rem_nonneg);
                            let ev = self.arena.apply_arguments(head, &[cur_t, c_t, z_le_cur]);
                            (zero_big.clone(), ev)
                        }
                    } else if ity.sign() == IntegerSign::Signed && cur_val <= zero_big {
                        let cur_le_z = if cur_val.is_zero() {
                            cur_ev
                        } else {
                            let Some(v_le_z) = self.big_le_numeral(&cur_val, &zero_big)? else {
                                return Ok(None);
                            };
                            self.ord_trans(false, false, cur_t, cur_val_t, zero, cur_ev, v_le_z)?
                        };
                        let head = self.constant(div_laws.int_rem_nonpos);
                        let ev = self.arena.apply_arguments(head, &[cur_t, c_t, cur_le_z]);
                        (zero_big.clone(), ev)
                    } else if ity.sign() == IntegerSign::Unsigned && cur_val <= max_mag {
                        let Some(z_le_v) = self.big_le_numeral(&zero_big, &cur_val)? else {
                            return Ok(None);
                        };
                        let head = self.constant(div_laws.int_rem_le_upper);
                        let ev = self
                            .arena
                            .apply_arguments(head, &[cur_t, c_t, cur_val_t, cur_ev, z_le_v]);
                        (cur_val.clone(), ev)
                    } else {
                        let abs_t = self.math_literal(c_abs.clone())?;
                        let rem_lt_abs = if !constant_value.is_negative() {
                            let Some(z_lt_c) = self.big_lt_numeral(&zero_big, &constant_value)?
                            else {
                                return Ok(None);
                            };
                            let lt_fn = self.constant(div_laws.int_rem_lt_pos);
                            self.arena.apply_arguments(lt_fn, &[cur_t, c_t, z_lt_c])
                        } else {
                            let Some(z_lt_abs) = self.big_lt_numeral(&zero_big, &c_abs)? else {
                                return Ok(None);
                            };
                            let neg_c = self.app(neg_fn, c_t);
                            let neg_neg = self.constant(order.int_neg_neg);
                            let nn_eq = self.app(neg_neg, abs_t);
                            let sym_nn = self.symmetry(int, neg_c, abs_t, nn_eq);
                            let z_lt_nc =
                                self.ord_subst(true, false, abs_t, neg_c, zero, sym_nn, z_lt_abs)?;
                            let lt_fn = self.constant(div_laws.int_rem_lt_pos);
                            let raw_lt =
                                self.arena.apply_arguments(lt_fn, &[cur_t, neg_c, z_lt_nc]);
                            let rem_nc = self.int_rem_terms(cur_t, neg_c)?;
                            let rem_neg_div = self.constant(div_laws.int_rem_neg_divisor);
                            let rem_eq = self.arena.apply_binary(rem_neg_div, cur_t, c_t);
                            let s1 =
                                self.ord_subst(true, true, rem_nc, rem_t, neg_c, rem_eq, raw_lt)?;
                            self.ord_subst(true, false, neg_c, abs_t, rem_t, nn_eq, s1)?
                        };
                        let to_add1 = self.constant(order.int_lt_to_add_one_le);
                        let rem1_le_abs = self
                            .arena
                            .apply_arguments(to_add1, &[rem_t, abs_t, rem_lt_abs]);
                        let rem1 = self.binary_terms(BinaryOp::Add, rem_t, one)?;
                        let (max_app, abs_app, succ_eq) =
                            self.rem_succ_applied_big_inner(&max_mag)?;
                        let max_p1 = self.binary_terms(BinaryOp::Add, max_app, one)?;
                        let abs_eq_mp1 = self.symmetry(int, max_p1, abs_app, succ_eq);
                        let rem1_le_mp1 = self.ord_subst(
                            false,
                            false,
                            abs_t,
                            max_p1,
                            rem1,
                            abs_eq_mp1,
                            rem1_le_abs,
                        )?;
                        let cancel_r = self.constant(order.int_sub_cancel_add_right);
                        let rem1_sub1_le = self
                            .arena
                            .apply_arguments(cancel_r, &[max_app, rem1, one, rem1_le_mp1]);
                        let rem1_sub1 = self.binary_terms(BinaryOp::Sub, rem1, one)?;
                        let sub_cancel = self.constant(bw_laws.int_sub_add_cancel_right);
                        let eq_rem = self.arena.apply_binary(sub_cancel, rem_t, one);
                        let max_t = self.math_literal(max_mag.clone())?;
                        let ev = self.ord_subst(
                            false,
                            true,
                            rem1_sub1,
                            rem_t,
                            max_t,
                            eq_rem,
                            rem1_sub1_le,
                        )?;
                        (max_mag, ev)
                    };
                    let next_val_t = self.math_literal(next_val.clone())?;
                    cur_ev = self.ord_subst(
                        false,
                        !cur_lower,
                        rem_t,
                        next_t,
                        next_val_t,
                        step.eq_expr_next,
                        raw,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::BitAnd(mask) => {
                    let (_, _, _, _, _, bw_laws) = self.integer_bitwise_laws()?;
                    if strict {
                        return Ok(None);
                    }
                    let mask_t = self.math_literal(mask.clone())?;
                    let (_, bw_ops) = self.integer_bitwise_ops()?;
                    let and_fn = self.constant(bw_ops.int_and);
                    let and_t = self.arena.apply_binary(and_fn, cur_t, mask_t);
                    let Some(z_le_mask) = self.big_le_numeral(&zero_big, &mask)? else {
                        return Ok(None);
                    };
                    let (next_val, next_val_t, raw) = if cur_lower {
                        let head = self.constant(bw_laws.int_and_nonneg_any_left);
                        let ev = self
                            .arena
                            .apply_arguments(head, &[cur_t, mask_t, z_le_mask]);
                        (zero_big.clone(), zero, ev)
                    } else {
                        let head = self.constant(bw_laws.int_and_le_right_any_left);
                        let ev = self
                            .arena
                            .apply_arguments(head, &[cur_t, mask_t, z_le_mask]);
                        (mask.clone(), mask_t, ev)
                    };
                    cur_ev = self.ord_subst(
                        false,
                        !cur_lower,
                        and_t,
                        next_t,
                        next_val_t,
                        step.eq_expr_next,
                        raw,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::BitOr(lit) => {
                    let (_, _, _, pow2, _, bw_laws) = self.integer_bitwise_laws()?;
                    if strict {
                        return Ok(None);
                    }
                    let lit_t = self.math_literal(lit.clone())?;
                    let (_, bw_ops) = self.integer_bitwise_ops()?;
                    let or_fn = self.constant(bw_ops.int_or);
                    let or_t = self.arena.apply_binary(or_fn, cur_t, lit_t);
                    let Some(z_le_lit) = self.big_le_numeral(&zero_big, &lit)? else {
                        return Ok(None);
                    };
                    let (next_val, next_val_t, raw) = if cur_lower {
                        let head = self.constant(bw_laws.int_or_ge_left_any_left);
                        let cur_le_or = self.arena.apply_arguments(head, &[cur_t, lit_t, z_le_lit]);
                        let val_le_or = self
                            .ord_trans(false, false, cur_val_t, cur_t, or_t, cur_ev, cur_le_or)?;
                        (cur_val.clone(), cur_val_t, val_le_or)
                    } else if cur_val.is_negative() {
                        let Some(v_lt_z) = self.big_lt_numeral(&cur_val, &zero_big)? else {
                            return Ok(None);
                        };
                        let cur_lt_z =
                            self.ord_trans(false, true, cur_t, cur_val_t, zero, cur_ev, v_lt_z)?;
                        let head = self.constant(bw_laws.int_or_neg_le_neg_one);
                        let ev = self
                            .arena
                            .apply_arguments(head, &[cur_t, lit_t, cur_lt_z, z_le_lit]);
                        (BigInt::from_i64(-1), self.app(neg_fn, one), ev)
                    } else {
                        let width = cur_val.bit_length().max(lit.bit_length());
                        let pow_big = one_big.shl_bits(width);
                        let maximum_value = pow_big.sub(&one_big);
                        let max_t = self.math_literal(maximum_value.clone())?;
                        let pow_t = self.math_literal(pow_big.clone())?;
                        let (k_nat, pow_app, pow_eq) = self.rem_pow2_eq_big(width)?;
                        let nat_pow2_fn = self.constant(pow2.nat_pow2);
                        let pk_t = self.app(nat_pow2_fn, k_nat);
                        let reversed_power_equality = self.symmetry(int, pk_t, pow_app, pow_eq);
                        let Some(v_lt_pow) = self.big_lt_numeral(&cur_val, &pow_big)? else {
                            return Ok(None);
                        };
                        let cur_lt_pow =
                            self.ord_trans(false, true, cur_t, cur_val_t, pow_t, cur_ev, v_lt_pow)?;
                        let cur_lt_pk = self.ord_subst(
                            true,
                            false,
                            pow_t,
                            pk_t,
                            cur_t,
                            reversed_power_equality,
                            cur_lt_pow,
                        )?;
                        let Some(lit_lt_pow) = self.big_lt_numeral(&lit, &pow_big)? else {
                            return Ok(None);
                        };
                        let lit_lt_pk = self.ord_subst(
                            true,
                            false,
                            pow_t,
                            pk_t,
                            lit_t,
                            reversed_power_equality,
                            lit_lt_pow,
                        )?;
                        let head = self.constant(bw_laws.int_or_lt_pow2_any_left);
                        let or_lt_pk = self.arena.apply_arguments(
                            head,
                            &[k_nat, cur_t, lit_t, cur_lt_pk, z_le_lit, lit_lt_pk],
                        );
                        let or_lt_pow =
                            self.ord_subst(true, false, pk_t, pow_t, or_t, pow_eq, or_lt_pk)?;
                        let to_add1 = self.constant(order.int_lt_to_add_one_le);
                        let or1_le_pow = self
                            .arena
                            .apply_arguments(to_add1, &[or_t, pow_t, or_lt_pow]);
                        let or1 = self.binary_terms(BinaryOp::Add, or_t, one)?;
                        let (max_app, _, succ_eq) =
                            self.rem_succ_applied_big_inner(&maximum_value)?;
                        let max_p1 = self.binary_terms(BinaryOp::Add, max_app, one)?;
                        let pow_eq_mp1 = self.symmetry(int, max_p1, pow_app, succ_eq);
                        let or1_le_mp1 = self
                            .ord_subst(false, false, pow_t, max_p1, or1, pow_eq_mp1, or1_le_pow)?;
                        let cancel_r = self.constant(order.int_sub_cancel_add_right);
                        let or1_sub1_le = self
                            .arena
                            .apply_arguments(cancel_r, &[max_app, or1, one, or1_le_mp1]);
                        let or1_sub1 = self.binary_terms(BinaryOp::Sub, or1, one)?;
                        let sub_cancel = self.constant(bw_laws.int_sub_add_cancel_right);
                        let eq_or = self.arena.apply_binary(sub_cancel, or_t, one);
                        let ev =
                            self.ord_subst(false, true, or1_sub1, or_t, max_t, eq_or, or1_sub1_le)?;
                        (maximum_value, max_t, ev)
                    };
                    cur_ev = self.ord_subst(
                        false,
                        !cur_lower,
                        or_t,
                        next_t,
                        next_val_t,
                        step.eq_expr_next,
                        raw,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::SaturatingAdd(constant_value) => {
                    if strict {
                        return Ok(None);
                    }
                    let (Some(min_bound), Some(max_bound)) = (ity.minimum_big(), ity.maximum_big())
                    else {
                        return Ok(None);
                    };
                    let (_, _, clamp_laws) = self.integer_clamp_laws()?;
                    let c_t = self.math_literal(constant_value.clone())?;
                    let sum_val = cur_val.add(&constant_value);
                    let sum_t = self.math_literal(sum_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Add, cur_t, c_t)?;
                    let val_op = self.binary_terms(BinaryOp::Add, cur_val_t, c_t)?;
                    let mono_add = self.constant(order.int_add_monotone_both);
                    let c_le_c = self.le_refl(c_t)?;
                    let ord_raw = if cur_lower {
                        self.arena.apply_arguments(
                            mono_add,
                            &[cur_val_t, cur_t, c_t, c_t, cur_ev, c_le_c],
                        )
                    } else {
                        self.arena.apply_arguments(
                            mono_add,
                            &[cur_t, cur_val_t, c_t, c_t, cur_ev, c_le_c],
                        )
                    };
                    let val_eq = self.rem_eval_add_big(&cur_val, &constant_value)?;
                    let s1 =
                        self.ord_subst(false, cur_lower, val_op, sum_t, cur_op, val_eq, ord_raw)?;
                    let lo_t = self.math_literal(min_bound.clone())?;
                    let hi_t = self.math_literal(max_bound.clone())?;
                    let mono_clamp = self.constant(clamp_laws.int_clamp_range_mono);
                    let clamped_ord = if cur_lower {
                        self.arena
                            .apply_arguments(mono_clamp, &[lo_t, hi_t, sum_t, cur_op, s1])
                    } else {
                        self.arena
                            .apply_arguments(mono_clamp, &[lo_t, hi_t, cur_op, sum_t, s1])
                    };
                    let Some((clamped_val, clamped_t, clamped_eq)) =
                        self.clamp_range_numeral_eq(&min_bound, &max_bound, &sum_val)?
                    else {
                        return Ok(None);
                    };
                    let clamp_fn = self.constant(clamp_laws.int_clamp_range);
                    let clamp_val_t = self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, sum_t]);
                    let clamp_cur_t = self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, cur_op]);
                    let s2 = self.ord_subst(
                        false,
                        cur_lower,
                        clamp_val_t,
                        clamped_t,
                        clamp_cur_t,
                        clamped_eq,
                        clamped_ord,
                    )?;
                    cur_ev = self.ord_subst(
                        false,
                        !cur_lower,
                        clamp_cur_t,
                        next_t,
                        clamped_t,
                        step.eq_expr_next,
                        s2,
                    )?;
                    cur_val = clamped_val;
                }
                ChainOp::SaturatingSubUnsigned(constant_value) => {
                    if strict {
                        return Ok(None);
                    }
                    let (_, _, clamp_laws) = self.integer_clamp_laws()?;
                    let c_t = self.math_literal(constant_value.clone())?;
                    let diff_val = cur_val.sub(&constant_value);
                    let diff_t = self.math_literal(diff_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Sub, cur_t, c_t)?;
                    let val_op = self.binary_terms(BinaryOp::Sub, cur_val_t, c_t)?;
                    let mono_sub = self.constant(order.int_sub_monotone_antitone);
                    let c_le_c = self.le_refl(c_t)?;
                    let ord_raw = if cur_lower {
                        self.arena.apply_arguments(
                            mono_sub,
                            &[cur_val_t, cur_t, c_t, c_t, cur_ev, c_le_c],
                        )
                    } else {
                        self.arena.apply_arguments(
                            mono_sub,
                            &[cur_t, cur_val_t, c_t, c_t, cur_ev, c_le_c],
                        )
                    };
                    let val_eq = self.rem_eval_sub_big(&cur_val, &constant_value)?;
                    let s1 =
                        self.ord_subst(false, cur_lower, val_op, diff_t, cur_op, val_eq, ord_raw)?;
                    let mono_clamp = self.constant(clamp_laws.int_clamp_nonneg_mono);
                    let clamped_ord = if cur_lower {
                        self.arena
                            .apply_arguments(mono_clamp, &[diff_t, cur_op, s1])
                    } else {
                        self.arena
                            .apply_arguments(mono_clamp, &[cur_op, diff_t, s1])
                    };
                    let Some((clamped_val, clamped_t, clamped_eq)) =
                        self.clamp_nonneg_numeral_eq(&diff_val)?
                    else {
                        return Ok(None);
                    };
                    let clamp_fn = self.constant(clamp_laws.int_clamp_nonneg);
                    let clamp_val_t = self.app(clamp_fn, diff_t);
                    let clamp_cur_t = self.app(clamp_fn, cur_op);
                    let s2 = self.ord_subst(
                        false,
                        cur_lower,
                        clamp_val_t,
                        clamped_t,
                        clamp_cur_t,
                        clamped_eq,
                        clamped_ord,
                    )?;
                    cur_ev = self.ord_subst(
                        false,
                        !cur_lower,
                        clamp_cur_t,
                        next_t,
                        clamped_t,
                        step.eq_expr_next,
                        s2,
                    )?;
                    cur_val = clamped_val;
                }
                ChainOp::SaturatingSubSigned(constant_value) => {
                    if strict {
                        return Ok(None);
                    }
                    let (Some(min_bound), Some(max_bound)) = (ity.minimum_big(), ity.maximum_big())
                    else {
                        return Ok(None);
                    };
                    let (_, _, clamp_laws) = self.integer_clamp_laws()?;
                    let c_t = self.math_literal(constant_value.clone())?;
                    let diff_val = cur_val.sub(&constant_value);
                    let diff_t = self.math_literal(diff_val.clone())?;
                    let cur_op = self.binary_terms(BinaryOp::Sub, cur_t, c_t)?;
                    let val_op = self.binary_terms(BinaryOp::Sub, cur_val_t, c_t)?;
                    let mono_sub = self.constant(order.int_sub_monotone_antitone);
                    let c_le_c = self.le_refl(c_t)?;
                    let ord_raw = if cur_lower {
                        self.arena.apply_arguments(
                            mono_sub,
                            &[cur_val_t, cur_t, c_t, c_t, cur_ev, c_le_c],
                        )
                    } else {
                        self.arena.apply_arguments(
                            mono_sub,
                            &[cur_t, cur_val_t, c_t, c_t, cur_ev, c_le_c],
                        )
                    };
                    let val_eq = self.rem_eval_sub_big(&cur_val, &constant_value)?;
                    let s1 =
                        self.ord_subst(false, cur_lower, val_op, diff_t, cur_op, val_eq, ord_raw)?;
                    let lo_t = self.math_literal(min_bound.clone())?;
                    let hi_t = self.math_literal(max_bound.clone())?;
                    let mono_clamp = self.constant(clamp_laws.int_clamp_range_mono);
                    let clamped_ord = if cur_lower {
                        self.arena
                            .apply_arguments(mono_clamp, &[lo_t, hi_t, diff_t, cur_op, s1])
                    } else {
                        self.arena
                            .apply_arguments(mono_clamp, &[lo_t, hi_t, cur_op, diff_t, s1])
                    };
                    let Some((clamped_val, clamped_t, clamped_eq)) =
                        self.clamp_range_numeral_eq(&min_bound, &max_bound, &diff_val)?
                    else {
                        return Ok(None);
                    };
                    let clamp_fn = self.constant(clamp_laws.int_clamp_range);
                    let clamp_val_t = self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, diff_t]);
                    let clamp_cur_t = self.arena.apply_arguments(clamp_fn, &[lo_t, hi_t, cur_op]);
                    let s2 = self.ord_subst(
                        false,
                        cur_lower,
                        clamp_val_t,
                        clamped_t,
                        clamp_cur_t,
                        clamped_eq,
                        clamped_ord,
                    )?;
                    cur_ev = self.ord_subst(
                        false,
                        !cur_lower,
                        clamp_cur_t,
                        next_t,
                        clamped_t,
                        step.eq_expr_next,
                        s2,
                    )?;
                    cur_val = clamped_val;
                }
                ChainOp::WrappingAdd {
                    raw_val,
                    is_sub,
                    operand,
                } => {
                    let (Some(min_bound), Some(max_bound)) = (ity.minimum_big(), ity.maximum_big())
                    else {
                        return Ok(None);
                    };
                    let delta = if is_sub {
                        raw_val.negate()
                    } else {
                        raw_val.clone()
                    };
                    let next_val = cur_val.add(&delta);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    if let Some(wrap_eq) = self.prove_wrap_no_wrap_eq(
                        ity,
                        &operand,
                        &raw_val,
                        is_sub,
                        &extra_evidences,
                        Some((cur_lower, strict, &cur_val, cur_ev)),
                    )? {
                        let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(min_bound)?;
                        let mod_t = self.math_literal(modulus)?;
                        let raw_t = self.math_literal(raw_val.clone())?;
                        let op_kind = if is_sub { BinaryOp::Sub } else { BinaryOp::Add };
                        let cur_op = self.binary_terms(op_kind, cur_t, raw_t)?;
                        let val_op = self.binary_terms(op_kind, cur_val_t, raw_t)?;
                        let wrap_t = self.wrap_range_term(lo_t, mod_t, cur_op)?;
                        let reversed_wrap_equality = self.symmetry(int, wrap_t, cur_op, wrap_eq);
                        let exact_eq_next = self.transitivity(
                            int,
                            cur_op,
                            wrap_t,
                            next_t,
                            reversed_wrap_equality,
                            step.eq_expr_next,
                        );
                        let ord_raw = if strict {
                            let shift_t = if is_sub {
                                self.app(neg_fn, raw_t)
                            } else {
                                raw_t
                            };
                            if cur_lower {
                                self.int_add_lt_mono_right(cur_val_t, cur_t, shift_t, cur_ev)?
                            } else {
                                self.int_add_lt_mono_right(cur_t, cur_val_t, shift_t, cur_ev)?
                            }
                        } else {
                            let mono = self.constant(if is_sub {
                                order.int_sub_monotone_antitone
                            } else {
                                order.int_add_monotone_both
                            });
                            let r_le_r = self.le_refl(raw_t)?;
                            if cur_lower {
                                self.arena.apply_arguments(
                                    mono,
                                    &[cur_val_t, cur_t, raw_t, raw_t, cur_ev, r_le_r],
                                )
                            } else {
                                self.arena.apply_arguments(
                                    mono,
                                    &[cur_t, cur_val_t, raw_t, raw_t, cur_ev, r_le_r],
                                )
                            }
                        };
                        let val_eq = if is_sub {
                            self.rem_eval_sub_big(&cur_val, &raw_val)?
                        } else {
                            self.rem_eval_add_big(&cur_val, &raw_val)?
                        };
                        let s1 = self.ord_subst(
                            strict, cur_lower, val_op, next_val_t, cur_op, val_eq, ord_raw,
                        )?;
                        cur_ev = self.ord_subst(
                            strict,
                            !cur_lower,
                            cur_op,
                            next_t,
                            next_val_t,
                            exact_eq_next,
                            s1,
                        )?;
                        cur_val = next_val;
                    } else if !strict && !cur_lower && next_val >= max_bound {
                        let (_, next_le_hi) = self.carrier_bound(&step.next, false, &ity)?;
                        let hi_t = self.math_literal(max_bound.clone())?;
                        let Some(hi_le_nv) = self.big_le_numeral(&max_bound, &next_val)? else {
                            return Ok(None);
                        };
                        cur_ev = self.ord_trans(
                            false, false, next_t, hi_t, next_val_t, next_le_hi, hi_le_nv,
                        )?;
                        cur_val = next_val;
                    } else if !strict && cur_lower && next_val <= min_bound {
                        let (_, lo_le_next) = self.carrier_bound(&step.next, true, &ity)?;
                        let lo_t = self.math_literal(min_bound.clone())?;
                        let Some(nv_le_lo) = self.big_le_numeral(&next_val, &min_bound)? else {
                            return Ok(None);
                        };
                        cur_ev = self.ord_trans(
                            false, false, next_val_t, lo_t, next_t, nv_le_lo, lo_le_next,
                        )?;
                        cur_val = next_val;
                    } else {
                        return Ok(None);
                    }
                }
                ChainOp::WrappingAddBackward {
                    val: endpoint_value,
                    operand,
                } => {
                    let (Some(min_bound), Some(max_bound)) = (ity.minimum_big(), ity.maximum_big())
                    else {
                        return Ok(None);
                    };
                    let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                    let lo_t = self.math_literal(min_bound.clone())?;
                    let hi_t = self.math_literal(max_bound.clone())?;
                    let mod_t = self.math_literal(modulus.clone())?;
                    let c_t = self.math_literal(endpoint_value.clone())?;
                    let next_plus_c = self.binary_terms(BinaryOp::Add, next_t, c_t)?;
                    let wrap_t = self.wrap_range_term(lo_t, mod_t, next_plus_c)?;
                    let cur_eq_wrap = self.symmetry(int, wrap_t, cur_t, step.eq_expr_next);
                    let ord_sum = if let Some(wrap_eq) = self.prove_wrap_no_wrap_eq(
                        ity,
                        &operand,
                        &endpoint_value,
                        false,
                        &extra_evidences,
                        None,
                    )? {
                        let cur_eq_sum = self.transitivity(
                            int,
                            cur_t,
                            wrap_t,
                            next_plus_c,
                            cur_eq_wrap,
                            wrap_eq,
                        );
                        self.ord_subst(
                            strict,
                            !cur_lower,
                            cur_t,
                            next_plus_c,
                            cur_val_t,
                            cur_eq_sum,
                            cur_ev,
                        )?
                    } else if (endpoint_value > zero_big && cur_lower && cur_val <= max_bound)
                        || (endpoint_value < zero_big && !cur_lower && cur_val >= min_bound)
                    {
                        let (_, _, cmp_ops, cmp_laws) = self.integer_compare_laws()?;
                        let (_, _, wrap_laws) = self.integer_wrap_laws()?;
                        let hi_plus_1 = min_bound.add(&modulus);
                        let hi1_t = self.math_literal(hi_plus_1.clone())?;
                        let lom_t = self.binary_terms(BinaryOp::Add, lo_t, mod_t)?;
                        let Some(hi_lt_hi1) = self.big_lt_numeral(&max_bound, &hi_plus_1)? else {
                            return Ok(None);
                        };
                        let lom_eq = self.rem_eval_add_big(&min_bound, &modulus)?;
                        let reversed_lower_bound_plus_modulus =
                            self.symmetry(int, lom_t, hi1_t, lom_eq);
                        let hi_lt_lom = self.ord_subst(
                            true,
                            false,
                            hi1_t,
                            lom_t,
                            hi_t,
                            reversed_lower_bound_plus_modulus,
                            hi_lt_hi1,
                        )?;

                        let le_bool_fn = self.constant(cmp_ops.int_le_bool);
                        let true_to_le = self.constant(cmp_laws.int_le_bool_true_to_le);
                        let false_to_lt = self.constant(cmp_laws.int_le_bool_false_to_lt);
                        let le_lt_trans = self.constant(order.int_le_lt_trans);
                        let lt_le_trans = self.constant(order.int_lt_le_trans);
                        let lt_to_le = self.constant(order.int_lt_to_le);
                        let wrap_id = self.constant(wrap_laws.int_wrap_range_id);
                        let rel_fn = self.constant(if strict { core.int_lt } else { core.int_le });
                        let goal_type = if cur_lower {
                            self.arena.apply_binary(rel_fn, cur_val_t, next_plus_c)
                        } else {
                            self.arena.apply_binary(rel_fn, next_plus_c, cur_val_t)
                        };

                        let (scrut, zero_branch, one_branch) = if cur_lower {
                            // `val > 0 && cur_val <= hi`: we already know `lo <= next_plus_c`.
                            let (_, lo_le_next) = self.carrier_bound(&operand, true, &ity)?;
                            let lo_plus_c_val = min_bound.add(&endpoint_value);
                            let lo_plus_c_t = self.math_literal(lo_plus_c_val.clone())?;
                            let lo_op_c = self.binary_terms(BinaryOp::Add, lo_t, c_t)?;
                            let c_le_c = self.le_refl(c_t)?;
                            let mono_add = self.constant(order.int_add_monotone_both);
                            let raw_lo = self.arena.apply_arguments(
                                mono_add,
                                &[lo_t, next_t, c_t, c_t, lo_le_next, c_le_c],
                            );
                            let eq_lpc = self.rem_eval_add_big(&min_bound, &endpoint_value)?;
                            let lpc_le_sum = self.ord_subst(
                                false,
                                true,
                                lo_op_c,
                                lo_plus_c_t,
                                next_plus_c,
                                eq_lpc,
                                raw_lo,
                            )?;
                            let Some(lo_le_lpc) =
                                self.big_le_numeral(&min_bound, &lo_plus_c_val)?
                            else {
                                return Ok(None);
                            };
                            let lo_le_sum = self.ord_trans(
                                false,
                                false,
                                lo_t,
                                lo_plus_c_t,
                                next_plus_c,
                                lo_le_lpc,
                                lpc_le_sum,
                            )?;
                            let Some(cv_le_hi) = self.big_le_numeral(&cur_val, &max_bound)? else {
                                return Ok(None);
                            };

                            let scrut = self.arena.apply_binary(le_bool_fn, next_plus_c, hi_t);
                            // one_branch (`next_plus_c <= hi`): `wrap_range_id` rewrites `cur = next_plus_c`.
                            let one_dom = self.id(self.two, scrut, self.two_one);
                            let s_sum = shift(&mut self.arena, next_plus_c, 0, 1);
                            let s_hi = shift(&mut self.arena, hi_t, 0, 1);
                            let s_lo = shift(&mut self.arena, lo_t, 0, 1);
                            let s_mod = shift(&mut self.arena, mod_t, 0, 1);
                            let s_lom = shift(&mut self.arena, lom_t, 0, 1);
                            let s_hi_lt_lom = shift(&mut self.arena, hi_lt_lom, 0, 1);
                            let s_lo_le_sum = shift(&mut self.arena, lo_le_sum, 0, 1);
                            let s_cur = shift(&mut self.arena, cur_t, 0, 1);
                            let s_wrap = shift(&mut self.arena, wrap_t, 0, 1);
                            let s_cur_eq_wrap = shift(&mut self.arena, cur_eq_wrap, 0, 1);
                            let s_cv = shift(&mut self.arena, cur_val_t, 0, 1);
                            let s_cur_ev = shift(&mut self.arena, cur_ev, 0, 1);
                            let v0 = self.var(0);
                            let sum_le_hi =
                                self.arena.apply_arguments(true_to_le, &[s_sum, s_hi, v0]);
                            let sum_lt_lom = self.arena.apply_arguments(
                                le_lt_trans,
                                &[s_sum, s_hi, s_lom, sum_le_hi, s_hi_lt_lom],
                            );
                            let wrap_eq_sum = self.arena.apply_arguments(
                                wrap_id,
                                &[s_lo, s_mod, s_sum, s_lo_le_sum, sum_lt_lom],
                            );
                            let cur_eq_sum = self.transitivity(
                                int,
                                s_cur,
                                s_wrap,
                                s_sum,
                                s_cur_eq_wrap,
                                wrap_eq_sum,
                            );
                            let one_body = self.ord_subst(
                                strict, false, s_cur, s_sum, s_cv, cur_eq_sum, s_cur_ev,
                            )?;
                            let one_branch = self.arena.insert(Term::Lambda {
                                domain: one_dom,
                                body: one_body,
                            });

                            // zero_branch (`hi < next_plus_c`): `cur_val <= hi < next_plus_c`.
                            let zero_dom = self.id(self.two, scrut, self.two_zero);
                            let s_cv_le_hi = shift(&mut self.arena, cv_le_hi, 0, 1);
                            let hi_lt_sum =
                                self.arena.apply_arguments(false_to_lt, &[s_sum, s_hi, v0]);
                            let cv_lt_sum = self.arena.apply_arguments(
                                le_lt_trans,
                                &[s_cv, s_hi, s_sum, s_cv_le_hi, hi_lt_sum],
                            );
                            let zero_body = if strict {
                                cv_lt_sum
                            } else {
                                self.arena
                                    .apply_arguments(lt_to_le, &[s_cv, s_sum, cv_lt_sum])
                            };
                            let zero_branch = self.arena.insert(Term::Lambda {
                                domain: zero_dom,
                                body: zero_body,
                            });
                            (scrut, zero_branch, one_branch)
                        } else {
                            // `val < 0 && lo <= cur_val`: we already know `next_plus_c <= hi`.
                            let (_, next_le_hi) = self.carrier_bound(&operand, false, &ity)?;
                            let hi_plus_c_val = max_bound.add(&endpoint_value);
                            let hi_plus_c_t = self.math_literal(hi_plus_c_val.clone())?;
                            let hi_op_c = self.binary_terms(BinaryOp::Add, hi_t, c_t)?;
                            let c_le_c = self.le_refl(c_t)?;
                            let mono_add = self.constant(order.int_add_monotone_both);
                            let raw_hi = self.arena.apply_arguments(
                                mono_add,
                                &[next_t, hi_t, c_t, c_t, next_le_hi, c_le_c],
                            );
                            let eq_hpc = self.rem_eval_add_big(&max_bound, &endpoint_value)?;
                            let sum_le_hpc = self.ord_subst(
                                false,
                                false,
                                hi_op_c,
                                hi_plus_c_t,
                                next_plus_c,
                                eq_hpc,
                                raw_hi,
                            )?;
                            let Some(hpc_le_hi) =
                                self.big_le_numeral(&hi_plus_c_val, &max_bound)?
                            else {
                                return Ok(None);
                            };
                            let sum_le_hi = self.ord_trans(
                                false,
                                false,
                                next_plus_c,
                                hi_plus_c_t,
                                hi_t,
                                sum_le_hpc,
                                hpc_le_hi,
                            )?;
                            let sum_lt_lom = self.arena.apply_arguments(
                                le_lt_trans,
                                &[next_plus_c, hi_t, lom_t, sum_le_hi, hi_lt_lom],
                            );
                            let Some(lo_le_cv) = self.big_le_numeral(&min_bound, &cur_val)? else {
                                return Ok(None);
                            };

                            let scrut = self.arena.apply_binary(le_bool_fn, lo_t, next_plus_c);
                            // one_branch (`lo <= next_plus_c`): `wrap_range_id` rewrites `cur = next_plus_c`.
                            let one_dom = self.id(self.two, scrut, self.two_one);
                            let s_sum = shift(&mut self.arena, next_plus_c, 0, 1);
                            let s_lo = shift(&mut self.arena, lo_t, 0, 1);
                            let s_mod = shift(&mut self.arena, mod_t, 0, 1);
                            let s_sum_lt_lom = shift(&mut self.arena, sum_lt_lom, 0, 1);
                            let s_cur = shift(&mut self.arena, cur_t, 0, 1);
                            let s_wrap = shift(&mut self.arena, wrap_t, 0, 1);
                            let s_cur_eq_wrap = shift(&mut self.arena, cur_eq_wrap, 0, 1);
                            let s_cv = shift(&mut self.arena, cur_val_t, 0, 1);
                            let s_cur_ev = shift(&mut self.arena, cur_ev, 0, 1);
                            let v0 = self.var(0);
                            let lo_le_sum =
                                self.arena.apply_arguments(true_to_le, &[s_lo, s_sum, v0]);
                            let wrap_eq_sum = self.arena.apply_arguments(
                                wrap_id,
                                &[s_lo, s_mod, s_sum, lo_le_sum, s_sum_lt_lom],
                            );
                            let cur_eq_sum = self.transitivity(
                                int,
                                s_cur,
                                s_wrap,
                                s_sum,
                                s_cur_eq_wrap,
                                wrap_eq_sum,
                            );
                            let one_body = self.ord_subst(
                                strict, true, s_cur, s_sum, s_cv, cur_eq_sum, s_cur_ev,
                            )?;
                            let one_branch = self.arena.insert(Term::Lambda {
                                domain: one_dom,
                                body: one_body,
                            });

                            // zero_branch (`next_plus_c < lo`): `next_plus_c < lo <= cur_val`.
                            let zero_dom = self.id(self.two, scrut, self.two_zero);
                            let s_lo_le_cv = shift(&mut self.arena, lo_le_cv, 0, 1);
                            let sum_lt_lo =
                                self.arena.apply_arguments(false_to_lt, &[s_lo, s_sum, v0]);
                            let sum_lt_cv = self.arena.apply_arguments(
                                lt_le_trans,
                                &[s_sum, s_lo, s_cv, sum_lt_lo, s_lo_le_cv],
                            );
                            let zero_body = if strict {
                                sum_lt_cv
                            } else {
                                self.arena
                                    .apply_arguments(lt_to_le, &[s_sum, s_cv, sum_lt_cv])
                            };
                            let zero_branch = self.arena.insert(Term::Lambda {
                                domain: zero_dom,
                                body: zero_body,
                            });
                            (scrut, zero_branch, one_branch)
                        };

                        let scrut_s1 = shift(&mut self.arena, scrut, 0, 1);
                        let goal_s2 = shift(&mut self.arena, goal_type, 0, 2);
                        let v0 = self.var(0);
                        let eq_scrut_v0 = self.id(self.two, scrut_s1, v0);
                        let motive_body = self.pi(eq_scrut_v0, goal_s2);
                        let motive = self.arena.insert(Term::Lambda {
                            domain: self.two,
                            body: motive_body,
                        });
                        let split_fn = self.arena.insert(Term::CaseTwo {
                            motive,
                            zero_branch,
                            one_branch,
                            scrutinee: scrut,
                        });
                        let scrut_refl = self.refl(self.two, scrut);
                        self.app(split_fn, scrut_refl)
                    } else {
                        return Ok(None);
                    };

                    // Subtract `c_t` from both sides and cancel `(next_t + c_t) - c_t = next_t`.
                    let next_val = cur_val.sub(&endpoint_value);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    let sum_sub_c = self.binary_terms(BinaryOp::Sub, next_plus_c, c_t)?;
                    let val_sub_c = self.binary_terms(BinaryOp::Sub, cur_val_t, c_t)?;
                    let ord_sub = if strict {
                        let neg_c = self.app(neg_fn, c_t);
                        if cur_lower {
                            self.int_add_lt_mono_right(cur_val_t, next_plus_c, neg_c, ord_sum)?
                        } else {
                            self.int_add_lt_mono_right(next_plus_c, cur_val_t, neg_c, ord_sum)?
                        }
                    } else {
                        let mono_sub = self.constant(order.int_sub_monotone_antitone);
                        let c_le_c = self.le_refl(c_t)?;
                        if cur_lower {
                            self.arena.apply_arguments(
                                mono_sub,
                                &[cur_val_t, next_plus_c, c_t, c_t, ord_sum, c_le_c],
                            )
                        } else {
                            self.arena.apply_arguments(
                                mono_sub,
                                &[next_plus_c, cur_val_t, c_t, c_t, ord_sum, c_le_c],
                            )
                        }
                    };
                    let val_eq = self.rem_eval_sub_big(&cur_val, &endpoint_value)?;
                    let s1 = self.ord_subst(
                        strict, cur_lower, val_sub_c, next_val_t, sum_sub_c, val_eq, ord_sub,
                    )?;
                    let cancel_fn = self.constant(bw_laws.int_sub_add_cancel_right);
                    let cancel_eq = self.arena.apply_binary(cancel_fn, next_t, c_t);
                    cur_ev = self.ord_subst(
                        strict, !cur_lower, sum_sub_c, next_t, next_val_t, cancel_eq, s1,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::ShiftLeft(count) => {
                    if strict {
                        return Ok(None);
                    }
                    let (_, _, mul_laws, _) = self.ensure_integer_pow2_laws()?;
                    let (count_t, _, pow_eq) = self.pow2_binary_literal_eq(u64::from(count))?;
                    let d_val = BigInt::from_u64(1).shl_bits(count as usize);
                    let d_t = self.math_literal(d_val.clone())?;
                    let pow_t = self.pow2_term(count_t)?;
                    let Some(z_le_d) = self.big_le_numeral(&zero_big, &d_val)? else {
                        return Ok(None);
                    };
                    let next_val = cur_val.shl_bits(count as usize);
                    let next_val_t = self.math_literal(next_val.clone())?;
                    let cur_mul_d = self.binary_terms(BinaryOp::Mul, cur_t, d_t)?;
                    let val_mul_d = self.binary_terms(BinaryOp::Mul, cur_val_t, d_t)?;
                    let cur_mul_pow = self.binary_terms(BinaryOp::Mul, cur_t, pow_t)?;
                    let mono_r = self.constant(mul_laws.int_mul_le_mono_right);
                    let ord_raw = if cur_lower {
                        self.arena
                            .apply_arguments(mono_r, &[cur_val_t, cur_t, d_t, z_le_d, cur_ev])
                    } else {
                        self.arena
                            .apply_arguments(mono_r, &[cur_t, cur_val_t, d_t, z_le_d, cur_ev])
                    };
                    let val_eq = self.rem_eval_mul_big(&cur_val, &d_val)?;
                    let s1 = self.ord_subst(
                        false, cur_lower, val_mul_d, next_val_t, cur_mul_d, val_eq, ord_raw,
                    )?;
                    let reversed_power_equality = self.symmetry(int, pow_t, d_t, pow_eq);
                    let mul_fn = self.constant(core.int_mul);
                    let eq_d_pow = {
                        let shifted_l = shift(&mut self.arena, cur_mul_d, 0, 2);
                        let shifted_c = shift(&mut self.arena, cur_t, 0, 2);
                        let v1 = self.var(1);
                        let right_operand = self.arena.apply_binary(mul_fn, shifted_c, v1);
                        let body = self.id(int, shifted_l, right_operand);
                        let base = self.refl(int, cur_mul_d);
                        self.id_elim(int, d_t, pow_t, reversed_power_equality, base, body)
                    };
                    let full_eq = self.transitivity(
                        int,
                        cur_mul_d,
                        cur_mul_pow,
                        next_t,
                        eq_d_pow,
                        step.eq_expr_next,
                    );
                    cur_ev = self.ord_subst(
                        false, !cur_lower, cur_mul_d, next_t, next_val_t, full_eq, s1,
                    )?;
                    cur_val = next_val;
                }
                ChainOp::ShiftRight(count) => {
                    if strict {
                        return Ok(None);
                    }
                    let (_, _, _, floor_div) = self.integer_floor_div_laws()?;
                    let (_, div_ops) = self.integer_div_ops()?;
                    let fd_fn = self.constant(div_ops.int_floor_div);
                    let (count_t, _, pow_eq) = self.pow2_binary_literal_eq(u64::from(count))?;
                    let d_val = BigInt::from_u64(1).shl_bits(count as usize);
                    let d_t = self.math_literal(d_val.clone())?;
                    let pow_t = self.pow2_term(count_t)?;
                    let Some(z_lt_d) = self.big_lt_numeral(&zero_big, &d_val)? else {
                        return Ok(None);
                    };
                    let k_val = cur_val.shr_bits(count as usize);
                    let k_t = self.math_literal(k_val.clone())?;
                    let fd_d = self.floor_div_term(cur_t, d_t)?;
                    let fd_pow = self.floor_div_term(cur_t, pow_t)?;
                    let fd_ord = if cur_lower {
                        let prod_val = k_val.mul(&d_val);
                        let prod_t = self.math_literal(prod_val.clone())?;
                        let kd_t = self.binary_terms(BinaryOp::Mul, k_t, d_t)?;
                        let mul_eq = self.rem_eval_mul_big(&k_val, &d_val)?;
                        let reversed_product_equality = self.symmetry(int, kd_t, prod_t, mul_eq);
                        let Some(prod_le_v) = self.big_le_numeral(&prod_val, &cur_val)? else {
                            return Ok(None);
                        };
                        let kd_le_v = self.ord_subst(
                            false,
                            true,
                            prod_t,
                            kd_t,
                            cur_val_t,
                            reversed_product_equality,
                            prod_le_v,
                        )?;
                        let kd_le_cur =
                            self.ord_trans(false, false, kd_t, cur_val_t, cur_t, kd_le_v, cur_ev)?;
                        let head = self.constant(floor_div.int_floor_div_lower);
                        self.arena
                            .apply_arguments(head, &[cur_t, d_t, k_t, z_lt_d, kd_le_cur])
                    } else {
                        let k1_val = k_val.add(&one_big);
                        let k1_t = self.math_literal(k1_val.clone())?;
                        let k_add_1 = self.binary_terms(BinaryOp::Add, k_t, one)?;
                        let prod_val = k1_val.mul(&d_val);
                        let prod_t = self.math_literal(prod_val.clone())?;
                        let k1d_t = self.binary_terms(BinaryOp::Mul, k1_t, d_t)?;
                        let kadd1_d_t = self.binary_terms(BinaryOp::Mul, k_add_1, d_t)?;
                        let Some(v_lt_prod) = self.big_lt_numeral(&cur_val, &prod_val)? else {
                            return Ok(None);
                        };
                        let cur_lt_prod = self
                            .ord_trans(false, true, cur_t, cur_val_t, prod_t, cur_ev, v_lt_prod)?;
                        let mul_eq = self.rem_eval_mul_big(&k1_val, &d_val)?;
                        let reversed_product_equality = self.symmetry(int, k1d_t, prod_t, mul_eq);
                        let cur_lt_k1d = self.ord_subst(
                            true,
                            false,
                            prod_t,
                            k1d_t,
                            cur_t,
                            reversed_product_equality,
                            cur_lt_prod,
                        )?;
                        let add1_eq = self.rem_eval_add_big(&k_val, &one_big)?;
                        let sym_add1 = self.symmetry(int, k_add_1, k1_t, add1_eq);
                        let mul_fn = self.constant(core.int_mul);
                        let eq_k1d = {
                            let shifted_l = shift(&mut self.arena, k1d_t, 0, 2);
                            let shifted_d = shift(&mut self.arena, d_t, 0, 2);
                            let v1 = self.var(1);
                            let right_operand = self.arena.apply_binary(mul_fn, v1, shifted_d);
                            let body = self.id(int, shifted_l, right_operand);
                            let base = self.refl(int, k1d_t);
                            self.id_elim(int, k1_t, k_add_1, sym_add1, base, body)
                        };
                        let cur_lt_kadd1_d = self
                            .ord_subst(true, false, k1d_t, kadd1_d_t, cur_t, eq_k1d, cur_lt_k1d)?;
                        let head = self.constant(floor_div.int_floor_div_upper);
                        self.arena
                            .apply_arguments(head, &[cur_t, d_t, k_t, z_lt_d, cur_lt_kadd1_d])
                    };
                    let reversed_power_equality = self.symmetry(int, pow_t, d_t, pow_eq);
                    let eq_d_pow = {
                        let shifted_l = shift(&mut self.arena, fd_d, 0, 2);
                        let shifted_c = shift(&mut self.arena, cur_t, 0, 2);
                        let v1 = self.var(1);
                        let right_operand = self.arena.apply_binary(fd_fn, shifted_c, v1);
                        let body = self.id(int, shifted_l, right_operand);
                        let base = self.refl(int, fd_d);
                        self.id_elim(int, d_t, pow_t, reversed_power_equality, base, body)
                    };
                    let full_eq =
                        self.transitivity(int, fd_d, fd_pow, next_t, eq_d_pow, step.eq_expr_next);
                    cur_ev =
                        self.ord_subst(false, !cur_lower, fd_d, next_t, k_t, full_eq, fd_ord)?;
                    cur_val = k_val;
                }
            }
            cur_term = step.next;
            cur_t = next_t;
        }

        if cur_term != witness.target || cur_lower != goal_lower {
            return Ok(None);
        }
        if cur_val == g_val && strict == goal_strict {
            return Ok(Some(cur_ev));
        }
        if strict == goal_strict {
            if goal_lower && g_val > cur_val || !goal_lower && cur_val > g_val {
                return Ok(None);
            }
        } else if !strict && goal_strict {
            if goal_lower && g_val >= cur_val || !goal_lower && cur_val >= g_val {
                return Ok(None);
            }
        } else if goal_lower && g_val > cur_val || !goal_lower && cur_val > g_val {
            return Ok(None);
        }
        let target_t = cur_t;
        let cur_val_t = self.math_literal(cur_val.clone())?;
        let g_t = self.fixed_scalar_term(goal_lit)?;
        if strict == goal_strict {
            if goal_lower {
                let Some(g_le_cur) = self.big_le_numeral(&g_val, &cur_val)? else {
                    return Ok(None);
                };
                Ok(Some(self.ord_trans(
                    false, strict, g_t, cur_val_t, target_t, g_le_cur, cur_ev,
                )?))
            } else {
                let Some(cur_le_g) = self.big_le_numeral(&cur_val, &g_val)? else {
                    return Ok(None);
                };
                Ok(Some(self.ord_trans(
                    strict, false, target_t, cur_val_t, g_t, cur_ev, cur_le_g,
                )?))
            }
        } else if !strict && goal_strict {
            if goal_lower {
                let Some(g_lt_cur) = self.big_lt_numeral(&g_val, &cur_val)? else {
                    return Ok(None);
                };
                Ok(Some(self.ord_trans(
                    true, false, g_t, cur_val_t, target_t, g_lt_cur, cur_ev,
                )?))
            } else {
                let Some(cur_lt_g) = self.big_lt_numeral(&cur_val, &g_val)? else {
                    return Ok(None);
                };
                Ok(Some(self.ord_trans(
                    false, true, target_t, cur_val_t, g_t, cur_ev, cur_lt_g,
                )?))
            }
        } else {
            // `strict && !goal_strict`
            let le_ev = if goal_lower {
                self.le_of_lt(cur_val_t, target_t, cur_ev)?
            } else {
                self.le_of_lt(target_t, cur_val_t, cur_ev)?
            };
            if cur_val == g_val {
                return Ok(Some(le_ev));
            }
            if goal_lower {
                let Some(g_le_cur) = self.big_le_numeral(&g_val, &cur_val)? else {
                    return Ok(None);
                };
                Ok(Some(self.ord_trans(
                    false, false, g_t, cur_val_t, target_t, g_le_cur, le_ev,
                )?))
            } else {
                let Some(cur_le_g) = self.big_le_numeral(&cur_val, &g_val)? else {
                    return Ok(None);
                };
                Ok(Some(self.ord_trans(
                    false, false, target_t, cur_val_t, g_t, le_ev, cur_le_g,
                )?))
            }
        }
    }
}
