// Derives `IntegerMultipleRemainder` by normalizing the dividend as a
// polynomial over `Int`, eliminating disjunctive divisibility premises, and
// factoring every monomial as a multiple of the literal divisor.

use super::*;

type VarKey = (IntegerType, ValueId);
type Monomial = Vec<VarKey>;
type Poly = Vec<(Monomial, BigInt)>;

/// Flat key/value table for variables known divisible by the current divisor.
/// Replaces `BTreeMap<VarKey, (TermHandle, TermHandle)>` with contiguous
/// zero-node-allocation storage over the small active variable set.
struct KnownDivisible {
    entries: Vec<(VarKey, TermHandle, TermHandle)>,
}

impl KnownDivisible {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    fn with_capacity(cap: usize) -> Self {
        Self {
            entries: Vec::with_capacity(cap),
        }
    }

    fn insert_if_absent(&mut self, key: VarKey, value_type: TermHandle, ev: TermHandle) {
        if !self
            .entries
            .iter()
            .any(|(entry_key, _, _)| *entry_key == key)
        {
            self.entries.push((key, value_type, ev));
        }
    }

    fn insert_or_replace(&mut self, key: VarKey, value_type: TermHandle, ev: TermHandle) {
        if let Some(slot) = self
            .entries
            .iter_mut()
            .find(|(entry_key, _, _)| *entry_key == key)
        {
            slot.1 = value_type;
            slot.2 = ev;
        } else {
            self.entries.push((key, value_type, ev));
        }
    }

    fn get_entry(&self, key: VarKey) -> Option<(VarKey, (TermHandle, TermHandle))> {
        self.entries
            .iter()
            .find(|(entry_key, _, _)| *entry_key == key)
            .map(|&(entry_key, ty, ev)| (entry_key, (ty, ev)))
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    fn iter(&self) -> std::slice::Iter<'_, (VarKey, TermHandle, TermHandle)> {
        self.entries.iter()
    }
}

struct MultipleContext<'a> {
    defs: &'a [(Proposition, TermHandle)],
    math_eqs: &'a [(&'a Proposition, TermHandle)],
    divisor_big: BigInt,
    divisor_lit: TermHandle,
    divisor_sign_ev: TermHandle,
    divisor_positive: bool,
    int: TermHandle,
    zero: TermHandle,
    one: TermHandle,
}

impl Denotation {
    fn mr_app1(&mut self, declaration: u32, term_handle: TermHandle) -> TermHandle {
        let head = self.constant(declaration);
        self.app(head, term_handle)
    }

    fn mr_app2(&mut self, declaration: u32, a: TermHandle, b: TermHandle) -> TermHandle {
        let head = self.constant(declaration);
        self.arena.apply_binary(head, a, b)
    }

    fn mr_apps(&mut self, declaration: u32, arguments: &[TermHandle]) -> TermHandle {
        let head = self.constant(declaration);
        self.arena.apply_arguments(head, arguments)
    }

    fn mr_id_elim(
        &mut self,
        motive: TermHandle,
        base: TermHandle,
        endpoint: TermHandle,
        proof: TermHandle,
    ) -> TermHandle {
        self.arena.insert(Term::IdElim {
            motive,
            base,
            endpoint,
            proof,
        })
    }

    fn orient_eq_type(
        &mut self,
        eq_ty: TermHandle,
        want_lhs: TermHandle,
        want_rhs: TermHandle,
        ev: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        match self.arena.get(eq_ty) {
            Term::Id { left, right, .. } if left == want_lhs && right == want_rhs => Ok(ev),
            Term::Id { ty, left, right } if left == want_rhs && right == want_lhs => {
                Ok(self.symmetry(ty, left, right, ev))
            }
            Term::Dummy
            | Term::Variable(_)
            | Term::Sort(_)
            | Term::Pi { .. }
            | Term::Lambda { .. }
            | Term::Apply { .. }
            | Term::Sigma { .. }
            | Term::Pair { .. }
            | Term::Fst { .. }
            | Term::Snd { .. }
            | Term::Two
            | Term::TwoZero
            | Term::TwoOne
            | Term::CaseTwo { .. }
            | Term::Id { .. }
            | Term::Refl { .. }
            | Term::IdElim { .. }
            | Term::Empty
            | Term::EmptyElim { .. }
            | Term::Squash { .. }
            | Term::SquashIntro { .. }
            | Term::SquashElim { .. }
            | Term::Box { .. }
            | Term::BoxIntro { .. }
            | Term::BoxElim { .. }
            | Term::Constant { .. } => Err(BoundedDenotationError::Unsupported(
                "unexpected equality orientation",
            )),
        }
    }

    /// Derive `result <= 0` or `0 <= result` for `AcceptedProofRule::IntegerMultipleRemainder`
    /// by normalizing the dividend polynomial in the checked integer ring and applying
    /// `int_rem_mul_zero_pos` / `int_rem_mul_zero_neg`.
    pub(super) fn multiple_remainder_evidence(
        &mut self,
        root_bound: &Proposition,
        root_ev: TermHandle,
        witness: &IntegerAffineWitness,
        defs: &[(Proposition, TermHandle)],
        goal: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let goal_is_upper = match goal {
            Proposition::LessOrEqual(left_term, _) if left_term == &witness.target => true,
            Proposition::LessOrEqual(_, right_term) if right_term == &witness.target => false,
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
        let (scalar_type, dividend, divisor, result_def_eq, upper_slot) = match &witness.target {
            ScalarTerm::ExactIntegerRemainder {
                scalar_type,
                left,
                right,
            } => (
                *scalar_type,
                left.as_ref(),
                right.as_ref(),
                None,
                defs.len(),
            ),
            ScalarTerm::Value { .. } => {
                let Some((
                    def_prop @ Proposition::Equal(
                        result,
                        ScalarTerm::ExactIntegerRemainder {
                            scalar_type,
                            left,
                            right,
                        },
                    ),
                    def_eq,
                )) = defs.last()
                else {
                    return Ok(None);
                };
                if result != &witness.target {
                    return Ok(None);
                }
                (
                    *scalar_type,
                    left.as_ref(),
                    right.as_ref(),
                    Some((def_prop, *def_eq)),
                    defs.len() - 1,
                )
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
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

        let (divisor_val, divisor_eq, divisor_lit) = match divisor {
            ScalarTerm::Integer {
                scalar_type: actual,
                value,
            } if *actual == scalar_type => (*value, None, self.fixed_scalar_term(divisor)?),
            ScalarTerm::Value { .. } => {
                let Some((
                    def_prop @ Proposition::Equal(
                        _,
                        lit_term @ ScalarTerm::Integer {
                            scalar_type: actual,
                            value,
                        },
                    ),
                    eq,
                )) = defs[..upper_slot].iter().find(
                    |(premise, _)| matches!(premise, Proposition::Equal(lhs, _) if lhs == divisor),
                )
                else {
                    return Ok(None);
                };
                if *actual != scalar_type {
                    return Ok(None);
                }
                let lit_h = self.fixed_scalar_term(lit_term)?;
                let div_h = self.fixed_scalar_term(divisor)?;
                let eq_ty = self.denote(def_prop)?;
                let oriented = self.orient_eq_type(eq_ty, div_h, lit_h, *eq)?;
                (*value, Some(oriented), lit_h)
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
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

        if matches!(
            divisor_val,
            IntegerValue::Signed(0) | IntegerValue::Unsigned(0)
        ) {
            return Ok(None);
        }
        let divisor_big = unbounded_integer(divisor_val);
        let divisor_positive = !divisor_big.is_negative();
        let Some(divisor_sign_ev) = (if divisor_positive {
            self.integer_le_numeral(IntegerValue::Unsigned(1), divisor_val)?
        } else {
            self.integer_le_numeral(divisor_val, IntegerValue::Signed(-1))?
        }) else {
            return Ok(None);
        };

        // Ensure checked order, multiplication, and division laws are emitted up front.
        let _ = self.integer_div_laws()?;
        let int = self.integer_constant()?;
        let zero = self.binary_term(false, 0)?;
        let one = self.binary_term(false, 1)?;

        let mut known_divisible = KnownDivisible::new();
        let mut disjs: Vec<(Vec<VarKey>, Vec<TermHandle>, TermHandle)> = Vec::new();
        let mut math_eqs: Vec<(&Proposition, TermHandle)> = Vec::new();
        self.collect_multiple_premises(
            root_bound,
            root_ev,
            scalar_type,
            divisor_val,
            &mut known_divisible,
            &mut disjs,
            &mut math_eqs,
        )?;

        let context = MultipleContext {
            defs,
            math_eqs: &math_eqs,
            divisor_big,
            divisor_lit,
            divisor_sign_ev,
            divisor_positive,
            int,
            zero,
            one,
        };

        let mut active_math = vec![false; math_eqs.len()];
        let Some((poly, eq_poly)) =
            self.expand_scalar_poly(dividend, upper_slot, &mut active_math, &context)?
        else {
            return Ok(None);
        };

        let dividend_term = self.fixed_scalar_term(dividend)?;
        let divisor_term = self.fixed_scalar_term(divisor)?;
        let target_term = self.fixed_scalar_term(&witness.target)?;
        let result_def_eq = match result_def_eq {
            Some((def_prop, def_eq)) => {
                let (_, _, _, div_ops, _) = self.integer_div_laws()?;
                let rem_head = self.constant(div_ops.int_rem);
                let rem_actual = self
                    .arena
                    .apply_binary(rem_head, dividend_term, divisor_term);
                let eq_ty = self.denote(def_prop)?;
                Some(self.orient_eq_type(eq_ty, target_term, rem_actual, def_eq)?)
            }
            None => None,
        };
        let goal_type = self.denote(goal)?;
        let disj_refs: Vec<(&[VarKey], &[TermHandle], TermHandle)> = disjs
            .iter()
            .map(|(ks, ts, step_ev)| (ks.as_slice(), ts.as_slice(), *step_ev))
            .collect();

        self.discharge_multiple_disjs(
            &context,
            &poly,
            dividend_term,
            divisor_term,
            target_term,
            goal_type,
            goal_is_upper,
            eq_poly,
            divisor_eq,
            result_def_eq,
            &known_divisible,
            &disj_refs,
        )
    }

    fn collect_multiple_premises<'a>(
        &mut self,
        root_bound: &'a Proposition,
        root_ev: TermHandle,
        scalar_type: IntegerType,
        divisor_val: IntegerValue,
        known: &mut KnownDivisible,
        disjs: &mut Vec<(Vec<VarKey>, Vec<TermHandle>, TermHandle)>,
        math_eqs: &mut Vec<(&'a Proposition, TermHandle)>,
    ) -> Result<(), BoundedDenotationError> {
        if matches!(root_bound, Proposition::Truth) {
            return Ok(());
        }
        let parts: &[Proposition] = match root_bound {
            Proposition::Conjunction(parts) if !parts.is_empty() => parts.as_slice(),
            single @ Proposition::Truth
            | single @ Proposition::Falsehood
            | single @ Proposition::Atom(_)
            | single @ Proposition::CpuSupports(_)
            | single @ Proposition::Equal(..)
            | single @ Proposition::LessThan(..)
            | single @ Proposition::LessOrEqual(..)
            | single @ Proposition::IntegerMathEqual(..)
            | single @ Proposition::IntegerMathLessThan(..)
            | single @ Proposition::IntegerMathLessOrEqual(..)
            | single @ Proposition::IeeeFloatComparison { .. }
            | single @ Proposition::ScalarIeeeFloatComparison { .. }
            | single @ Proposition::StructuralCaseMembership { .. }
            | single @ Proposition::Conjunction(_)
            | single @ Proposition::Disjunction(_)
            | single @ Proposition::Implication { .. }
            | single @ Proposition::ContentConservation(_)
            | single @ Proposition::FloatIntegerConversion(_)
            | single @ Proposition::IeeeFloatIntegerExact { .. }
            | single @ Proposition::IntegerIeeeFloatExact { .. }
            | single @ Proposition::DeclarationIdentity(_)
            | single @ Proposition::IsMere(_)
            | single @ Proposition::Squash(_)
            | single @ Proposition::Boxed(_)
            | single @ Proposition::Universal { .. }
            | single @ Proposition::PortWritten { .. }
            | single @ Proposition::ModelSpecificWritten { .. } => std::slice::from_ref(single),
        };
        let mut current_ev = root_ev;
        for (part_index, prop) in parts.iter().enumerate() {
            let ev = if part_index + 1 < parts.len() {
                let head = self.fst(current_ev);
                current_ev = self.snd(current_ev);
                head
            } else {
                current_ev
            };
            if matches!(prop, Proposition::IntegerMathEqual(..)) {
                math_eqs.push((prop, ev));
            } else if let Some(key) = match_factor_divisible_prop(prop, scalar_type, divisor_val) {
                let value_type = self.denote(prop)?;
                known.insert_if_absent(key, value_type, ev);
            } else if let Proposition::Disjunction(alts) = prop
                && alts.len() >= 2
            {
                let mut keys = Vec::with_capacity(alts.len());
                let mut types = Vec::with_capacity(alts.len());
                let mut all_match = true;
                for alt in alts {
                    if let Some(key) = match_factor_divisible_prop(alt, scalar_type, divisor_val) {
                        keys.push(key);
                        types.push(self.denote(alt)?);
                    } else {
                        all_match = false;
                        break;
                    }
                }
                if all_match {
                    disjs.push((keys, types, ev));
                }
            }
        }
        Ok(())
    }

    fn discharge_multiple_disjs(
        &mut self,
        context: &MultipleContext<'_>,
        poly: &Poly,
        dividend_term: TermHandle,
        divisor_term: TermHandle,
        target_term: TermHandle,
        goal_type: TermHandle,
        goal_is_upper: bool,
        eq_poly: TermHandle,
        divisor_eq: Option<TermHandle>,
        result_def_eq: Option<TermHandle>,
        known: &KnownDivisible,
        disjs: &[(&[VarKey], &[TermHandle], TermHandle)],
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if let Some((&(keys, tys, scrutinee), rest_disjs)) = disjs.split_first() {
            return self.eliminate_factor_disjunction(
                context,
                poly,
                dividend_term,
                divisor_term,
                target_term,
                goal_type,
                goal_is_upper,
                eq_poly,
                divisor_eq,
                result_def_eq,
                known,
                keys,
                tys,
                scrutinee,
                rest_disjs,
            );
        }

        let Some((factor_k, poly_eq_kd)) = self.factor_poly_multiple(poly, known, context)? else {
            return Ok(None);
        };
        let eval_poly_t = self.eval_poly(poly, context)?;
        let kd = self.binary_terms(BinaryOp::Mul, factor_k, context.divisor_lit)?;
        let divd_eq_kd = self.transitivity(
            context.int,
            dividend_term,
            eval_poly_t,
            kd,
            eq_poly,
            poly_eq_kd,
        );

        let (_, order, _, div_ops, div_laws) = self.integer_div_laws()?;
        let rem_head = self.constant(div_ops.int_rem);
        let rem_divd_lit = self
            .arena
            .apply_binary(rem_head, dividend_term, context.divisor_lit);
        let rem_kd_lit = self.arena.apply_binary(rem_head, kd, context.divisor_lit);
        let rem_cong = self.cong_rem_left(
            context.int,
            rem_head,
            context.divisor_lit,
            dividend_term,
            kd,
            divd_eq_kd,
        );
        let rem_zero_declaration = if context.divisor_positive {
            div_laws.int_rem_mul_zero_pos
        } else {
            div_laws.int_rem_mul_zero_neg
        };
        let rem_kd_zero = self.mr_apps(
            rem_zero_declaration,
            &[factor_k, context.divisor_lit, context.divisor_sign_ev],
        );
        let mut rem_eq_zero = self.transitivity(
            context.int,
            rem_divd_lit,
            rem_kd_lit,
            context.zero,
            rem_cong,
            rem_kd_zero,
        );

        let rem_actual = self
            .arena
            .apply_binary(rem_head, dividend_term, divisor_term);
        if let Some(d_eq) = divisor_eq {
            let cong_d = self.cong_rem_right(
                context.int,
                rem_head,
                dividend_term,
                divisor_term,
                context.divisor_lit,
                d_eq,
            );
            rem_eq_zero = self.transitivity(
                context.int,
                rem_actual,
                rem_divd_lit,
                context.zero,
                cong_d,
                rem_eq_zero,
            );
        }

        let target_eq_zero = if let Some(def_eq) = result_def_eq {
            self.transitivity(
                context.int,
                target_term,
                rem_actual,
                context.zero,
                def_eq,
                rem_eq_zero,
            )
        } else {
            rem_eq_zero
        };

        let result_ev = if goal_is_upper {
            self.mr_apps(
                order.int_eq_to_le,
                &[target_term, context.zero, target_eq_zero],
            )
        } else {
            let sym_eq = self.symmetry(context.int, target_term, context.zero, target_eq_zero);
            self.mr_apps(order.int_eq_to_le, &[context.zero, target_term, sym_eq])
        };
        Ok(Some(result_ev))
    }

    fn eliminate_factor_disjunction(
        &mut self,
        context: &MultipleContext<'_>,
        poly: &Poly,
        dividend_term: TermHandle,
        divisor_term: TermHandle,
        target_term: TermHandle,
        goal_type: TermHandle,
        goal_is_upper: bool,
        eq_poly: TermHandle,
        divisor_eq: Option<TermHandle>,
        result_def_eq: Option<TermHandle>,
        known: &KnownDivisible,
        keys: &[VarKey],
        types: &[TermHandle],
        scrutinee: TermHandle,
        rest_disjs: &[(&[VarKey], &[TermHandle], TermHandle)],
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let shift1 =
            |den: &mut Self, h: TermHandle| mathematical_kernel::shift(&mut den.arena, h, 0, 1);

        let first_type = types[0];
        let rest_type = if types.len() == 2 {
            types[1]
        } else {
            self.disjunction_terms(types[1..].to_vec())
        };

        let mut known_0 = KnownDivisible::with_capacity(known.len() + 1);
        for &(k, ty, v) in known.iter() {
            known_0.insert_or_replace(k, ty, shift1(self, v));
        }
        known_0.insert_or_replace(keys[0], types[0], self.var(0));
        let rest_disjs_0: Vec<(&[VarKey], &[TermHandle], TermHandle)> = rest_disjs
            .iter()
            .map(|&(ks, ts, step_ev)| (ks, ts, shift1(self, step_ev)))
            .collect();
        let eq_poly_0 = shift1(self, eq_poly);
        let divisor_eq_0 = divisor_eq.map(|eq_ev| shift1(self, eq_ev));
        let result_def_eq_0 = result_def_eq.map(|eq_ev| shift1(self, eq_ev));
        let Some(body_0) = self.discharge_multiple_disjs(
            context,
            poly,
            dividend_term,
            divisor_term,
            target_term,
            goal_type,
            goal_is_upper,
            eq_poly_0,
            divisor_eq_0,
            result_def_eq_0,
            &known_0,
            &rest_disjs_0,
        )?
        else {
            return Ok(None);
        };
        let zero_branch = self.lam(first_type, body_0);

        let mut known_1 = KnownDivisible::with_capacity(known.len() + 1);
        for &(k, ty, v) in known.iter() {
            known_1.insert_or_replace(k, ty, shift1(self, v));
        }
        let rest_disjs_1: Vec<(&[VarKey], &[TermHandle], TermHandle)> = rest_disjs
            .iter()
            .map(|&(ks, ts, step_ev)| (ks, ts, shift1(self, step_ev)))
            .collect();
        let eq_poly_1 = shift1(self, eq_poly);
        let divisor_eq_1 = divisor_eq.map(|eq_ev| shift1(self, eq_ev));
        let result_def_eq_1 = result_def_eq.map(|eq_ev| shift1(self, eq_ev));
        let body_1 = if keys.len() == 2 {
            known_1.insert_or_replace(keys[1], types[1], self.var(0));
            let Some(branch_body) = self.discharge_multiple_disjs(
                context,
                poly,
                dividend_term,
                divisor_term,
                target_term,
                goal_type,
                goal_is_upper,
                eq_poly_1,
                divisor_eq_1,
                result_def_eq_1,
                &known_1,
                &rest_disjs_1,
            )?
            else {
                return Ok(None);
            };
            branch_body
        } else {
            let tail_scrutinee = self.var(0);
            let Some(branch_body) = self.eliminate_factor_disjunction(
                context,
                poly,
                dividend_term,
                divisor_term,
                target_term,
                goal_type,
                goal_is_upper,
                eq_poly_1,
                divisor_eq_1,
                result_def_eq_1,
                &known_1,
                &keys[1..],
                &types[1..],
                tail_scrutinee,
                &rest_disjs_1,
            )?
            else {
                return Ok(None);
            };
            branch_body
        };
        let one_branch = self.lam(rest_type, body_1);
        Ok(Some(self.tagged_sum_elim(
            first_type,
            rest_type,
            scrutinee,
            zero_branch,
            one_branch,
            goal_type,
        )))
    }

    // ========================================================================
    // Checked polynomial ring normalizer over Int
    // ========================================================================

    fn var_term(&mut self, key: VarKey) -> Result<TermHandle, BoundedDenotationError> {
        self.math_term(&IntegerMathTerm::MathValue {
            source_type: key.0,
            value: key.1,
        })
    }

    fn eval_monomial(
        &mut self,
        variable_key: &[VarKey],
    ) -> Result<TermHandle, BoundedDenotationError> {
        let mut iter = variable_key.iter().rev();
        let &last = iter.next().expect("non-empty monomial");
        let mut accumulator = self.var_term(last)?;
        for &var_key in iter {
            let vt = self.var_term(var_key)?;
            accumulator = self.binary_terms(BinaryOp::Mul, vt, accumulator)?;
        }
        Ok(accumulator)
    }

    fn eval_term(
        &mut self,
        variable_key: &[VarKey],
        big_int: &BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let ct = self.math_literal(big_int.clone())?;
        if variable_key.is_empty() {
            Ok(ct)
        } else {
            let mt = self.eval_monomial(variable_key)?;
            self.binary_terms(BinaryOp::Mul, ct, mt)
        }
    }

    fn eval_poly(
        &mut self,
        poly: &[(Monomial, BigInt)],
        context: &MultipleContext<'_>,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if poly.is_empty() {
            return Ok(context.zero);
        }
        let mut iter = poly.iter().rev();
        let (last_m, last_c) = iter.next().expect("non-empty poly");
        let mut accumulator = self.eval_term(last_m, last_c)?;
        for (m, c) in iter {
            let tt = self.eval_term(m, c)?;
            accumulator = self.binary_terms(BinaryOp::Add, tt, accumulator)?;
        }
        Ok(accumulator)
    }

    fn int_add_cong(
        &mut self,
        int: TermHandle,
        a1: TermHandle,
        a2: TermHandle,
        b1: TermHandle,
        b2: TermHandle,
        ea: TermHandle,
        eb: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let add_pos = self.binary_op_position(BinaryOp::Add)?;
        let add_h = self.constant(add_pos);
        let start = self.arena.apply_binary(add_h, a1, b1);
        let (_, eq) = self.source_binary_congruence(int, add_h, start, a1, b1, a2, ea, b2, eb)?;
        Ok(eq)
    }

    fn int_mul_cong(
        &mut self,
        int: TermHandle,
        a1: TermHandle,
        a2: TermHandle,
        b1: TermHandle,
        b2: TermHandle,
        ea: TermHandle,
        eb: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let mul_pos = self.binary_op_position(BinaryOp::Mul)?;
        let mul_h = self.constant(mul_pos);
        let start = self.arena.apply_binary(mul_h, a1, b1);
        let (_, eq) = self.source_binary_congruence(int, mul_h, start, a1, b1, a2, ea, b2, eb)?;
        Ok(eq)
    }

    fn int_neg_cong(
        &mut self,
        int: TermHandle,
        a1: TermHandle,
        a2: TermHandle,
        ea: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let core = self.ensure_integer_order_laws()?.0;
        let neg_h = self.constant(core.int_neg);
        let f_a1 = self.app(neg_h, a1);
        let v0 = self.var(0);
        let v1 = self.var(1);
        let f_v1 = self.app(neg_h, v1);
        let inner = self.id(int, f_a1, f_v1);
        let dom = self.id(int, a1, v0);
        let inner_lam = self.lam(dom, inner);
        let motive = self.lam(int, inner_lam);
        let base = self.refl(int, f_a1);
        Ok(self.mr_id_elim(motive, base, a2, ea))
    }

    fn cong_rem_left(
        &mut self,
        int: TermHandle,
        rem_h: TermHandle,
        term_handle: TermHandle,
        a1: TermHandle,
        a2: TermHandle,
        ea: TermHandle,
    ) -> TermHandle {
        let f_a1 = self.arena.apply_binary(rem_h, a1, term_handle);
        let v0 = self.var(0);
        let v1 = self.var(1);
        let f_v1 = self.arena.apply_binary(rem_h, v1, term_handle);
        let inner = self.id(int, f_a1, f_v1);
        let dom = self.id(int, a1, v0);
        let inner_lam = self.lam(dom, inner);
        let motive = self.lam(int, inner_lam);
        let base = self.refl(int, f_a1);
        self.mr_id_elim(motive, base, a2, ea)
    }

    fn cong_rem_right(
        &mut self,
        int: TermHandle,
        rem_h: TermHandle,
        term_handle: TermHandle,
        d1: TermHandle,
        d2: TermHandle,
        ed: TermHandle,
    ) -> TermHandle {
        let f_d1 = self.arena.apply_binary(rem_h, term_handle, d1);
        let v0 = self.var(0);
        let v1 = self.var(1);
        let f_v1 = self.arena.apply_binary(rem_h, term_handle, v1);
        let inner = self.id(int, f_d1, f_v1);
        let dom = self.id(int, d1, v0);
        let inner_lam = self.lam(dom, inner);
        let motive = self.lam(int, inner_lam);
        let base = self.refl(int, f_d1);
        self.mr_id_elim(motive, base, d2, ed)
    }

    fn numeral_neg_eq(
        &mut self,
        big_int: &BigInt,
        context: &MultipleContext<'_>,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        if big_int.is_zero() {
            return Ok(self.constant(order.int_negate_zero));
        }
        let neg_c = big_int.negate();
        let res_t = self.math_literal(neg_c.clone())?;
        if closed_predicates::PredicateBudget::admits_literal_bits(big_int.bit_length()) {
            if !big_int.is_negative() {
                return Ok(self.refl(context.int, res_t));
            }
            return Ok(self.mr_app1(order.int_neg_neg, res_t));
        }
        let ct = self.math_literal(big_int.clone())?;
        let neg_ct = self.mr_app1(core.int_neg, ct);
        let sub_0_c = self.binary_terms(BinaryOp::Sub, context.zero, ct)?;
        let e1 = self.mr_app1(order.int_add_zero_left, neg_ct);
        let e1_sym = self.symmetry(context.int, sub_0_c, neg_ct, e1);
        let Some(e2) = self.numeral_binary_equation_big(
            BinaryOp::Sub,
            BigInt::zero(),
            big_int.clone(),
            neg_c,
            context.zero,
            ct,
            res_t,
        )?
        else {
            return Err(BoundedDenotationError::Unsupported("numeral negation"));
        };
        Ok(self.transitivity(context.int, neg_ct, sub_0_c, res_t, e1_sym, e2))
    }

    fn numeral_add_eq(
        &mut self,
        a: &BigInt,
        b: &BigInt,
        context: &MultipleContext<'_>,
    ) -> Result<(BigInt, TermHandle), BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        if a.is_zero() {
            let bt = self.math_literal(b.clone())?;
            return Ok((b.clone(), self.mr_app1(order.int_add_zero_left, bt)));
        }
        if b.is_zero() {
            let at = self.math_literal(a.clone())?;
            return Ok((a.clone(), self.mr_app1(order.int_add_zero_right, at)));
        }
        let sum = a.add(b);
        let (at, bt) = (self.math_literal(a.clone())?, self.math_literal(b.clone())?);
        if sum.is_zero() {
            let neg_a_eq_b = self.numeral_neg_eq(a, context)?;
            let neg_at = self.mr_app1(core.int_neg, at);
            let b_eq_neg_a = self.symmetry(context.int, neg_at, bt, neg_a_eq_b);
            let refl_a = self.refl(context.int, at);
            let e1 = self.int_add_cong(context.int, at, at, bt, neg_at, refl_a, b_eq_neg_a)?;
            let e2 = self.mr_app1(order.int_add_neg_right, at);
            let left_operand = self.binary_terms(BinaryOp::Add, at, bt)?;
            let mid = self.binary_terms(BinaryOp::Add, at, neg_at)?;
            return Ok((
                sum,
                self.transitivity(context.int, left_operand, mid, context.zero, e1, e2),
            ));
        }
        let st = self.math_literal(sum.clone())?;
        let Some(eq) = self.numeral_binary_equation_big(
            BinaryOp::Add,
            a.clone(),
            b.clone(),
            sum.clone(),
            at,
            bt,
            st,
        )?
        else {
            return Err(BoundedDenotationError::Unsupported("numeral addition"));
        };
        Ok((sum, eq))
    }

    fn numeral_mul_eq(
        &mut self,
        a: &BigInt,
        b: &BigInt,
    ) -> Result<(BigInt, TermHandle), BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        if a.is_zero() {
            let bt = self.math_literal(b.clone())?;
            return Ok((BigInt::zero(), self.mr_app1(mul.int_mul_zero_left, bt)));
        }
        if b.is_zero() {
            let at = self.math_literal(a.clone())?;
            return Ok((BigInt::zero(), self.mr_app1(mul.int_mul_zero_right, at)));
        }
        if !a.is_negative() && a.bit_length() == 1 {
            let bt = self.math_literal(b.clone())?;
            return Ok((b.clone(), self.mr_app1(mul.int_mul_one_left, bt)));
        }
        if !b.is_negative() && b.bit_length() == 1 {
            let at = self.math_literal(a.clone())?;
            return Ok((a.clone(), self.mr_app1(mul.int_mul_one_right, at)));
        }
        let prod = a.mul(b);
        let (at, bt, pt) = (
            self.math_literal(a.clone())?,
            self.math_literal(b.clone())?,
            self.math_literal(prod.clone())?,
        );
        let Some(eq) = self.numeral_binary_equation_big(
            BinaryOp::Mul,
            a.clone(),
            b.clone(),
            prod.clone(),
            at,
            bt,
            pt,
        )?
        else {
            return Err(BoundedDenotationError::Unsupported(
                "numeral multiplication",
            ));
        };
        Ok((prod, eq))
    }

    fn expand_var_poly(
        &mut self,
        value_type: IntegerType,
        id: ValueId,
        upper_slot: usize,
        active_math: &mut [bool],
        context: &MultipleContext<'_>,
    ) -> Result<Option<(Poly, TermHandle)>, BoundedDenotationError> {
        let scalar = ScalarTerm::value(id, ScalarType::Integer(value_type));
        if let Some((slot, (def_prop @ Proposition::Equal(_, rhs), def_eq))) =
            context.defs[..upper_slot].iter().enumerate().find(
                |(_, (premise, _))| matches!(premise, Proposition::Equal(lhs, _) if lhs == &scalar),
            )
        {
            let Some((poly, rhs_eq)) = self.expand_scalar_poly(rhs, slot, active_math, context)?
            else {
                return Ok(None);
            };
            let vt = self.fixed_scalar_term(&scalar)?;
            let rt = self.fixed_scalar_term(rhs)?;
            let eq_ty = self.denote(def_prop)?;
            let oriented_def = self.orient_eq_type(eq_ty, vt, rt, *def_eq)?;
            let pt = self.eval_poly(&poly, context)?;
            return Ok(Some((
                poly,
                self.transitivity(context.int, vt, rt, pt, oriented_def, rhs_eq),
            )));
        }
        let math_value = IntegerMathTerm::MathValue {
            source_type: value_type,
            value: id,
        };
        for (slot, &(eq_prop, eq_ev)) in context.math_eqs.iter().enumerate() {
            if active_math[slot] {
                continue;
            }
            let Proposition::IntegerMathEqual(left, right) = eq_prop else {
                continue;
            };
            let other = if left == &math_value && right != &math_value {
                right
            } else if right == &math_value && left != &math_value {
                left
            } else {
                continue;
            };
            active_math[slot] = true;
            let expanded = self.expand_math_poly(other, upper_slot, active_math, context)?;
            active_math[slot] = false;
            let Some((poly, rhs_eq)) = expanded else {
                return Ok(None);
            };
            let vt = self.var_term((value_type, id))?;
            let rt = self.math_term(other)?;
            let eq_ty = self.denote(eq_prop)?;
            let oriented_def = self.orient_eq_type(eq_ty, vt, rt, eq_ev)?;
            let pt = self.eval_poly(&poly, context)?;
            return Ok(Some((
                poly,
                self.transitivity(context.int, vt, rt, pt, oriented_def, rhs_eq),
            )));
        }
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let key = (value_type, id);
        let vt = self.var_term(key)?;
        let poly = vec![(vec![key], BigInt::from_u64(1))];
        let one_v = self.binary_terms(BinaryOp::Mul, context.one, vt)?;
        let one_eq = self.mr_app1(mul.int_mul_one_left, vt);
        let eq = self.symmetry(context.int, one_v, vt, one_eq);
        Ok(Some((poly, eq)))
    }

    fn expand_math_poly(
        &mut self,
        term: &IntegerMathTerm,
        upper_slot: usize,
        active_math: &mut [bool],
        context: &MultipleContext<'_>,
    ) -> Result<Option<(Poly, TermHandle)>, BoundedDenotationError> {
        let (core, _, _) = self.ensure_integer_mul_laws()?;
        if !matches!(term, IntegerMathTerm::Embed(_))
            && let Some(constant) = eval_closed_math(term)?
        {
            return if constant.is_zero() {
                Ok(Some((Vec::new(), self.refl(context.int, context.zero))))
            } else {
                let ct = self.math_literal(constant.clone())?;
                Ok(Some((
                    vec![(Vec::new(), constant)],
                    self.refl(context.int, ct),
                )))
            };
        }
        match term {
            IntegerMathTerm::MathValue { source_type, value } => {
                self.expand_var_poly(*source_type, *value, upper_slot, active_math, context)
            }
            IntegerMathTerm::IntegerLiteral(literal) => {
                let constant = crate::integer_rules::closed_integer::big_integer_literal(*literal);
                if constant.is_zero() {
                    Ok(Some((Vec::new(), self.refl(context.int, context.zero))))
                } else {
                    let ct = self.math_literal(constant.clone())?;
                    Ok(Some((
                        vec![(Vec::new(), constant)],
                        self.refl(context.int, ct),
                    )))
                }
            }
            IntegerMathTerm::Embed(scalar) => {
                self.expand_scalar_poly(scalar, upper_slot, active_math, context)
            }
            IntegerMathTerm::Add(left, right) => {
                if ClosedIntegerEvaluator::default()
                    .evaluate_closed(left)
                    .is_err()
                    || ClosedIntegerEvaluator::default()
                        .evaluate_closed(right)
                        .is_err()
                {
                    return Ok(None);
                }
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_math_poly(left, upper_slot, active_math, context)?,
                    self.expand_math_poly(right, upper_slot, active_math, context)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (self.math_term(left)?, self.math_term(right)?);
                let (lpt, rpt) = (self.eval_poly(&lp, context)?, self.eval_poly(&rp, context)?);
                let cong = self.int_add_cong(context.int, lt, lpt, rt, rpt, le, re)?;
                let (sum, sum_eq) = self.poly_add(&lp, &rp, context)?;
                let st = self.eval_poly(&sum, context)?;
                let left_operand = self.binary_terms(BinaryOp::Add, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Add, lpt, rpt)?;
                Ok(Some((
                    sum,
                    self.transitivity(context.int, left_operand, mid, st, cong, sum_eq),
                )))
            }
            IntegerMathTerm::Subtract(left, right) => {
                if ClosedIntegerEvaluator::default()
                    .evaluate_closed(left)
                    .is_err()
                    || ClosedIntegerEvaluator::default()
                        .evaluate_closed(right)
                        .is_err()
                {
                    return Ok(None);
                }
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_math_poly(left, upper_slot, active_math, context)?,
                    self.expand_math_poly(right, upper_slot, active_math, context)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (self.math_term(left)?, self.math_term(right)?);
                let (lpt, rpt) = (self.eval_poly(&lp, context)?, self.eval_poly(&rp, context)?);
                let neg_rt = self.mr_app1(core.int_neg, rt);
                let neg_rpt = self.mr_app1(core.int_neg, rpt);
                let neg_re = self.int_neg_cong(context.int, rt, rpt, re)?;
                let (neg_rp, neg_rp_eq) = self.poly_neg(&rp, context)?;
                let neg_rp_t = self.eval_poly(&neg_rp, context)?;
                let neg_r_full =
                    self.transitivity(context.int, neg_rt, neg_rpt, neg_rp_t, neg_re, neg_rp_eq);
                let cong =
                    self.int_add_cong(context.int, lt, lpt, neg_rt, neg_rp_t, le, neg_r_full)?;
                let (diff, diff_eq) = self.poly_add(&lp, &neg_rp, context)?;
                let dt = self.eval_poly(&diff, context)?;
                let left_operand = self.binary_terms(BinaryOp::Sub, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Add, lpt, neg_rp_t)?;
                Ok(Some((
                    diff,
                    self.transitivity(context.int, left_operand, mid, dt, cong, diff_eq),
                )))
            }
            IntegerMathTerm::Multiply(left, right) => {
                if ClosedIntegerEvaluator::default()
                    .evaluate_closed(left)
                    .is_err()
                    || ClosedIntegerEvaluator::default()
                        .evaluate_closed(right)
                        .is_err()
                {
                    return Ok(None);
                }
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_math_poly(left, upper_slot, active_math, context)?,
                    self.expand_math_poly(right, upper_slot, active_math, context)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (self.math_term(left)?, self.math_term(right)?);
                let (lpt, rpt) = (self.eval_poly(&lp, context)?, self.eval_poly(&rp, context)?);
                let cong = self.int_mul_cong(context.int, lt, lpt, rt, rpt, le, re)?;
                let (prod, prod_eq) = self.poly_mul(&lp, &rp, context)?;
                let pt = self.eval_poly(&prod, context)?;
                let left_operand = self.binary_terms(BinaryOp::Mul, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Mul, lpt, rpt)?;
                Ok(Some((
                    prod,
                    self.transitivity(context.int, left_operand, mid, pt, cong, prod_eq),
                )))
            }
            IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => Ok(None),
        }
    }

    fn expand_scalar_poly(
        &mut self,
        term: &ScalarTerm,
        upper_slot: usize,
        active_math: &mut [bool],
        context: &MultipleContext<'_>,
    ) -> Result<Option<(Poly, TermHandle)>, BoundedDenotationError> {
        let (core, _, _) = self.ensure_integer_mul_laws()?;
        match term {
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(ty),
            } => self.expand_var_poly(*ty, *id, upper_slot, active_math, context),
            ScalarTerm::Integer { value, .. } => {
                let constant = unbounded_integer(*value);
                if constant.is_zero() {
                    Ok(Some((Vec::new(), self.refl(context.int, context.zero))))
                } else {
                    let ct = self.math_literal(constant.clone())?;
                    Ok(Some((
                        vec![(Vec::new(), constant)],
                        self.refl(context.int, ct),
                    )))
                }
            }
            ScalarTerm::IntegerWiden { operand, .. }
            | ScalarTerm::IntegerExactCast { operand, .. } => {
                let Some((operation, _, None)) = IntegerOperation::from_scalar_term(term) else {
                    return Ok(None);
                };
                let Some((poly, op_eq)) =
                    self.expand_scalar_poly(operand, upper_slot, active_math, context)?
                else {
                    return Ok(None);
                };
                let cast_t = self.fixed_scalar_term(term)?;
                let inner_t = self.fixed_scalar_term(operand)?;
                let cast_id = self.law(CoreLaw::CastId(operation), &[inner_t])?;
                let pt = self.eval_poly(&poly, context)?;
                Ok(Some((
                    poly,
                    self.transitivity(context.int, cast_t, inner_t, pt, cast_id, op_eq),
                )))
            }
            ScalarTerm::ExactIntegerAdd { left, right, .. } => {
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_scalar_poly(left, upper_slot, active_math, context)?,
                    self.expand_scalar_poly(right, upper_slot, active_math, context)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (
                    self.fixed_scalar_term(left)?,
                    self.fixed_scalar_term(right)?,
                );
                let (lpt, rpt) = (self.eval_poly(&lp, context)?, self.eval_poly(&rp, context)?);
                let cong = self.int_add_cong(context.int, lt, lpt, rt, rpt, le, re)?;
                let (sum, sum_eq) = self.poly_add(&lp, &rp, context)?;
                let st = self.eval_poly(&sum, context)?;
                let left_operand = self.binary_terms(BinaryOp::Add, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Add, lpt, rpt)?;
                Ok(Some((
                    sum,
                    self.transitivity(context.int, left_operand, mid, st, cong, sum_eq),
                )))
            }
            ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_scalar_poly(left, upper_slot, active_math, context)?,
                    self.expand_scalar_poly(right, upper_slot, active_math, context)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (
                    self.fixed_scalar_term(left)?,
                    self.fixed_scalar_term(right)?,
                );
                let (lpt, rpt) = (self.eval_poly(&lp, context)?, self.eval_poly(&rp, context)?);
                let neg_rt = self.mr_app1(core.int_neg, rt);
                let neg_rpt = self.mr_app1(core.int_neg, rpt);
                let neg_re = self.int_neg_cong(context.int, rt, rpt, re)?;
                let (neg_rp, neg_rp_eq) = self.poly_neg(&rp, context)?;
                let neg_rp_t = self.eval_poly(&neg_rp, context)?;
                let neg_r_full =
                    self.transitivity(context.int, neg_rt, neg_rpt, neg_rp_t, neg_re, neg_rp_eq);
                let cong =
                    self.int_add_cong(context.int, lt, lpt, neg_rt, neg_rp_t, le, neg_r_full)?;
                let (diff, diff_eq) = self.poly_add(&lp, &neg_rp, context)?;
                let dt = self.eval_poly(&diff, context)?;
                let left_operand = self.binary_terms(BinaryOp::Sub, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Add, lpt, neg_rp_t)?;
                Ok(Some((
                    diff,
                    self.transitivity(context.int, left_operand, mid, dt, cong, diff_eq),
                )))
            }
            ScalarTerm::ExactIntegerMultiply { left, right, .. } => {
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_scalar_poly(left, upper_slot, active_math, context)?,
                    self.expand_scalar_poly(right, upper_slot, active_math, context)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (
                    self.fixed_scalar_term(left)?,
                    self.fixed_scalar_term(right)?,
                );
                let (lpt, rpt) = (self.eval_poly(&lp, context)?, self.eval_poly(&rp, context)?);
                let cong = self.int_mul_cong(context.int, lt, lpt, rt, rpt, le, re)?;
                let (prod, prod_eq) = self.poly_mul(&lp, &rp, context)?;
                let pt = self.eval_poly(&prod, context)?;
                let left_operand = self.binary_terms(BinaryOp::Mul, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Mul, lpt, rpt)?;
                Ok(Some((
                    prod,
                    self.transitivity(context.int, left_operand, mid, pt, cong, prod_eq),
                )))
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
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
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
    }

    fn term_neg_eq(
        &mut self,
        variable_key: &[VarKey],
        big_int: &BigInt,
        context: &MultipleContext<'_>,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (core, _, mul) = self.ensure_integer_mul_laws()?;
        let neg_c = big_int.negate();
        let neg_c_eq = self.numeral_neg_eq(big_int, context)?;
        if variable_key.is_empty() {
            return Ok(neg_c_eq);
        }
        let ct = self.math_literal(big_int.clone())?;
        let nct = self.math_literal(neg_c)?;
        let mt = self.eval_monomial(variable_key)?;
        let neg_ct = self.mr_app1(core.int_neg, ct);
        let ct_mt = self.binary_terms(BinaryOp::Mul, ct, mt)?;
        let left_operand = self.mr_app1(core.int_neg, ct_mt);
        let mid = self.binary_terms(BinaryOp::Mul, neg_ct, mt)?;
        let right_operand = self.binary_terms(BinaryOp::Mul, nct, mt)?;
        let neg_left = self.mr_app2(mul.int_mul_neg_left, ct, mt);
        let e1 = self.symmetry(context.int, mid, left_operand, neg_left);
        let refl_m = self.refl(context.int, mt);
        let e2 = self.int_mul_cong(context.int, neg_ct, nct, mt, mt, neg_c_eq, refl_m)?;
        Ok(self.transitivity(context.int, left_operand, mid, right_operand, e1, e2))
    }

    fn poly_neg(
        &mut self,
        poly: &[(Monomial, BigInt)],
        context: &MultipleContext<'_>,
    ) -> Result<(Poly, TermHandle), BoundedDenotationError> {
        let (core, order) = self.ensure_integer_order_laws()?;
        if poly.is_empty() {
            return Ok((Vec::new(), self.constant(order.int_negate_zero)));
        }
        let (m0, c0) = &poly[0];
        let e0 = self.term_neg_eq(m0, c0, context)?;
        let c0_neg = c0.negate();
        if poly.len() == 1 {
            return Ok((vec![(m0.clone(), c0_neg)], e0));
        }
        let (mut tail_neg, e_tail) = self.poly_neg(&poly[1..], context)?;
        let t0 = self.eval_term(m0, c0)?;
        let t0_neg = self.eval_term(m0, &c0_neg)?;
        let rest_t = self.eval_poly(&poly[1..], context)?;
        let rest_neg_t = self.eval_poly(&tail_neg, context)?;
        let sum_t = self.binary_terms(BinaryOp::Add, t0, rest_t)?;
        let left_operand = self.mr_app1(core.int_neg, sum_t);
        let neg_t0 = self.mr_app1(core.int_neg, t0);
        let neg_rest = self.mr_app1(core.int_neg, rest_t);
        let mid = self.binary_terms(BinaryOp::Add, neg_t0, neg_rest)?;
        let right_operand = self.binary_terms(BinaryOp::Add, t0_neg, rest_neg_t)?;
        let e1 = self.mr_app2(order.int_neg_add, t0, rest_t);
        let e2 = self.int_add_cong(
            context.int,
            neg_t0,
            t0_neg,
            neg_rest,
            rest_neg_t,
            e0,
            e_tail,
        )?;
        let eq = self.transitivity(context.int, left_operand, mid, right_operand, e1, e2);
        let mut result_terms = Vec::with_capacity(1 + tail_neg.len());
        result_terms.push((m0.clone(), c0_neg));
        result_terms.append(&mut tail_neg);
        Ok((result_terms, eq))
    }

    fn poly_add(
        &mut self,
        p: &[(Monomial, BigInt)],
        q: &[(Monomial, BigInt)],
        context: &MultipleContext<'_>,
    ) -> Result<(Poly, TermHandle), BoundedDenotationError> {
        let (_, order, mul) = self.ensure_integer_mul_laws()?;
        if p.is_empty() {
            let qt = self.eval_poly(q, context)?;
            return Ok((q.to_vec(), self.mr_app1(order.int_add_zero_left, qt)));
        }
        if q.is_empty() {
            let pt = self.eval_poly(p, context)?;
            return Ok((p.to_vec(), self.mr_app1(order.int_add_zero_right, pt)));
        }
        let (pm, pc) = &p[0];
        let (qm, qc) = &q[0];
        let p0_t = self.eval_term(pm, pc)?;
        let q0_t = self.eval_term(qm, qc)?;
        let pt = self.eval_poly(p, context)?;
        let qt = self.eval_poly(q, context)?;
        let left_operand = self.binary_terms(BinaryOp::Add, pt, qt)?;

        match pm.cmp(qm) {
            std::cmp::Ordering::Less => {
                if p.len() == 1 {
                    let mut result_terms = Vec::with_capacity(1 + q.len());
                    result_terms.push((pm.clone(), pc.clone()));
                    result_terms.extend_from_slice(q);
                    return Ok((result_terms, self.refl(context.int, left_operand)));
                }
                let p_tail_t = self.eval_poly(&p[1..], context)?;
                let assoc = self.mr_apps(order.int_add_assoc, &[p0_t, p_tail_t, qt]);
                let (tail_sum, tail_eq) = self.poly_add(&p[1..], q, context)?;
                let tail_sum_t = self.eval_poly(&tail_sum, context)?;
                let p_tail_q = self.binary_terms(BinaryOp::Add, p_tail_t, qt)?;
                let mid = self.binary_terms(BinaryOp::Add, p0_t, p_tail_q)?;
                let refl_p0 = self.refl(context.int, p0_t);
                let cong = self.int_add_cong(
                    context.int,
                    p0_t,
                    p0_t,
                    p_tail_q,
                    tail_sum_t,
                    refl_p0,
                    tail_eq,
                )?;
                let after = self.binary_terms(BinaryOp::Add, p0_t, tail_sum_t)?;
                let mut eq = self.transitivity(context.int, left_operand, mid, after, assoc, cong);
                let mut result_terms = Vec::with_capacity(1 + tail_sum.len());
                result_terms.push((pm.clone(), pc.clone()));
                if tail_sum.is_empty() {
                    let drop_z = self.mr_app1(order.int_add_zero_right, p0_t);
                    eq = self.transitivity(context.int, left_operand, after, p0_t, eq, drop_z);
                } else {
                    result_terms.extend(tail_sum);
                }
                Ok((result_terms, eq))
            }
            std::cmp::Ordering::Greater => {
                let comm = self.mr_app2(order.int_add_comm, pt, qt);
                let (sum, eq_qp) = self.poly_add(q, p, context)?;
                let st = self.eval_poly(&sum, context)?;
                let swapped = self.binary_terms(BinaryOp::Add, qt, pt)?;
                Ok((
                    sum,
                    self.transitivity(context.int, left_operand, swapped, st, comm, eq_qp),
                ))
            }
            std::cmp::Ordering::Equal => {
                let (p0_q0_sum_c, c_eq) = self.numeral_add_eq(pc, qc, context)?;
                let term_eq = if pm.is_empty() {
                    c_eq
                } else {
                    let mt = self.eval_monomial(pm)?;
                    let pct = self.math_literal(pc.clone())?;
                    let qct = self.math_literal(qc.clone())?;
                    let sct = self.math_literal(p0_q0_sum_c.clone())?;
                    let p0_plus_q0 = self.binary_terms(BinaryOp::Add, p0_t, q0_t)?;
                    let pc_plus_qc = self.binary_terms(BinaryOp::Add, pct, qct)?;
                    let factor_sum = self.binary_terms(BinaryOp::Mul, pc_plus_qc, mt)?;
                    let dist_r = self.mr_apps(mul.int_mul_distrib_add_right, &[pct, qct, mt]);
                    let e1 = self.symmetry(context.int, factor_sum, p0_plus_q0, dist_r);
                    let refl_m = self.refl(context.int, mt);
                    let e2 =
                        self.int_mul_cong(context.int, pc_plus_qc, sct, mt, mt, c_eq, refl_m)?;
                    let combined = self.binary_terms(BinaryOp::Mul, sct, mt)?;
                    let eq =
                        self.transitivity(context.int, p0_plus_q0, factor_sum, combined, e1, e2);
                    if p0_q0_sum_c.is_zero() {
                        let z_eq = self.mr_app1(mul.int_mul_zero_left, mt);
                        self.transitivity(context.int, p0_plus_q0, combined, context.zero, eq, z_eq)
                    } else {
                        eq
                    }
                };

                if p.len() == 1 && q.len() == 1 {
                    if p0_q0_sum_c.is_zero() {
                        return Ok((Vec::new(), term_eq));
                    }
                    return Ok((vec![(pm.clone(), p0_q0_sum_c)], term_eq));
                }

                let p0_plus_q0 = self.binary_terms(BinaryOp::Add, p0_t, q0_t)?;
                let (tail_poly, tail_t, regroup_eq) = if p.len() == 1 {
                    let q_tail_t = self.eval_poly(&q[1..], context)?;
                    let grouped = self.binary_terms(BinaryOp::Add, p0_plus_q0, q_tail_t)?;
                    let assoc = self.mr_apps(order.int_add_assoc, &[p0_t, q0_t, q_tail_t]);
                    let eq = self.symmetry(context.int, grouped, left_operand, assoc);
                    (q[1..].to_vec(), q_tail_t, eq)
                } else if q.len() == 1 {
                    let p_tail_t = self.eval_poly(&p[1..], context)?;
                    let pt_q0 = self.binary_terms(BinaryOp::Add, p_tail_t, q0_t)?;
                    let q0_pt = self.binary_terms(BinaryOp::Add, q0_t, p_tail_t)?;
                    let s1 = self.binary_terms(BinaryOp::Add, p0_t, pt_q0)?;
                    let s2 = self.binary_terms(BinaryOp::Add, p0_t, q0_pt)?;
                    let grouped = self.binary_terms(BinaryOp::Add, p0_plus_q0, p_tail_t)?;
                    let e1 = self.mr_apps(order.int_add_assoc, &[p0_t, p_tail_t, q0_t]);
                    let refl_p0 = self.refl(context.int, p0_t);
                    let comm = self.mr_app2(order.int_add_comm, p_tail_t, q0_t);
                    let e2 =
                        self.int_add_cong(context.int, p0_t, p0_t, pt_q0, q0_pt, refl_p0, comm)?;
                    let assoc3 = self.mr_apps(order.int_add_assoc, &[p0_t, q0_t, p_tail_t]);
                    let e3 = self.symmetry(context.int, grouped, s2, assoc3);
                    let e12 = self.transitivity(context.int, left_operand, s1, s2, e1, e2);
                    let eq = self.transitivity(context.int, left_operand, s2, grouped, e12, e3);
                    (p[1..].to_vec(), p_tail_t, eq)
                } else {
                    let p_tail_t = self.eval_poly(&p[1..], context)?;
                    let q_tail_t = self.eval_poly(&q[1..], context)?;
                    let pt_qt = self.binary_terms(BinaryOp::Add, p_tail_t, q_tail_t)?;
                    let s1_r = self.binary_terms(BinaryOp::Add, p_tail_t, qt)?;
                    let s1 = self.binary_terms(BinaryOp::Add, p0_t, s1_r)?;
                    let pt_q0 = self.binary_terms(BinaryOp::Add, p_tail_t, q0_t)?;
                    let q0_pt = self.binary_terms(BinaryOp::Add, q0_t, p_tail_t)?;
                    let s2_r = self.binary_terms(BinaryOp::Add, pt_q0, q_tail_t)?;
                    let s2 = self.binary_terms(BinaryOp::Add, p0_t, s2_r)?;
                    let s3_r = self.binary_terms(BinaryOp::Add, q0_pt, q_tail_t)?;
                    let s3 = self.binary_terms(BinaryOp::Add, p0_t, s3_r)?;
                    let s4_r = self.binary_terms(BinaryOp::Add, q0_t, pt_qt)?;
                    let s4 = self.binary_terms(BinaryOp::Add, p0_t, s4_r)?;
                    let s5 = self.binary_terms(BinaryOp::Add, p0_plus_q0, pt_qt)?;

                    let e1 = self.mr_apps(order.int_add_assoc, &[p0_t, p_tail_t, qt]);
                    let a2 = self.mr_apps(order.int_add_assoc, &[p_tail_t, q0_t, q_tail_t]);
                    let e2_r = self.symmetry(context.int, s2_r, s1_r, a2);
                    let refl_p0 = self.refl(context.int, p0_t);
                    let e2 =
                        self.int_add_cong(context.int, p0_t, p0_t, s1_r, s2_r, refl_p0, e2_r)?;
                    let comm3 = self.mr_app2(order.int_add_comm, p_tail_t, q0_t);
                    let refl_qt = self.refl(context.int, q_tail_t);
                    let e3_r = self.int_add_cong(
                        context.int,
                        pt_q0,
                        q0_pt,
                        q_tail_t,
                        q_tail_t,
                        comm3,
                        refl_qt,
                    )?;
                    let e3 =
                        self.int_add_cong(context.int, p0_t, p0_t, s2_r, s3_r, refl_p0, e3_r)?;
                    let e4_r = self.mr_apps(order.int_add_assoc, &[q0_t, p_tail_t, q_tail_t]);
                    let e4 =
                        self.int_add_cong(context.int, p0_t, p0_t, s3_r, s4_r, refl_p0, e4_r)?;
                    let a5 = self.mr_apps(order.int_add_assoc, &[p0_t, q0_t, pt_qt]);
                    let e5 = self.symmetry(context.int, s5, s4, a5);
                    let e12 = self.transitivity(context.int, left_operand, s1, s2, e1, e2);
                    let e123 = self.transitivity(context.int, left_operand, s2, s3, e12, e3);
                    let e1234 = self.transitivity(context.int, left_operand, s3, s4, e123, e4);
                    let e12345 = self.transitivity(context.int, left_operand, s4, s5, e1234, e5);

                    let (tail_sum, tail_eq) = self.poly_add(&p[1..], &q[1..], context)?;
                    let tail_sum_t = self.eval_poly(&tail_sum, context)?;
                    let s6 = self.binary_terms(BinaryOp::Add, p0_plus_q0, tail_sum_t)?;
                    let refl_pq = self.refl(context.int, p0_plus_q0);
                    let e6 = self.int_add_cong(
                        context.int,
                        p0_plus_q0,
                        p0_plus_q0,
                        pt_qt,
                        tail_sum_t,
                        refl_pq,
                        tail_eq,
                    )?;
                    let eq = self.transitivity(context.int, left_operand, s5, s6, e12345, e6);
                    (tail_sum, tail_sum_t, eq)
                };

                let grouped_t = self.binary_terms(BinaryOp::Add, p0_plus_q0, tail_t)?;
                let refl_tail = self.refl(context.int, tail_t);
                if p0_q0_sum_c.is_zero() {
                    let z_plus_tail = self.binary_terms(BinaryOp::Add, context.zero, tail_t)?;
                    let e_sub = self.int_add_cong(
                        context.int,
                        p0_plus_q0,
                        context.zero,
                        tail_t,
                        tail_t,
                        term_eq,
                        refl_tail,
                    )?;
                    let e_drop = self.mr_app1(order.int_add_zero_left, tail_t);
                    let e_mid = self.transitivity(
                        context.int,
                        left_operand,
                        grouped_t,
                        z_plus_tail,
                        regroup_eq,
                        e_sub,
                    );
                    let eq = self.transitivity(
                        context.int,
                        left_operand,
                        z_plus_tail,
                        tail_t,
                        e_mid,
                        e_drop,
                    );
                    return Ok((tail_poly, eq));
                }

                let head_t = self.eval_term(pm, &p0_q0_sum_c)?;
                let head_plus_tail = self.binary_terms(BinaryOp::Add, head_t, tail_t)?;
                let e_sub = self.int_add_cong(
                    context.int,
                    p0_plus_q0,
                    head_t,
                    tail_t,
                    tail_t,
                    term_eq,
                    refl_tail,
                )?;
                let mut eq = self.transitivity(
                    context.int,
                    left_operand,
                    grouped_t,
                    head_plus_tail,
                    regroup_eq,
                    e_sub,
                );
                let mut result_terms = Vec::with_capacity(1 + tail_poly.len());
                result_terms.push((pm.clone(), p0_q0_sum_c));
                if tail_poly.is_empty() {
                    let drop_z = self.mr_app1(order.int_add_zero_right, head_t);
                    eq = self.transitivity(
                        context.int,
                        left_operand,
                        head_plus_tail,
                        head_t,
                        eq,
                        drop_z,
                    );
                } else {
                    result_terms.extend(tail_poly);
                }
                Ok((result_terms, eq))
            }
        }
    }

    fn monomial_mul(
        &mut self,
        m1: &[VarKey],
        m2: &[VarKey],
        context: &MultipleContext<'_>,
    ) -> Result<(Monomial, TermHandle), BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let t1 = self.eval_monomial(m1)?;
        let t2 = self.eval_monomial(m2)?;
        let left_operand = self.binary_terms(BinaryOp::Mul, t1, t2)?;
        let v1 = m1[0];
        let v2 = m2[0];
        if v1 <= v2 {
            if m1.len() == 1 {
                let mut result_terms = Vec::with_capacity(1 + m2.len());
                result_terms.push(v1);
                result_terms.extend_from_slice(m2);
                return Ok((result_terms, self.refl(context.int, left_operand)));
            }
            let v1_t = self.var_term(v1)?;
            let r1_t = self.eval_monomial(&m1[1..])?;
            let assoc = self.mr_apps(mul.int_mul_assoc, &[v1_t, r1_t, t2]);
            let (tail, tail_eq) = self.monomial_mul(&m1[1..], m2, context)?;
            let tail_t = self.eval_monomial(&tail)?;
            let r1_t2 = self.binary_terms(BinaryOp::Mul, r1_t, t2)?;
            let mid = self.binary_terms(BinaryOp::Mul, v1_t, r1_t2)?;
            let right_operand = self.binary_terms(BinaryOp::Mul, v1_t, tail_t)?;
            let refl_v1 = self.refl(context.int, v1_t);
            let cong =
                self.int_mul_cong(context.int, v1_t, v1_t, r1_t2, tail_t, refl_v1, tail_eq)?;
            let mut result_terms = Vec::with_capacity(1 + tail.len());
            result_terms.push(v1);
            result_terms.extend(tail);
            Ok((
                result_terms,
                self.transitivity(context.int, left_operand, mid, right_operand, assoc, cong),
            ))
        } else {
            let comm = self.mr_app2(mul.int_mul_comm, t1, t2);
            let (merged, eq_swapped) = self.monomial_mul(m2, m1, context)?;
            let swapped = self.binary_terms(BinaryOp::Mul, t2, t1)?;
            let right_operand = self.eval_monomial(&merged)?;
            Ok((
                merged,
                self.transitivity(
                    context.int,
                    left_operand,
                    swapped,
                    right_operand,
                    comm,
                    eq_swapped,
                ),
            ))
        }
    }

    fn term_mul(
        &mut self,
        m1: &[VarKey],
        c1: &BigInt,
        m2: &[VarKey],
        c2: &BigInt,
        context: &MultipleContext<'_>,
    ) -> Result<(Monomial, BigInt, TermHandle), BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let t1 = self.eval_term(m1, c1)?;
        let t2 = self.eval_term(m2, c2)?;
        let left_operand = self.binary_terms(BinaryOp::Mul, t1, t2)?;
        let (c_prod, c_eq) = self.numeral_mul_eq(c1, c2)?;
        let (c1t, c2t, cpt) = (
            self.math_literal(c1.clone())?,
            self.math_literal(c2.clone())?,
            self.math_literal(c_prod.clone())?,
        );
        match (m1.is_empty(), m2.is_empty()) {
            (true, true) => Ok((Vec::new(), c_prod, c_eq)),
            (true, false) => {
                let m2t = self.eval_monomial(m2)?;
                let c1c2 = self.binary_terms(BinaryOp::Mul, c1t, c2t)?;
                let s1 = self.binary_terms(BinaryOp::Mul, c1c2, m2t)?;
                let right_operand = self.binary_terms(BinaryOp::Mul, cpt, m2t)?;
                let assoc = self.mr_apps(mul.int_mul_assoc, &[c1t, c2t, m2t]);
                let e1 = self.symmetry(context.int, s1, left_operand, assoc);
                let refl_m2 = self.refl(context.int, m2t);
                let e2 = self.int_mul_cong(context.int, c1c2, cpt, m2t, m2t, c_eq, refl_m2)?;
                Ok((
                    m2.to_vec(),
                    c_prod,
                    self.transitivity(context.int, left_operand, s1, right_operand, e1, e2),
                ))
            }
            (false, true) => {
                let m1t = self.eval_monomial(m1)?;
                let s1 = self.binary_terms(BinaryOp::Mul, c2t, t1)?;
                let c2c1 = self.binary_terms(BinaryOp::Mul, c2t, c1t)?;
                let c1c2 = self.binary_terms(BinaryOp::Mul, c1t, c2t)?;
                let s2 = self.binary_terms(BinaryOp::Mul, c2c1, m1t)?;
                let s3 = self.binary_terms(BinaryOp::Mul, c1c2, m1t)?;
                let right_operand = self.binary_terms(BinaryOp::Mul, cpt, m1t)?;
                let e1 = self.mr_app2(mul.int_mul_comm, t1, c2t);
                let a2 = self.mr_apps(mul.int_mul_assoc, &[c2t, c1t, m1t]);
                let e2 = self.symmetry(context.int, s2, s1, a2);
                let comm3 = self.mr_app2(mul.int_mul_comm, c2t, c1t);
                let refl_m1 = self.refl(context.int, m1t);
                let e3 = self.int_mul_cong(context.int, c2c1, c1c2, m1t, m1t, comm3, refl_m1)?;
                let e4 = self.int_mul_cong(context.int, c1c2, cpt, m1t, m1t, c_eq, refl_m1)?;
                let e12 = self.transitivity(context.int, left_operand, s1, s2, e1, e2);
                let e123 = self.transitivity(context.int, left_operand, s2, s3, e12, e3);
                Ok((
                    m1.to_vec(),
                    c_prod,
                    self.transitivity(context.int, left_operand, s3, right_operand, e123, e4),
                ))
            }
            (false, false) => {
                let m1t = self.eval_monomial(m1)?;
                let m2t = self.eval_monomial(m2)?;
                let m1_m2 = self.binary_terms(BinaryOp::Mul, m1t, m2t)?;
                let m1_c2 = self.binary_terms(BinaryOp::Mul, m1t, c2t)?;
                let c2_m1 = self.binary_terms(BinaryOp::Mul, c2t, m1t)?;
                let s1_r = self.binary_terms(BinaryOp::Mul, m1t, t2)?;
                let s1 = self.binary_terms(BinaryOp::Mul, c1t, s1_r)?;
                let s2_r = self.binary_terms(BinaryOp::Mul, m1_c2, m2t)?;
                let s2 = self.binary_terms(BinaryOp::Mul, c1t, s2_r)?;
                let s3_r = self.binary_terms(BinaryOp::Mul, c2_m1, m2t)?;
                let s3 = self.binary_terms(BinaryOp::Mul, c1t, s3_r)?;
                let s4_r = self.binary_terms(BinaryOp::Mul, c2t, m1_m2)?;
                let s4 = self.binary_terms(BinaryOp::Mul, c1t, s4_r)?;
                let c1c2 = self.binary_terms(BinaryOp::Mul, c1t, c2t)?;
                let s5 = self.binary_terms(BinaryOp::Mul, c1c2, m1_m2)?;

                let refl_c1 = self.refl(context.int, c1t);
                let refl_m2 = self.refl(context.int, m2t);
                let e1 = self.mr_apps(mul.int_mul_assoc, &[c1t, m1t, t2]);
                let a2 = self.mr_apps(mul.int_mul_assoc, &[m1t, c2t, m2t]);
                let e2_r = self.symmetry(context.int, s2_r, s1_r, a2);
                let e2 = self.int_mul_cong(context.int, c1t, c1t, s1_r, s2_r, refl_c1, e2_r)?;
                let comm3 = self.mr_app2(mul.int_mul_comm, m1t, c2t);
                let e3_r =
                    self.int_mul_cong(context.int, m1_c2, c2_m1, m2t, m2t, comm3, refl_m2)?;
                let e3 = self.int_mul_cong(context.int, c1t, c1t, s2_r, s3_r, refl_c1, e3_r)?;
                let e4_r = self.mr_apps(mul.int_mul_assoc, &[c2t, m1t, m2t]);
                let e4 = self.int_mul_cong(context.int, c1t, c1t, s3_r, s4_r, refl_c1, e4_r)?;
                let a5 = self.mr_apps(mul.int_mul_assoc, &[c1t, c2t, m1_m2]);
                let e5 = self.symmetry(context.int, s5, s4, a5);

                let (merged, m_eq) = self.monomial_mul(m1, m2, context)?;
                let merged_t = self.eval_monomial(&merged)?;
                let right_operand = self.binary_terms(BinaryOp::Mul, cpt, merged_t)?;
                let e6 = self.int_mul_cong(context.int, c1c2, cpt, m1_m2, merged_t, c_eq, m_eq)?;

                let e12 = self.transitivity(context.int, left_operand, s1, s2, e1, e2);
                let e123 = self.transitivity(context.int, left_operand, s2, s3, e12, e3);
                let e1234 = self.transitivity(context.int, left_operand, s3, s4, e123, e4);
                let e12345 = self.transitivity(context.int, left_operand, s4, s5, e1234, e5);
                Ok((
                    merged,
                    c_prod,
                    self.transitivity(context.int, left_operand, s5, right_operand, e12345, e6),
                ))
            }
        }
    }

    fn poly_mul_term(
        &mut self,
        variable_key: &[VarKey],
        big_int: &BigInt,
        monomial: &[(Monomial, BigInt)],
        context: &MultipleContext<'_>,
    ) -> Result<(Poly, TermHandle), BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let term_val = self.eval_term(variable_key, big_int)?;
        if monomial.is_empty() {
            return Ok((Vec::new(), self.mr_app1(mul.int_mul_zero_right, term_val)));
        }
        let (qm0, qc0) = &monomial[0];
        let (pm, pc, e0) = self.term_mul(variable_key, big_int, qm0, qc0, context)?;
        let head_poly = vec![(pm, pc)];
        if monomial.len() == 1 {
            return Ok((head_poly, e0));
        }
        let q0_t = self.eval_term(qm0, qc0)?;
        let q_tail_t = self.eval_poly(&monomial[1..], context)?;
        let qt = self.eval_poly(monomial, context)?;
        let left_operand = self.binary_terms(BinaryOp::Mul, term_val, qt)?;
        let dist = self.mr_apps(mul.int_mul_distrib_add, &[term_val, q0_t, q_tail_t]);
        let (tail_prod, e_tail) =
            self.poly_mul_term(variable_key, big_int, &monomial[1..], context)?;
        let head_t = self.eval_poly(&head_poly, context)?;
        let tail_t = self.eval_poly(&tail_prod, context)?;
        let t_q0 = self.binary_terms(BinaryOp::Mul, term_val, q0_t)?;
        let t_qt = self.binary_terms(BinaryOp::Mul, term_val, q_tail_t)?;
        let mid = self.binary_terms(BinaryOp::Add, t_q0, t_qt)?;
        let mid2 = self.binary_terms(BinaryOp::Add, head_t, tail_t)?;
        let cong = self.int_add_cong(context.int, t_q0, head_t, t_qt, tail_t, e0, e_tail)?;
        let (sum, sum_eq) = self.poly_add(&head_poly, &tail_prod, context)?;
        let st = self.eval_poly(&sum, context)?;
        let e12 = self.transitivity(context.int, left_operand, mid, mid2, dist, cong);
        let eq = self.transitivity(context.int, left_operand, mid2, st, e12, sum_eq);
        Ok((sum, eq))
    }

    fn poly_mul(
        &mut self,
        p: &[(Monomial, BigInt)],
        q: &[(Monomial, BigInt)],
        context: &MultipleContext<'_>,
    ) -> Result<(Poly, TermHandle), BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        if p.is_empty() {
            let qt = self.eval_poly(q, context)?;
            return Ok((Vec::new(), self.mr_app1(mul.int_mul_zero_left, qt)));
        }
        let (pm0, pc0) = &p[0];
        let (head_prod, e0) = self.poly_mul_term(pm0, pc0, q, context)?;
        if p.len() == 1 {
            return Ok((head_prod, e0));
        }
        let p0_t = self.eval_term(pm0, pc0)?;
        let p_tail_t = self.eval_poly(&p[1..], context)?;
        let pt = self.eval_poly(p, context)?;
        let qt = self.eval_poly(q, context)?;
        let left_operand = self.binary_terms(BinaryOp::Mul, pt, qt)?;
        let dist = self.mr_apps(mul.int_mul_distrib_add_right, &[p0_t, p_tail_t, qt]);
        let (tail_prod, e_tail) = self.poly_mul(&p[1..], q, context)?;
        let head_t = self.eval_poly(&head_prod, context)?;
        let tail_t = self.eval_poly(&tail_prod, context)?;
        let p0_q = self.binary_terms(BinaryOp::Mul, p0_t, qt)?;
        let pt_q = self.binary_terms(BinaryOp::Mul, p_tail_t, qt)?;
        let mid = self.binary_terms(BinaryOp::Add, p0_q, pt_q)?;
        let mid2 = self.binary_terms(BinaryOp::Add, head_t, tail_t)?;
        let cong = self.int_add_cong(context.int, p0_q, head_t, pt_q, tail_t, e0, e_tail)?;
        let (sum, sum_eq) = self.poly_add(&head_prod, &tail_prod, context)?;
        let st = self.eval_poly(&sum, context)?;
        let e12 = self.transitivity(context.int, left_operand, mid, mid2, dist, cong);
        let eq = self.transitivity(context.int, left_operand, mid2, st, e12, sum_eq);
        Ok((sum, eq))
    }

    // ========================================================================
    // Factoring each divisible term of `poly` as `k_i * d`, then summing
    // ========================================================================

    fn pull_var_right(
        &mut self,
        variable_key: &[VarKey],
        idx: usize,
        context: &MultipleContext<'_>,
    ) -> Result<(Option<TermHandle>, TermHandle), BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let vt = self.var_term(variable_key[idx])?;
        if variable_key.len() == 1 {
            return Ok((None, self.refl(context.int, vt)));
        }
        let mt = self.eval_monomial(variable_key)?;
        if idx == 0 {
            let tail_t = self.eval_monomial(&variable_key[1..])?;
            let comm = self.mr_app2(mul.int_mul_comm, vt, tail_t);
            return Ok((Some(tail_t), comm));
        }
        let head_t = self.var_term(variable_key[0])?;
        let tail_t = self.eval_monomial(&variable_key[1..])?;
        let (sub_rest, sub_eq) = self.pull_var_right(&variable_key[1..], idx - 1, context)?;
        let Some(rt) = sub_rest else {
            return Ok((Some(head_t), self.refl(context.int, mt)));
        };
        let rt_vt = self.binary_terms(BinaryOp::Mul, rt, vt)?;
        let mid = self.binary_terms(BinaryOp::Mul, head_t, rt_vt)?;
        let new_rest = self.binary_terms(BinaryOp::Mul, head_t, rt)?;
        let right_operand = self.binary_terms(BinaryOp::Mul, new_rest, vt)?;
        let refl_h = self.refl(context.int, head_t);
        let e1 = self.int_mul_cong(context.int, head_t, head_t, tail_t, rt_vt, refl_h, sub_eq)?;
        let assoc = self.mr_apps(mul.int_mul_assoc, &[head_t, rt, vt]);
        let e2 = self.symmetry(context.int, right_operand, mid, assoc);
        Ok((
            Some(new_rest),
            self.transitivity(context.int, mt, mid, right_operand, e1, e2),
        ))
    }

    fn factor_term_multiple(
        &mut self,
        variable_key: &[VarKey],
        big_int: &BigInt,
        known: &KnownDivisible,
        context: &MultipleContext<'_>,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let (_, order, mul, div_ops, div_laws) = self.integer_div_laws()?;
        let divisor_term = context.divisor_lit;

        if let Some((quotient, remainder)) = big_int.div_rem(&context.divisor_big)
            && remainder.is_zero()
        {
            let (_, qd_eq_c) = self.numeral_mul_eq(&quotient, &context.divisor_big)?;
            let qt = self.math_literal(quotient)?;
            let ct = self.math_literal(big_int.clone())?;
            let qd = self.binary_terms(BinaryOp::Mul, qt, divisor_term)?;
            let c_eq_qd = self.symmetry(context.int, qd, ct, qd_eq_c);
            if variable_key.is_empty() {
                return Ok(Some((qt, c_eq_qd)));
            }
            let term_t = self.eval_term(variable_key, big_int)?;
            let mt = self.eval_monomial(variable_key)?;
            let qm = self.binary_terms(BinaryOp::Mul, qt, mt)?;
            let s1 = self.binary_terms(BinaryOp::Mul, qd, mt)?;
            let dm = self.binary_terms(BinaryOp::Mul, divisor_term, mt)?;
            let md = self.binary_terms(BinaryOp::Mul, mt, divisor_term)?;
            let s2 = self.binary_terms(BinaryOp::Mul, qt, dm)?;
            let s3 = self.binary_terms(BinaryOp::Mul, qt, md)?;
            let right_operand = self.binary_terms(BinaryOp::Mul, qm, divisor_term)?;
            let refl_m = self.refl(context.int, mt);
            let refl_q = self.refl(context.int, qt);
            let e1 = self.int_mul_cong(context.int, ct, qd, mt, mt, c_eq_qd, refl_m)?;
            let e2 = self.mr_apps(mul.int_mul_assoc, &[qt, divisor_term, mt]);
            let comm3 = self.mr_app2(mul.int_mul_comm, divisor_term, mt);
            let e3 = self.int_mul_cong(context.int, qt, qt, dm, md, refl_q, comm3)?;
            let a4 = self.mr_apps(mul.int_mul_assoc, &[qt, mt, divisor_term]);
            let e4 = self.symmetry(context.int, right_operand, s3, a4);
            let e12 = self.transitivity(context.int, term_t, s1, s2, e1, e2);
            let e123 = self.transitivity(context.int, term_t, s2, s3, e12, e3);
            return Ok(Some((
                qm,
                self.transitivity(context.int, term_t, s3, right_operand, e123, e4),
            )));
        }

        let Some((found_index, (v_key, (rem_ty, rem_ev)))) = variable_key
            .iter()
            .enumerate()
            .find_map(|(entry_index, &entry_key)| {
                known.get_entry(entry_key).map(|kv| (entry_index, kv))
            })
        else {
            return Ok(None);
        };
        let term_t = self.eval_term(variable_key, big_int)?;
        let vt = self.var_term(v_key)?;
        let qv = self.mr_app2(div_ops.int_quot, vt, divisor_term);
        let rv = self.mr_app2(div_ops.int_rem, vt, divisor_term);
        let qv_d = self.binary_terms(BinaryOp::Mul, qv, divisor_term)?;
        let qvd_plus_0 = self.binary_terms(BinaryOp::Add, qv_d, context.zero)?;
        let qvd_plus_rv = self.binary_terms(BinaryOp::Add, qv_d, rv)?;
        let eq_v_qvd = {
            let add_z = self.mr_app1(order.int_add_zero_right, qv_d);
            let e1 = self.symmetry(context.int, qvd_plus_0, qv_d, add_z);
            let refl_qvd = self.refl(context.int, qv_d);
            let zero_eq_rv = self.orient_eq_type(rem_ty, context.zero, rv, rem_ev)?;
            let e2 = self.int_add_cong(
                context.int,
                qv_d,
                qv_d,
                context.zero,
                rv,
                refl_qvd,
                zero_eq_rv,
            )?;
            let e3 = self.mr_app2(div_laws.int_quot_rem_eq, vt, divisor_term);
            let e12 = self.transitivity(context.int, qv_d, qvd_plus_0, qvd_plus_rv, e1, e2);
            let qvd_eq_v = self.transitivity(context.int, qv_d, qvd_plus_rv, vt, e12, e3);
            self.symmetry(context.int, qv_d, vt, qvd_eq_v)
        };

        let ct = self.math_literal(big_int.clone())?;
        let mt = self.eval_monomial(variable_key)?;
        let (rest_opt, pull_eq) = self.pull_var_right(variable_key, found_index, context)?;
        let (m_prefix, mt_eq) = match rest_opt {
            None => (qv, eq_v_qvd),
            Some(rt) => {
                let s1 = self.binary_terms(BinaryOp::Mul, rt, vt)?;
                let s2 = self.binary_terms(BinaryOp::Mul, rt, qv_d)?;
                let pref = self.binary_terms(BinaryOp::Mul, rt, qv)?;
                let right_operand = self.binary_terms(BinaryOp::Mul, pref, divisor_term)?;
                let refl_rt = self.refl(context.int, rt);
                let e2 = self.int_mul_cong(context.int, rt, rt, vt, qv_d, refl_rt, eq_v_qvd)?;
                let a3 = self.mr_apps(mul.int_mul_assoc, &[rt, qv, divisor_term]);
                let e3 = self.symmetry(context.int, right_operand, s2, a3);
                let e12 = self.transitivity(context.int, mt, s1, s2, pull_eq, e2);
                let eq = self.transitivity(context.int, mt, s2, right_operand, e12, e3);
                (pref, eq)
            }
        };
        let pref_d = self.binary_terms(BinaryOp::Mul, m_prefix, divisor_term)?;
        let s1 = self.binary_terms(BinaryOp::Mul, ct, pref_d)?;
        let entry_key = self.binary_terms(BinaryOp::Mul, ct, m_prefix)?;
        let right_operand = self.binary_terms(BinaryOp::Mul, entry_key, divisor_term)?;
        let refl_ct = self.refl(context.int, ct);
        let e1 = self.int_mul_cong(context.int, ct, ct, mt, pref_d, refl_ct, mt_eq)?;
        let a2 = self.mr_apps(mul.int_mul_assoc, &[ct, m_prefix, divisor_term]);
        let e2 = self.symmetry(context.int, right_operand, s1, a2);
        Ok(Some((
            entry_key,
            self.transitivity(context.int, term_t, s1, right_operand, e1, e2),
        )))
    }

    fn factor_poly_multiple(
        &mut self,
        poly: &[(Monomial, BigInt)],
        known: &KnownDivisible,
        context: &MultipleContext<'_>,
    ) -> Result<Option<(TermHandle, TermHandle)>, BoundedDenotationError> {
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let divisor_term = context.divisor_lit;
        if poly.is_empty() {
            let zd = self.binary_terms(BinaryOp::Mul, context.zero, divisor_term)?;
            let mz = self.mr_app1(mul.int_mul_zero_left, divisor_term);
            let eq = self.symmetry(context.int, zd, context.zero, mz);
            return Ok(Some((context.zero, eq)));
        }
        let (m0, c0) = &poly[0];
        let Some((k0, e0)) = self.factor_term_multiple(m0, c0, known, context)? else {
            return Ok(None);
        };
        if poly.len() == 1 {
            return Ok(Some((k0, e0)));
        }
        let Some((k_tail, e_tail)) = self.factor_poly_multiple(&poly[1..], known, context)? else {
            return Ok(None);
        };
        let t0 = self.eval_term(m0, c0)?;
        let rest_t = self.eval_poly(&poly[1..], context)?;
        let k0_d = self.binary_terms(BinaryOp::Mul, k0, divisor_term)?;
        let kt_d = self.binary_terms(BinaryOp::Mul, k_tail, divisor_term)?;
        let k_sum = self.binary_terms(BinaryOp::Add, k0, k_tail)?;
        let left_operand = self.binary_terms(BinaryOp::Add, t0, rest_t)?;
        let mid = self.binary_terms(BinaryOp::Add, k0_d, kt_d)?;
        let right_operand = self.binary_terms(BinaryOp::Mul, k_sum, divisor_term)?;
        let e1 = self.int_add_cong(context.int, t0, k0_d, rest_t, kt_d, e0, e_tail)?;
        let dist = self.mr_apps(mul.int_mul_distrib_add_right, &[k0, k_tail, divisor_term]);
        let e2 = self.symmetry(context.int, right_operand, mid, dist);
        Ok(Some((
            k_sum,
            self.transitivity(context.int, left_operand, mid, right_operand, e1, e2),
        )))
    }

    /// Elaborate `ProofRule::IntegerMathRemainderZero` directly into the checked
    /// mathematical core using polynomial normalization and `int_rem_mul_zero_pos` /
    /// `int_rem_mul_zero_neg`. Supports `address` and computational integer carriers
    /// as well as divisor refinement (`d_prem % d == 0`).
    pub(super) fn math_remainder_zero_evidence(
        &mut self,
        goal: &Proposition,
        premises: &[(&Proposition, TermHandle)],
    ) -> Result<TermHandle, BoundedDenotationError> {
        use crate::proof::math_remainder_zero::{
            extract_remainder_zero_goal, match_divisibility_premise, resolve_divisor_from_premises,
        };

        let Some((dividend, divisor, zero_on_left)) = extract_remainder_zero_goal(goal) else {
            return Err(BoundedDenotationError::Unsupported(
                "math remainder zero goal shape",
            ));
        };
        let premise_props: Vec<&Proposition> = premises.iter().map(|(prop, _)| *prop).collect();
        let Some((divisor_big, divisor_eq_slot)) =
            resolve_divisor_from_premises(divisor, &premise_props)
        else {
            return Err(BoundedDenotationError::Unsupported(
                "math remainder zero divisor",
            ));
        };
        let divisor_val = match crate::bounded_denotation::vocabulary::fixed_magnitude(&divisor_big)
        {
            Some((false, mag)) => IntegerValue::Unsigned(mag),
            Some((true, mag)) => i128::try_from(mag)
                .ok()
                .and_then(i128::checked_neg)
                .map(IntegerValue::Signed)
                .ok_or(BoundedDenotationError::Unsupported(
                    "math remainder zero divisor range",
                ))?,
            None => {
                return Err(BoundedDenotationError::Unsupported(
                    "math remainder zero wide divisor",
                ));
            }
        };
        let divisor_positive = !divisor_big.is_negative();
        let Some(divisor_sign_ev) = (if divisor_positive {
            self.integer_le_numeral(IntegerValue::Unsigned(1), divisor_val)?
        } else {
            self.integer_le_numeral(divisor_val, IntegerValue::Signed(-1))?
        }) else {
            return Err(BoundedDenotationError::Unsupported(
                "math remainder zero divisor sign",
            ));
        };

        let (_, order, mul, div_ops, div_laws) = self.integer_div_laws()?;
        let int = self.integer_constant()?;
        let zero = self.binary_term(false, 0)?;
        let one = self.binary_term(false, 1)?;
        let divisor_lit = self.math_literal(divisor_big.clone())?;
        let rem_head = self.constant(div_ops.int_rem);

        let mut known_divisible = KnownDivisible::new();
        for &(prop, ev) in premises {
            let Some((var_key, prem_d)) = match_divisibility_premise(prop) else {
                continue;
            };
            let Some((q_d, rem_d)) = prem_d.div_rem(&divisor_big) else {
                continue;
            };
            if !rem_d.is_zero() {
                continue;
            }
            let prem_type = self.denote(prop)?;
            if prem_d == divisor_big {
                known_divisible.insert_if_absent(var_key, prem_type, ev);
            } else {
                // Refine `rem(v, d_prem) == 0` into `rem(v, d) == 0` where `d_prem = q_d * d`.
                let vt = self.var_term(var_key)?;
                let prem_d_lit = self.math_literal(prem_d.clone())?;
                let qv = self.mr_app2(div_ops.int_quot, vt, prem_d_lit);
                let rv = self.mr_app2(div_ops.int_rem, vt, prem_d_lit);
                let qv_dp = self.binary_terms(BinaryOp::Mul, qv, prem_d_lit)?;
                let qv_dp_plus_0 = self.binary_terms(BinaryOp::Add, qv_dp, zero)?;
                let qv_dp_plus_rv = self.binary_terms(BinaryOp::Add, qv_dp, rv)?;
                let add_z = self.mr_app1(order.int_add_zero_right, qv_dp);
                let e1 = self.symmetry(int, qv_dp_plus_0, qv_dp, add_z);
                let refl_qv_dp = self.refl(int, qv_dp);
                let zero_eq_rv = self.orient_eq_type(prem_type, zero, rv, ev)?;
                let e2 = self.int_add_cong(int, qv_dp, qv_dp, zero, rv, refl_qv_dp, zero_eq_rv)?;
                let e3 = self.mr_app2(div_laws.int_quot_rem_eq, vt, prem_d_lit);
                let e12 = self.transitivity(int, qv_dp, qv_dp_plus_0, qv_dp_plus_rv, e1, e2);
                let qv_dp_eq_v = self.transitivity(int, qv_dp, qv_dp_plus_rv, vt, e12, e3);
                let v_eq_qv_dp = self.symmetry(int, qv_dp, vt, qv_dp_eq_v);

                let (_, qd_d_eq_dp) = self.numeral_mul_eq(&q_d, &divisor_big)?;
                let qd_t = self.math_literal(q_d)?;
                let qd_d = self.binary_terms(BinaryOp::Mul, qd_t, divisor_lit)?;
                let dp_eq_qd_d = self.symmetry(int, qd_d, prem_d_lit, qd_d_eq_dp);
                let refl_qv = self.refl(int, qv);
                let s1 = self.binary_terms(BinaryOp::Mul, qv, qd_d)?;
                let qv_qd = self.binary_terms(BinaryOp::Mul, qv, qd_t)?;
                let s2 = self.binary_terms(BinaryOp::Mul, qv_qd, divisor_lit)?;
                let mul_cong =
                    self.int_mul_cong(int, qv, qv, prem_d_lit, qd_d, refl_qv, dp_eq_qd_d)?;
                let assoc = self.mr_apps(mul.int_mul_assoc, &[qv, qd_t, divisor_lit]);
                let s1_eq_s2 = self.symmetry(int, s2, s1, assoc);
                let v_eq_s1 = self.transitivity(int, vt, qv_dp, s1, v_eq_qv_dp, mul_cong);
                let v_eq_s2 = self.transitivity(int, vt, s1, s2, v_eq_s1, s1_eq_s2);

                let rem_v_d = self.arena.apply_binary(rem_head, vt, divisor_lit);
                let rem_s2_d = self.arena.apply_binary(rem_head, s2, divisor_lit);
                let r_cong = self.cong_rem_left(int, rem_head, divisor_lit, vt, s2, v_eq_s2);
                let rem_zero_declaration = if divisor_positive {
                    div_laws.int_rem_mul_zero_pos
                } else {
                    div_laws.int_rem_mul_zero_neg
                };
                let rem_s2_zero =
                    self.mr_apps(rem_zero_declaration, &[qv_qd, divisor_lit, divisor_sign_ev]);
                let rem_v_d_zero =
                    self.transitivity(int, rem_v_d, rem_s2_d, zero, r_cong, rem_s2_zero);
                let rem_v_d_type = self.id(int, rem_v_d, zero);
                known_divisible.insert_if_absent(var_key, rem_v_d_type, rem_v_d_zero);
            }
        }

        let context = MultipleContext {
            defs: &[],
            math_eqs: &[],
            divisor_big,
            divisor_lit,
            divisor_sign_ev,
            divisor_positive,
            int,
            zero,
            one,
        };
        let mut active = vec![false; premises.len()];
        let Some((poly, eq_poly)) =
            self.expand_math_poly_from_premises(dividend, premises, &mut active, &context)?
        else {
            return Err(BoundedDenotationError::Unsupported(
                "math remainder zero polynomial expansion",
            ));
        };
        let Some((factor_k, poly_eq_kd)) =
            self.factor_poly_multiple(&poly, &known_divisible, &context)?
        else {
            return Err(BoundedDenotationError::Unsupported(
                "math remainder zero factorization",
            ));
        };
        let dividend_term = self.math_term(dividend)?;
        let divisor_term = self.math_term(divisor)?;
        let eval_poly_t = self.eval_poly(&poly, &context)?;
        let kd = self.binary_terms(BinaryOp::Mul, factor_k, divisor_lit)?;
        let divd_eq_kd =
            self.transitivity(int, dividend_term, eval_poly_t, kd, eq_poly, poly_eq_kd);

        let rem_divd_lit = self
            .arena
            .apply_binary(rem_head, dividend_term, divisor_lit);
        let rem_kd_lit = self.arena.apply_binary(rem_head, kd, divisor_lit);
        let rem_cong =
            self.cong_rem_left(int, rem_head, divisor_lit, dividend_term, kd, divd_eq_kd);
        let rem_zero_declaration = if divisor_positive {
            div_laws.int_rem_mul_zero_pos
        } else {
            div_laws.int_rem_mul_zero_neg
        };
        let rem_kd_zero = self.mr_apps(
            rem_zero_declaration,
            &[factor_k, divisor_lit, divisor_sign_ev],
        );
        let mut rem_eq_zero =
            self.transitivity(int, rem_divd_lit, rem_kd_lit, zero, rem_cong, rem_kd_zero);

        let rem_actual = self
            .arena
            .apply_binary(rem_head, dividend_term, divisor_term);
        if let Some(slot) = divisor_eq_slot {
            let (def_prop, def_ev) = premises[slot];
            let eq_ty = self.denote(def_prop)?;
            let d_eq = self.orient_eq_type(eq_ty, divisor_term, divisor_lit, def_ev)?;
            let cong_d = self.cong_rem_right(
                int,
                rem_head,
                dividend_term,
                divisor_term,
                divisor_lit,
                d_eq,
            );
            rem_eq_zero =
                self.transitivity(int, rem_actual, rem_divd_lit, zero, cong_d, rem_eq_zero);
        }
        if zero_on_left {
            Ok(self.symmetry(int, rem_actual, zero, rem_eq_zero))
        } else {
            Ok(rem_eq_zero)
        }
    }

    fn expand_var_poly_from_premises(
        &mut self,
        value_type: IntegerType,
        id: ValueId,
        premises: &[(&Proposition, TermHandle)],
        active: &mut [bool],
        context: &MultipleContext<'_>,
    ) -> Result<Option<(Poly, TermHandle)>, BoundedDenotationError> {
        let math_var = IntegerMathTerm::MathValue {
            source_type: value_type,
            value: id,
        };
        let scalar_var = ScalarTerm::value(id, ScalarType::Integer(value_type));
        for (slot, &(prop, ev)) in premises.iter().enumerate() {
            if active[slot] {
                continue;
            }
            match prop {
                Proposition::IntegerMathEqual(left, right) => {
                    let other = if left == &math_var && right != &math_var {
                        right
                    } else if right == &math_var && left != &math_var {
                        left
                    } else {
                        continue;
                    };
                    active[slot] = true;
                    let expanded =
                        self.expand_math_poly_from_premises(other, premises, active, context)?;
                    active[slot] = false;
                    if let Some((poly, rhs_eq)) = expanded {
                        let vt = self.var_term((value_type, id))?;
                        let rt = self.math_term(other)?;
                        let eq_ty = self.denote(prop)?;
                        let oriented = self.orient_eq_type(eq_ty, vt, rt, ev)?;
                        let pt = self.eval_poly(&poly, context)?;
                        return Ok(Some((
                            poly,
                            self.transitivity(context.int, vt, rt, pt, oriented, rhs_eq),
                        )));
                    }
                }
                Proposition::Equal(left, right) => {
                    let other = if left == &scalar_var && right != &scalar_var {
                        right
                    } else if right == &scalar_var && left != &scalar_var {
                        left
                    } else {
                        continue;
                    };
                    active[slot] = true;
                    let expanded =
                        self.expand_scalar_poly_from_premises(other, premises, active, context)?;
                    active[slot] = false;
                    if let Some((poly, rhs_eq)) = expanded {
                        let vt = self.var_term((value_type, id))?;
                        let rt = self.fixed_scalar_term(other)?;
                        let eq_ty = self.denote(prop)?;
                        let oriented = self.orient_eq_type(eq_ty, vt, rt, ev)?;
                        let pt = self.eval_poly(&poly, context)?;
                        return Ok(Some((
                            poly,
                            self.transitivity(context.int, vt, rt, pt, oriented, rhs_eq),
                        )));
                    }
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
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
                | Proposition::ModelSpecificWritten { .. } => {}
            }
        }
        let (_, _, mul) = self.ensure_integer_mul_laws()?;
        let key = (value_type, id);
        let vt = self.var_term(key)?;
        let poly = vec![(vec![key], BigInt::from_u64(1))];
        let one_v = self.binary_terms(BinaryOp::Mul, context.one, vt)?;
        let one_eq = self.mr_app1(mul.int_mul_one_left, vt);
        let eq = self.symmetry(context.int, one_v, vt, one_eq);
        Ok(Some((poly, eq)))
    }

    fn expand_math_poly_from_premises(
        &mut self,
        term: &IntegerMathTerm,
        premises: &[(&Proposition, TermHandle)],
        active: &mut [bool],
        context: &MultipleContext<'_>,
    ) -> Result<Option<(Poly, TermHandle)>, BoundedDenotationError> {
        let (core, _, _) = self.ensure_integer_mul_laws()?;
        match term {
            IntegerMathTerm::IntegerLiteral(literal) => {
                let constant = crate::integer_rules::closed_integer::big_integer_literal(*literal);
                if constant.is_zero() {
                    Ok(Some((Vec::new(), self.refl(context.int, context.zero))))
                } else {
                    let ct = self.math_literal(constant.clone())?;
                    Ok(Some((
                        vec![(Vec::new(), constant)],
                        self.refl(context.int, ct),
                    )))
                }
            }
            IntegerMathTerm::MathValue { source_type, value } => {
                self.expand_var_poly_from_premises(*source_type, *value, premises, active, context)
            }
            IntegerMathTerm::Embed(scalar) => {
                self.expand_scalar_poly_from_premises(scalar, premises, active, context)
            }
            IntegerMathTerm::Add(left, right) => {
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_math_poly_from_premises(left, premises, active, context)?,
                    self.expand_math_poly_from_premises(right, premises, active, context)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (self.math_term(left)?, self.math_term(right)?);
                let (lpt, rpt) = (self.eval_poly(&lp, context)?, self.eval_poly(&rp, context)?);
                let cong = self.int_add_cong(context.int, lt, lpt, rt, rpt, le, re)?;
                let (sum, sum_eq) = self.poly_add(&lp, &rp, context)?;
                let st = self.eval_poly(&sum, context)?;
                let left_operand = self.binary_terms(BinaryOp::Add, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Add, lpt, rpt)?;
                Ok(Some((
                    sum,
                    self.transitivity(context.int, left_operand, mid, st, cong, sum_eq),
                )))
            }
            IntegerMathTerm::Subtract(left, right) => {
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_math_poly_from_premises(left, premises, active, context)?,
                    self.expand_math_poly_from_premises(right, premises, active, context)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (self.math_term(left)?, self.math_term(right)?);
                let (lpt, rpt) = (self.eval_poly(&lp, context)?, self.eval_poly(&rp, context)?);
                let neg_rt = self.mr_app1(core.int_neg, rt);
                let neg_rpt = self.mr_app1(core.int_neg, rpt);
                let neg_re = self.int_neg_cong(context.int, rt, rpt, re)?;
                let (neg_rp, neg_rp_eq) = self.poly_neg(&rp, context)?;
                let neg_rp_t = self.eval_poly(&neg_rp, context)?;
                let neg_r_full =
                    self.transitivity(context.int, neg_rt, neg_rpt, neg_rp_t, neg_re, neg_rp_eq);
                let cong =
                    self.int_add_cong(context.int, lt, lpt, neg_rt, neg_rp_t, le, neg_r_full)?;
                let (diff, diff_eq) = self.poly_add(&lp, &neg_rp, context)?;
                let dt = self.eval_poly(&diff, context)?;
                let left_operand = self.binary_terms(BinaryOp::Sub, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Add, lpt, neg_rp_t)?;
                Ok(Some((
                    diff,
                    self.transitivity(context.int, left_operand, mid, dt, cong, diff_eq),
                )))
            }
            IntegerMathTerm::Multiply(left, right) => {
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_math_poly_from_premises(left, premises, active, context)?,
                    self.expand_math_poly_from_premises(right, premises, active, context)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (self.math_term(left)?, self.math_term(right)?);
                let (lpt, rpt) = (self.eval_poly(&lp, context)?, self.eval_poly(&rp, context)?);
                let cong = self.int_mul_cong(context.int, lt, lpt, rt, rpt, le, re)?;
                let (prod, prod_eq) = self.poly_mul(&lp, &rp, context)?;
                let pt = self.eval_poly(&prod, context)?;
                let left_operand = self.binary_terms(BinaryOp::Mul, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Mul, lpt, rpt)?;
                Ok(Some((
                    prod,
                    self.transitivity(context.int, left_operand, mid, pt, cong, prod_eq),
                )))
            }
            IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => Ok(None),
        }
    }

    fn expand_scalar_poly_from_premises(
        &mut self,
        term: &ScalarTerm,
        premises: &[(&Proposition, TermHandle)],
        active: &mut [bool],
        context: &MultipleContext<'_>,
    ) -> Result<Option<(Poly, TermHandle)>, BoundedDenotationError> {
        let (core, _, _) = self.ensure_integer_mul_laws()?;
        match term {
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(ty),
            } => self.expand_var_poly_from_premises(*ty, *id, premises, active, context),
            ScalarTerm::Integer { value, .. } => {
                let constant = unbounded_integer(*value);
                if constant.is_zero() {
                    Ok(Some((Vec::new(), self.refl(context.int, context.zero))))
                } else {
                    let ct = self.math_literal(constant.clone())?;
                    Ok(Some((
                        vec![(Vec::new(), constant)],
                        self.refl(context.int, ct),
                    )))
                }
            }
            ScalarTerm::WideInteger { .. } => {
                let Some((_, constant)) = term.integer_big() else {
                    return Ok(None);
                };
                if constant.is_zero() {
                    Ok(Some((Vec::new(), self.refl(context.int, context.zero))))
                } else {
                    let ct = self.math_literal(constant.clone())?;
                    Ok(Some((
                        vec![(Vec::new(), constant)],
                        self.refl(context.int, ct),
                    )))
                }
            }
            ScalarTerm::IntegerWiden { operand, .. }
            | ScalarTerm::IntegerExactCast { operand, .. } => {
                let Some((operation, _, None)) = IntegerOperation::from_scalar_term(term) else {
                    return Ok(None);
                };
                let Some((poly, op_eq)) =
                    self.expand_scalar_poly_from_premises(operand, premises, active, context)?
                else {
                    return Ok(None);
                };
                let cast_t = self.fixed_scalar_term(term)?;
                let inner_t = self.fixed_scalar_term(operand)?;
                let cast_id = self.law(CoreLaw::CastId(operation), &[inner_t])?;
                let pt = self.eval_poly(&poly, context)?;
                Ok(Some((
                    poly,
                    self.transitivity(context.int, cast_t, inner_t, pt, cast_id, op_eq),
                )))
            }
            ScalarTerm::ExactIntegerAdd { left, right, .. } => {
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_scalar_poly_from_premises(left, premises, active, context)?,
                    self.expand_scalar_poly_from_premises(right, premises, active, context)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (
                    self.fixed_scalar_term(left)?,
                    self.fixed_scalar_term(right)?,
                );
                let (lpt, rpt) = (self.eval_poly(&lp, context)?, self.eval_poly(&rp, context)?);
                let cong = self.int_add_cong(context.int, lt, lpt, rt, rpt, le, re)?;
                let (sum, sum_eq) = self.poly_add(&lp, &rp, context)?;
                let st = self.eval_poly(&sum, context)?;
                let left_operand = self.binary_terms(BinaryOp::Add, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Add, lpt, rpt)?;
                Ok(Some((
                    sum,
                    self.transitivity(context.int, left_operand, mid, st, cong, sum_eq),
                )))
            }
            ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_scalar_poly_from_premises(left, premises, active, context)?,
                    self.expand_scalar_poly_from_premises(right, premises, active, context)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (
                    self.fixed_scalar_term(left)?,
                    self.fixed_scalar_term(right)?,
                );
                let (lpt, rpt) = (self.eval_poly(&lp, context)?, self.eval_poly(&rp, context)?);
                let neg_rt = self.mr_app1(core.int_neg, rt);
                let neg_rpt = self.mr_app1(core.int_neg, rpt);
                let neg_re = self.int_neg_cong(context.int, rt, rpt, re)?;
                let (neg_rp, neg_rp_eq) = self.poly_neg(&rp, context)?;
                let neg_rp_t = self.eval_poly(&neg_rp, context)?;
                let neg_r_full =
                    self.transitivity(context.int, neg_rt, neg_rpt, neg_rp_t, neg_re, neg_rp_eq);
                let cong =
                    self.int_add_cong(context.int, lt, lpt, neg_rt, neg_rp_t, le, neg_r_full)?;
                let (diff, diff_eq) = self.poly_add(&lp, &neg_rp, context)?;
                let dt = self.eval_poly(&diff, context)?;
                let left_operand = self.binary_terms(BinaryOp::Sub, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Add, lpt, neg_rp_t)?;
                Ok(Some((
                    diff,
                    self.transitivity(context.int, left_operand, mid, dt, cong, diff_eq),
                )))
            }
            ScalarTerm::ExactIntegerMultiply { left, right, .. } => {
                let (Some((lp, le)), Some((rp, re))) = (
                    self.expand_scalar_poly_from_premises(left, premises, active, context)?,
                    self.expand_scalar_poly_from_premises(right, premises, active, context)?,
                ) else {
                    return Ok(None);
                };
                let (lt, rt) = (
                    self.fixed_scalar_term(left)?,
                    self.fixed_scalar_term(right)?,
                );
                let (lpt, rpt) = (self.eval_poly(&lp, context)?, self.eval_poly(&rp, context)?);
                let cong = self.int_mul_cong(context.int, lt, lpt, rt, rpt, le, re)?;
                let (prod, prod_eq) = self.poly_mul(&lp, &rp, context)?;
                let pt = self.eval_poly(&prod, context)?;
                let left_operand = self.binary_terms(BinaryOp::Mul, lt, rt)?;
                let mid = self.binary_terms(BinaryOp::Mul, lpt, rpt)?;
                Ok(Some((
                    prod,
                    self.transitivity(context.int, left_operand, mid, pt, cong, prod_eq),
                )))
            }
            ScalarTerm::Value { .. }
            | ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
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
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::IeeeFloatBits { .. } => Ok(None),
        }
    }
}

fn match_factor_divisible_prop(
    prop: &Proposition,
    scalar_type: IntegerType,
    divisor_val: IntegerValue,
) -> Option<VarKey> {
    let Proposition::Equal(lhs, rhs) = prop else {
        return None;
    };
    let (
        ScalarTerm::ExactIntegerRemainder {
            scalar_type: rem_ty,
            left,
            right,
        },
        ScalarTerm::Integer {
            scalar_type: zero_ty,
            value: zero_val,
        },
    ) = (lhs, rhs)
    else {
        return None;
    };
    if *rem_ty != scalar_type
        || *zero_ty != scalar_type
        || !matches!(
            *zero_val,
            IntegerValue::Signed(0) | IntegerValue::Unsigned(0)
        )
    {
        return None;
    }
    let ScalarTerm::Integer {
        scalar_type: div_ty,
        value: div_val,
    } = right.as_ref()
    else {
        return None;
    };
    if *div_ty != scalar_type || *div_val != divisor_val {
        return None;
    }
    let ScalarTerm::Value {
        id,
        scalar_type: ScalarType::Integer(v_ty),
    } = left.as_ref()
    else {
        return None;
    };
    if *v_ty != scalar_type {
        return None;
    }
    Some((*v_ty, *id))
}

#[cfg(test)]
mod tests {
    use crate::AcceptedProofRule;
    use crate::bounded_denotation::verify_bounded_proof_evidence;
    use mathematical_kernel::{Budget, proof_evidence_assumption_closure};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
        ScalarType, ValueId,
    };
    use terminal_psi::{IntegerAffineWitness, ProofNode, ProofRule};

    #[test]
    fn multiple_remainder_derives_polynomial_and_disjunctive_factors_without_rule_axioms() {
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let x_id = ValueId::new(1).unwrap();
        let y_id = ValueId::new(2).unwrap();
        let p_id = ValueId::new(3).unwrap();
        let first_term = ScalarTerm::value(x_id, ScalarType::Integer(u32_ty));
        let second_term = ScalarTerm::value(y_id, ScalarType::Integer(u32_ty));
        let prod_term = ScalarTerm::value(p_id, ScalarType::Integer(u32_ty));
        let lit = |raw_value: u128| {
            ScalarTerm::integer(u32_ty, IntegerValue::Unsigned(raw_value)).unwrap()
        };
        let context = PropositionContext::from_value_types([
            (x_id, ScalarType::Integer(u32_ty)),
            (y_id, ScalarType::Integer(u32_ty)),
            (p_id, ScalarType::Integer(u32_ty)),
        ])
        .unwrap();

        // 1. Disjunctive factor divisibility: p = x * y, (x % 8 == 0 \/ y % 8 == 0) |- p % 8 <= 0.
        let prod_def = Proposition::Equal(
            prod_term.clone(),
            ScalarTerm::exact_integer_multiply(u32_ty, first_term.clone(), second_term.clone())
                .unwrap(),
        );
        let rem_x =
            ScalarTerm::exact_integer_remainder(u32_ty, first_term.clone(), lit(8)).unwrap();
        let rem_y =
            ScalarTerm::exact_integer_remainder(u32_ty, second_term.clone(), lit(8)).unwrap();
        let rem_p = ScalarTerm::exact_integer_remainder(u32_ty, prod_term.clone(), lit(8)).unwrap();
        let disj = Proposition::Disjunction(vec![
            Proposition::Equal(rem_x, lit(0)),
            Proposition::Equal(rem_y, lit(0)),
        ]);
        let goal = Proposition::LessOrEqual(rem_p.clone(), lit(0));
        let proof = ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: disj.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
                witness: std::sync::Arc::new(IntegerAffineWitness {
                    root: rem_p.clone(),
                    target: rem_p.clone(),
                    definition_axioms: vec![0],
                    literal_axioms: vec![None],
                }),
            },
        };
        let decision = verify_bounded_proof_evidence(
            &context,
            &goal,
            std::slice::from_ref(&disj),
            std::slice::from_ref(&prod_def),
            &proof,
            &mut Budget::default(),
        )
        .expect("disjunctive multiple remainder derives and verifies cleanly");
        assert!(
            decision
                .rules
                .contains(&AcceptedProofRule::IntegerMultipleRemainder)
        );
        assert_eq!(
            proof_evidence_assumption_closure(&decision.arena, &decision.proof_evidence).len(),
            3,
            "only x, y, and p appear as signature assumptions"
        );

        // 2. Negative twin: non-multiple `p = x * 2 + 1` modulo 2 must reject.
        let odd_def = Proposition::Equal(
            prod_term.clone(),
            ScalarTerm::exact_integer_add(
                u32_ty,
                ScalarTerm::exact_integer_multiply(u32_ty, first_term, lit(2)).unwrap(),
                lit(1),
            )
            .unwrap(),
        );
        let rem_p_2 = ScalarTerm::exact_integer_remainder(u32_ty, prod_term, lit(2)).unwrap();
        let bad_goal = Proposition::LessOrEqual(rem_p_2.clone(), lit(0));
        let bad_proof = ProofNode {
            conclusion: bad_goal.clone(),
            rule: ProofRule::IntegerAffineBound {
                root_bound: std::sync::Arc::new(ProofNode {
                    conclusion: Proposition::Truth,
                    rule: ProofRule::Primitive(crate::PrimitiveJudgment::Truth),
                }),
                witness: std::sync::Arc::new(IntegerAffineWitness {
                    root: rem_p_2.clone(),
                    target: rem_p_2,
                    definition_axioms: vec![0],
                    literal_axioms: vec![None],
                }),
            },
        };
        assert!(
            verify_bounded_proof_evidence(
                &context,
                &bad_goal,
                &[],
                std::slice::from_ref(&odd_def),
                &bad_proof,
                &mut Budget::default(),
            )
            .is_err()
        );
    }

    #[test]
    fn known_divisible_preserves_first_or_replaces_on_branch() {
        use super::{KnownDivisible, Term, TermArena};
        let mut arena = TermArena::new();
        let h0 = arena.insert(Term::Two);
        let h1 = arena.insert(Term::TwoZero);
        let h2 = arena.insert(Term::TwoOne);
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let k1 = (u32_ty, ValueId::new(1).unwrap());
        let k2 = (u32_ty, ValueId::new(2).unwrap());

        let mut known = KnownDivisible::new();
        assert_eq!(known.len(), 0);
        assert!(known.get_entry(k1).is_none());

        known.insert_if_absent(k1, h0, h1);
        known.insert_if_absent(k1, h2, h2);
        assert_eq!(known.len(), 1);
        assert_eq!(known.get_entry(k1), Some((k1, (h0, h1))));

        known.insert_or_replace(k1, h1, h2);
        assert_eq!(known.len(), 1);
        assert_eq!(known.get_entry(k1), Some((k1, (h1, h2))));

        known.insert_or_replace(k2, h0, h2);
        assert_eq!(known.len(), 2);
        assert_eq!(known.get_entry(k2), Some((k2, (h0, h2))));
    }

    #[test]
    fn math_remainder_zero_derives_address_alignment_and_rejects_unaligned() {
        use semantic_vocabulary::IntegerMathTerm;
        let address_type = IntegerType::address(64).unwrap();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let base_id = ValueId::new(1).unwrap();
        let idx_id = ValueId::new(2).unwrap();
        let offset_id = ValueId::new(3).unwrap();
        let slot_id = ValueId::new(4).unwrap();

        let context = PropositionContext::from_value_types([
            (base_id, ScalarType::Integer(address_type)),
            (idx_id, ScalarType::Integer(u64_ty)),
            (offset_id, ScalarType::Integer(u64_ty)),
            (slot_id, ScalarType::Integer(address_type)),
        ])
        .unwrap();

        let m_base = IntegerMathTerm::MathValue {
            source_type: address_type,
            value: base_id,
        };
        let m_offset = IntegerMathTerm::MathValue {
            source_type: u64_ty,
            value: offset_id,
        };
        let m_slot = IntegerMathTerm::MathValue {
            source_type: address_type,
            value: slot_id,
        };
        let m_lit = |raw_value: u128| IntegerMathTerm::literal(IntegerValue::Unsigned(raw_value));
        let math_eq = |left_term: IntegerMathTerm, right_term: IntegerMathTerm| {
            if left_term <= right_term {
                Proposition::IntegerMathEqual(left_term, right_term)
            } else {
                Proposition::IntegerMathEqual(right_term, left_term)
            }
        };

        // Premises:
        // [0] embed(base) % 8 == 0
        // [1] offset == idx * 16u64
        // [2] embed(slot) == embed(base) + embed(offset)
        let p0 = math_eq(
            IntegerMathTerm::Remainder(Box::new(m_base.clone()), Box::new(m_lit(8))),
            m_lit(0),
        );
        let p1 = Proposition::Equal(
            ScalarTerm::value(offset_id, ScalarType::Integer(u64_ty)),
            ScalarTerm::exact_integer_multiply(
                u64_ty,
                ScalarTerm::value(idx_id, ScalarType::Integer(u64_ty)),
                ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(16)).unwrap(),
            )
            .unwrap(),
        );
        let p2 = math_eq(
            m_slot.clone(),
            IntegerMathTerm::Add(Box::new(m_base.clone()), Box::new(m_offset)),
        );
        let assumptions = vec![p0.clone(), p1.clone(), p2.clone()];
        let premise_nodes = vec![
            std::sync::Arc::new(ProofNode {
                conclusion: p0.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            std::sync::Arc::new(ProofNode {
                conclusion: p1.clone(),
                rule: ProofRule::Assumption { index: 1 },
            }),
            std::sync::Arc::new(ProofNode {
                conclusion: p2.clone(),
                rule: ProofRule::Assumption { index: 2 },
            }),
        ];

        // 1. Positive: `0 == embed(slot) % 8` (canonical orientation).
        let goal_8 = math_eq(
            m_lit(0),
            IntegerMathTerm::Remainder(Box::new(m_slot.clone()), Box::new(m_lit(8))),
        );
        let proof_8 = ProofNode {
            conclusion: goal_8.clone(),
            rule: ProofRule::IntegerMathRemainderZero(premise_nodes.clone()),
        };
        let d8 = verify_bounded_proof_evidence(
            &context,
            &goal_8,
            &assumptions,
            &[],
            &proof_8,
            &mut Budget::default(),
        )
        .expect("address + idx * 16 % 8 == 0 derives and verifies in kernel");
        assert!(
            d8.rules
                .contains(&AcceptedProofRule::IntegerMathRemainderZero)
        );

        // 2. Positive: divisor refinement `embed(slot) % 4 == 0` from `embed(base) % 8 == 0`.
        let goal_4 = math_eq(
            IntegerMathTerm::Remainder(Box::new(m_slot), Box::new(m_lit(4))),
            m_lit(0),
        );
        let proof_4 = ProofNode {
            conclusion: goal_4.clone(),
            rule: ProofRule::IntegerMathRemainderZero(premise_nodes),
        };
        let d4 = verify_bounded_proof_evidence(
            &context,
            &goal_4,
            &assumptions,
            &[],
            &proof_4,
            &mut Budget::default(),
        )
        .expect("divisor refinement 8 -> 4 derives and verifies in kernel");
        assert!(
            d4.rules
                .contains(&AcceptedProofRule::IntegerMathRemainderZero)
        );

        // 3. Negative twin: `(embed(base) + 3) % 8 == 0` must reject.
        let bad_goal = math_eq(
            IntegerMathTerm::Remainder(
                Box::new(IntegerMathTerm::Add(Box::new(m_base), Box::new(m_lit(3)))),
                Box::new(m_lit(8)),
            ),
            m_lit(0),
        );
        let bad_proof = ProofNode {
            conclusion: bad_goal.clone(),
            rule: ProofRule::IntegerMathRemainderZero(vec![std::sync::Arc::new(ProofNode {
                conclusion: p0,
                rule: ProofRule::Assumption { index: 0 },
            })]),
        };
        assert!(
            verify_bounded_proof_evidence(
                &context,
                &bad_goal,
                &assumptions,
                &[],
                &bad_proof,
                &mut Budget::default(),
            )
            .is_err()
        );
    }
}
