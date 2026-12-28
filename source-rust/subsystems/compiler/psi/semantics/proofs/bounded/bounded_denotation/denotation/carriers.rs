// Denotes scalar carriers, IEEE float literals and exactness predicates, content
// algebras, fixed-width and mathematical integer terms, and leaf propositions
// into `mathematical_kernel` terms.

use super::denotation::flat_index_hash;
use super::*;

#[inline]
pub(in crate::bounded_denotation) fn lift_simple_computational_scalar(
    term: &ScalarTerm,
) -> Option<IntegerMathTerm> {
    match term {
        ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Integer(source_type),
        } if source_type.is_computational() => Some(IntegerMathTerm::MathValue {
            source_type: *source_type,
            value: *id,
        }),
        ScalarTerm::Integer { scalar_type, value } if scalar_type.is_computational() => {
            Some(IntegerMathTerm::literal(*value))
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
        | ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

impl Denotation {
    pub(in crate::bounded_denotation) fn carrier(
        &mut self,
        scalar_type: ScalarType,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if scalar_type == ScalarType::Boolean {
            return Ok(self.two);
        }
        if let ScalarType::IeeeFloat(format) = scalar_type {
            if let Some(&carrier_position) = self.tables.carriers.get(&scalar_type) {
                return Ok(self.constant(carrier_position));
            }
            let integer_carrier = self.integer_constant()?;
            let meaning_carrier = self.meaning_carrier(format)?;
            let body = self.sigma(integer_carrier, meaning_carrier);
            let carrier_position = self.position()?;
            self.declarations
                .push(Declaration::definition(0, self.type_zero, body));
            self.tables.carriers.insert(scalar_type, carrier_position);
            return Ok(self.constant(carrier_position));
        }
        let carrier_position = self.interned_keyed(
            |denotation| &mut denotation.tables.carriers,
            scalar_type,
            |denotation| Ok(denotation.type_zero),
        )?;
        Ok(self.constant(carrier_position))
    }

    /// Classifies an IEEE-754 float literal into `(raw_bits, meaning_tag)` where
    /// finite values carry their order-isomorphic signed-magnitude integer.
    pub(super) fn ieee_float_literal_parts(
        value: semantic_vocabulary::IeeeFloatValue,
    ) -> (u128, Option<Result<i128, u8>>) {
        let (raw_bits, is_negative, exponent_is_all_ones, has_nonzero_fraction, magnitude) =
            match value {
                semantic_vocabulary::IeeeFloatValue::Binary32(bits) => (
                    u128::from(bits),
                    (bits >> 31) != 0,
                    ((bits >> 23) & 0xff) == 0xff,
                    (bits & 0x7f_ffff) != 0,
                    u128::from(bits & 0x7fff_ffff),
                ),
                semantic_vocabulary::IeeeFloatValue::Binary64(bits) => (
                    u128::from(bits),
                    (bits >> 63) != 0,
                    ((bits >> 52) & 0x7ff) == 0x7ff,
                    (bits & 0xf_ffff_ffff_ffff) != 0,
                    u128::from(bits & 0x7fff_ffff_ffff_ffff),
                ),
            };
        let meaning = if exponent_is_all_ones {
            if has_nonzero_fraction {
                Some(Err(0)) // NaN
            } else if is_negative {
                Some(Err(1)) // NegInf
            } else {
                Some(Err(2)) // PosInf
            }
        } else if magnitude == 0 {
            if is_negative {
                Some(Err(3)) // NegZero
            } else {
                Some(Ok(0)) // +0.0
            }
        } else {
            let signed = if is_negative {
                -(magnitude as i128)
            } else {
                magnitude as i128
            };
            Some(Ok(signed))
        };
        (raw_bits, meaning)
    }

    pub(in crate::bounded_denotation) fn ieee_literal_meaning_term(
        &mut self,
        value: semantic_vocabulary::IeeeFloatValue,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let (binary_declarations, ops) = self.ensure_ieee_ops()?;
        let (_, meaning_tag) = Self::ieee_float_literal_parts(value);
        Ok(match meaning_tag {
            Some(Err(0)) => self.constant(ops.ieee_nan),
            Some(Err(1)) => self.constant(ops.ieee_neg_inf),
            Some(Err(2)) => self.constant(ops.ieee_pos_inf),
            Some(Err(3)) => self.constant(ops.ieee_neg_zero),
            Some(Ok(signed_magnitude)) => {
                let magnitude_term = mathematical_kernel::arithmetic::bin_int_literal(
                    &mut self.arena,
                    binary_declarations,
                    signed_magnitude < 0,
                    signed_magnitude.unsigned_abs(),
                );
                let finite_constructor = self.constant(ops.ieee_finite);
                self.app(finite_constructor, magnitude_term)
            }
            _ => unreachable!(),
        })
    }

    pub(in crate::bounded_denotation) fn ieee_float_literal_term(
        &mut self,
        value: semantic_vocabulary::IeeeFloatValue,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let key = ScalarTerm::IeeeFloatLiteral(value);
        if let Some(&literal_position) = self.tables.terms.get(&key) {
            return Ok(self.constant(literal_position));
        }
        let format = value.format();
        let float_carrier = self.carrier(ScalarType::IeeeFloat(format))?;
        let (raw_bits, _) = Self::ieee_float_literal_parts(value);
        let raw_bits_term = self.math_literal(BigInt::from_u128(raw_bits))?;
        let meaning_term = self.ieee_literal_meaning_term(value)?;
        let body = self.pair(raw_bits_term, meaning_term);
        let literal_position = self.position()?;
        self.declarations
            .push(Declaration::definition(0, float_carrier, body));
        self.tables.terms.insert(key, literal_position);
        Ok(self.constant(literal_position))
    }

    /// Defines `float_int_exact(format, target) : Meaning(format) -> Type0` as
    /// the product of its three IEEE converter preconditions together with an
    /// exact-integrality core predicate so precondition entailment is projection.
    pub(in crate::bounded_denotation) fn float_integer_exact_predicate(
        &mut self,
        format: IeeeFloatFormat,
        target: IntegerType,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(&decl_pos) = self.tables.float_integer_exact.get(&(format, target)) {
            return Ok(decl_pos);
        }
        let carrier = semantic_vocabulary::fixed_integer_type(target).map_err(|_| {
            BoundedDenotationError::Unsupported(
                "float-to-integer exactness requires a fixed-width integer target",
            )
        })?;
        let dummy = ScalarTerm::IeeeFloatLiteral(match format {
            IeeeFloatFormat::Binary32 => semantic_vocabulary::IeeeFloatValue::Binary32(0),
            IeeeFloatFormat::Binary64 => semantic_vocabulary::IeeeFloatValue::Binary64(0),
        });
        let preconditions = semantic_vocabulary::float_integer_preconditions(dummy, carrier)
            .map_err(|_| BoundedDenotationError::Unsupported("float integer preconditions"))?;
        if preconditions.len() != 3 {
            return Err(BoundedDenotationError::Unsupported(
                "expected three float-to-integer preconditions",
            ));
        }
        let (
            Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::LessThan,
                right: upper_lit,
                ..
            },
            Proposition::ScalarIeeeFloatComparison {
                kind: lower_kind,
                left: lower_lit,
                ..
            },
        ) = (&preconditions[1], &preconditions[2])
        else {
            return Err(BoundedDenotationError::Unsupported(
                "unexpected float-to-integer precondition shape",
            ));
        };
        let meaning_ty = self.meaning_carrier(format)?;
        let eq_decl = self.ieee_comparison_decl(format, IeeeFloatComparisonKind::Equal)?;
        let lt_decl = self.ieee_comparison_decl(format, IeeeFloatComparisonKind::LessThan)?;
        let lower_declaration = self.ieee_comparison_decl(format, *lower_kind)?;
        let core_pos = self.interned_keyed(
            |denotation| &mut denotation.tables.float_integer_exact_core,
            (format, target),
            |denotation| {
                let meaning_ty = denotation.meaning_carrier(format)?;
                Ok(denotation.pi(meaning_ty, denotation.type_zero))
            },
        )?;
        let eq_c = self.constant(eq_decl);
        let lt_c = self.constant(lt_decl);
        let lower_c = self.constant(lower_declaration);
        let core_c = self.constant(core_pos);
        let upper_m = self.projected_float(upper_lit)?;
        let lower_m = self.projected_float(lower_lit)?;

        // Inside `λ(m : meaning_ty). Σ(_:c0). Σ(_:c1). Σ(_:c2). c3`:
        let m3 = self.var(3);
        let c3 = self.app(core_c, m3);

        let m2 = self.var(2);
        let lower_cmp = self.arena.apply_arguments(lower_c, &[lower_m, m2]);
        let c2 = self.id(self.two, lower_cmp, self.two_one);
        let t2 = self.sigma(c2, c3);

        let m1 = self.var(1);
        let upper_cmp = self.arena.apply_arguments(lt_c, &[m1, upper_m]);
        let c1 = self.id(self.two, upper_cmp, self.two_one);
        let t1 = self.sigma(c1, t2);

        let m0 = self.var(0);
        let self_eq = self.arena.apply_arguments(eq_c, &[m0, m0]);
        let c0 = self.id(self.two, self_eq, self.two_one);
        let t0 = self.sigma(c0, t1);

        let body = self.lam(meaning_ty, t0);
        let value_type = self.pi(meaning_ty, self.type_zero);
        let decl_pos = self.position()?;
        self.declarations
            .push(Declaration::definition(0, value_type, body));
        self.tables
            .float_integer_exact
            .insert((format, target), decl_pos);
        Ok(decl_pos)
    }

    /// Derives `ProofRule::FloatIntegerConversion` directly in the mathematical
    /// kernel: precondition entailment projects from `float_integer_exact_predicate`,
    /// and finite-nonzero literal transport lifts IEEE equality to `Id IeeeMeaning`
    /// via `ieee_eq_nonzero_finite_to_id` and transports with `IdElim`.
    pub(in crate::bounded_denotation) fn float_integer_conversion_evidence(
        &mut self,
        goal: &Proposition,
        premise: &Proposition,
        prem_ev: TermHandle,
        computed: Option<(&Proposition, TermHandle)>,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let Some((_comp_prop, comp_ev)) = computed else {
            let Proposition::IeeeFloatIntegerExact { source, target } = premise else {
                return Err(BoundedDenotationError::Unsupported(
                    "float integer conversion precondition requires exact premise",
                ));
            };
            let carrier = semantic_vocabulary::fixed_integer_type(*target).map_err(|_| {
                BoundedDenotationError::Unsupported("float integer conversion carrier")
            })?;
            let preconditions = semantic_vocabulary::float_integer_preconditions(
                source.clone(),
                carrier,
            )
            .map_err(|_| {
                BoundedDenotationError::Unsupported("float integer conversion preconditions")
            })?;
            let precondition_index = preconditions
                .iter()
                .position(|precond| precond == goal)
                .ok_or(BoundedDenotationError::Unsupported(
                    "float integer conversion goal not in preconditions",
                ))?;
            return Ok(match precondition_index {
                0 => self.fst(prem_ev),
                1 => {
                    let s1 = self.snd(prem_ev);
                    self.fst(s1)
                }
                2 => {
                    let s1 = self.snd(prem_ev);
                    let s2 = self.snd(s1);
                    self.fst(s2)
                }
                _ => unreachable!(),
            });
        };

        // Case 2: IEEE equality `subject == lit` (or `lit == subject`) at a finite
        // nonzero literal `lit`, transporting `comp_ev` to `goal`.
        let Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::Equal,
            format,
            left,
            right,
        } = premise
        else {
            return Err(BoundedDenotationError::Unsupported(
                "float integer conversion transport requires IEEE equality premise",
            ));
        };
        let (subject, lit, flipped) = match (left, right) {
            (subj, ScalarTerm::IeeeFloatLiteral(float_bits)) => (subj, *float_bits, false),
            (ScalarTerm::IeeeFloatLiteral(float_bits), subj) => (subj, *float_bits, true),
            _ => {
                return Err(BoundedDenotationError::Unsupported(
                    "float integer conversion transport requires a literal operand",
                ));
            }
        };
        let (_, Some(Ok(float_val))) = Self::ieee_float_literal_parts(lit) else {
            return Err(BoundedDenotationError::Unsupported(
                "float integer conversion transport requires a finite nonzero literal",
            ));
        };
        if float_val == 0 {
            return Err(BoundedDenotationError::Unsupported(
                "float integer conversion transport cannot transport across zero",
            ));
        }
        let goal_valid = match goal {
            Proposition::IeeeFloatIntegerExact { source, .. } => source == subject,
            Proposition::ScalarIeeeFloatComparison { format: gfmt, .. } => gfmt == format,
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
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => false,
        };
        if !goal_valid {
            return Err(BoundedDenotationError::Unsupported(
                "float integer conversion transport goal mismatch",
            ));
        }

        let (bin, bl, ieee) = self.ensure_ieee_order_laws()?;
        let q_pos = mathematical_kernel::arithmetic::bin_pos_literal(
            &mut self.arena,
            bin,
            float_val.unsigned_abs(),
        );
        let q_t = mathematical_kernel::arithmetic::bin_int_literal(
            &mut self.arena,
            bin,
            float_val < 0,
            float_val.unsigned_abs(),
        );
        let lit_term = ScalarTerm::IeeeFloatLiteral(lit);
        let subj_m = self.projected_float(subject)?;
        let lit_m = self.projected_float(&lit_term)?;
        let oriented_eq = if flipped {
            let sym = self.constant(ieee.ieee_eq_sym);
            self.arena.apply_arguments(sym, &[lit_m, subj_m, prem_ev])
        } else {
            prem_ev
        };

        // Prove `nz : Id BinInt q_t BZero -> Empty` directly from constructor discrimination.
        let nz_fn = self.constant(if float_val > 0 {
            bl.bin_pos_ne_zero
        } else {
            bl.bin_neg_ne_zero
        });
        let nz = self.app(nz_fn, q_pos);

        let to_id = self.constant(ieee.ieee_eq_nonzero_finite_to_id);
        let subj_eq_lit = self
            .arena
            .apply_arguments(to_id, &[subj_m, q_t, nz, oriented_eq]);
        let meaning_type = self.meaning_carrier(*format)?;
        let lit_eq_subj = self.symmetry(meaning_type, subj_m, lit_m, subj_eq_lit);

        match goal {
            Proposition::IeeeFloatIntegerExact { source, target } if source == subject => {
                let pred_pos = self.float_integer_exact_predicate(*format, *target)?;
                let pred = self.constant(pred_pos);
                let witness_var = self.var(1);
                let body = self.app(pred, witness_var);
                Ok(self.id_elim(meaning_type, lit_m, subj_m, lit_eq_subj, comp_ev, body))
            }
            Proposition::ScalarIeeeFloatComparison {
                kind,
                format: gfmt,
                left: gl,
                right: gr,
            } if gfmt == format => {
                let (canonical_kind, expected_bit) = match kind {
                    IeeeFloatComparisonKind::Equal
                    | IeeeFloatComparisonKind::LessThan
                    | IeeeFloatComparisonKind::LessOrEqual => (*kind, self.two_one),
                    IeeeFloatComparisonKind::NotEqual
                    | IeeeFloatComparisonKind::NotLessThan
                    | IeeeFloatComparisonKind::NotLessOrEqual => (kind.negated(), self.two_zero),
                };
                let comp_pos = self.ieee_comparison_decl(*gfmt, canonical_kind)?;
                let comp = self.constant(comp_pos);
                let wl = if gl == subject {
                    self.var(1)
                } else {
                    self.projected_float(gl)?
                };
                let wr = if gr == subject {
                    self.var(1)
                } else {
                    self.projected_float(gr)?
                };
                let app = self.arena.apply_arguments(comp, &[wl, wr]);
                let body = self.id(self.two, app, expected_bit);
                Ok(self.id_elim(meaning_type, lit_m, subj_m, lit_eq_subj, comp_ev, body))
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
            | Proposition::ModelSpecificWritten { .. } => Err(BoundedDenotationError::Unsupported(
                "float integer conversion transport goal mismatch",
            )),
        }
    }

    pub(in crate::bounded_denotation) fn content_carrier(
        &mut self,
        algebra: &ContentAlgebra,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if let Some(&carrier_term) = self.tables.content_carriers.get(algebra) {
            return Ok(carrier_term);
        }
        let parameter_declaration_index = self.interned_keyed(
            |denotation| &mut denotation.tables.content_parameters,
            algebra.parameter.clone(),
            |denotation| Ok(denotation.type_zero),
        )?;
        let parameter_term = self.constant(parameter_declaration_index);
        let carrier_term =
            self.content_carrier_at(algebra.kind, parameter_term, Level::Constant(0))?;
        self.tables
            .content_carriers
            .insert(algebra.clone(), carrier_term);
        Ok(carrier_term)
    }

    pub(in crate::bounded_denotation) fn content_carrier_at(
        &mut self,
        kind: ContentAlgebraKind,
        parameter: TermHandle,
        level: Level,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let slot = usize::from(matches!(kind, ContentAlgebraKind::Quantity));
        let declaration = match self.tables.content_families[slot] {
            Some(decl_pos) => decl_pos,
            None => {
                let dom = self
                    .arena
                    .insert(Term::Sort(Sort::Type(Level::Parameter(0))));
                let value_type = self.pi(dom, self.type_zero);
                let decl_pos = self.position()?;
                self.declarations
                    .push(Declaration::assumption(1, value_type));
                self.tables.content_families[slot] = Some(decl_pos);
                decl_pos
            }
        };
        let head_fn = self.arena.insert(Term::Constant {
            declaration,
            levels: vec![level],
        });
        Ok(self.app(head_fn, parameter))
    }

    pub(in crate::bounded_denotation) fn content_term(
        &mut self,
        alg: &ContentAlgebra,
        term: &ContentTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let term_pos = self.interned_keyed(
            |denotation| &mut denotation.tables.content_terms,
            (alg.clone(), term.clone()),
            |denotation| denotation.content_carrier(alg),
        )?;
        Ok(self.constant(term_pos))
    }

    pub(in crate::bounded_denotation) fn integer_operation(
        &mut self,
        operation: IntegerOperation,
    ) -> Result<u32, BoundedDenotationError> {
        let declaration_position = self.interned_keyed(
            |denotation| &mut denotation.tables.integer_operations,
            operation,
            |denotation| {
                let mut ty = match operation {
                    #[cfg(test)]
                    IntegerOperation::TypedEqual(_) => denotation.two,
                    IntegerOperation::TypedValue(ty) => {
                        denotation.carrier(ScalarType::Integer(ty))?
                    }
                    _ => denotation.integer_constant()?,
                };
                let dom = match operation {
                    #[cfg(test)]
                    IntegerOperation::TypedEqual(ty) => {
                        denotation.carrier(ScalarType::Integer(ty))?
                    }
                    IntegerOperation::MathematicalValue(ty) => {
                        denotation.carrier(ScalarType::Integer(ty))?
                    }
                    _ => denotation.integer_constant()?,
                };
                for _ in 0..operation.arity() {
                    ty = denotation.pi(dom, ty);
                }
                Ok(ty)
            },
        )?;
        self.tables
            .integer_operation_by_decl
            .insert(declaration_position, operation);
        Ok(declaration_position)
    }

    pub(in crate::bounded_denotation) fn apply_integer_operation(
        &mut self,
        operation: IntegerOperation,
        term_handle: TermHandle,
        right_term: Option<TermHandle>,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let op_pos = self.integer_operation(operation)?;
        let op_fn = self.constant(op_pos);
        Ok(match right_term {
            Some(right_term) => self.arena.apply_binary(op_fn, term_handle, right_term),
            None => self.app(op_fn, term_handle),
        })
    }

    /// Integer theorem parameters bind their exact mathematical values. Map
    /// those same terms into the original computational type so abstracting a
    /// parameter also abstracts every occurrence of it in an identity.
    pub(in crate::bounded_denotation) fn typed_integer_value(
        &mut self,
        value_type: IntegerType,
        subject: &ScalarTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let value = self.fixed_scalar_term(subject)?;
        self.apply_integer_operation(IntegerOperation::TypedValue(value_type), value, None)
    }

    /// Apply one function to both ends of a proved identity by identity elimination.
    pub(in crate::bounded_denotation) fn map_integer_identity(
        &mut self,
        operation: IntegerOperation,
        domain: TermHandle,
        codomain: TermHandle,
        left: TermHandle,
        right: TermHandle,
        proof: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let image = self.apply_integer_operation(operation, left, None)?;
        let endpoint = self.var(1);
        let other = self.apply_integer_operation(operation, endpoint, None)?;
        let body = self.id(codomain, image, other);
        let base = self.refl(codomain, image);
        Ok(self.id_elim(domain, left, right, proof, base, body))
    }

    /// A theorem binds its integer inputs together with their carrier bounds.
    /// A literal supplies those bounds by computation. Only those bounds
    /// license recovering the exact integer after conversion to a finite type.
    pub(in crate::bounded_denotation) fn integer_round_trip(
        &mut self,
        value_type: IntegerType,
        subject: &ScalarTerm,
        value: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let mut arguments = [value; 3];
        let mut argument_length = 1usize;
        for (index, endpoint) in round_trip_endpoints(value_type)?.into_iter().enumerate() {
            let Some(endpoint) = endpoint else {
                continue;
            };
            let lower = index == 0;
            let evidence = match subject {
                ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. } => {
                    self.carrier_bound(subject, lower, &value_type)?.1
                }
                ScalarTerm::WideInteger { value, .. }
                    if lower && !value.is_negative() && endpoint.is_zero() =>
                {
                    self.positive_wide_lower_bound(value)?
                }
                literal @ ScalarTerm::Integer { .. }
                    if let Some((_, exact)) = literal.integer_value() =>
                {
                    let Some(endpoint) = value_type.compact_literal(&endpoint) else {
                        return Ok(None);
                    };
                    let proof = if lower {
                        self.integer_le_numeral(endpoint, exact)?
                    } else {
                        self.integer_le_numeral(exact, endpoint)?
                    };
                    let Some(proof) = proof else {
                        return Ok(None);
                    };
                    proof
                }
                ScalarTerm::DeclarationApplication { .. }
                | ScalarTerm::Application { .. }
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
            arguments[argument_length] = evidence;
            argument_length += 1;
        }
        self.law(
            CoreLaw::IntegerValueRoundTrip(value_type),
            &arguments[..argument_length],
        )
        .map(Some)
    }

    /// Source predicates can spell a true comparison as an equality of exact
    /// numeric values. Construct the conversion over the same variables so
    /// that closing a theorem does not leave a subject-specific rule assumption.
    pub(in crate::bounded_denotation) fn numeric_comparison_evidence(
        &mut self,
        premise: &Proposition,
        goal: &Proposition,
        evidence: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (comparison, numeric, comparison_first) =
            if let Some(cmp) = equality_rules::true_integer_comparison(premise) {
                (cmp, goal, true)
            } else if let Some(cmp) = equality_rules::true_integer_comparison(goal) {
                (cmp, premise, false)
            } else {
                return Ok(None);
            };
        let (ty, left, right, truth_on_left) = comparison;
        let Proposition::Equal(left_term, right_term) = numeric else {
            return Ok(None);
        };
        if left_term != left
            || right_term != right
            || ty.is_address()
            || [left_term, right_term]
                .iter()
                .any(|operand| operand.scalar_type() != ScalarType::Integer(ty))
        {
            return Ok(None);
        }
        let (left_term, right_term) = (
            self.fixed_scalar_term(left_term)?,
            self.fixed_scalar_term(right_term)?,
        );
        let (_, cmp) = self.integer_compare_ops()?;
        let int = self.integer_constant()?;
        let eq_bool = self.constant(cmp.int_eq_bool);
        let compared = self.arena.apply_binary(eq_bool, left_term, right_term);
        let numeric_identity = self.denote(numeric)?;
        let comparison_order = self.id(int, left_term, right_term);
        if !comparison_first {
            let Some(eq_int) =
                self.oriented_evidence(numeric_identity, comparison_order, evidence)?
            else {
                return Ok(None);
            };
            let to_bool = self.constant(cmp.int_eq_to_eq_bool_true);
            let applied = self
                .arena
                .apply_arguments(to_bool, &[left_term, right_term, eq_int]);
            return Ok(Some(if truth_on_left {
                self.symmetry(self.two, compared, self.two_one, applied)
            } else {
                applied
            }));
        }
        let evidence = if truth_on_left {
            self.symmetry(self.two, self.two_one, compared, evidence)
        } else {
            evidence
        };
        let to_eq = self.constant(cmp.int_eq_bool_true_to_eq);
        let numeric_proof = self
            .arena
            .apply_arguments(to_eq, &[left_term, right_term, evidence]);
        self.oriented_evidence(comparison_order, numeric_identity, numeric_proof)
    }

    /// Connect checked `int_eq_bool` equality with `DeclarationIdentity` on the
    /// integer carrier without relying on an assumed comparison law.
    pub(in crate::bounded_denotation) fn integer_comparison_evidence(
        &mut self,
        bridge: equality_rules::IntegerComparisonBridge<'_>,
        evidence: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let equality_rules::IntegerComparisonBridge {
            ty,
            left,
            right,
            comparison_first,
            truth_on_left,
        } = bridge;
        let (lx, ly) = (
            self.fixed_scalar_term(left)?,
            self.fixed_scalar_term(right)?,
        );
        let (_, cmp) = self.integer_compare_ops()?;
        let int = self.integer_constant()?;
        let carrier = self.carrier(ScalarType::Integer(ty))?;
        let encode = IntegerOperation::TypedValue(ty);
        let eq_bool = self.constant(cmp.int_eq_bool);
        let compared = self.arena.apply_binary(eq_bool, lx, ly);
        if comparison_first {
            let evidence = if truth_on_left {
                self.symmetry(self.two, self.two_one, compared, evidence)
            } else {
                evidence
            };
            let to_eq = self.constant(cmp.int_eq_bool_true_to_eq);
            let eq_int = self.arena.apply_arguments(to_eq, &[lx, ly, evidence]);
            return self.map_integer_identity(encode, int, carrier, lx, ly, eq_int);
        }
        let (Some(round_x), Some(round_y)) = (
            self.integer_round_trip(ty, left, lx)?,
            self.integer_round_trip(ty, right, ly)?,
        ) else {
            return Err(BoundedDenotationError::Unsupported(
                "integer comparison identity round trip",
            ));
        };
        let (tx, ty_y) = (
            self.apply_integer_operation(encode, lx, None)?,
            self.apply_integer_operation(encode, ly, None)?,
        );
        let decode = IntegerOperation::MathematicalValue(ty);
        let exact = self.map_integer_identity(decode, carrier, int, tx, ty_y, evidence)?;
        let (dx, dy) = (
            self.apply_integer_operation(decode, tx, None)?,
            self.apply_integer_operation(decode, ty_y, None)?,
        );
        let x_to_dx = self.symmetry(int, dx, lx, round_x);
        let x_to_dy = self.transitivity(int, lx, dx, dy, x_to_dx, exact);
        let eq_int = self.transitivity(int, lx, dy, ly, x_to_dy, round_y);
        let to_bool = self.constant(cmp.int_eq_to_eq_bool_true);
        let applied = self.arena.apply_arguments(to_bool, &[lx, ly, eq_int]);
        Ok(if truth_on_left {
            self.symmetry(self.two, compared, self.two_one, applied)
        } else {
            applied
        })
    }

    pub(in crate::bounded_denotation) fn integer_relation_term(
        &mut self,
        term: &ScalarTerm,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (kind, left_term, right_term) = match term {
            ScalarTerm::IntegerEqual { left, right, .. } => (RelOp::Eq, left, right),
            ScalarTerm::IntegerLessThan { left, right, .. } => (RelOp::Lt, left, right),
            ScalarTerm::IntegerLessOrEqual { left, right, .. } => (RelOp::Le, left, right),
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
        let (lt, rt) = (
            self.fixed_scalar_term(left_term)?,
            self.fixed_scalar_term(right_term)?,
        );
        let (_, cmp) = self.integer_compare_ops()?;
        let declaration = match kind {
            RelOp::Eq => cmp.int_eq_bool,
            RelOp::Lt => cmp.int_lt_bool,
            RelOp::Le => cmp.int_le_bool,
        };
        let head = self.constant(declaration);
        Ok(Some(self.arena.apply_binary(head, lt, rt)))
    }

    /// Denote an indexed `StructuralRead` as an applied function over its denoted
    /// index terms so equality transport rewrites indices by kernel `IdElim`.
    pub(in crate::bounded_denotation) fn indexed_structural_read(
        &mut self,
        term: &ScalarTerm,
        codomain: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ScalarTerm::StructuralRead {
            root,
            path,
            scalar_type,
        } = term
        else {
            return Ok(None);
        };
        if !path
            .iter()
            .any(|step| matches!(step, semantic_vocabulary::ScalarReadProjection::Index(_)))
        {
            return Ok(None);
        }
        let mut shape = Vec::with_capacity(path.len());
        let mut indices = Vec::new();
        for step in path {
            match step {
                semantic_vocabulary::ScalarReadProjection::Static(seg) => {
                    shape.push(IndexedReadStep::Static(*seg));
                }
                semantic_vocabulary::ScalarReadProjection::Referent => {
                    shape.push(IndexedReadStep::Referent);
                }
                semantic_vocabulary::ScalarReadProjection::Extent => {
                    shape.push(IndexedReadStep::Extent);
                }
                semantic_vocabulary::ScalarReadProjection::Alignment => {
                    shape.push(IndexedReadStep::Alignment);
                }
                semantic_vocabulary::ScalarReadProjection::Index(index_term) => {
                    shape.push(IndexedReadStep::Index);
                    indices.push(index_term);
                }
            }
        }
        let mut arguments = Vec::with_capacity(indices.len());
        for field_index in indices {
            if field_index.scalar_type().as_integer().is_some() {
                arguments.push(self.fixed_scalar_term(field_index)?);
            } else {
                return Ok(None);
            }
        }
        let int = self.integer_constant()?;
        let arity = arguments.len();
        let declaration_position = self.interned_keyed(
            |denotation| &mut denotation.tables.indexed_reads,
            (*root, *scalar_type, shape),
            |denotation| {
                let mut ty = codomain;
                for _ in 0..arity {
                    ty = denotation.pi(int, ty);
                }
                Ok(ty)
            },
        )?;
        let head = self.constant(declaration_position);
        Ok(Some(self.arena.apply_arguments(head, &arguments)))
    }

    pub(in crate::bounded_denotation) fn math_term(
        &mut self,
        term: &IntegerMathTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        #[inline]
        fn operand_evaluates_safely(term: &IntegerMathTerm) -> bool {
            match term {
                IntegerMathTerm::MathValue { .. } => true,
                IntegerMathTerm::IntegerLiteral(literal) => {
                    !(literal.negative() && literal.magnitude() == 0)
                }
                IntegerMathTerm::Embed(_)
                | IntegerMathTerm::Add(..)
                | IntegerMathTerm::Subtract(..)
                | IntegerMathTerm::Multiply(..)
                | IntegerMathTerm::ShiftLeft { .. }
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..) => ClosedIntegerEvaluator::default()
                    .evaluate_closed(term)
                    .is_ok(),
            }
        }
        fn is_compositional_closed(term: &IntegerMathTerm) -> bool {
            match term {
                IntegerMathTerm::IntegerLiteral(_) => true,
                IntegerMathTerm::Embed(inner) => !contains_opaque_integer_op(inner),
                IntegerMathTerm::Add(left_term, right_term)
                | IntegerMathTerm::Subtract(left_term, right_term)
                | IntegerMathTerm::Multiply(left_term, right_term) => {
                    is_compositional_closed(left_term) && is_compositional_closed(right_term)
                }
                IntegerMathTerm::ShiftLeft { value, count } => {
                    is_compositional_closed(value) && is_compositional_closed(count)
                }
                IntegerMathTerm::MathValue { .. }
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..) => false,
            }
        }
        match term {
            IntegerMathTerm::Embed(inner) => return self.fixed_scalar_term(inner),
            IntegerMathTerm::MathValue { .. } => {
                return self.intern_math_term(MathTermKey::Open(term.clone()));
            }
            IntegerMathTerm::IntegerLiteral(literal)
                if !(literal.negative() && literal.magnitude() == 0) =>
            {
                return self
                    .intern_math_term(MathTermKey::Closed(crate::big_integer_literal(*literal)));
            }
            IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::Add(..)
            | IntegerMathTerm::Subtract(..)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => {}
        }
        let closed_val = if is_compositional_closed(term) {
            eval_closed_math(term)?
        } else {
            None
        };
        let key = match closed_val {
            Some(closed_value) => MathTermKey::Closed(closed_value),
            None => {
                let bin = match term {
                    IntegerMathTerm::Add(left_term, right_term) => {
                        Some((BinaryOp::Add, left_term, right_term))
                    }
                    IntegerMathTerm::Subtract(left_term, right_term) => {
                        Some((BinaryOp::Sub, left_term, right_term))
                    }
                    IntegerMathTerm::Multiply(left_term, right_term) => {
                        Some((BinaryOp::Mul, left_term, right_term))
                    }
                    IntegerMathTerm::IntegerLiteral(_)
                    | IntegerMathTerm::MathValue { .. }
                    | IntegerMathTerm::Embed(_)
                    | IntegerMathTerm::ShiftLeft { .. }
                    | IntegerMathTerm::Quotient(..)
                    | IntegerMathTerm::Remainder(..) => None,
                };
                if let Some((binary_op, left_term, right_term)) = bin
                    && operand_evaluates_safely(left_term)
                    && operand_evaluates_safely(right_term)
                {
                    let (lt, rt) = (self.math_term(left_term)?, self.math_term(right_term)?);
                    return self.binary_terms(binary_op, lt, rt);
                }
                match term {
                    IntegerMathTerm::Quotient(left_term, right_term)
                        if operand_evaluates_safely(left_term)
                            && operand_evaluates_safely(right_term) =>
                    {
                        let (lt, rt) = (self.math_term(left_term)?, self.math_term(right_term)?);
                        return self.int_quot_terms(lt, rt);
                    }
                    IntegerMathTerm::Remainder(left_term, right_term)
                        if operand_evaluates_safely(left_term)
                            && operand_evaluates_safely(right_term) =>
                    {
                        let (lt, rt) = (self.math_term(left_term)?, self.math_term(right_term)?);
                        return self.int_rem_terms(lt, rt);
                    }
                    IntegerMathTerm::ShiftLeft { value, count }
                        if !self
                            .tables
                            .integer
                            .is_some_and(|_| self.tables.integer_theory.core().is_none())
                            && operand_evaluates_safely(value)
                            && operand_evaluates_safely(count) =>
                    {
                        let count_t = self.math_term(count)?;
                        let pow = self.pow2_term(count_t)?;
                        if is_compositional_closed(value)
                            && eval_closed_math(value)?.is_some_and(|closed_value| {
                                !closed_value.is_negative() && closed_value.bit_length() == 1
                            })
                        {
                            return Ok(pow);
                        }
                        let value_t = self.math_term(value)?;
                        return self.binary_terms(BinaryOp::Mul, value_t, pow);
                    }
                    IntegerMathTerm::IntegerLiteral(_)
                    | IntegerMathTerm::MathValue { .. }
                    | IntegerMathTerm::Embed(_)
                    | IntegerMathTerm::Add(..)
                    | IntegerMathTerm::Subtract(..)
                    | IntegerMathTerm::Multiply(..)
                    | IntegerMathTerm::ShiftLeft { .. }
                    | IntegerMathTerm::Quotient(..)
                    | IntegerMathTerm::Remainder(..) => {}
                }
                MathTermKey::Open(term.clone())
            }
        };
        self.intern_math_term(key)
    }

    pub(in crate::bounded_denotation) fn math_literal(
        &mut self,
        value: BigInt,
    ) -> Result<TermHandle, BoundedDenotationError> {
        self.intern_math_term(MathTermKey::Closed(value))
    }

    pub(in crate::bounded_denotation) fn intern_math_term(
        &mut self,
        key: MathTermKey,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let hash = flat_index_hash(&key);
        if let Some(&term_pos) = self.tables.math_terms.get_with_hash(hash, &key) {
            return Ok(self.constant(term_pos));
        }
        // A computational literal can be cited in an unsigned range proof,
        // which needs its binary constructors. Larger results of closed
        // mathematical evaluation already carry their exact value in the
        // key; an equality between them can close by reflexivity in constant
        // signature space.
        if let MathTermKey::Closed(closed_value) = &key
            && closed_predicates::PredicateBudget::admits_literal_bits(closed_value.bit_length())
        {
            let term_pos =
                self.binary_digits(closed_value.is_negative(), magnitude_bits(closed_value))?;
            self.record_closed_math_value(term_pos, closed_value.clone());
            self.tables.math_terms.insert_with_hash(hash, key, term_pos);
            return Ok(self.constant(term_pos));
        }
        let value_type = self.integer_constant()?;
        let term_pos = self.position()?;
        self.declarations
            .push(Declaration::assumption(0, value_type));
        if let MathTermKey::Closed(closed_value) = &key {
            self.record_closed_math_value(term_pos, closed_value.clone());
        }
        self.tables.math_terms.insert_with_hash(hash, key, term_pos);
        Ok(self.constant(term_pos))
    }

    pub(in crate::bounded_denotation) fn fixed_scalar_term(
        &mut self,
        term: &ScalarTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        enum Pending<'a> {
            Unary(IntegerOperation),
            Left(Option<BinaryOp>, Option<IntegerOperation>, &'a ScalarTerm),
            LeftClampSub(&'a ScalarTerm),
            LeftClampRange(BinaryOp, IntegerType, &'a ScalarTerm),
            LeftWrapRange(BinaryOp, IntegerType, &'a ScalarTerm),
            LeftQuot(&'a ScalarTerm),
            LeftWrapQuot(IntegerType, &'a ScalarTerm),
            LeftClampQuot(IntegerType, &'a ScalarTerm),
            LeftRem(&'a ScalarTerm),
            LeftBitAnd(&'a ScalarTerm),
            LeftBitOr(&'a ScalarTerm),
            LeftExactShl(&'a ScalarTerm),
            LeftExactShr(&'a ScalarTerm),
            LeftWrapShl(IntegerType, &'a ScalarTerm),
            LeftWrapShr(IntegerType, &'a ScalarTerm),
            Right(Option<BinaryOp>, Option<IntegerOperation>, TermHandle),
            RightClampSub(TermHandle),
            RightClampRange(BinaryOp, IntegerType, TermHandle),
            RightWrapRange(BinaryOp, IntegerType, TermHandle),
            RightQuot(TermHandle),
            RightWrapQuot(IntegerType, TermHandle),
            RightClampQuot(IntegerType, TermHandle),
            RightRem(TermHandle),
            RightBitAnd(TermHandle),
            RightBitOr(TermHandle),
            RightExactShl(TermHandle),
            RightExactShr(TermHandle),
            RightWrapShl(IntegerType, TermHandle),
            RightWrapShr(IntegerType, TermHandle),
        }
        let (mut pending, mut current) = (Vec::new(), term);
        'enter: loop {
            // An embedded closed scalar must denote the same numeral as its
            // value in mathematical integer arithmetic, at every width. Keep
            // any scalar expression containing an opaque bitwise, division, or
            // remainder subterm compositional so equality transport rewrites
            // its operands by kernel `IdElim`.
            let mut constructed_term = if !contains_opaque_integer_op(current)
                && let Some((_, value)) = current.integer_big()
            {
                self.math_literal(value)?
            } else {
                match current {
                    // The float carrier is (raw bits, meaning). Only the
                    // first projection retains zero signs and NaN payloads.
                    ScalarTerm::IeeeFloatBits { format, operand } => {
                        if operand.scalar_type() != ScalarType::IeeeFloat(*format) {
                            return Err(BoundedDenotationError::Unsupported(
                                "float bits source type",
                            ));
                        }
                        let pair = self.scalar_term(operand)?;
                        self.fst(pair)
                    }
                    ScalarTerm::Value {
                        id,
                        scalar_type: ScalarType::Integer(source_type),
                    } => self.intern_math_term(MathTermKey::Open(IntegerMathTerm::MathValue {
                        source_type: *source_type,
                        value: *id,
                    }))?,
                    ScalarTerm::ExactIntegerAdd { left, right, .. } => {
                        pending.push(Pending::Left(Some(BinaryOp::Add), None, right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
                        pending.push(Pending::Left(Some(BinaryOp::Sub), None, right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::SaturatingIntegerSubtract {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.sign() == IntegerSign::Unsigned => {
                        pending.push(Pending::LeftClampSub(right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::SaturatingIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                        pending.push(Pending::LeftClampRange(BinaryOp::Add, *scalar_type, right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::SaturatingIntegerSubtract {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                        pending.push(Pending::LeftClampRange(BinaryOp::Sub, *scalar_type, right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::SaturatingIntegerMultiply {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                        pending.push(Pending::LeftClampRange(BinaryOp::Mul, *scalar_type, right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                        pending.push(Pending::LeftWrapRange(BinaryOp::Add, *scalar_type, right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerSubtract {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                        pending.push(Pending::LeftWrapRange(BinaryOp::Sub, *scalar_type, right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerMultiply {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational() && scalar_type.bits().is_some() => {
                        pending.push(Pending::LeftWrapRange(BinaryOp::Mul, *scalar_type, right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::ExactIntegerMultiply { left, right, .. } => {
                        pending.push(Pending::Left(Some(BinaryOp::Mul), None, right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::ExactIntegerDivide { left, right, .. } => {
                        pending.push(Pending::LeftQuot(right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerDivide {
                        scalar_type,
                        left,
                        right,
                    }
                    | ScalarTerm::SaturatingIntegerDivide {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.sign() == IntegerSign::Unsigned => {
                        pending.push(Pending::LeftQuot(right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerDivide {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational()
                        && scalar_type.bits().is_some()
                        && scalar_type.sign() == IntegerSign::Signed =>
                    {
                        pending.push(Pending::LeftWrapQuot(*scalar_type, right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::SaturatingIntegerDivide {
                        scalar_type,
                        left,
                        right,
                    } if scalar_type.is_computational()
                        && scalar_type.bits().is_some()
                        && scalar_type.sign() == IntegerSign::Signed =>
                    {
                        pending.push(Pending::LeftClampQuot(*scalar_type, right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::ExactIntegerRemainder { left, right, .. }
                    | ScalarTerm::WrappingIntegerRemainder { left, right, .. }
                    | ScalarTerm::SaturatingIntegerRemainder { left, right, .. } => {
                        pending.push(Pending::LeftRem(right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::IntegerBitwiseAnd { left, right, .. } => {
                        pending.push(Pending::LeftBitAnd(right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::IntegerBitwiseOr { left, right, .. } => {
                        pending.push(Pending::LeftBitOr(right));
                        current = left;
                        continue 'enter;
                    }
                    ScalarTerm::ExactIntegerShiftLeft { value, count, .. } => {
                        pending.push(Pending::LeftExactShl(count));
                        current = value;
                        continue 'enter;
                    }
                    ScalarTerm::ExactIntegerShiftRight { value, count, .. } => {
                        pending.push(Pending::LeftExactShr(count));
                        current = value;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerShiftLeft {
                        value_type,
                        value,
                        count,
                        ..
                    } if value_type.is_computational()
                        && value_type.bits().is_some_and(|bitwise_op| bitwise_op > 0) =>
                    {
                        pending.push(Pending::LeftWrapShl(*value_type, count));
                        current = value;
                        continue 'enter;
                    }
                    ScalarTerm::WrappingIntegerShiftRight {
                        value_type,
                        value,
                        count,
                        ..
                    } if value_type.is_computational()
                        && value_type.bits().is_some_and(|bitwise_op| bitwise_op > 0) =>
                    {
                        pending.push(Pending::LeftWrapShr(*value_type, count));
                        current = value;
                        continue 'enter;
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
                    | ScalarTerm::IntegerBitwiseNot { .. }
                    | ScalarTerm::IntegerWiden { .. }
                    | ScalarTerm::IntegerExactCast { .. }
                    | ScalarTerm::IntegerBitwiseXor { .. }
                    | ScalarTerm::WrappingIntegerShiftLeft { .. }
                    | ScalarTerm::WrappingIntegerShiftRight { .. }
                    | ScalarTerm::WrappingIntegerDivide { .. }
                    | ScalarTerm::SaturatingIntegerDivide { .. }
                    | ScalarTerm::Integer { .. }
                    | ScalarTerm::WrappingIntegerAdd { .. }
                    | ScalarTerm::SaturatingIntegerAdd { .. }
                    | ScalarTerm::WrappingIntegerSubtract { .. }
                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                    | ScalarTerm::WrappingIntegerMultiply { .. }
                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                    | ScalarTerm::ByteSequencePredicate { .. }
                    | ScalarTerm::WideInteger { .. } => {
                        if let Some((binary_op, left_term, right_term)) =
                            IntegerOperation::from_scalar_term(current)
                        {
                            match right_term {
                                Some(right_term) => {
                                    pending.push(Pending::Left(None, Some(binary_op), right_term))
                                }
                                None => pending.push(Pending::Unary(binary_op)),
                            }
                            current = left_term;
                            continue 'enter;
                        }
                        if let Some(read) = self.data_payload_read(current)? {
                            read
                        } else if let Some(indexed) = {
                            let int = self.integer_constant()?;
                            self.indexed_structural_read(current, int)?
                        } {
                            indexed
                        } else {
                            let op_pos = self.interned_keyed(
                                |denotation| &mut denotation.tables.scalar_integer_terms,
                                current.clone(),
                                Self::integer_constant,
                            )?;
                            self.constant(op_pos)
                        }
                    }
                }
            };
            loop {
                let Some(pending_frame) = pending.pop() else {
                    return Ok(constructed_term);
                };
                match pending_frame {
                    Pending::Unary(binary_op) => {
                        constructed_term =
                            self.apply_integer_operation(binary_op, constructed_term, None)?
                    }
                    Pending::Left(bitwise_op, op_pos, right_term) => {
                        pending.push(Pending::Right(bitwise_op, op_pos, constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftClampSub(right_term) => {
                        pending.push(Pending::RightClampSub(constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftClampRange(binary_op, ty, right_term) => {
                        pending.push(Pending::RightClampRange(binary_op, ty, constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftWrapRange(binary_op, ty, right_term) => {
                        pending.push(Pending::RightWrapRange(binary_op, ty, constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftQuot(right_term) => {
                        pending.push(Pending::RightQuot(constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftWrapQuot(ty, right_term) => {
                        pending.push(Pending::RightWrapQuot(ty, constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftClampQuot(ty, right_term) => {
                        pending.push(Pending::RightClampQuot(ty, constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftRem(right_term) => {
                        pending.push(Pending::RightRem(constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftBitAnd(right_term) => {
                        pending.push(Pending::RightBitAnd(constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftBitOr(right_term) => {
                        pending.push(Pending::RightBitOr(constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftExactShl(right_term) => {
                        pending.push(Pending::RightExactShl(constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftExactShr(right_term) => {
                        pending.push(Pending::RightExactShr(constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftWrapShl(ty, right_term) => {
                        pending.push(Pending::RightWrapShl(ty, constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::LeftWrapShr(ty, right_term) => {
                        pending.push(Pending::RightWrapShr(ty, constructed_term));
                        current = right_term;
                        continue 'enter;
                    }
                    Pending::Right(Some(bitwise_op), None, left_term) => {
                        constructed_term =
                            self.binary_terms(bitwise_op, left_term, constructed_term)?
                    }
                    Pending::Right(None, Some(op_pos), left_term) => {
                        constructed_term =
                            self.apply_integer_operation(op_pos, left_term, Some(constructed_term))?
                    }
                    Pending::RightClampSub(left_term) => {
                        let diff = self.binary_terms(BinaryOp::Sub, left_term, constructed_term)?;
                        constructed_term = self.clamp_nonneg_term(diff)?;
                    }
                    Pending::RightClampRange(binary_op, ty, left_term) => {
                        let raw = self.binary_terms(binary_op, left_term, constructed_term)?;
                        let min_bound = ty.minimum_big().expect("fixed-width minimum");
                        let max_bound = ty.maximum_big().expect("fixed-width maximum");
                        let lo_t = self.math_literal(min_bound)?;
                        let hi_t = self.math_literal(max_bound)?;
                        constructed_term = self.clamp_range_term(lo_t, hi_t, raw)?;
                    }
                    Pending::RightWrapRange(binary_op, ty, left_term) => {
                        let raw = self.binary_terms(binary_op, left_term, constructed_term)?;
                        let min_bound = ty.minimum_big().expect("fixed-width minimum");
                        let max_bound = ty.maximum_big().expect("fixed-width maximum");
                        let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(min_bound)?;
                        let mod_t = self.math_literal(modulus)?;
                        constructed_term = self.wrap_range_term(lo_t, mod_t, raw)?;
                    }
                    Pending::RightWrapQuot(ty, left_term) => {
                        let raw = self.int_quot_terms(left_term, constructed_term)?;
                        let min_bound = ty.minimum_big().expect("fixed-width minimum");
                        let max_bound = ty.maximum_big().expect("fixed-width maximum");
                        let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(min_bound)?;
                        let mod_t = self.math_literal(modulus)?;
                        constructed_term = self.wrap_range_term(lo_t, mod_t, raw)?;
                    }
                    Pending::RightClampQuot(ty, left_term) => {
                        let raw = self.int_quot_terms(left_term, constructed_term)?;
                        let min_bound = ty.minimum_big().expect("fixed-width minimum");
                        let max_bound = ty.maximum_big().expect("fixed-width maximum");
                        let lo_t = self.math_literal(min_bound)?;
                        let hi_t = self.math_literal(max_bound)?;
                        constructed_term = self.clamp_range_term(lo_t, hi_t, raw)?;
                    }
                    Pending::RightQuot(left_term) => {
                        constructed_term = self.int_quot_terms(left_term, constructed_term)?
                    }
                    Pending::RightRem(left_term) => {
                        constructed_term = self.int_rem_terms(left_term, constructed_term)?
                    }
                    Pending::RightBitAnd(left_term) => {
                        constructed_term = self.int_and_terms(left_term, constructed_term)?
                    }
                    Pending::RightBitOr(left_term) => {
                        constructed_term = self.int_or_terms(left_term, constructed_term)?
                    }
                    Pending::RightExactShl(left_term) => {
                        let pow = self.pow2_term(constructed_term)?;
                        constructed_term = self.binary_terms(BinaryOp::Mul, left_term, pow)?;
                    }
                    Pending::RightExactShr(left_term) => {
                        let pow = self.pow2_term(constructed_term)?;
                        constructed_term = self.floor_div_term(left_term, pow)?;
                    }
                    Pending::RightWrapShl(ty, left_term) => {
                        let bits = ty.bits().expect("fixed-width bits");
                        let zero_t = self.math_literal(BigInt::zero())?;
                        let width_t = self.math_literal(BigInt::from(u64::from(bits)))?;
                        let masked = self.wrap_range_term(zero_t, width_t, constructed_term)?;
                        let pow = self.pow2_term(masked)?;
                        let raw = self.binary_terms(BinaryOp::Mul, left_term, pow)?;
                        let min_bound = ty.minimum_big().expect("fixed-width minimum");
                        let max_bound = ty.maximum_big().expect("fixed-width maximum");
                        let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
                        let lo_t = self.math_literal(min_bound)?;
                        let mod_t = self.math_literal(modulus)?;
                        constructed_term = self.wrap_range_term(lo_t, mod_t, raw)?;
                    }
                    Pending::RightWrapShr(ty, left_term) => {
                        let bits = ty.bits().expect("fixed-width bits");
                        let zero_t = self.math_literal(BigInt::zero())?;
                        let width_t = self.math_literal(BigInt::from(u64::from(bits)))?;
                        let masked = self.wrap_range_term(zero_t, width_t, constructed_term)?;
                        let pow = self.pow2_term(masked)?;
                        constructed_term = self.floor_div_term(left_term, pow)?;
                    }
                    Pending::Right(..) => unreachable!(),
                }
            }
        }
    }

    pub(in crate::bounded_denotation) fn integer_scalar_relation(
        &mut self,
        prop: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let (left_term, right_term) = match prop {
            semantic_vocabulary::ordered_comparison_operands!(left_term, right_term) => {
                (left_term, right_term)
            }
            semantic_vocabulary::Proposition::Truth
            | semantic_vocabulary::Proposition::Falsehood
            | semantic_vocabulary::Proposition::Atom(_)
            | semantic_vocabulary::Proposition::CpuSupports(_)
            | semantic_vocabulary::Proposition::IntegerMathEqual(..)
            | semantic_vocabulary::Proposition::IntegerMathLessThan(..)
            | semantic_vocabulary::Proposition::IntegerMathLessOrEqual(..)
            | semantic_vocabulary::Proposition::IeeeFloatComparison { .. }
            | semantic_vocabulary::Proposition::ScalarIeeeFloatComparison { .. }
            | semantic_vocabulary::Proposition::StructuralCaseMembership { .. }
            | semantic_vocabulary::Proposition::Conjunction(_)
            | semantic_vocabulary::Proposition::Disjunction(_)
            | semantic_vocabulary::Proposition::Implication { .. }
            | semantic_vocabulary::Proposition::ContentConservation(_)
            | semantic_vocabulary::Proposition::FloatIntegerConversion(_)
            | semantic_vocabulary::Proposition::IeeeFloatIntegerExact { .. }
            | semantic_vocabulary::Proposition::IntegerIeeeFloatExact { .. }
            | semantic_vocabulary::Proposition::DeclarationIdentity(_)
            | semantic_vocabulary::Proposition::IsMere(_)
            | semantic_vocabulary::Proposition::Squash(_)
            | semantic_vocabulary::Proposition::Boxed(_)
            | semantic_vocabulary::Proposition::Universal { .. }
            | semantic_vocabulary::Proposition::PortWritten { .. }
            | semantic_vocabulary::Proposition::ModelSpecificWritten { .. } => return Ok(None),
        };
        // Comparing an address compares its embedded numeric value, including when
        // the proof evidence restates one endpoint in mathematical integers.
        if left_term.scalar_type().as_integer().is_none()
            || right_term.scalar_type() != left_term.scalar_type()
        {
            return Ok(None);
        }
        let (lt, rt) = (
            self.fixed_scalar_term(left_term)?,
            self.fixed_scalar_term(right_term)?,
        );
        Ok(Some(if matches!(prop, Proposition::Equal(..)) {
            let int = self.integer_constant()?;
            self.id(int, lt, rt)
        } else {
            self.order_term(matches!(prop, Proposition::LessThan(..)), lt, rt)?
        }))
    }

    pub(in crate::bounded_denotation) fn denote(
        &mut self,
        prop: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        logical::denote(self, prop)
    }

    pub(in crate::bounded_denotation) fn denote_leaf(
        &mut self,
        prop: &Proposition,
    ) -> Result<TermHandle, BoundedDenotationError> {
        Ok(match prop {
            Proposition::Truth => self.id(self.two, self.two_zero, self.two_zero),
            Proposition::Falsehood => self.id(self.two, self.two_zero, self.two_one),
            Proposition::Equal(left_term, right_term)
            | Proposition::LessThan(left_term, right_term)
            | Proposition::LessOrEqual(left_term, right_term) => {
                if let (Some(mut ml), Some(mut mr)) = (
                    lift_simple_computational_scalar(left_term),
                    lift_simple_computational_scalar(right_term),
                ) {
                    match prop {
                        Proposition::Equal(..) => {
                            // Canonicalize operand order so `a == b` and `b == a` on simple
                            // computational scalars denote the same kernel `Id` type.
                            if ml > mr {
                                std::mem::swap(&mut ml, &mut mr);
                            }
                            let (lt, rt, int) = (
                                self.math_term(&ml)?,
                                self.math_term(&mr)?,
                                self.integer_constant()?,
                            );
                            self.id(int, lt, rt)
                        }
                        Proposition::LessThan(..) => {
                            let (lt, rt) = (self.math_term(&ml)?, self.math_term(&mr)?);
                            self.order_term(true, lt, rt)?
                        }
                        Proposition::Truth
                        | Proposition::Falsehood
                        | Proposition::Atom(_)
                        | Proposition::CpuSupports(_)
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
                        | Proposition::ModelSpecificWritten { .. } => {
                            let (lt, rt) = (self.math_term(&ml)?, self.math_term(&mr)?);
                            self.order_term(false, lt, rt)?
                        }
                    }
                } else if let Some(lifted) = lift_fixed_integer_relation(prop) {
                    self.denote(&lifted)?
                } else if let Some(decl_pos) = self.integer_scalar_relation(prop)? {
                    decl_pos
                } else if let Proposition::Equal(left_term, right_term) = prop {
                    let (ty, lt, rt) = (
                        self.carrier(left_term.scalar_type())?,
                        self.scalar_term(left_term)?,
                        self.scalar_term(right_term)?,
                    );
                    self.id(ty, lt, rt)
                } else {
                    self.atom(prop)?
                }
            }
            Proposition::IntegerMathEqual(left_term, right_term) => {
                let (lt, rt, int) = (
                    self.math_term(left_term)?,
                    self.math_term(right_term)?,
                    self.integer_constant()?,
                );
                self.id(int, lt, rt)
            }
            Proposition::IntegerMathLessThan(left_term, right_term) => {
                let (lt, rt) = (self.math_term(left_term)?, self.math_term(right_term)?);
                self.order_term(true, lt, rt)?
            }
            Proposition::IntegerMathLessOrEqual(left_term, right_term) => {
                let (lt, rt) = (self.math_term(left_term)?, self.math_term(right_term)?);
                self.order_term(false, lt, rt)?
            }
            Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. } => unreachable!(),

            Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
                match self.float_meaning_identity(clause)? {
                    Some(identity) => identity,
                    None => self.atom(prop)?,
                }
            }
            // IEEE-754 comparisons are decidable Booleans (`Two`), and each
            // negated comparison kind is the exact logical complement of its
            // positive partner (even for NaN). Denoting both through one
            // `Two`-valued predicate lets `PredicateDenotation` derive both
            // directions of `not P <-> complement(P)` constructively via
            // `case_two` without a `rule_instance` fallback.
            Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => {
                let (canonical_kind, expected_bit) = match kind {
                    IeeeFloatComparisonKind::Equal
                    | IeeeFloatComparisonKind::LessThan
                    | IeeeFloatComparisonKind::LessOrEqual => (*kind, self.two_one),
                    IeeeFloatComparisonKind::NotEqual
                    | IeeeFloatComparisonKind::NotLessThan
                    | IeeeFloatComparisonKind::NotLessOrEqual => (kind.negated(), self.two_zero),
                };
                let decl_pos = self.ieee_comparison_decl(*format, canonical_kind)?;
                let compare = self.constant(decl_pos);
                let left = self.projected_float(left)?;
                let right = self.projected_float(right)?;
                let result = self.arena.apply_arguments(compare, &[left, right]);
                self.id(self.two, result, expected_bit)
            }
            Proposition::IntegerIeeeFloatExact { source, target } => {
                let decl_pos = self.integer_float_exact_predicate(*target)?;
                let exact = self.constant(decl_pos);
                let source = self.fixed_scalar_term(source)?;
                self.app(exact, source)
            }
            Proposition::FloatIntegerConversion(conversion) => {
                self.float_integer_conversion_predicate(prop, conversion)?
            }
            Proposition::PortWritten { port, byte } => self.binary_scalar_predicate(
                prop,
                BinaryScalarPredicateKind::PortWritten,
                port,
                byte,
            )?,
            Proposition::ModelSpecificWritten { index, value } => self.binary_scalar_predicate(
                prop,
                BinaryScalarPredicateKind::ModelSpecificWritten,
                index,
                value,
            )?,
            Proposition::IeeeFloatIntegerExact { source, target } => {
                let Some(format) = source.scalar_type().as_ieee_float() else {
                    return self.atom(prop);
                };
                let decl_pos = self.float_integer_exact_predicate(format, *target)?;
                let exact = self.constant(decl_pos);
                let projected = self.projected_float(source)?;
                self.app(exact, projected)
            }
            Proposition::ContentConservation(conservation) => {
                let (ty, left_term, right_term) = (
                    self.content_carrier(conservation.algebra())?,
                    self.content_term(conservation.algebra(), conservation.left())?,
                    self.content_term(conservation.algebra(), conservation.right())?,
                );
                self.id(ty, left_term, right_term)
            }
            atomic @ Proposition::Atom(_)
            | atomic @ Proposition::CpuSupports(_)
            | atomic @ Proposition::IeeeFloatComparison { .. }
            | atomic @ Proposition::StructuralCaseMembership { .. }
            | atomic @ Proposition::DeclarationIdentity(_)
            | atomic @ Proposition::IsMere(_)
            | atomic @ Proposition::Squash(_)
            | atomic @ Proposition::Boxed(_)
            | atomic @ Proposition::Universal { .. } => {
                if let Proposition::DeclarationIdentity(identity) = atomic
                    && let Some((ty, left, right)) = identity.integer_subjects()
                {
                    let carrier = self.carrier(ScalarType::Integer(ty))?;
                    let left = self.typed_integer_value(ty, left)?;
                    let right = self.typed_integer_value(ty, right)?;
                    self.id(carrier, left, right)
                } else if let Some(test) = self.data_case_test(atomic)? {
                    test
                } else if let Some(identity) = self.data_identity(atomic)? {
                    identity
                } else if let Proposition::DeclarationIdentity(identity) = atomic
                    && let Some(term) = self.declaration_identity_with_scalars(identity)?
                {
                    term
                } else {
                    self.atom(atomic)?
                }
            }
        })
    }

    /// Denotes a `DeclarationIdentity` that carries `ClauseOperand::Scalar`
    /// operands as an uninterpreted predicate applied to each denoted scalar
    /// argument, so `ValueEqualityTransport` can rewrite those arguments via
    /// kernel identity elimination (`J`) without any extra axioms.
    pub(super) fn declaration_identity_with_scalars(
        &mut self,
        identity: &semantic_vocabulary::ClauseIdentity,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        if !identity.values.iter().any(|entry_value| {
            matches!(
                entry_value.operand,
                semantic_vocabulary::ClauseOperand::Scalar(_)
            )
        }) {
            return Ok(None);
        }
        let mut skeleton_values = Vec::with_capacity(identity.values.len());
        let mut carriers = Vec::new();
        let mut arguments = Vec::new();
        for value in &identity.values {
            if let semantic_vocabulary::ClauseOperand::Scalar(term) = &value.operand {
                let refl = self.denote(&Proposition::Equal(term.clone(), term.clone()))?;
                let Some((carrier, arg, _)) = self.identity_parts(refl) else {
                    return Ok(None);
                };
                carriers.push(carrier);
                arguments.push(arg);
                skeleton_values.push((value.carrier, None));
            } else {
                skeleton_values.push((value.carrier, Some(value.operand.clone())));
            }
        }
        let key = DeclarationIdentityKey {
            values: skeleton_values,
            left: identity.left,
            right: identity.right,
            carriers: carriers.clone(),
        };
        let declaration_position = self.interned_keyed(
            |denotation| &mut denotation.tables.declaration_identity_predicates,
            key,
            |denotation| {
                let mut ty = denotation.type_zero;
                for &carrier in carriers.iter().rev() {
                    ty = denotation.pi(carrier, ty);
                }
                Ok(ty)
            },
        )?;
        let head = self.constant(declaration_position);
        Ok(Some(self.arena.apply_arguments(head, &arguments)))
    }

    /// Denotes a `FloatIntegerConversion` as an uninterpreted predicate applied
    /// to its projected float source and denoted integer result so
    /// `ValueEqualityTransport` can rewrite either operand via kernel identity
    /// elimination (`J`) without any extra axioms.
    pub(super) fn float_integer_conversion_predicate(
        &mut self,
        proposition: &Proposition,
        conversion: &semantic_vocabulary::FloatIntegerConversion,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let Some(format) = conversion.source.scalar_type().as_ieee_float() else {
            return self.atom(proposition);
        };
        let source_carrier = self.meaning_carrier(format)?;
        let source_argument = self.projected_float(&conversion.source)?;
        let result_reflexive = self.denote(&Proposition::Equal(
            conversion.result.clone(),
            conversion.result.clone(),
        ))?;
        let Some((result_carrier, result_argument, _)) = self.identity_parts(result_reflexive)
        else {
            return self.atom(proposition);
        };
        let key = FloatIntegerConversionKey {
            projection: conversion.projection,
            operation: conversion.operation,
            source_carrier,
            result_carrier,
        };
        let position = self.interned_keyed(
            |denotation| &mut denotation.tables.float_integer_conversion_predicates,
            key,
            |denotation| {
                let result_to_prop = denotation.pi(result_carrier, denotation.type_zero);
                Ok(denotation.pi(source_carrier, result_to_prop))
            },
        )?;
        let head = self.constant(position);
        Ok(self
            .arena
            .apply_arguments(head, &[source_argument, result_argument]))
    }

    /// Denotes a two-operand scalar proposition (`PortWritten`, `ModelSpecificWritten`)
    /// as an uninterpreted predicate applied to its denoted scalar arguments so
    /// `ValueEqualityTransport` can rewrite either operand via kernel identity
    /// elimination (`J`).
    pub(super) fn binary_scalar_predicate(
        &mut self,
        proposition: &Proposition,
        kind: BinaryScalarPredicateKind,
        left: &ScalarTerm,
        right: &ScalarTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let left_reflexive = self.denote(&Proposition::Equal(left.clone(), left.clone()))?;
        let Some((left_carrier, left_argument, _)) = self.identity_parts(left_reflexive) else {
            return self.atom(proposition);
        };
        let right_reflexive = self.denote(&Proposition::Equal(right.clone(), right.clone()))?;
        let Some((right_carrier, right_argument, _)) = self.identity_parts(right_reflexive) else {
            return self.atom(proposition);
        };
        let key = BinaryScalarPredicateKey {
            kind,
            left_carrier,
            right_carrier,
        };
        let position = self.interned_keyed(
            |denotation| &mut denotation.tables.binary_scalar_predicates,
            key,
            |denotation| {
                let right_to_prop = denotation.pi(right_carrier, denotation.type_zero);
                Ok(denotation.pi(left_carrier, right_to_prop))
            },
        )?;
        let head = self.constant(position);
        Ok(self
            .arena
            .apply_arguments(head, &[left_argument, right_argument]))
    }

    pub(in crate::bounded_denotation) fn conjunction_terms_slice(
        &mut self,
        ms: &[TermHandle],
    ) -> TermHandle {
        let (&last, prefix) = ms.split_last().expect("arity >= 2");
        let mut tail = last;
        for &decl_pos in prefix.iter().rev() {
            tail = self.sigma(decl_pos, tail);
        }
        tail
    }

    pub(in crate::bounded_denotation) fn disjunction(
        &mut self,
        ds: &[Proposition],
    ) -> Result<TermHandle, BoundedDenotationError> {
        if ds.len() < 2 {
            return Err(BoundedDenotationError::ProofEvidence(
                ProofError::RuleConclusionMismatch("disjunction arity"),
            ));
        }
        let terms = ds
            .iter()
            .map(|domain| self.denote(domain))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(self.disjunction_terms(terms))
    }

    pub(in crate::bounded_denotation) fn disjunction_terms(
        &mut self,
        ms: Vec<TermHandle>,
    ) -> TermHandle {
        self.disjunction_terms_slice(&ms)
    }

    pub(in crate::bounded_denotation) fn disjunction_terms_slice(
        &mut self,
        ms: &[TermHandle],
    ) -> TermHandle {
        let (&last, prefix) = ms.split_last().expect("arity >= 2");
        let mut tail = last;
        for &field in prefix.iter().rev() {
            tail = self.tagged_sum(field, tail);
        }
        tail
    }

    pub(in crate::bounded_denotation) fn decision(
        &mut self,
        value_type: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let decision_pos = self.interned_keyed(
            |denotation| &mut denotation.decisions,
            value_type,
            |_| Ok(value_type),
        )?;
        Ok(self.constant(decision_pos))
    }

    /// Defines `exact(target) : Int -> Type0` in the mathematical kernel as the
    /// exact IEEE-754 integer representability witness:
    /// `Σ(s : Int). Σ(e : Int). 0 <= e × s * 2^e = n × -2^p <= s <= 2^p × -2^(e_max+1) < n < 2^(e_max+1)`.
    pub(in crate::bounded_denotation) fn integer_float_exact_predicate(
        &mut self,
        target: IeeeFloatFormat,
    ) -> Result<u32, BoundedDenotationError> {
        if let Some(&decl_pos) = self.tables.integer_float_exact.get(&target) {
            return Ok(decl_pos);
        }
        let (precision, maximum_exponent) = match target {
            IeeeFloatFormat::Binary32 => (24u64, 127u64),
            IeeeFloatFormat::Binary64 => (53u64, 1023u64),
        };
        let (core, _, _, pow2) = self.ensure_integer_pow2_laws()?;
        let int = self.constant(core.int);
        let int_le = self.constant(core.int_le);
        let int_lt = self.constant(core.int_lt);
        let int_mul = self.constant(core.int_mul);
        let int_neg = self.constant(core.int_neg);
        let int_pow2 = self.constant(pow2.int_pow2);

        let zero = self.binary_term(false, 0)?;
        let p_big = BigInt::from_u64(1).shl_bits(precision as usize);
        let p_bound = self.math_literal(p_big.clone())?;
        let neg_p_bound = self.math_literal(p_big.negate())?;
        let exp_limit = self.math_literal(BigInt::from_u64(maximum_exponent + 1))?;
        let exp_bound = self.app(int_pow2, exp_limit);
        let neg_exp_bound = self.app(int_neg, exp_bound);

        let n7 = self.var(7);
        let c6 = self.arena.apply_binary(int_lt, n7, exp_bound);

        let n6 = self.var(6);
        let c5 = self.arena.apply_binary(int_lt, neg_exp_bound, n6);
        let t5 = self.sigma(c5, c6);

        let s4 = self.var(4);
        let c4 = self.arena.apply_binary(int_le, s4, p_bound);
        let t4 = self.sigma(c4, t5);

        let s3 = self.var(3);
        let c3 = self.arena.apply_binary(int_le, neg_p_bound, s3);
        let t3 = self.sigma(c3, t4);

        let n3 = self.var(3);
        let s2 = self.var(2);
        let e1 = self.var(1);
        let pow2_e1 = self.app(int_pow2, e1);
        let prod = self.arena.apply_binary(int_mul, s2, pow2_e1);
        let c2 = self.id(int, prod, n3);
        let t2 = self.sigma(c2, t3);

        let e0 = self.var(0);
        let c1 = self.arena.apply_binary(int_le, zero, e0);
        let t1 = self.sigma(c1, t2);

        let sig_e = self.sigma(int, t1);
        let sig_s = self.sigma(int, sig_e);
        let body = self.lam(int, sig_s);
        let value_type = self.pi(int, self.type_zero);

        let decl_pos = self.position()?;
        self.declarations
            .push(Declaration::definition(0, value_type, body));
        self.tables.integer_float_exact.insert(target, decl_pos);
        Ok(decl_pos)
    }

    pub(in crate::bounded_denotation) fn carrier_bound(
        &mut self,
        op: &ScalarTerm,
        lower: bool,
        ity: &IntegerType,
    ) -> Result<(ScalarTerm, TermHandle), BoundedDenotationError> {
        if !matches!(
            op,
            ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }
        ) {
            return Err(BoundedDenotationError::Unsupported(
                "carrier bounds apply only to declared values and structural reads",
            ));
        }
        let ep = if let Some(endpoint_val) = if lower {
            ity.minimum_value()
        } else {
            ity.maximum_value()
        } {
            ScalarTerm::integer(*ity, endpoint_val).expect("carrier endpoint is representable")
        } else {
            let bound_val = if lower {
                ity.minimum_big()
            } else {
                ity.maximum_big()
            }
            .ok_or(BoundedDenotationError::Unsupported(
                "the requested integer endpoint is not a known literal",
            ))?;
            ScalarTerm::integer_literal(*ity, bound_val).expect("carrier endpoint is representable")
        };
        let declaration_position = self.interned_keyed(
            |denotation| &mut denotation.tables.carrier_bounds,
            (op.clone(), lower),
            |denotation| {
                let prop = if lower {
                    Proposition::LessOrEqual(ep.clone(), op.clone())
                } else {
                    Proposition::LessOrEqual(op.clone(), ep.clone())
                };
                denotation.denote(&prop)
            },
        )?;
        Ok((ep, self.constant(declaration_position)))
    }
}

fn contains_opaque_integer_op(mut current: &ScalarTerm) -> bool {
    let mut stack: Vec<&ScalarTerm> = Vec::new();
    loop {
        match current {
            ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. } => return true,
            ScalarTerm::IntegerWiden { operand, .. }
            | ScalarTerm::IntegerExactCast { operand, .. } => {
                current = operand;
                continue;
            }
            ScalarTerm::WrappingIntegerShiftLeft { value, count, .. }
            | ScalarTerm::WrappingIntegerShiftRight { value, count, .. }
            | ScalarTerm::ExactIntegerShiftLeft { value, count, .. }
            | ScalarTerm::ExactIntegerShiftRight { value, count, .. } => {
                stack.push(count);
                current = value;
                continue;
            }
            ScalarTerm::ExactIntegerAdd { left, right, .. }
            | ScalarTerm::ExactIntegerSubtract { left, right, .. }
            | ScalarTerm::ExactIntegerMultiply { left, right, .. }
            | ScalarTerm::WrappingIntegerAdd { left, right, .. }
            | ScalarTerm::SaturatingIntegerAdd { left, right, .. }
            | ScalarTerm::WrappingIntegerSubtract { left, right, .. }
            | ScalarTerm::SaturatingIntegerSubtract { left, right, .. }
            | ScalarTerm::WrappingIntegerMultiply { left, right, .. }
            | ScalarTerm::SaturatingIntegerMultiply { left, right, .. } => {
                stack.push(right);
                current = left;
                continue;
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
            | ScalarTerm::Integer { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => {}
        }
        let Some(next) = stack.pop() else {
            return false;
        };
        current = next;
    }
}
