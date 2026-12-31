// Denotes scalar carriers, IEEE float literals and exactness predicates, content
// algebras, fixed-width and mathematical integer terms, and leaf propositions
// into `mathematical_kernel` terms.

use super::denotation::flat_index_hash;
use super::*;

#[inline]
pub(in crate::bounded_denotation) fn lift_simple_computational_scalar(
    term: &ScalarTerm,
) -> Option<IntegerMathTerm> {
    if let ScalarTerm::Value {
        id,
        scalar_type: ScalarType::Integer(source_type),
    } = term
        && source_type.is_computational()
    {
        Some(IntegerMathTerm::MathValue {
            source_type: *source_type,
            value: *id,
        })
    } else if let ScalarTerm::Integer { scalar_type, value } = term
        && scalar_type.is_computational()
    {
        Some(IntegerMathTerm::literal(*value))
    } else {
        None
    }
}

impl Denotation {
    pub(in crate::bounded_denotation) fn carrier(
        &mut self,
        scalar_type: ScalarType,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if matches!(scalar_type, ScalarType::BooleanBits(_)) {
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
            self.tables
                .carriers_mut()
                .insert(scalar_type, carrier_position);
            return Ok(self.constant(carrier_position));
        }
        let carrier_position = self.interned_keyed(
            |denotation| denotation.tables.carriers_mut(),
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
        self.tables.terms_mut().insert(key, literal_position);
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
            |denotation| denotation.tables.float_integer_exact_core_mut(),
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
            .float_integer_exact_mut()
            .insert((format, target), decl_pos);
        Ok(decl_pos)
    }

    /// Derives `ProofRule::FloatIntegerConversion` directly in the mathematical
    /// kernel: precondition entailment projects from `float_integer_exact_predicate`,
    /// and finite-nonzero literal transport lifts IEEE equality to `Id IeeeMeaning`
    /// via `ieee_eq_nonzero_finite_to_id` and transports with `IdEliminate`.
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
        let goal_valid = matches!(
            goal,
            Proposition::IeeeFloatIntegerExact { source, .. } if source == subject
        ) || matches!(
            goal,
            Proposition::ScalarIeeeFloatComparison { format: goal_format, .. } if goal_format == format
        );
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
            self.app_const(ieee.ieee_eq_sym, &[lit_m, subj_m, prem_ev])
        } else {
            prem_ev
        };

        // Prove `nz : Id BinInt q_t BZero -> Empty` directly from constructor discrimination.
        let nz = self.app_const1(
            if float_val > 0 {
                bl.bin_pos_ne_zero
            } else {
                bl.bin_neg_ne_zero
            },
            q_pos,
        );
        let subj_eq_lit = self.app_const(
            ieee.ieee_eq_nonzero_finite_to_id,
            &[subj_m, q_t, nz, oriented_eq],
        );
        let meaning_ty = self.meaning_carrier(*format)?;
        let lit_eq_subj = self.symmetry(meaning_ty, subj_m, lit_m, subj_eq_lit);

        let body = if let Proposition::IeeeFloatIntegerExact { source, target } = goal
            && source == subject
        {
            let pred_pos = self.float_integer_exact_predicate(*format, *target)?;
            let witness_var = self.var(1);
            self.app_const1(pred_pos, witness_var)
        } else if let Proposition::ScalarIeeeFloatComparison {
            kind,
            format: goal_format,
            left: goal_left,
            right: goal_right,
        } = goal
            && goal_format == format
        {
            let (canonical_kind, expected_bit) = self.ieee_comparison_canonical_and_bit(*kind);
            let comp_pos = self.ieee_comparison_decl(*goal_format, canonical_kind)?;
            let left_operand = if goal_left == subject {
                self.var(1)
            } else {
                self.projected_float(goal_left)?
            };
            let right_operand = if goal_right == subject {
                self.var(1)
            } else {
                self.projected_float(goal_right)?
            };
            let comparison = self.app_const2(comp_pos, left_operand, right_operand);
            self.id(self.two, comparison, expected_bit)
        } else {
            return Err(BoundedDenotationError::Unsupported(
                "float integer conversion transport goal mismatch",
            ));
        };
        Ok(self.id_eliminate(meaning_ty, lit_m, subj_m, lit_eq_subj, comp_ev, body))
    }

    pub(in crate::bounded_denotation) fn content_carrier(
        &mut self,
        algebra: &ContentAlgebra,
    ) -> Result<TermHandle, BoundedDenotationError> {
        if let Some(&carrier_term) = self.tables.content_carriers.get(algebra) {
            return Ok(carrier_term);
        }
        let parameter_declaration_index = self.interned_keyed(
            |denotation| denotation.tables.content_parameters_mut(),
            algebra.parameter.clone(),
            |denotation| Ok(denotation.type_zero),
        )?;
        let parameter_term = self.constant(parameter_declaration_index);
        let carrier_term =
            self.content_carrier_at(algebra.kind, parameter_term, Level::Constant(0))?;
        self.tables
            .content_carriers_mut()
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
            |denotation| denotation.tables.content_terms_mut(),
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
            |denotation| denotation.tables.integer_operations_mut(),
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
            .integer_operation_by_decl_mut()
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
        Ok(self.id_eliminate(domain, left, right, proof, base, body))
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
            let evidence = if matches!(
                subject,
                ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }
            ) {
                self.carrier_bound(subject, lower, &value_type)?.1
            } else if let ScalarTerm::WideInteger { value, .. } = subject
                && lower
                && !value.is_negative()
                && endpoint.is_zero()
            {
                self.positive_wide_lower_bound(value)?
            } else if matches!(subject, ScalarTerm::Integer { .. })
                && let Some((_, exact)) = subject.integer_value()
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
            } else {
                return Ok(None);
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
        let (kind, left_term, right_term) =
            if let ScalarTerm::IntegerEqual { left, right, .. } = term {
                (RelOp::Eq, left, right)
            } else if let ScalarTerm::IntegerLessThan { left, right, .. } = term {
                (RelOp::Lt, left, right)
            } else if let ScalarTerm::IntegerLessOrEqual { left, right, .. } = term {
                (RelOp::Le, left, right)
            } else {
                return Ok(None);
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
        Ok(Some(self.app_const2(declaration, lt, rt)))
    }

    /// Denote an indexed `StructuralRead` as an applied function over its denoted
    /// index terms so equality transport rewrites indices by kernel `IdEliminate`.
    pub(in crate::bounded_denotation) fn indexed_structural_read(
        &mut self,
        term: &ScalarTerm,
        codomain: TermHandle,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let ScalarTerm::StructuralRead {
            version,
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
            |denotation| denotation.tables.indexed_reads_mut(),
            (*version, *root, *scalar_type, shape),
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
        if let IntegerMathTerm::Embed(inner) = term {
            return self.fixed_scalar_term(inner);
        } else if matches!(term, IntegerMathTerm::MathValue { .. }) {
            return self.intern_math_term(MathTermKey::Open(term.clone()));
        } else if let IntegerMathTerm::IntegerLiteral(literal) = term
            && !(literal.negative() && literal.magnitude() == 0)
        {
            return self
                .intern_math_term(MathTermKey::Closed(crate::big_integer_literal(*literal)));
        }
        if is_compositional_closed(term)
            && let Some(closed_value) = eval_closed_math(term)?
        {
            return self.intern_math_term(MathTermKey::Closed(closed_value));
        }
        match term {
            IntegerMathTerm::Add(left_term, right_term)
            | IntegerMathTerm::Subtract(left_term, right_term)
            | IntegerMathTerm::Multiply(left_term, right_term)
                if operand_evaluates_safely(left_term) && operand_evaluates_safely(right_term) =>
            {
                let binary_op = if matches!(term, IntegerMathTerm::Add(..)) {
                    BinaryOp::Add
                } else if matches!(term, IntegerMathTerm::Subtract(..)) {
                    BinaryOp::Sub
                } else {
                    BinaryOp::Mul
                };
                let (lt, rt) = (self.math_term(left_term)?, self.math_term(right_term)?);
                self.binary_terms(binary_op, lt, rt)
            }
            IntegerMathTerm::Quotient(left_term, right_term)
                if operand_evaluates_safely(left_term) && operand_evaluates_safely(right_term) =>
            {
                let (lt, rt) = (self.math_term(left_term)?, self.math_term(right_term)?);
                self.int_quot_terms(lt, rt)
            }
            IntegerMathTerm::Remainder(left_term, right_term)
                if operand_evaluates_safely(left_term) && operand_evaluates_safely(right_term) =>
            {
                let (lt, rt) = (self.math_term(left_term)?, self.math_term(right_term)?);
                self.int_rem_terms(lt, rt)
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
                self.binary_terms(BinaryOp::Mul, value_t, pow)
            }
            IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::MathValue { .. }
            | IntegerMathTerm::Embed(_)
            | IntegerMathTerm::Add(..)
            | IntegerMathTerm::Subtract(..)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => {
                self.intern_math_term(MathTermKey::Open(term.clone()))
            }
        }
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
            let term_pos = if let Some((negative, magnitude)) =
                crate::bounded_denotation::vocabulary::fixed_magnitude(closed_value)
            {
                self.binary_integer(negative, magnitude)?
            } else {
                self.binary_digits(closed_value.is_negative(), magnitude_bits(closed_value))?
            };
            self.record_closed_math_value(term_pos, closed_value.clone());
            self.tables
                .math_terms_mut()
                .insert_with_hash(hash, key, term_pos);
            return Ok(self.constant(term_pos));
        }
        let value_type = self.integer_constant()?;
        let term_pos = self.position()?;
        self.declarations
            .push(Declaration::assumption(0, value_type));
        if let MathTermKey::Closed(closed_value) = &key {
            self.record_closed_math_value(term_pos, closed_value.clone());
        }
        self.tables
            .math_terms_mut()
            .insert_with_hash(hash, key, term_pos);
        Ok(self.constant(term_pos))
    }

    pub(super) fn ieee_comparison_canonical_and_bit(
        &self,
        kind: IeeeFloatComparisonKind,
    ) -> (IeeeFloatComparisonKind, TermHandle) {
        match kind {
            IeeeFloatComparisonKind::Equal
            | IeeeFloatComparisonKind::LessThan
            | IeeeFloatComparisonKind::LessOrEqual => (kind, self.two_one),
            IeeeFloatComparisonKind::NotEqual
            | IeeeFloatComparisonKind::NotLessThan
            | IeeeFloatComparisonKind::NotLessOrEqual => (kind.negated(), self.two_zero),
        }
    }

    fn clamp_to_type_range(
        &mut self,
        integer_type: IntegerType,
        raw_value: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let min_bound = integer_type.minimum_big().expect("fixed-width minimum");
        let max_bound = integer_type.maximum_big().expect("fixed-width maximum");
        let lower_term = self.math_literal(min_bound)?;
        let upper_term = self.math_literal(max_bound)?;
        self.clamp_range_term(lower_term, upper_term, raw_value)
    }

    fn wrap_to_type_range(
        &mut self,
        integer_type: IntegerType,
        raw_value: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let min_bound = integer_type.minimum_big().expect("fixed-width minimum");
        let max_bound = integer_type.maximum_big().expect("fixed-width maximum");
        let modulus = max_bound.sub(&min_bound).add(&BigInt::from(1u64));
        let lower_term = self.math_literal(min_bound)?;
        let modulus_term = self.math_literal(modulus)?;
        self.wrap_range_term(lower_term, modulus_term, raw_value)
    }

    fn wrapping_shift_pow2(
        &mut self,
        integer_type: IntegerType,
        count_term: TermHandle,
    ) -> Result<TermHandle, BoundedDenotationError> {
        let bits = integer_type.bits().expect("fixed-width bits");
        let zero_term = self.math_literal(BigInt::zero())?;
        let width_term = self.math_literal(BigInt::from(u64::from(bits)))?;
        let masked_count = self.wrap_range_term(zero_term, width_term, count_term)?;
        self.pow2_term(masked_count)
    }

    pub(in crate::bounded_denotation) fn fixed_scalar_term(
        &mut self,
        term: &ScalarTerm,
    ) -> Result<TermHandle, BoundedDenotationError> {
        enum FixedBinaryOp {
            Math(BinaryOp),
            IntegerOp(IntegerOperation),
            ClampSub,
            ClampRange(BinaryOp, IntegerType),
            WrapRange(BinaryOp, IntegerType),
            Quot,
            WrapQuot(IntegerType),
            ClampQuot(IntegerType),
            Rem,
            BitAnd,
            BitOr,
            ExactShl,
            ExactShr,
            WrapShl(IntegerType),
            WrapShr(IntegerType),
        }
        enum Pending<'a> {
            Unary(IntegerOperation),
            Left(FixedBinaryOp, &'a ScalarTerm),
            Right(FixedBinaryOp, TermHandle),
        }
        fn classify_fixed_binary(
            scalar: &ScalarTerm,
        ) -> Option<(FixedBinaryOp, &ScalarTerm, &ScalarTerm)> {
            if let ScalarTerm::ExactIntegerAdd { left, right, .. } = scalar {
                Some((FixedBinaryOp::Math(BinaryOp::Add), left, right))
            } else if let ScalarTerm::ExactIntegerSubtract { left, right, .. } = scalar {
                Some((FixedBinaryOp::Math(BinaryOp::Sub), left, right))
            } else if let ScalarTerm::ExactIntegerMultiply { left, right, .. } = scalar {
                Some((FixedBinaryOp::Math(BinaryOp::Mul), left, right))
            } else if let ScalarTerm::SaturatingIntegerSubtract {
                scalar_type,
                left,
                right,
            } = scalar
                && scalar_type.sign() == IntegerSign::Unsigned
            {
                Some((FixedBinaryOp::ClampSub, left, right))
            } else if let ScalarTerm::SaturatingIntegerAdd {
                scalar_type,
                left,
                right,
            } = scalar
                && scalar_type.is_computational()
                && scalar_type.bits().is_some()
            {
                Some((
                    FixedBinaryOp::ClampRange(BinaryOp::Add, *scalar_type),
                    left,
                    right,
                ))
            } else if let ScalarTerm::SaturatingIntegerSubtract {
                scalar_type,
                left,
                right,
            } = scalar
                && scalar_type.is_computational()
                && scalar_type.bits().is_some()
            {
                Some((
                    FixedBinaryOp::ClampRange(BinaryOp::Sub, *scalar_type),
                    left,
                    right,
                ))
            } else if let ScalarTerm::SaturatingIntegerMultiply {
                scalar_type,
                left,
                right,
            } = scalar
                && scalar_type.is_computational()
                && scalar_type.bits().is_some()
            {
                Some((
                    FixedBinaryOp::ClampRange(BinaryOp::Mul, *scalar_type),
                    left,
                    right,
                ))
            } else if let ScalarTerm::WrappingIntegerAdd {
                scalar_type,
                left,
                right,
            } = scalar
                && scalar_type.is_computational()
                && scalar_type.bits().is_some()
            {
                Some((
                    FixedBinaryOp::WrapRange(BinaryOp::Add, *scalar_type),
                    left,
                    right,
                ))
            } else if let ScalarTerm::WrappingIntegerSubtract {
                scalar_type,
                left,
                right,
            } = scalar
                && scalar_type.is_computational()
                && scalar_type.bits().is_some()
            {
                Some((
                    FixedBinaryOp::WrapRange(BinaryOp::Sub, *scalar_type),
                    left,
                    right,
                ))
            } else if let ScalarTerm::WrappingIntegerMultiply {
                scalar_type,
                left,
                right,
            } = scalar
                && scalar_type.is_computational()
                && scalar_type.bits().is_some()
            {
                Some((
                    FixedBinaryOp::WrapRange(BinaryOp::Mul, *scalar_type),
                    left,
                    right,
                ))
            } else if let ScalarTerm::ExactIntegerDivide { left, right, .. } = scalar {
                Some((FixedBinaryOp::Quot, left, right))
            } else if let ScalarTerm::WrappingIntegerDivide {
                scalar_type,
                left,
                right,
            }
            | ScalarTerm::SaturatingIntegerDivide {
                scalar_type,
                left,
                right,
            } = scalar
                && scalar_type.sign() == IntegerSign::Unsigned
            {
                Some((FixedBinaryOp::Quot, left, right))
            } else if let ScalarTerm::WrappingIntegerDivide {
                scalar_type,
                left,
                right,
            } = scalar
                && scalar_type.is_computational()
                && scalar_type.bits().is_some()
                && scalar_type.sign() == IntegerSign::Signed
            {
                Some((FixedBinaryOp::WrapQuot(*scalar_type), left, right))
            } else if let ScalarTerm::SaturatingIntegerDivide {
                scalar_type,
                left,
                right,
            } = scalar
                && scalar_type.is_computational()
                && scalar_type.bits().is_some()
                && scalar_type.sign() == IntegerSign::Signed
            {
                Some((FixedBinaryOp::ClampQuot(*scalar_type), left, right))
            } else if let ScalarTerm::ExactIntegerRemainder { left, right, .. }
            | ScalarTerm::WrappingIntegerRemainder { left, right, .. }
            | ScalarTerm::SaturatingIntegerRemainder { left, right, .. } = scalar
            {
                Some((FixedBinaryOp::Rem, left, right))
            } else if let ScalarTerm::IntegerBitwiseAnd { left, right, .. } = scalar {
                Some((FixedBinaryOp::BitAnd, left, right))
            } else if let ScalarTerm::IntegerBitwiseOr { left, right, .. } = scalar {
                Some((FixedBinaryOp::BitOr, left, right))
            } else if let ScalarTerm::ExactIntegerShiftLeft { value, count, .. } = scalar {
                Some((FixedBinaryOp::ExactShl, value, count))
            } else if let ScalarTerm::ExactIntegerShiftRight { value, count, .. } = scalar {
                Some((FixedBinaryOp::ExactShr, value, count))
            } else if let ScalarTerm::WrappingIntegerShiftLeft {
                value_type,
                value,
                count,
                ..
            } = scalar
                && value_type.is_computational()
                && value_type.bits().is_some_and(|bits| bits > 0)
            {
                Some((FixedBinaryOp::WrapShl(*value_type), value, count))
            } else if let ScalarTerm::WrappingIntegerShiftRight {
                value_type,
                value,
                count,
                ..
            } = scalar
                && value_type.is_computational()
                && value_type.bits().is_some_and(|bits| bits > 0)
            {
                Some((FixedBinaryOp::WrapShr(*value_type), value, count))
            } else {
                None
            }
        }
        let (mut pending, mut current) = (Vec::new(), term);
        'enter: loop {
            // An embedded closed scalar must denote the same numeral as its
            // value in mathematical integer arithmetic, at every width. Keep
            // any scalar expression containing an opaque bitwise, division, or
            // remainder subterm compositional so equality transport rewrites
            // its operands by kernel `IdEliminate`.
            let mut constructed_term = if !contains_opaque_integer_op(current)
                && let Some((_, value)) = current.integer_big()
            {
                self.math_literal(value)?
            } else if let ScalarTerm::IeeeFloatBits { format, operand } = current {
                // The float carrier is (raw bits, meaning). Only the
                // first projection retains zero signs and NaN payloads.
                if operand.scalar_type() != ScalarType::IeeeFloat(*format) {
                    return Err(BoundedDenotationError::Unsupported(
                        "float bits source type",
                    ));
                }
                let pair = self.scalar_term(operand)?;
                self.fst(pair)
            } else if let ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(source_type),
            } = current
            {
                self.intern_math_term(MathTermKey::Open(IntegerMathTerm::MathValue {
                    source_type: *source_type,
                    value: *id,
                }))?
            } else if let Some((binary_kind, left_operand, right_operand)) =
                classify_fixed_binary(current)
            {
                pending.push(Pending::Left(binary_kind, right_operand));
                current = left_operand;
                continue 'enter;
            } else if let Some((integer_op, left_operand, right_operand)) =
                IntegerOperation::from_scalar_term(current)
            {
                match right_operand {
                    Some(right_operand) => pending.push(Pending::Left(
                        FixedBinaryOp::IntegerOp(integer_op),
                        right_operand,
                    )),
                    None => pending.push(Pending::Unary(integer_op)),
                }
                current = left_operand;
                continue 'enter;
            } else if let Some(read) = self.data_payload_read(current)? {
                read
            } else if let Some(indexed) = {
                let int = self.integer_constant()?;
                self.indexed_structural_read(current, int)?
            } {
                indexed
            } else {
                let op_pos = self.interned_keyed(
                    |denotation| denotation.tables.scalar_integer_terms_mut(),
                    current.clone(),
                    Self::integer_constant,
                )?;
                self.constant(op_pos)
            };
            loop {
                let Some(pending_frame) = pending.pop() else {
                    return Ok(constructed_term);
                };
                match pending_frame {
                    Pending::Unary(integer_op) => {
                        constructed_term =
                            self.apply_integer_operation(integer_op, constructed_term, None)?
                    }
                    Pending::Left(binary_kind, right_operand) => {
                        pending.push(Pending::Right(binary_kind, constructed_term));
                        current = right_operand;
                        continue 'enter;
                    }
                    Pending::Right(binary_kind, left_term) => {
                        constructed_term = match binary_kind {
                            FixedBinaryOp::Math(binary_op) => {
                                self.binary_terms(binary_op, left_term, constructed_term)?
                            }
                            FixedBinaryOp::IntegerOp(integer_op) => self.apply_integer_operation(
                                integer_op,
                                left_term,
                                Some(constructed_term),
                            )?,
                            FixedBinaryOp::ClampSub => {
                                let difference =
                                    self.binary_terms(BinaryOp::Sub, left_term, constructed_term)?;
                                self.clamp_nonneg_term(difference)?
                            }
                            FixedBinaryOp::ClampRange(binary_op, integer_type) => {
                                let raw =
                                    self.binary_terms(binary_op, left_term, constructed_term)?;
                                self.clamp_to_type_range(integer_type, raw)?
                            }
                            FixedBinaryOp::WrapRange(binary_op, integer_type) => {
                                let raw =
                                    self.binary_terms(binary_op, left_term, constructed_term)?;
                                self.wrap_to_type_range(integer_type, raw)?
                            }
                            FixedBinaryOp::Quot => {
                                self.int_quot_terms(left_term, constructed_term)?
                            }
                            FixedBinaryOp::WrapQuot(integer_type) => {
                                let raw = self.int_quot_terms(left_term, constructed_term)?;
                                self.wrap_to_type_range(integer_type, raw)?
                            }
                            FixedBinaryOp::ClampQuot(integer_type) => {
                                let raw = self.int_quot_terms(left_term, constructed_term)?;
                                self.clamp_to_type_range(integer_type, raw)?
                            }
                            FixedBinaryOp::Rem => {
                                self.int_rem_terms(left_term, constructed_term)?
                            }
                            FixedBinaryOp::BitAnd => {
                                self.int_and_terms(left_term, constructed_term)?
                            }
                            FixedBinaryOp::BitOr => {
                                self.int_or_terms(left_term, constructed_term)?
                            }
                            FixedBinaryOp::ExactShl => {
                                let pow = self.pow2_term(constructed_term)?;
                                self.binary_terms(BinaryOp::Mul, left_term, pow)?
                            }
                            FixedBinaryOp::ExactShr => {
                                let pow = self.pow2_term(constructed_term)?;
                                self.floor_div_term(left_term, pow)?
                            }
                            FixedBinaryOp::WrapShl(integer_type) => {
                                let pow =
                                    self.wrapping_shift_pow2(integer_type, constructed_term)?;
                                let raw = self.binary_terms(BinaryOp::Mul, left_term, pow)?;
                                self.wrap_to_type_range(integer_type, raw)?
                            }
                            FixedBinaryOp::WrapShr(integer_type) => {
                                let pow =
                                    self.wrapping_shift_pow2(integer_type, constructed_term)?;
                                self.floor_div_term(left_term, pow)?
                            }
                        };
                    }
                }
            }
        }
    }

    pub(in crate::bounded_denotation) fn integer_scalar_relation(
        &mut self,
        prop: &Proposition,
    ) -> Result<Option<TermHandle>, BoundedDenotationError> {
        let semantic_vocabulary::ordered_comparison_operands!(left_term, right_term) = prop else {
            return Ok(None);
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
                    if matches!(prop, Proposition::Equal(..)) {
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
                    } else {
                        let (lt, rt) = (self.math_term(&ml)?, self.math_term(&mr)?);
                        self.order_term(matches!(prop, Proposition::LessThan(..)), lt, rt)?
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
            Proposition::DeclarationIdentity(clause) if clause.is_byte_contents() => {
                let Some((left, right)) = clause.byte_contents_pair() else {
                    return self.atom(prop);
                };
                let carrier_decl = match self.tables.byte_contents_carrier {
                    Some(decl_pos) => decl_pos,
                    None => {
                        let decl_pos = self.position()?;
                        self.declarations
                            .push(Declaration::assumption(0, self.type_zero));
                        self.tables.byte_contents_carrier = Some(decl_pos);
                        decl_pos
                    }
                };
                let carrier = self.constant(carrier_decl);
                let left_decl = self.interned_keyed(
                    |denotation| denotation.tables.byte_contents_terms_mut(),
                    left.clone(),
                    |_| Ok(carrier),
                )?;
                let right_decl = self.interned_keyed(
                    |denotation| denotation.tables.byte_contents_terms_mut(),
                    right.clone(),
                    |_| Ok(carrier),
                )?;
                let left_term = self.constant(left_decl);
                let right_term = self.constant(right_decl);
                self.id(carrier, left_term, right_term)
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
                let (canonical_kind, expected_bit) = self.ieee_comparison_canonical_and_bit(*kind);
                let decl_pos = self.ieee_comparison_decl(*format, canonical_kind)?;
                let left = self.projected_float(left)?;
                let right = self.projected_float(right)?;
                let result = self.app_const2(decl_pos, left, right);
                self.id(self.two, result, expected_bit)
            }
            Proposition::IntegerIeeeFloatExact { source, target } => {
                let decl_pos = self.integer_float_exact_predicate(*target)?;
                let source = self.fixed_scalar_term(source)?;
                self.app_const1(decl_pos, source)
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
                let projected = self.projected_float(source)?;
                self.app_const1(decl_pos, projected)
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
            |denotation| denotation.tables.declaration_identity_predicates_mut(),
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
            |denotation| denotation.tables.float_integer_conversion_predicates_mut(),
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
            |denotation| denotation.tables.binary_scalar_predicates_mut(),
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
        self.tables
            .integer_float_exact_mut()
            .insert(target, decl_pos);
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
            |denotation| denotation.tables.carrier_bounds_mut(),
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
