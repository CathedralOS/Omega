use super::*;

impl<'p> Converter<'p, '_> {
    /// The laws of a theorem a quotient operation selects: a machine with
    /// no result.
    pub(super) fn theorem(&mut self, id: MachineId, theorem: MachineId) -> Checked<Vec<u32>> {
        let signature = self.program.signatures.get(theorem).ok_or_else(|| {
            foreign_signature(
                id,
                "quotient operation selected a theorem without a signature",
            )
        })?;
        if signature.result.is_some() {
            return Err(self.violation(id, "quotient operation must select a resultless theorem"));
        }
        self.laws(theorem)
    }

    /// Records the statement law `law` of `machine` must have proved: for
    /// exactly `binders`, from `premises`, `goal`.
    pub(super) fn seal(
        &mut self,
        machine: MachineId,
        law: u32,
        binders: &[TermHandle],
        premises: &[TermHandle],
        goal: TermHandle,
        refusal: String,
    ) -> Checked<()> {
        let stated = &self.signature.laws[law as usize];
        // A theorem may also take the binders of the needed conclusion's
        // arrow after these (`pointwise`).
        if stated.formals.len() < binders.len()
            || !stated
                .formals
                .iter()
                .zip(binders)
                .all(|(&formal, &binder)| self.signature.arena.structurally_equal(formal, binder))
        {
            return Err(self.violation(
                machine,
                "theorem of a quotient operation must take two representatives of each class and one value of each other argument",
            ));
        }
        let extra = (stated.formals.len() - binders.len()) as u32;
        if extra > 0 {
            if self.pointwise_laws.iter().all(|&(known, _)| known != law) {
                let entry = self.pointwise(
                    machine,
                    law,
                    binders.to_vec(),
                    premises.to_vec(),
                    goal,
                    extra,
                )?;
                self.pointwise_laws.push((law, entry));
            }
            return Ok(());
        }
        if let Some(known) = &self.signature.laws[law as usize].declared {
            let arena = &self.signature.arena;
            if known.premises.len() != premises.len()
                || !arena.structurally_equal(known.goal, goal)
                || !known
                    .premises
                    .iter()
                    .zip(premises)
                    .all(|(&known, &premise)| arena.structurally_equal(known, premise))
            {
                return Err(reject_signature(
                    machine,
                    "theorem of a quotient operation that already owes another statement",
                ));
            }
            if known.refusal != refusal {
                self.signature.laws[law as usize]
                    .declared
                    .as_mut()
                    .expect("checked Some above")
                    .refusal = refusal;
            }
            return Ok(());
        }
        self.signature.laws[law as usize].declared = Some(DeclaredLaw {
            premises: premises.to_vec(),
            goal,
            refusal,
        });
        Ok(())
    }

    /// A law machine `id` owes without having written it: for all
    /// `context`, from `premises`, `goal`, proved with no citation.
    pub(super) fn owe(
        &mut self,
        id: MachineId,
        context: &[TermHandle],
        premises: &[TermHandle],
        goal: TermHandle,
        text: String,
    ) -> Checked<()> {
        let program = self.program;
        let owner = program.machine_symbol(id)?;
        let mut statement = self.implication(premises, goal);
        for &variable in context.iter().rev() {
            statement = self.signature.arena.insert(Term::Pi {
                domain: variable,
                codomain: statement,
            });
        }
        let law = index(id, self.signature.laws.len())?;
        index(id, self.signature.declarations.len() + 1)?;
        let owner_name = self.name(owner);
        let entry = self.push(
            Declaration::assumption(0, statement),
            SignatureEntryKind::Statement { law },
            owner_name.clone(),
        );
        self.signature.laws.push(Law {
            machine: owner,
            clause: 0,
            statement: entry,
            formals: context.to_vec(),
            premises: premises.to_vec(),
            goal,
            declared: None,
            proof: LawProof::Direct(LawCase::default()),
            formal_names: Vec::new(),
            machine_name: owner_name,
            text,
            source: program
                .machine_context(id)
                .map(|row| &row.names)
                .and_then(|names| names.declared),
        });
        Ok(())
    }
}

impl<'p, Source> SignatureBuilder<'p, Source>
where
    Self: IndexedSource<'p>,
{
    /// `premises` then `goal`, each premise stated under the ones before
    /// it. All are given under one context.
    pub(super) fn implication(&mut self, premises: &[TermHandle], goal: TermHandle) -> TermHandle {
        if premises.is_empty() {
            return goal;
        }
        let arena = &mut self.signature.arena;
        let mut statement = shift(arena, goal, 0, premises.len() as u32);
        for (position, &premise) in premises.iter().enumerate().rev() {
            let domain = if position == 0 {
                premise
            } else {
                shift(arena, premise, 0, position as u32)
            };
            statement = arena.insert(Term::Pi {
                domain,
                codomain: statement,
            });
        }
        statement
    }

    /// One entry per declaration the kernel's builders added since the last
    /// entry: they push declarations themselves.
    pub(super) fn sync(&mut self, name: &str) {
        let missing = self
            .signature
            .declarations
            .len()
            .saturating_sub(self.signature.entries.len());
        if missing == 0 {
            return;
        }
        self.signature.entries.reserve(missing);
        for _ in 0..missing {
            self.signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Scheme,
                name: name.to_owned(),
            });
        }
    }

    /// Declares the integer vocabulary, once: for the indices of indexed
    /// data, or for a fixed-width payload or formal, which is the integer it
    /// holds.
    pub(super) fn declare_integers(&mut self, id: MachineId) -> Checked<u32> {
        if let Some(theory) = &self.integers {
            return Ok(theory.positions().vocabulary.carrier);
        }
        let theory = proof_admission::SourceIntegerTheory::new(
            &mut self.signature.arena,
            &mut self.signature.declarations,
        )
        .map_err(|_| foreign_signature(id, "integer vocabulary the kernel cannot declare"))?;
        let positions = theory.positions();
        self.signature.integers = Some(IntegerPositions {
            carrier: positions.vocabulary.carrier,
            less_than: positions.vocabulary.less_than,
            less_or_equal: positions.vocabulary.less_or_equal,
            add: positions.vocabulary.add,
            subtract: positions.vocabulary.subtract,
            multiply: positions.vocabulary.multiply,
            numeral_zero: positions.numeral_zero,
            numeral_double: positions.numeral_double,
            numeral_odd: positions.numeral_odd,
            numeral_negate: positions.numeral_negate,
        });
        let carrier = positions.vocabulary.carrier;
        self.integers = Some(theory);
        self.sync("integer");
        Ok(carrier)
    }

    /// Runs `work` with the integer vocabulary and records what it declared.
    pub(super) fn with_integers<T>(
        &mut self,
        id: MachineId,
        work: impl FnOnce(
            &mut proof_admission::SourceIntegerTheory,
            &mut mathematical_kernel::TermArena,
            &mut Vec<Declaration>,
        ) -> Result<T, proof_admission::BoundedDenotationError>,
    ) -> Checked<T> {
        let mut theory = self.integers.take().ok_or_else(|| {
            foreign_signature(id, "integer term in a program without indexed data")
        })?;
        let done = work(
            &mut theory,
            &mut self.signature.arena,
            &mut self.signature.declarations,
        );
        self.integers = Some(theory);
        self.sync("integer");
        done.map_err(|_| foreign_signature(id, "integer term the integer vocabulary cannot state"))
    }

    pub(super) fn integer_literal(
        &mut self,
        id: MachineId,
        value: bignum::BigInt,
    ) -> Checked<TermHandle> {
        self.with_integers(id, |theory, arena, declarations| {
            theory.literal(arena, declarations, value)
        })
    }

    pub(super) fn integer_vocabulary(
        &self,
        id: MachineId,
    ) -> Checked<proof_admission::SourceIntegerVocabulary> {
        self.integers
            .as_ref()
            .map(|theory| theory.vocabulary())
            .ok_or_else(|| foreign_signature(id, "integer term in a program without indexed data"))
    }

    /// A scalar of a clause over indexed data as an integer: an index, a
    /// payload value of the case in scope, or a literal. A fixed-width
    /// value is the integer it holds, so only terms with no arithmetic of
    /// their own are read; arithmetic is written on `embed`.
    pub(super) fn integer_scalar(
        &mut self,
        id: MachineId,
        term: &ScalarTerm,
        scope: &Integers<'_>,
    ) -> Checked<TermHandle> {
        match term {
            ScalarTerm::WideInteger { value, .. } => {
                self.integer_literal(id, value.as_ref().clone())
            }
            ScalarTerm::Value { id: value, .. } => scope
                .indices
                .get(value.get() as usize - 1)
                .copied()
                .ok_or_else(|| {
                    reject_signature(id, "clause over indexed data names another value")
                }),
            ScalarTerm::IntegerField { root, path, .. }
                if Some(*root) == crate::body::self_place() =>
            {
                match (path.as_slice(), scope.payload) {
                    (
                        [
                            CanonicalStructuralPathSegment::Case(case),
                            CanonicalStructuralPathSegment::Field(field),
                        ],
                        Some((own, payload)),
                    ) if *case == own => payload
                        .iter()
                        .find(|(known, _)| known == field)
                        .map(|(_, term)| *term)
                        .ok_or_else(|| {
                            reject_signature(
                                id,
                                "clause over indexed data names a field that is no payload value",
                            )
                        }),
                    _ => Err(reject_signature(
                        id,
                        "clause over indexed data names a payload value of another case",
                    )),
                }
            }
            ScalarTerm::Integer { value, .. } => self.integer_literal(
                id,
                match *value {
                    IntegerValue::Signed(value) => bignum::BigInt::from_i128(value),
                    IntegerValue::Unsigned(value) => bignum::BigInt::from_u128(value),
                },
            ),
            _ => Err(reject_signature(
                id,
                "clause over indexed data with a term other than an index, a payload value or a literal",
            )),
        }
    }

    pub(super) fn integer_term(
        &mut self,
        id: MachineId,
        term: &IntegerMathTerm,
        scope: &Integers<'_>,
    ) -> Checked<TermHandle> {
        let vocabulary = self.integer_vocabulary(id)?;
        let binary = |converter: &mut Self, operation: u32, left, right| {
            let left = converter.integer_term(id, left, scope)?;
            let right = converter.integer_term(id, right, scope)?;
            let operation = converter.constant(operation);
            Ok(converter
                .signature
                .arena
                .apply_arguments(operation, &[left, right]))
        };
        match term {
            IntegerMathTerm::IntegerLiteral(literal) => {
                let magnitude = bignum::BigInt::from_u128(literal.magnitude());
                let value = if literal.negative() {
                    magnitude.negate()
                } else {
                    magnitude
                };
                self.integer_literal(id, value)
            }
            IntegerMathTerm::MathValue { value, source_type } => self.integer_scalar(
                id,
                &ScalarTerm::Value {
                    id: *value,
                    scalar_type: semantic_vocabulary::ScalarType::Integer(*source_type),
                },
                scope,
            ),
            IntegerMathTerm::Embed(scalar) => self.integer_scalar(id, scalar, scope),
            IntegerMathTerm::Add(left, right) => binary(self, vocabulary.add, left, right),
            IntegerMathTerm::Subtract(left, right) => {
                binary(self, vocabulary.subtract, left, right)
            }
            IntegerMathTerm::Multiply(left, right) => {
                binary(self, vocabulary.multiply, left, right)
            }
            IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => Err(reject_signature(
                id,
                "clause over indexed data with a shift, quotient, or remainder",
            )),
        }
    }

    /// A clause over indexed data as kernel propositions over the integer
    /// vocabulary, one per conjunct.
    pub(super) fn integer_proposition(
        &mut self,
        id: MachineId,
        proposition: &Proposition,
        scope: &Integers<'_>,
        components: &mut Vec<TermHandle>,
    ) -> Checked<()> {
        match proposition {
            Proposition::Conjunction(parts) => {
                for part in parts {
                    self.integer_proposition(id, part, scope, components)?;
                }
                return Ok(());
            }
            // An Identity over data, read as a law's is, with each index
            // and payload value the term it stands for.
            Proposition::DeclarationIdentity(_) => {
                components.push(self.index_identity(id, proposition, scope.inputs)?);
                return Ok(());
            }
            _ => {}
        }
        let vocabulary = self.integer_vocabulary(id)?;
        let related = |converter: &mut Self, relation: u32, left, right| {
            let relation = converter.constant(relation);
            converter
                .signature
                .arena
                .apply_arguments(relation, &[left, right])
        };
        let equal = |converter: &mut Self, left, right| {
            let ty = converter.constant(vocabulary.carrier);
            converter
                .signature
                .arena
                .insert(Term::Id { ty, left, right })
        };
        let term = match proposition {
            Proposition::Equal(left, right) => {
                let left = self.integer_scalar(id, left, scope)?;
                let right = self.integer_scalar(id, right, scope)?;
                equal(self, left, right)
            }
            Proposition::LessThan(left, right) => {
                let left = self.integer_scalar(id, left, scope)?;
                let right = self.integer_scalar(id, right, scope)?;
                related(self, vocabulary.less_than, left, right)
            }
            Proposition::LessOrEqual(left, right) => {
                let left = self.integer_scalar(id, left, scope)?;
                let right = self.integer_scalar(id, right, scope)?;
                related(self, vocabulary.less_or_equal, left, right)
            }
            Proposition::IntegerMathEqual(left, right) => {
                let left = self.integer_term(id, left, scope)?;
                let right = self.integer_term(id, right, scope)?;
                equal(self, left, right)
            }
            Proposition::IntegerMathLessThan(left, right) => {
                let left = self.integer_term(id, left, scope)?;
                let right = self.integer_term(id, right, scope)?;
                related(self, vocabulary.less_than, left, right)
            }
            Proposition::IntegerMathLessOrEqual(left, right) => {
                let left = self.integer_term(id, left, scope)?;
                let right = self.integer_term(id, right, scope)?;
                related(self, vocabulary.less_or_equal, left, right)
            }
            _ => {
                return Err(reject_signature(
                    id,
                    "clause over indexed data other than Identities and orders of integers",
                ));
            }
        };
        components.push(term);
        Ok(())
    }

    /// The propositions as one type: each paired with the rest.
    pub(super) fn conjunction(&mut self, components: &[TermHandle]) -> Option<TermHandle> {
        self.signature.arena.product_type(components)
    }
}

#[cfg(test)]
mod tests {
    use super::super::laws::test_support::*;
    use super::*;
    use crate::body::Signature;
    use semantic_vocabulary::{IntegerSign, IntegerType, ValueId};
    use terminal_check_tables::RefusalReason;

    #[test]
    fn theorems_and_integers_positive_violations_foreign_identities_and_rejections() {
        let (typed, syms) = build_typed_trees();
        let mut program = new_program(&typed);
        let nat = add_nat_record(&mut program, &syms);
        let mut bodies = IdTable::default();

        let lift_span = sample_span(10, 25);
        let thm_span = sample_span(30, 50);

        let mut lift_sig = Signature::unread();
        lift_sig.parameters = vec![ValueType::record(nat)];
        lift_sig.result = Some(ValueType::record(nat));
        let m_lift = add_machine(
            &mut program,
            &mut bodies,
            syms.m1,
            lift_sig,
            empty_body(vec![ValueType::record(nat)]),
            "lifted",
            Some(lift_span),
        );

        let mut res_sig = Signature::unread();
        res_sig.result = Some(ValueType::record(nat));
        let m_with_result = add_machine(
            &mut program,
            &mut bodies,
            syms.m2,
            res_sig,
            empty_body(Vec::new()),
            "returns_value",
            None,
        );

        let mut thm_sig = Signature::unread();
        thm_sig.parameters = vec![ValueType::record(nat)];
        let m_thm = add_machine(
            &mut program,
            &mut bodies,
            syms.m3,
            thm_sig,
            empty_body(vec![ValueType::record(nat)]),
            "congruence",
            Some(thm_span),
        );

        let mut converter = new_converter(&program, &bodies, &[]);
        let nat_entry = converter.data(m_lift, nat).expect("declare Nat");
        let bool_entry = converter.boolean(m_lift).expect("declare bool");
        let nat_ty = converter.constant(nat_entry);
        let bool_ty = converter.constant(bool_entry);

        // Positive: resultless theorem succeeds.
        assert_eq!(
            converter.theorem(m_lift, m_thm).expect("resultless"),
            vec![]
        );

        // Violation (spec-invalid): quotient operation selecting a theorem with a result.
        let err = converter.theorem(m_lift, m_with_result).unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);
        assert_eq!(err.source_span, Some(lift_span));

        // ForeignIdentity: selecting a theorem MachineId without a signature row.
        let missing_id = MachineId::new(99).expect("nonzero");
        let err = converter.theorem(m_lift, missing_id).unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // Push a law over [nat_ty] to exercise `seal`.
        let var0 = converter.variable(0);
        let goal_a = converter.signature.arena.insert(Term::Id {
            ty: nat_ty,
            left: var0,
            right: var0,
        });
        let two_zero = converter.signature.arena.insert(Term::TwoZero);
        let two_one = converter.signature.arena.insert(Term::TwoOne);
        let goal_b = converter.signature.arena.insert(Term::Id {
            ty: bool_ty,
            left: two_zero,
            right: two_one,
        });
        converter.signature.laws.push(Law {
            machine: syms.m3,
            clause: 0,
            statement: 0,
            formals: vec![nat_ty],
            premises: Vec::new(),
            goal: goal_a,
            declared: None,
            proof: LawProof::Direct(LawCase::default()),
            formal_names: vec!["a".to_owned()],
            machine_name: "congruence".to_owned(),
            text: String::new(),
            source: Some(thm_span),
        });

        // Violation (spec-invalid): wrong binder type or too few binders in `seal`.
        let err = converter
            .seal(m_thm, 0, &[bool_ty], &[], goal_a, "wrong type".to_owned())
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);
        assert_eq!(err.source_span, Some(thm_span));

        let err = converter
            .seal(
                m_thm,
                0,
                &[nat_ty, nat_ty],
                &[],
                goal_a,
                "too few binders".to_owned(),
            )
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);
        assert_eq!(err.source_span, Some(thm_span));

        // Positive: sealing with matching binders succeeds (and re-sealing same statement succeeds).
        converter
            .seal(m_thm, 0, &[nat_ty], &[], goal_a, "ok".to_owned())
            .expect("matching seal");
        converter
            .seal(m_thm, 0, &[nat_ty], &[], goal_a, "ok".to_owned())
            .expect("identical re-seal");

        // Honest Unsupported: re-sealing same law with a structurally different statement.
        let err = converter
            .seal(m_thm, 0, &[nat_ty], &[], goal_b, "conflict".to_owned())
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        // ForeignIdentity: integer vocabulary/literal requested before `declare_integers`.
        let err = converter.integer_vocabulary(m_lift).unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);
        let err = converter
            .integer_literal(m_lift, bignum::BigInt::from_i128(1))
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);

        // Positive: declare integers and translate scalar, math term, and order proposition.
        converter
            .declare_integers(m_lift)
            .expect("declare integer vocabulary");
        let idx0 = converter.variable(0);
        let scope = Integers {
            indices: &[idx0],
            payload: None,
            inputs: &[],
        };
        let i32_ty = IntegerType::new(IntegerSign::Signed, 32).expect("i32");
        let prop = Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::Add(
                Box::new(IntegerMathTerm::MathValue {
                    value: ValueId::new(1).expect("nonzero"),
                    source_type: i32_ty,
                }),
                Box::new(IntegerMathTerm::Embed(Box::new(ScalarTerm::Integer {
                    value: IntegerValue::Signed(1),
                    scalar_type: i32_ty,
                }))),
            ),
            IntegerMathTerm::Embed(Box::new(ScalarTerm::Integer {
                value: IntegerValue::Signed(10),
                scalar_type: i32_ty,
            })),
        );
        let mut components = Vec::new();
        converter
            .integer_proposition(m_lift, &prop, &scope, &mut components)
            .expect("translate integer order");
        assert_eq!(components.len(), 1);

        // Honest Unsupported: out-of-range value, non-order proposition, and quotient term.
        let bad_val = ScalarTerm::Value {
            id: ValueId::new(9).expect("nonzero"),
            scalar_type: ScalarType::Integer(i32_ty),
        };
        let err = converter
            .integer_scalar(m_lift, &bad_val, &scope)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let quot_term = IntegerMathTerm::Quotient(
            Box::new(IntegerMathTerm::Embed(Box::new(ScalarTerm::Integer {
                value: IntegerValue::Signed(6),
                scalar_type: i32_ty,
            }))),
            Box::new(IntegerMathTerm::Embed(Box::new(ScalarTerm::Integer {
                value: IntegerValue::Signed(2),
                scalar_type: i32_ty,
            }))),
        );
        let err = converter
            .integer_term(m_lift, &quot_term, &scope)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);

        let non_order = Proposition::Disjunction(Vec::new());
        let err = converter
            .integer_proposition(m_lift, &non_order, &scope, &mut components)
            .unwrap_err();
        assert_eq!(err.reason, RefusalReason::Violation);
    }
}
