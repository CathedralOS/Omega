use super::*;

impl<'p> Converter<'p, '_> {
    /// The laws of a theorem a quotient operation selects: a machine with
    /// no result.
    pub(super) fn theorem(&mut self, id: MachineId, theorem: MachineId) -> Checked<Vec<u32>> {
        if self
            .program
            .signatures
            .get(theorem)
            .is_none_or(|signature| signature.result.is_some())
        {
            return Err(reject_signature(
                id,
                "quotient operation that selects a theorem with a result",
            ));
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
            return Err(reject_signature(
                machine,
                "theorem of a quotient operation over other than two representatives of each class and one value of each other argument",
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
        let arena = &self.signature.arena;
        if stated.declared.as_ref().is_some_and(|known| {
            known.premises.len() != premises.len()
                || !arena.structurally_equal(known.goal, goal)
                || !known
                    .premises
                    .iter()
                    .zip(premises)
                    .all(|(&known, &premise)| arena.structurally_equal(known, premise))
        }) {
            return Err(reject_signature(
                machine,
                "theorem of a quotient operation that already owes another statement",
            ));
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

    /// `premises` then `goal`, each premise stated under the ones before
    /// it. All are given under one context.
    pub(super) fn implication(&mut self, premises: &[TermHandle], goal: TermHandle) -> TermHandle {
        let arena = &mut self.signature.arena;
        let mut statement = shift(arena, goal, 0, premises.len() as u32);
        for (position, &premise) in premises.iter().enumerate().rev() {
            let domain = shift(arena, premise, 0, position as u32);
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
        while self.signature.entries.len() < self.signature.declarations.len() {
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
                components.push(self.equality_at(id, proposition, &[], None, scope.inputs)?);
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
