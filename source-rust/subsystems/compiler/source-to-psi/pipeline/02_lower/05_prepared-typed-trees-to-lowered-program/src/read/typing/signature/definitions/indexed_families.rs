// Translates value-indexed data families, evidence constructions, index
// equalities, and inductive family theorems into mathematical-kernel
// declarations and laws.

use super::*;

impl<'p, Source> SignatureBuilder<'p, Source>
where
    Self: IndexedSource<'p>,
{
    /// Declares data indexed by values as the kernel's indexed family: its
    /// indices and payload values are integers, each case's label carries a
    /// proof of what the declaration requires of that case, and each child
    /// sits at the index its field's type names.
    pub(super) fn indexed_family(&mut self, id: MachineId, family: &FamilyRecord) -> Checked<()> {
        let index_domains = family
            .indices
            .iter()
            .map(|index| self.family_domain(id, index))
            .collect::<Checked<Vec<_>>>()?;
        let indices = family.indices.len() as u32;
        // What the declaration requires of each case: one disjunct per
        // case, naming it.
        let required: Vec<&[Proposition]> = match family.requires.as_slice() {
            [Proposition::Disjunction(cases)] => cases
                .iter()
                .map(|case| match case {
                    Proposition::Conjunction(parts) => Ok(parts.as_slice()),
                    _ => Err(reject_signature(
                        id,
                        "indexed data whose `requires` is not one clause per case",
                    )),
                })
                .collect::<Checked<_>>()?,
            _ => {
                return Err(reject_signature(
                    id,
                    "indexed data whose `requires` is not one clause per case",
                ));
            }
        };
        let mut cases = Vec::with_capacity(family.cases.len());
        let mut described = Vec::with_capacity(family.cases.len());
        for case in &family.cases {
            let payload = case.payload.len() as u32;
            let total = indices + payload;
            let index_terms: Vec<_> = (0..indices)
                .map(|index| self.variable(total - 1 - index))
                .collect();
            let payload_terms: Vec<_> = case
                .payload
                .iter()
                .enumerate()
                .map(|(position, value)| {
                    let field = value
                        .field
                        .ok_or_else(|| foreign_signature(id, "payload value lost its field"))?;
                    Ok((field, self.variable(payload - 1 - position as u32)))
                })
                .collect::<Checked<Vec<_>>>()?;
            let inputs =
                self.family_inputs(id, family, &index_terms, Some((case, &payload_terms)))?;
            let scope = Integers {
                indices: &index_terms,
                payload: Some((case.case, &payload_terms)),
                inputs: &inputs,
            };
            let payload_domains = case
                .payload
                .iter()
                .map(|value| self.family_domain(id, value))
                .collect::<Checked<Vec<_>>>()?;
            let binders: Vec<_> = index_domains
                .iter()
                .chain(&payload_domains)
                .copied()
                .collect();
            let mut clauses = required.iter().filter(|parts| {
                parts.iter().any(|part| {
                    matches!(part, Proposition::StructuralCaseMembership { case: named, .. }
                        if *named == case.case)
                })
            });
            let (Some(parts), None) = (clauses.next(), clauses.next()) else {
                return Err(reject_signature(
                    id,
                    "indexed data whose `requires` is not one clause per case",
                ));
            };
            let mut constraints = Vec::new();
            for part in parts.iter() {
                if matches!(part, Proposition::StructuralCaseMembership { .. }) {
                    continue;
                }
                self.integer_proposition(id, part, &scope, &mut constraints)?;
            }
            let all = self.conjunction(&constraints).ok_or_else(|| {
                reject_signature(
                    id,
                    "case of indexed data that requires nothing of its payload",
                )
            })?;
            let mut children = Vec::with_capacity(case.children.len());
            let mut child_indices = Vec::with_capacity(case.children.len());
            for child in &case.children {
                let mut at = Vec::with_capacity(child.at.len());
                for term in &child.at {
                    at.push(self.family_term_kernel(id, term, &index_terms, &payload_terms)?);
                }
                let tuple = self.index_tuple(&at);
                child_indices.push(self.over(&binders, tuple));
                children.push(at);
            }
            described.push(IndexedCase {
                payload: payload_domains
                    .iter()
                    .enumerate()
                    .map(|(position, &domain)| IndexedField {
                        name: indices + position as u32,
                        domain,
                    })
                    .collect(),
                constraints: self.over(&binders, all),
                child_indices,
            });
            cases.push(FamilyCaseTerms {
                payload,
                constraints,
                children,
            });
        }
        let declared = IndexedData {
            parameters: Vec::new(),
            fields: index_domains
                .iter()
                .enumerate()
                .map(|(index, &domain)| IndexedField {
                    name: index as u32,
                    domain,
                })
                .collect(),
            indices: (0..indices).collect(),
            cases: described,
            level_arity: 0,
        }
        .declare(&mut self.signature.arena, &mut self.signature.declarations)
        .map_err(|_| reject_signature(id, "indexed data the kernel's family builder refuses"))?;
        let name = self.family_name(family.declaration);
        self.sync(&name);
        let position = index(id, self.signature.families.len())?;
        self.signature.families.push(declared);
        self.families.push(FamilyDeclared {
            record: family.record,
            family: position,
            cases,
        });
        Ok(())
    }

    /// What each case literal a running machine writes owes: the case's
    /// constraints at the literal's index and payload, one law per
    /// constraint, from what the machine requires of its value parameters.
    pub(super) fn evidence_laws(&mut self, id: MachineId, used: &EvidenceUse) -> Checked<()> {
        let vocabulary = self.integer_vocabulary(id)?;
        let integer = self.constant(vocabulary.carrier);
        let count = used.parameters.len() as u32;
        let open: Vec<_> = (0..count)
            .map(|parameter| self.variable(count - 1 - parameter))
            .collect();
        let mut premises = Vec::new();
        let mut components = Vec::new();
        for proposition in &used.requires {
            // A requirement the integer vocabulary cannot state is no
            // hypothesis; nothing is assumed in its place.
            components.clear();
            let scope = Integers {
                indices: &open,
                payload: None,
                inputs: &[],
            };
            if self
                .integer_proposition(id, proposition, &scope, &mut components)
                .is_ok()
            {
                premises.extend(components.iter().copied());
            }
        }
        let formal_names: Vec<Box<str>> =
            if used.constructions.is_empty() && used.index_equalities.is_empty() {
                Vec::new()
            } else {
                used.parameters
                    .iter()
                    .map(|parameter| Box::from(parameter.name.as_ref()))
                    .collect()
            };
        for construction in &used.constructions {
            let declared_index = self
                .families
                .iter()
                .position(|declared| declared.record == construction.record)
                .ok_or_else(|| {
                    reject_signature(id, "evidence of indexed data that is not declared")
                })?;
            let source = self
                .records()
                .iter()
                .find(|family| family.record == construction.record)
                .ok_or_else(|| {
                    reject_signature(id, "evidence of indexed data that is not declared")
                })?;
            let (payload_count, constraint_count) = self.families[declared_index]
                .cases
                .get(construction.case)
                .map(|terms| (terms.payload as usize, terms.constraints.len()))
                .ok_or_else(|| {
                    foreign_signature(id, "literal of indexed data that names no case")
                })?;
            if construction.at.len() != source.indices.len()
                || construction.payload.len() != payload_count
            {
                return Err(reject_signature(
                    id,
                    "literal of indexed data without each value once",
                ));
            }
            let mut actuals =
                Vec::with_capacity(construction.at.len() + construction.payload.len());
            for term in construction.at.iter().chain(&construction.payload) {
                actuals.push(self.evidence_term_kernel(id, term, &open)?);
            }
            let case = format!(
                "{}::{}",
                self.family_name(source.declaration),
                source.cases[construction.case].name
            );
            let text = format!("what `{case}` requires of the value built here");
            for constraint_index in 0..constraint_count {
                let constraint = self.families[declared_index].cases[construction.case].constraints
                    [constraint_index];
                let goal = instantiate(&mut self.signature.arena, constraint, &actuals);
                let mut statement = self.implication(&premises, goal);
                for _ in 0..count {
                    statement = self.signature.arena.insert(Term::Pi {
                        domain: integer,
                        codomain: statement,
                    });
                }
                let law = index(id, self.signature.laws.len())?;
                index(id, self.signature.declarations.len() + 1)?;
                let entry = self.push(
                    Declaration::assumption(0, statement),
                    SignatureEntryKind::Statement { law },
                    used.name.as_ref().to_owned(),
                );
                self.signature.laws.push(Law {
                    machine: used.machine,
                    clause: 0,
                    statement: entry,
                    formals: vec![integer; count as usize],
                    premises: premises.clone(),
                    goal,
                    declared: None,
                    proof: LawProof::Integers,
                    formal_names: formal_names.clone(),
                    machine_name: Box::from(used.name.as_ref()),
                    text: Box::from(text.as_str()),
                    source: construction.source,
                });
            }
        }
        for equality in &used.index_equalities {
            let left = self.evidence_term_kernel(id, &equality.left, &open)?;
            let right = self.evidence_term_kernel(id, &equality.right, &open)?;
            let goal = self.signature.arena.insert(Term::Id {
                ty: integer,
                left,
                right,
            });
            let mut statement = self.implication(&premises, goal);
            for _ in 0..count {
                statement = self.signature.arena.insert(Term::Pi {
                    domain: integer,
                    codomain: statement,
                });
            }
            let law = index(id, self.signature.laws.len())?;
            index(id, self.signature.declarations.len() + 1)?;
            let entry = self.push(
                Declaration::assumption(0, statement),
                SignatureEntryKind::Statement { law },
                used.name.as_ref(),
            );
            self.signature.laws.push(Law {
                machine: used.machine,
                clause: 0,
                statement: entry,
                formals: vec![integer; count as usize],
                premises: premises.clone(),
                goal,
                declared: None,
                proof: LawProof::Integers,
                formal_names: formal_names.clone(),
                machine_name: Box::from(used.name.as_ref()),
                text: Box::from("indices of indexed data must be equal"),
                source: equality.source,
            });
        }
        Ok(())
    }

    pub(super) fn family_term_kernel(
        &mut self,
        id: MachineId,
        term: &FamilyTerm,
        index_terms: &[TermHandle],
        payload_terms: &[(semantic_vocabulary::StructuralFieldId, TermHandle)],
    ) -> Checked<TermHandle> {
        use crate::read::families::IndexOp;
        match term {
            FamilyTerm::Index(index) => Ok(index_terms[*index as usize]),
            FamilyTerm::Payload(position) => Ok(payload_terms[*position as usize].1),
            FamilyTerm::Literal(value) => {
                self.integer_literal(id, bignum::BigInt::from_i128(*value))
            }
            FamilyTerm::Binary(operator, left, right) => {
                let left = self.family_term_kernel(id, left, index_terms, payload_terms)?;
                let right = self.family_term_kernel(id, right, index_terms, payload_terms)?;
                let vocab = self.integer_vocabulary(id)?;
                let head = self.constant(match operator {
                    IndexOp::Add => vocab.add,
                    IndexOp::Sub => vocab.subtract,
                    IndexOp::Mul => vocab.multiply,
                });
                Ok(self.signature.arena.apply_arguments(head, &[left, right]))
            }
            FamilyTerm::Name(_) => Err(reject_signature(
                id,
                "child of indexed data at something other than an index, a payload value or a literal",
            )),
        }
    }

    pub(super) fn evidence_term_kernel(
        &mut self,
        id: MachineId,
        term: &crate::read::families::EvidenceTerm,
        open: &[TermHandle],
    ) -> Checked<TermHandle> {
        use crate::read::families::{EvidenceTerm, IndexOp};
        match term {
            EvidenceTerm::Parameter(parameter) => Ok(open[*parameter as usize]),
            EvidenceTerm::Literal(value) => {
                self.integer_literal(id, bignum::BigInt::from_i128(*value))
            }
            EvidenceTerm::Binary(operator, left, right) => {
                let left = self.evidence_term_kernel(id, left, open)?;
                let right = self.evidence_term_kernel(id, right, open)?;
                let vocab = self.integer_vocabulary(id)?;
                let head = self.constant(match operator {
                    IndexOp::Add => vocab.add,
                    IndexOp::Sub => vocab.subtract,
                    IndexOp::Mul => vocab.multiply,
                });
                Ok(self.signature.arena.apply_arguments(head, &[left, right]))
            }
        }
    }

    /// The index with these components: each paired with the rest.
    pub(super) fn index_tuple(&mut self, components: &[TermHandle]) -> TermHandle {
        self.signature
            .arena
            .tuple(components)
            .expect("indexed data has at least one index")
    }

    /// `body` as a function of a value of each domain, outermost first.
    pub(super) fn over(&mut self, domains: &[TermHandle], mut body: TermHandle) -> TermHandle {
        for &domain in domains.iter().rev() {
            body = self.signature.arena.insert(Term::Lambda { domain, body });
        }
        body
    }

    /// The type of an index or payload value of a family: the integer
    /// carrier, or the data it is.
    pub(super) fn family_domain(
        &mut self,
        id: MachineId,
        value: &FamilyValue,
    ) -> Checked<TermHandle> {
        let entry = match value.domain {
            FamilyDomain::Integer(_) => self.integer_vocabulary(id)?.carrier,
            FamilyDomain::Data(record) => self.index_data(id, record)?,
        };
        Ok(self.constant(entry))
    }

    /// The input each data index stands at in a family's clauses, with
    /// its term, and each data payload value of `case` at its field.
    pub(super) fn family_inputs(
        &self,
        id: MachineId,
        family: &FamilyRecord,
        index_terms: &[TermHandle],
        payload: Option<(
            &crate::read::families::FamilyCase,
            &[(StructuralFieldId, TermHandle)],
        )>,
    ) -> Checked<Vec<(StructuralCaseSubject, TermHandle)>> {
        let mut inputs = Vec::new();
        for (position, (index, &term)) in family.indices.iter().zip(index_terms).enumerate() {
            if let FamilyDomain::Data(_) = index.domain {
                let place = crate::read::families::index_place(position)
                    .ok_or_else(|| foreign_signature(id, "index place identity"))?;
                inputs.push((StructuralCaseSubject::new(place, Vec::new()), term));
            }
        }
        if let Some((case, terms)) = payload {
            let root = crate::body::self_place()
                .ok_or_else(|| foreign_signature(id, "self place identity"))?;
            for (value, &(field, term)) in case.payload.iter().zip(terms) {
                if let FamilyDomain::Data(_) = value.domain {
                    inputs.push((
                        StructuralCaseSubject::new(
                            root,
                            vec![
                                CanonicalStructuralPathSegment::Case(case.case),
                                CanonicalStructuralPathSegment::Field(field),
                            ],
                        ),
                        term,
                    ));
                }
            }
        }
        Ok(inputs)
    }

    /// A theorem over indexed data: for every index and every value of the
    /// data at it, each `ensures` clause. Its proof is an induction over
    /// the value, whose cases stage 06 proves from what the data requires
    /// of each case and the theorem at the children the body cites.
    pub(super) fn family_laws(
        &mut self,
        id: MachineId,
        theorem: &FamilyTheorem,
    ) -> Checked<Vec<u32>> {
        let declared = self
            .families
            .iter()
            .find(|declared| declared.record == theorem.record)
            .ok_or_else(|| reject_signature(id, "theorem over indexed data that is not declared"))?
            .clone();
        let source = self
            .records()
            .iter()
            .find(|family| family.record == theorem.record)
            .ok_or_else(|| {
                reject_signature(id, "theorem over indexed data that is not declared")
            })?;
        let (symbol, names) = self.theorem_source(id)?;
        let index_domains = source
            .indices
            .iter()
            .map(|index| self.family_domain(id, index))
            .collect::<Checked<Vec<_>>>()?;
        let indices = source.indices.len() as u32;
        let open: Vec<_> = (0..indices)
            .map(|index| self.variable(indices - 1 - index))
            .collect();
        let family = self.signature.families[declared.family as usize].clone();
        let instance = family.at(&mut self.signature.arena, &[]).map_err(|_| {
            reject_signature(id, "indexed data the kernel's family builder refuses")
        })?;
        // What each step requires, per case, under the indices and the
        // case's payload; and, for the theorem's rank, that it is smaller
        // at each child the step cites.
        // Only an unsigned integer is natural, and only one may rank the
        // theorem; a family of data alone needs no integers.
        let unsigned = |value: &crate::read::families::FamilyValue| {
            value
                .integer()
                .is_some_and(|integer| integer.sign() == semantic_vocabulary::IntegerSign::Unsigned)
        };
        let mut owed = Vec::with_capacity(theorem.cases.len());
        let mut domains = Vec::with_capacity(theorem.cases.len());
        let mut ranked = Vec::with_capacity(theorem.cases.len());
        let mut natural_ops: Option<(TermHandle, TermHandle)> = None;
        let mut descent_ops: Option<(TermHandle, TermHandle, TermHandle)> = None;
        for ((case, read), terms) in source.cases.iter().zip(&theorem.cases).zip(&declared.cases) {
            let total = indices + terms.payload;
            let index_terms: Vec<_> = (0..indices)
                .map(|index| self.variable(total - 1 - index))
                .collect();
            let payload_terms: Vec<_> = case
                .payload
                .iter()
                .enumerate()
                .map(|(position, value)| {
                    let field = value
                        .field
                        .ok_or_else(|| foreign_signature(id, "payload value lost its field"))?;
                    Ok((field, self.variable(terms.payload - 1 - position as u32)))
                })
                .collect::<Checked<Vec<_>>>()?;
            let inputs =
                self.family_inputs(id, source, &index_terms, Some((case, &payload_terms)))?;
            let scope = Integers {
                indices: &index_terms,
                payload: Some((case.case, &payload_terms)),
                inputs: &inputs,
            };
            let mut required = Vec::new();
            for proposition in &read.requires {
                self.integer_proposition(id, proposition, &scope, &mut required)?;
            }
            owed.push(required);
            let payload_domains = case
                .payload
                .iter()
                .map(|value| self.family_domain(id, value))
                .collect::<Checked<Vec<_>>>()?;
            domains.push(payload_domains);
            let mut natural = Vec::new();
            let held = source.indices.iter().zip(&index_terms).chain(
                case.payload
                    .iter()
                    .zip(payload_terms.iter().map(|(_, term)| term)),
            );
            for (value, &term) in held {
                if unsigned(value) {
                    let (at_most, zero) = match natural_ops {
                        Some(ops) => ops,
                        None => {
                            let at_most = self.integer_vocabulary(id)?.less_or_equal;
                            let at_most = self.constant(at_most);
                            let zero = self.integer_literal(id, bignum::BigInt::from_u128(0))?;
                            natural_ops = Some((at_most, zero));
                            (at_most, zero)
                        }
                    };
                    natural.push(self.signature.arena.apply_arguments(at_most, &[zero, term]));
                }
            }
            let mut descent = Vec::new();
            // Ranked on the evidence, each cited child is a part of it and
            // owes nothing more.
            if let Some(crate::read::families::FamilyRank::Index(rank)) = theorem.rank {
                for (child, _) in read.cited.iter().enumerate().filter(|(_, cited)| **cited) {
                    let smaller = *terms
                        .children
                        .get(child)
                        .and_then(|at| at.get(rank as usize))
                        .ok_or_else(|| {
                            foreign_signature(id, "cited child without the ranked index")
                        })?;
                    let (at_most, add, one) = match descent_ops {
                        Some(ops) => ops,
                        None => {
                            let vocabulary = self.integer_vocabulary(id)?;
                            let at_most = self.constant(vocabulary.less_or_equal);
                            let add = self.constant(vocabulary.add);
                            let one = self.integer_literal(id, bignum::BigInt::from_u128(1))?;
                            descent_ops = Some((at_most, add, one));
                            (at_most, add, one)
                        }
                    };
                    let arena = &mut self.signature.arena;
                    let next = arena.apply_arguments(add, &[smaller, one]);
                    descent
                        .push(arena.apply_arguments(at_most, &[next, index_terms[rank as usize]]));
                }
            }
            ranked.push((natural, descent));
        }
        let mut laws = Vec::with_capacity(theorem.ensures.len());
        let inputs = self.family_inputs(id, source, &open, None)?;
        let formal_names: Vec<Box<str>> = source
            .indices
            .iter()
            .map(|index| Box::from(index.name.as_ref()))
            .collect();
        let source_name = self.family_name(source.declaration);
        let case_names: Vec<Box<str>> = source
            .cases
            .iter()
            .map(|case| format!("{source_name}::{}", case.name).into_boxed_str())
            .collect();
        let mut components = Vec::new();
        for (clause, proposition) in theorem.ensures.iter().enumerate() {
            components.clear();
            self.integer_proposition(
                id,
                proposition,
                &Integers {
                    indices: &open,
                    payload: None,
                    inputs: &inputs,
                },
                &mut components,
            )?;
            let goal = self.conjunction(&components).ok_or_else(|| {
                reject_signature(id, "theorem over indexed data that guarantees nothing")
            })?;
            // The goal as a function of the index: each index is a
            // projection of the tuple.
            let tuple = self.variable(0);
            let count = indices as usize;
            let projections: Vec<_> = (0..count)
                .map(|index| self.signature.arena.tuple_component(tuple, index, count))
                .collect();
            let body = instantiate(&mut self.signature.arena, goal, &projections);
            let invariant = self.signature.arena.insert(Term::Lambda {
                domain: instance.index_type,
                body,
            });
            let invariant = instance.declare_invariant(
                &mut self.signature.arena,
                &mut self.signature.declarations,
                invariant,
                Level::Constant(0),
            );
            self.sync(&names.machine);
            // For every index and every value of the data at it.
            let arena = &mut self.signature.arena;
            let at = arena.insert(Term::Variable(0));
            let value = instance.family_type(arena, at);
            let at = arena.insert(Term::Variable(1));
            let holds = arena.insert(Term::Apply {
                function: invariant,
                argument: at,
            });
            let statement = arena.insert(Term::Pi {
                domain: value,
                codomain: holds,
            });
            let statement = arena.insert(Term::Pi {
                domain: instance.index_type,
                codomain: statement,
            });
            let law = index(id, self.signature.laws.len())?;
            index(id, self.signature.declarations.len() + 1)?;
            let entry = self.push(
                Declaration::assumption(0, statement),
                SignatureEntryKind::Statement { law },
                names.machine.clone(),
            );
            let (text, text_source) = names
                .ensures
                .get(clause)
                .or(theorem.ensures_text.get(clause))
                .map(|text| (names.authored(text), text.source))
                .unwrap_or_default();
            self.signature.laws.push(Law {
                machine: symbol,
                clause: clause as u32,
                statement: entry,
                formals: index_domains.clone(),
                premises: Vec::new(),
                goal,
                declared: None,
                proof: LawProof::Family {
                    family: declared.family,
                    invariant,
                    cases: declared
                        .cases
                        .iter()
                        .zip(&theorem.cases)
                        .zip(owed.iter().zip(&case_names))
                        .zip(ranked.iter().zip(&domains))
                        .map(
                            |(
                                ((terms, read), (owed, case_name)),
                                ((natural, descent), domains),
                            )| {
                                FamilyLawCase {
                                    natural: natural.clone(),
                                    descent: descent.clone(),
                                    name: case_name.clone(),
                                    payload: terms.payload,
                                    payload_domains: domains.clone(),
                                    constraints: terms.constraints.clone(),
                                    children: terms.children.clone(),
                                    cited: read.cited.clone(),
                                    owed: owed.clone(),
                                    source: read.source,
                                }
                            },
                        )
                        .collect(),
                },
                formal_names: formal_names.clone(),
                machine_name: names.machine.clone(),
                text: text.into_boxed_str(),
                source: text_source.or(names.declared),
            });
            laws.push(law);
        }
        Ok(laws)
    }
}
