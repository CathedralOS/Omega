// Support for `reuse`: carries generic proof evidence and selected conformance
// refinement proofs onto a specialization without running proof search.

use super::*;

/// Proofs reused by a specialization from its generic body and selected conformance proofs.
pub(crate) struct Carry<'a> {
    pub(super) specialization: MachineId, // Specialized machine being certified.
    pub(super) instantiation: Instantiation, // Inferred type/value/width bindings from generic -> specialization.
    requirements: crate::effects::ceilings::MachineIdLookup<'a>, // Generic machine-parameter requirement IDs.
    applications: crate::effects::ceilings::MachineIdLookup<'a>, // Applied generic machines (keep own contracts; no selection).
    // Generic body's tables and proved verdicts.
    pub(super) template: &'a MachineTables,
    pub(super) found: &'a IdTable<ObligationId, Checked<Discharged>>,
    // Specialization's tables, lowered body, and chosen implementations.
    pub(super) tables: &'a MachineTables,
    pub(super) lowered: &'a TerminalMachine,
    pub(super) selections: &'a [Selection<'a>],
}

/// The single call inside a conformance proof, read from its tables.
pub(super) struct Witness<'a> {
    pub(super) tables: &'a MachineTables,
    pub(super) verdicts: &'a IdTable<ObligationId, Checked<Discharged>>,
    pub(super) invocation: InvocationId, // The sole call to the chosen implementation inside machine 1.
    /// Number of scalar parameters forwarded in order.
    pub(super) formals: usize,
    /// Scalar value returned by the call, if any.
    pub(super) result: Option<ValueId>,
}

impl<'a> Carry<'a> {
    /// Builds proof reuse for `generic`'s `template` into `specialization`. Refuses
    /// as `ForeignIdentity` if `specialization` has a different body (`corresponds`)
    /// or mismatched contract instantiation (`Instantiation::of`), or `Unsupported`
    /// when proof reuse hits an explicit correspondence or pairing boundary.
    pub(super) fn new(
        generic: &'a Elaboration,
        found: &'a Discharge,
        template: MachineId,
        specialization: MachineId,
        selections: &'a [Selection<'a>],
        tables: &'a MachineTables,
        lowered: &'a TerminalMachine,
        module: &'a terminal_psi::TerminalModule,
    ) -> Checked<Self> {
        crate::generic_storage::declared(generic)?;
        let rigid = generic.value_parameters.get(template).copied().unwrap_or(0);
        let generic_tables = terminal_check_tables::row(
            &generic.tables.machines,
            template,
            specialization,
            Construct::Machine,
        )?;
        let instantiation = Instantiation::of(
            crate::terminal_machine(&generic.module.machines, template, specialization)?,
            generic_tables,
            rigid,
            lowered,
            tables,
            specialization,
            generic,
            module,
        )?;
        let carry = Carry {
            specialization,
            instantiation,
            requirements: crate::effects::ceilings::MachineIdLookup::new(&generic.requirements),
            applications: crate::effects::ceilings::MachineIdLookup::new(&generic.applications),
            template: generic_tables,
            found: &terminal_check_tables::row(
                &found.machines,
                template,
                specialization,
                Construct::Machine,
            )?
            .verdicts,
            tables,
            lowered,
            selections,
        };
        carry.corresponds()?;
        Ok(carry)
    }

    /// Checks one proof requirement of the specialization by moving a generic
    /// proof evidence to `point` and verifying it in the kernel without search.
    pub(crate) fn certify(
        &self,
        context: &PropositionContext,
        graph: &crate::graph::Graph,
        obligation: ObligationId,
        kind: &ObligationKind,
        point: terminal_check_tables::ProgramPoint,
        goal: Proposition,
    ) -> Checked<Evidence> {
        let hypotheses =
            crate::hypotheses(graph, self.tables, self.specialization, obligation, point)?;
        let proof = self.proof(obligation, kind, &goal, &hypotheses)?;
        let identity = EvidenceIdentity::new(obligation.get()).ok_or_else(|| {
            self.refuse(
                RefusalReason::ForeignIdentity,
                Construct::Obligation(obligation),
                "obligation identity is not an evidence identity",
            )
        })?;
        crate::verify(
            context,
            self.specialization,
            obligation,
            goal,
            hypotheses,
            ProofEvidenceEnvelope {
                identity,
                proof_system_marker: ProofSystemMarker::CURRENT,
                proof,
            },
        )
    }
}

impl Carry<'_> {
    pub(super) fn refuse(
        &self,
        reason: RefusalReason,
        concerns: Construct,
        detail: &str,
    ) -> Refusal {
        refusal(reason, self.specialization, concerns, detail)
    }

    /// Checks whether the specialization's value row `mine` matches `theirs`,
    /// mapping rigid type parameters through `Instantiation::types`.
    pub(super) fn same_value(
        &self,
        theirs: &terminal_check_tables::values::ValueRow,
        mine: &terminal_check_tables::values::ValueRow,
    ) -> bool {
        match theirs.rigid {
            None => {
                mine.rigid.is_none()
                    && mine.origin == theirs.origin
                    && self.instantiation.scalar_type(theirs.scalar_type) == Some(mine.scalar_type)
            }
            Some(rigid) => {
                mine.rigid.is_none()
                    && mine.origin == theirs.origin
                    && self.instantiation.types.iter().any(|(bound, argument)| {
                        *bound == rigid
                            && matches!(argument, TypeArgument::Scalar {
                            scalar_type, ..
                        } if *scalar_type == mine.scalar_type)
                    })
            }
        }
    }

    /// Verifies `specialization` has the generic body's values and calls, minus
    /// bound value parameters. Extra storage observations from a concrete type are
    /// allowed because they cannot become executable operands. Anything else (such
    /// as a constant replacing a value parameter operand) is refused.
    pub(super) fn corresponds(&self) -> Checked<()> {
        let same_values =
            self.template
                .values
                .len()
                .checked_sub(self.instantiation.bound.len())
                .is_some_and(|matched| {
                    self.tables.values.len() >= matched
                        && self.tables.values.iter().skip(matched).all(|(_, row)| {
                            row.rigid.is_none() && row.origin.is_storage_observation()
                        })
                })
                && self.template.values.iter().all(|(value, theirs)| {
                    match self.instantiation.moved(value) {
                        Some(Moved::Value(mine)) => self
                            .tables
                            .values
                            .get(mine)
                            .is_some_and(|mine| self.same_value(&theirs, &mine)),
                        // Value parameters appear as formals in the generic body even if unused.
                        Some(Moved::Literal(_)) | None => matches!(
                            theirs.origin,
                            terminal_check_tables::values::ValueOrigin::MachineParameter { .. }
                        ),
                    }
                });
        let same_actuals =
            |mine: &[terminal_check_tables::edges::Actual],
             theirs: &[terminal_check_tables::edges::Actual]| {
                use terminal_check_tables::edges::Actual;
                mine.len() == theirs.len()
                    && mine.iter().zip(theirs).all(|pair| match pair {
                        (Actual::Value(mine), Actual::Value(theirs)) => {
                            matches!(
                                self.instantiation.moved(*theirs),
                                Some(Moved::Value(moved)) if moved == *mine
                            )
                        }
                        (mine, theirs) => mine == theirs,
                    })
            };
        let same_calls = self.tables.invocations.len() == self.template.invocations.len()
            && self
                .tables
                .invocations
                .iter()
                .zip(self.template.invocations.iter())
                .all(|((_, mine), (_, theirs))| {
                    mine.site == theirs.site && same_actuals(&mine.actuals, &theirs.actuals)
                });
        if same_values && same_calls {
            Ok(())
        } else {
            Err(self.refuse(
                RefusalReason::ForeignIdentity,
                Construct::Machine,
                "the specialization's values and calls are not the generic body's",
            ))
        }
    }

    /// Returns the selected implementation for `invocation`, or `None` for ordinary calls.
    pub(super) fn selection(&self, invocation: InvocationId) -> Checked<Option<&Selection<'_>>> {
        let concerns = Construct::Invocation(invocation);
        let row = terminal_check_tables::row(
            &self.template.invocations,
            invocation,
            self.specialization,
            concerns,
        )?;
        let Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) =
            row.callee
        else {
            return Ok(None);
        };
        // Applied generic machines keep their own contracts, so no implementation is
        // selected; proofs cite their facts directly from the specialization.
        if !self.requirements.contains(callee) || self.applications.contains(callee) {
            return Ok(None);
        }
        self.selections
            .iter()
            .find(|selection| selection.requirement == callee)
            .map(Some)
            .ok_or_else(|| {
                self.refuse(
                    RefusalReason::ForeignIdentity,
                    concerns,
                    "no implementation is selected for this machine parameter",
                )
            })
    }

    pub(super) fn witness<'s>(
        &self,
        selection: &'s Selection<'_>,
        concerns: Construct,
    ) -> Checked<Witness<'s>> {
        let foreign = |detail| self.refuse(RefusalReason::ForeignIdentity, concerns, detail);
        let entry = MachineId::new(1).ok_or_else(|| foreign("machine identity"))?;
        let tables = selection
            .witness
            .tables
            .machines
            .get(entry)
            .ok_or_else(|| foreign("internal compiler error: conformance proof has no machine"))?;
        let verdicts = &selection
            .refinement
            .machines
            .get(entry)
            .ok_or_else(|| foreign("internal compiler error: conformance proof was not checked"))?
            .verdicts;
        let lowered = crate::terminal_machine(&selection.witness.module.machines, entry, entry)?;
        let mut invocations = tables.invocations.iter();
        let (Some((invocation, row)), None) = (invocations.next(), invocations.next()) else {
            return Err(foreign(
                "internal compiler error: conformance proof is not a single call to the implementation",
            ));
        };
        let actuals = crate::scalar_actuals(&row.actuals);
        let forwards = actuals
            .iter()
            .enumerate()
            .all(|(position, actual)| actual.get() == position as u64 + 1)
            && actuals.len() == lowered.parameters.len();
        if !forwards {
            return Err(foreign(
                "internal compiler error: conformance proof does not forward parameters in order",
            ));
        }
        let result = match row.site {
            semantic_vocabulary::InvocationSite::Operation(operation) => {
                crate::operation_result(lowered, operation)
            }
            semantic_vocabulary::InvocationSite::ExternalCompletion(_)
            | semantic_vocabulary::InvocationSite::InvokeNoNormal(_)
            | semantic_vocabulary::InvocationSite::Cleanup { .. } => None,
        };
        Ok(Witness {
            tables,
            verdicts,
            invocation,
            formals: actuals.len(),
            result,
        })
    }

    /// Returns the proof evidence for the unique proof check in `tables` matching `select`.
    pub(super) fn proof_evidence<'t>(
        &self,
        tables: &MachineTables,
        verdicts: &'t IdTable<ObligationId, Checked<Discharged>>,
        select: impl Fn(&ObligationKind) -> bool,
        concerns: Construct,
    ) -> Checked<&'t Evidence> {
        let mut picked = tables
            .obligations
            .iter()
            .filter(|(_, row)| select(&row.kind))
            .map(|(obligation, _)| obligation);
        let (Some(obligation), None) = (picked.next(), picked.next()) else {
            return Err(self.refuse(
                RefusalReason::ForeignIdentity,
                concerns,
                "internal compiler error: expected a single proof check to reuse",
            ));
        };
        match verdicts.get(obligation) {
            Some(Ok(Discharged::ProofEvidence(evidence))) => Ok(evidence.as_ref()),
            // Nothing was proved for the generic body, so leave this unproved without searching.
            _ => Err(self.refuse(
                RefusalReason::Unproved(UnprovedCause::NoDerivation),
                concerns,
                "no proof of this was found to carry",
            )),
        }
    }

    /// Builds the reused proof for one specialization proof check.
    pub(super) fn proof(
        &self,
        obligation: ObligationId,
        kind: &ObligationKind,
        goal: &Proposition,
        target: &Hypotheses,
    ) -> Checked<ProofNode> {
        let concerns = Construct::Obligation(obligation);
        let expected = match *kind {
            ObligationKind::CallRequirement { invocation, .. } => {
                return self.call_requirement(invocation, goal, target, concerns);
            }
            ObligationKind::NormalGuarantee { .. }
            | ObligationKind::OperationSafety { .. }
            | ObligationKind::AssemblyInstructionContract { .. }
            | ObligationKind::CollectionRequirement { .. }
            | ObligationKind::DataDomain { .. }
            | ObligationKind::RecordIndexCompatibility { .. } => *kind,
            ObligationKind::Claim { .. }
            | ObligationKind::Loan { .. }
            | ObligationKind::RestorationWindow { .. }
            | ObligationKind::DomainDebt { .. }
            | ObligationKind::EstablishmentDebt { .. }
            | ObligationKind::ExecutableMembership { .. }
            | ObligationKind::IrrefutableCase { .. }
            | ObligationKind::IntegerWidthPositive { .. }
            | ObligationKind::TheoremRequirement { .. }
            | ObligationKind::ArrivalInvariant { .. }
            | ObligationKind::PublishedGuarantee { .. }
            | ObligationKind::CrashCoverage { .. }
            | ObligationKind::WellFoundedness { .. }
            | ObligationKind::RankComparison { .. } => {
                return Err(self.refuse(
                    RefusalReason::ForeignIdentity,
                    concerns,
                    "internal compiler error: unexpected proof requirement kind for this route",
                ));
            }
        };
        let same = |other: &ObligationKind| {
            // Match normal guarantees by exit and clause because each machine has its own ID.
            if let ObligationKind::NormalGuarantee { exit, clause, .. } = expected {
                matches!(
                    other,
                    ObligationKind::NormalGuarantee {
                        exit: e,
                        clause: c,
                        ..
                    } if *e == exit && *c == clause
                )
            } else {
                *other == expected
            }
        };
        let evidence = self.proof_evidence(self.template, self.found, same, concerns)?;
        self.carried(evidence, target, concerns)
    }

    /// Moves a generic proof evidence record into the specialization under `target`. Values keep
    /// their IDs and hypotheses map to matching specialization rows; missing public
    /// call facts must come from the selected implementation's refinement proof.
    pub(super) fn carried(
        &self,
        evidence: &Evidence,
        target: &Hypotheses,
        concerns: Construct,
    ) -> Checked<ProofNode> {
        let cited = |rows: &[KnowledgeId], index: usize| {
            rows.get(index).copied().ok_or_else(|| {
                self.refuse(
                    RefusalReason::ForeignIdentity,
                    concerns,
                    "the proof cites a hypothesis its evidence does not list",
                )
            })
        };
        Transport {
            scalar_type: &|scalar| self.instantiation.scalar_type(scalar),
            value: &|value, scalar_type| {
                self.instantiation.moved_as(self.tables, value, scalar_type)
            },
            assumption: &|index, concluded| {
                // Past the evidence's own hypotheses, an index names a
                // premise the proof itself introduced (an implication or a
                // case it opened), numbered after them in both places.
                if let Some(local) = index.checked_sub(evidence.assumptions.len()) {
                    return Ok(Cited::Index(target.assumptions.len() + local));
                }
                let row = cited(&evidence.assumptions, index)?;
                let justification = self
                    .template
                    .knowledge
                    .get(row)
                    .map(|row| row.justification);
                if let Some(Justification::CalleeGuarantee { invocation, .. }) = justification {
                    if let Some(index) = self.call_assumption(invocation, concluded, target) {
                        return Ok(Cited::Index(index));
                    }
                    if let Some(selection) = self.selection(invocation)? {
                        return self
                            .requirement_guarantee(
                                selection, invocation, concluded, target, concerns,
                            )
                            .map(Cited::Proof);
                    }
                    return Err(self.refuse(
                        RefusalReason::Unproved(UnprovedCause::NoDerivation),
                        concerns,
                        "the call does not retain the guarantee this proof cites",
                    ));
                }
                // Match entry `requires` clauses by moved proposition, not position, because
                // substituting a literal for a value parameter can change canonical order.
                if let Some(Justification::EntryRequirement { .. }) = justification {
                    return self.entry_requirement(concluded, target, concerns);
                }
                self.position(row, &target.assumption_rows, concerns)
                    .map(Cited::Index)
            },
            axiom: &|index| {
                self.position(
                    cited(&evidence.axioms, index)?,
                    &target.axiom_rows,
                    concerns,
                )
            },
        }
        .proof_evidence(&evidence.proof_evidence.proof)
        .map_err(|refused| {
            refused.unwrap_or_else(|| {
                self.refuse(
                    RefusalReason::Unproved(UnprovedCause::NoDerivation),
                    concerns,
                    "the generic body's proof names a value or rule that cannot be carried",
                )
            })
        })
    }

    /// Finds the specialization's entry `requires` assumption matching `concluded`.
    pub(super) fn entry_requirement(
        &self,
        concluded: &Proposition,
        target: &Hypotheses,
        concerns: Construct,
    ) -> Checked<Cited> {
        target
            .assumption_rows
            .iter()
            .zip(&target.assumptions)
            .position(|(row, assumed)| {
                assumed == concluded
                    && matches!(
                        self.tables.knowledge.get(*row).map(|row| row.justification),
                        Some(Justification::EntryRequirement { .. })
                    )
            })
            .map(Cited::Index)
            .ok_or_else(|| {
                self.refuse(
                    RefusalReason::Unproved(UnprovedCause::NoDerivation),
                    concerns,
                    "an entry requirement the generic proof cites is not assumed here",
                )
            })
    }

    /// Finds the index in `rows` matching generic knowledge row `row` by justification
    /// and ordinal within that justification.
    pub(super) fn position(
        &self,
        row: KnowledgeId,
        rows: &[KnowledgeId],
        concerns: Construct,
    ) -> Checked<usize> {
        let unavailable = || {
            self.refuse(
                RefusalReason::Unproved(UnprovedCause::NoDerivation),
                concerns,
                "a hypothesis the generic proof cites is not available here",
            )
        };
        let justification = self
            .template
            .knowledge
            .get(row)
            .ok_or_else(unavailable)?
            .justification;
        // @Speed: scans both knowledge tables linearly per citation; index by
        // justification if specialized machines with large knowledge tables show up.
        let nth = self
            .template
            .knowledge
            .iter()
            .filter(|(_, other)| other.justification == justification)
            .position(|(other, _)| other == row)
            .ok_or_else(unavailable)?;
        let mine = self
            .tables
            .knowledge
            .iter()
            .filter(|(_, other)| other.justification == justification)
            .map(|(other, _)| other)
            .nth(nth)
            .ok_or_else(unavailable)?;
        rows.iter()
            .position(|candidate| *candidate == mine)
            .ok_or_else(unavailable)
    }

    /// Returns `invocation`'s scalar arguments and result value in the specialization.
    pub(super) fn call(
        &self,
        invocation: InvocationId,
    ) -> Checked<(Vec<ValueId>, Option<ValueId>)> {
        let row = terminal_check_tables::row(
            &self.tables.invocations,
            invocation,
            self.specialization,
            Construct::Invocation(invocation),
        )?;
        let result = match row.site {
            semantic_vocabulary::InvocationSite::Operation(operation) => {
                crate::operation_result(self.lowered, operation)
            }
            semantic_vocabulary::InvocationSite::ExternalCompletion(_)
            | semantic_vocabulary::InvocationSite::InvokeNoNormal(_)
            | semantic_vocabulary::InvocationSite::Cleanup { .. } => None,
        };
        Ok((crate::scalar_actuals(&row.actuals), result))
    }

    /// Proves a call requirement from the generic proof, or from the selected
    /// refinement proof if public and implementing clause positions differ.
    pub(super) fn call_requirement(
        &self,
        invocation: InvocationId,
        goal: &Proposition,
        target: &Hypotheses,
        concerns: Construct,
    ) -> Checked<ProofNode> {
        let selection = self.selection(invocation)?;
        let called = terminal_check_tables::row(
            &self.template.invocations,
            invocation,
            self.specialization,
            concerns,
        )?;
        let public = self.matching_proof(
            self.found,
            called.requirements.iter().copied(),
            (goal, target),
            concerns,
            |evidence| self.carried(evidence, target, concerns),
        );
        match (public, selection) {
            (Ok(proof), _) => Ok(proof),
            (Err(_), Some(selection)) => {
                let witness = self.witness(selection, concerns)?;
                let called = terminal_check_tables::row(
                    &witness.tables.invocations,
                    witness.invocation,
                    self.specialization,
                    concerns,
                )?;
                self.matching_proof(
                    witness.verdicts,
                    called.requirements.iter().copied(),
                    (goal, target),
                    concerns,
                    |evidence| {
                        self.moved_from_witness(&witness, evidence, invocation, target, concerns)
                    },
                )
            }
            (Err(refusal), None) => Err(refusal),
        }
    }

    // Match cited call facts by exact moved proposition on this call, not clause index.
    pub(super) fn call_assumption(
        &self,
        invocation: InvocationId,
        concluded: &Proposition,
        target: &Hypotheses,
    ) -> Option<usize> {
        target
            .assumption_rows
            .iter()
            .zip(&target.assumptions)
            .position(|(row, proposition)| {
                same_relation(proposition, concluded)
                    && matches!(
                        self.tables.knowledge.get(*row).map(|row| row.justification),
                        Some(Justification::CalleeGuarantee { invocation: actual, .. })
                            if actual == invocation
                    )
            })
    }

    // Finds an existing proof evidence matching `goal` without starting a prover.
    pub(super) fn matching_proof(
        &self,
        verdicts: &IdTable<ObligationId, Checked<Discharged>>,
        obligations: impl Iterator<Item = ObligationId>,
        (goal, target): (&Proposition, &Hypotheses),
        concerns: Construct,
        moved: impl Fn(&Evidence) -> Checked<ProofNode>,
    ) -> Checked<ProofNode> {
        let mut matched = None;
        let mut refused = None;
        for obligation in obligations {
            let Some(Ok(Discharged::ProofEvidence(evidence))) = verdicts.get(obligation) else {
                continue;
            };
            // A goal stated over mathematical integers is met by a proof of
            // the fixed-width relation it lifts from exactly; the kernel
            // checks the restatement.
            let moved = moved(evidence).map(|proof| {
                if proof.conclusion != *goal
                    && proof_admission::lift_fixed_integer_relation(&proof.conclusion).as_ref()
                        == Some(goal)
                {
                    proof_admission::restate_integer_relation(
                        goal.clone(),
                        proof,
                        target.assumptions.len(),
                    )
                } else {
                    proof
                }
            });
            match moved {
                Ok(proof) if proof.conclusion == *goal => {
                    if matched.replace(proof).is_some() {
                        return Err(self.refuse(
                            RefusalReason::ForeignIdentity,
                            concerns,
                            "more than one proof evidence matches the call judgment",
                        ));
                    }
                }
                Ok(_) => {}
                Err(refusal) => refused = Some(refusal),
            }
        }
        matched.ok_or_else(|| {
            refused.unwrap_or_else(|| {
                self.refuse(
                    RefusalReason::Unproved(UnprovedCause::NoDerivation),
                    concerns,
                    "no carried proof evidence matches the call's exact judgment",
                )
            })
        })
    }

    pub(super) fn requirement_guarantee(
        &self,
        selection: &Selection<'_>,
        invocation: InvocationId,
        goal: &Proposition,
        target: &Hypotheses,
        concerns: Construct,
    ) -> Checked<ProofNode> {
        let witness = self.witness(selection, concerns)?;
        self.matching_proof(
            witness.verdicts,
            witness
                .tables
                .obligations
                .iter()
                .filter_map(|(obligation, row)| {
                    matches!(row.kind, ObligationKind::NormalGuarantee { .. }).then_some(obligation)
                }),
            (goal, target),
            concerns,
            |evidence| self.moved_from_witness(&witness, evidence, invocation, target, concerns),
        )
    }

    pub(super) fn moved_from_witness(
        &self,
        witness: &Witness<'_>,
        evidence: &Evidence,
        invocation: InvocationId,
        target: &Hypotheses,
        concerns: Construct,
    ) -> Checked<ProofNode> {
        let (actuals, result) = self.call(invocation)?;
        let foreign = |detail| self.refuse(RefusalReason::ForeignIdentity, concerns, detail);
        Transport {
            scalar_type: &Some,
            value: &|value, scalar_type| {
                let position = usize::try_from(value.get() - 1).ok()?;
                let mine = if position < witness.formals {
                    *actuals.get(position)?
                } else if Some(value) == witness.result {
                    result?
                } else {
                    return None;
                };
                (self.tables.values.get(mine)?.scalar_type == scalar_type)
                    .then_some(Moved::Value(mine))
            },
            assumption: &|index, concluded| {
                if let Some(local) = index.checked_sub(evidence.assumptions.len()) {
                    return Ok(Cited::Index(target.assumptions.len() + local));
                }
                let row = evidence.assumptions.get(index).copied().ok_or_else(|| {
                    foreign("the refinement proof cites a hypothesis its evidence does not list")
                })?;
                match witness
                    .tables
                    .knowledge
                    .get(row)
                    .map(|row| row.justification)
                {
                    // The requirement's `requires`, already proved for these arguments.
                    Some(Justification::EntryRequirement { .. }) => {
                        let called = terminal_check_tables::row(
                            &self.template.invocations,
                            invocation,
                            self.specialization,
                            concerns,
                        )?;
                        self.matching_proof(
                            self.found,
                            called.requirements.iter().copied(),
                            (concluded, target),
                            concerns,
                            |evidence| self.carried(evidence, target, concerns),
                        )
                        .map(Cited::Proof)
                    }
                    // Require the exact implementation guarantee at the caller; a same-numbered
                    // public clause cannot stand in for a stronger premise.
                    Some(Justification::CalleeGuarantee {
                        invocation: called, ..
                    }) if called == witness.invocation => self
                        .call_assumption(invocation, concluded, target)
                        .map(Cited::Index)
                        .ok_or_else(|| {
                            self.refuse(
                                RefusalReason::Unproved(UnprovedCause::NoDerivation),
                                concerns,
                                "the implementation's exact guarantee is not available here",
                            )
                        }),
                    _ => Err(foreign(
                        "the refinement proof cites something other than the two contracts",
                    )),
                }
            },
            // Refinement proofs contain only one call with no result equation.
            axiom: &|_| Err(foreign("the refinement proof cites an operation")),
        }
        .proof_evidence(&evidence.proof_evidence.proof)
        .map_err(|refused| {
            refused.unwrap_or_else(|| {
                foreign("the refinement proof names a value that is not a formal or the result")
            })
        })
    }
}

/// Maps callee parameters to caller arguments (`k`-th formal -> `k`-th actual)
/// and the post-formal result slot to `result` in guarantees (calls_and_outcomes.md).
/// Refuses any `requires` clause that references a result.
#[cfg(any(test, feature = "test-support"))]
pub(super) struct ScalarActuals<'a> {
    pub(super) actuals: &'a [ValueId],
    pub(super) result: Option<ValueId>,
    pub(super) tables: &'a MachineTables,
}

#[cfg(any(test, feature = "test-support"))]
impl crate::Bindings for ScalarActuals<'_> {
    type Error = crate::Unbound;
    fn value(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        match self.result {
            Some(result) if id.get() == self.actuals.len() as u64 + 1 => {
                let row = self
                    .tables
                    .values
                    .get(result)
                    .ok_or(crate::Unbound::Unproved(
                        "call result is past the end of the caller's values",
                    ))?;
                if row.scalar_type != scalar_type {
                    return Err(crate::Unbound::Unproved(
                        "call result type differs from the callee's",
                    ));
                }
                Ok(ScalarTerm::value(result, scalar_type))
            }
            _ => crate::scalar_actual(self.actuals, self.tables, id, scalar_type),
        }
    }

    fn field(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: semantic_vocabulary::PlaceId,
        _: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        Err(crate::Unbound::Unproved(
            "clause term outside the scalar subset",
        ))
    }

    fn case(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: semantic_vocabulary::PlaceId,
        _: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _: semantic_vocabulary::StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        Err(crate::Unbound::Unproved(
            "clause form outside the scalar subset",
        ))
    }
}

/// Two spellings of one relation: equal, or one the exact lift of the other
/// from a fixed-width carrier to mathematical integers. The kernel accepts a
/// citation of either for the other.
fn same_relation(left: &Proposition, right: &Proposition) -> bool {
    left == right
        || proof_admission::lift_fixed_integer_relation(left).as_ref() == Some(right)
        || proof_admission::lift_fixed_integer_relation(right).as_ref() == Some(left)
}
