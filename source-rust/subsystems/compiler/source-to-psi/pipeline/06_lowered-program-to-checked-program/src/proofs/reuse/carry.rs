use super::*;

/// The proofs a specialization takes from its generic body and from each
/// selected implementation's conformance witness.
pub(crate) struct Carry<'a> {
    pub(super) specialization: MachineId,
    pub(super) instantiation: Instantiation,
    pub(super) generic: &'a Elaboration,
    /// The generic body's tables and its verdicts.
    pub(super) template: &'a MachineTables,
    pub(super) found: &'a IdTable<ObligationId, Checked<Discharged>>,
    /// The specialization's tables and lowered form.
    pub(super) tables: &'a MachineTables,
    pub(super) lowered: &'a TerminalMachine,
    pub(super) selections: &'a [Selection<'a>],
}

/// The conformance witness's one call, read from its tables.
pub(super) struct Witness<'a> {
    pub(super) tables: &'a MachineTables,
    pub(super) verdicts: &'a IdTable<ObligationId, Checked<Discharged>>,
    pub(super) invocation: InvocationId,
    /// How many scalar formals the witness forwards, in order.
    pub(super) formals: usize,
    /// The value its call defines, when the member returns a scalar.
    pub(super) result: Option<ValueId>,
}

impl<'a> Carry<'a> {
    /// The carrier of `generic`'s certificates for its machine `template`
    /// into `specialization`, whose tables and lowered form are given.
    /// Refused as `Unsupported` when `specialization` is not that body
    /// (`corresponds`) or its contract is not the body's at any value of the
    /// body's parameters (`Instantiation::of`).
    #[allow(clippy::too_many_arguments)]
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
            generic,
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

    /// Decides one obligation of the specialization from the carried
    /// proof: the goal is the specialization's own, the hypotheses are
    /// those its graph makes available at `point`, and the kernel decides
    /// the moved certificate against them. No search runs.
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
            CertificateEnvelope {
                identity,
                proof_system_marker: ProofSystemMarker::CURRENT,
                proof,
            },
        )
    }

    /// Carry a checked generic index-compatibility kernel judgment into a
    /// specialization without re-running algebraic proof search.
    ///
    /// The generic check form already proved the equality under its abstract
    /// const/value parameters and trait operations. This checks that the
    /// specialization's goal is the exact substitution of that generic goal
    /// under `self.instantiation` and consistent operation selections, then
    /// verifies the retained kernel certificate once.
    pub(crate) fn carry_identity(
        &self,
        obligation: ObligationId,
        kind: &ObligationKind,
        goal: &Proposition,
    ) -> Checked<crate::proofs::equality::Judgment> {
        let concerns = Construct::Obligation(obligation);
        let ObligationKind::RecordIndexCompatibility { index } = *kind else {
            return Err(self.refuse(
                RefusalReason::Unsupported,
                concerns,
                "carried identity is only supported for index compatibility obligations",
            ));
        };
        let mut picked = self
            .template
            .obligations
            .iter()
            .filter(|(_, row)| row.kind == *kind)
            .map(|(ob, _)| ob);
        let (Some(generic_ob), None) = (picked.next(), picked.next()) else {
            return Err(self.refuse(
                RefusalReason::Unsupported,
                concerns,
                "no single generic index compatibility obligation to carry",
            ));
        };
        let Some(Ok(Discharged::Identity(judgment))) = self.found.get(generic_ob) else {
            return Err(self.refuse(
                RefusalReason::Unproved(UnprovedCause::NoDerivation),
                concerns,
                "generic index compatibility obligation has no identity judgment to carry",
            ));
        };
        if !judgment.citations.is_empty() {
            return Err(self.refuse(
                RefusalReason::Unsupported,
                concerns,
                "generic identity judgment with local citations requires local discharge",
            ));
        }
        let Some(generic_goal) = self.template.record_index_equalities.get(index as usize) else {
            return Err(self.refuse(
                RefusalReason::ForeignIdentity,
                concerns,
                "generic index compatibility obligation lost its proposition",
            ));
        };
        let (
            Proposition::Equal(gen_left, gen_right),
            Proposition::Equal(spec_left, spec_right),
        ) = (generic_goal, goal)
        else {
            return Err(self.refuse(
                RefusalReason::Unsupported,
                concerns,
                "index compatibility goal is not a scalar equality",
            ));
        };
        let mut op_map = Vec::new();
        let mut var_map = Vec::new();
        if !self.matches_instantiated_scalar(gen_left, spec_left, &mut op_map, &mut var_map)
            || !self.matches_instantiated_scalar(gen_right, spec_right, &mut op_map, &mut var_map)
        {
            return Err(self.refuse(
                RefusalReason::Unsupported,
                concerns,
                "specialization index equality is not an instance of the generic proof",
            ));
        }
        let mut checked =
            terminal_codec::decode_mathematical_certificate(&judgment.certificate).map_err(
                |_| {
                    self.refuse(
                        RefusalReason::ForeignIdentity,
                        concerns,
                        "carried generic identity certificate could not be decoded",
                    )
                },
            )?;
        proof_admission::verify_mathematical_certificate(
            &mut checked.arena,
            &checked.certificate,
            &mut proof_admission::Budget::new(
                proof_admission::DEFAULT_CONVERSION_STEPS.saturating_mul(64),
            ),
        )
        .map_err(|_| {
            self.refuse(
                RefusalReason::Unproved(UnprovedCause::KernelRefused),
                concerns,
                "mathematical kernel refused carried generic identity certificate",
            )
        })?;
        Ok(judgment.clone())
    }

    fn matches_instantiated_scalar<'t>(
        &self,
        generic: &ScalarTerm,
        specialized: &'t ScalarTerm,
        op_map: &mut Vec<(
            semantic_vocabulary::ClauseDeclaration,
            semantic_vocabulary::ClauseDeclaration,
        )>,
        var_map: &mut Vec<(ValueId, &'t ScalarTerm)>,
    ) -> bool {
        if self.instantiation.scalar_type(generic.scalar_type()) != Some(specialized.scalar_type())
        {
            return false;
        }
        match (generic, specialized) {
            (ScalarTerm::Value { id, scalar_type }, actual) => {
                if let Some(moved) = self.instantiation.moved_as(self.tables, *id, *scalar_type) {
                    let expected = match (moved, self.instantiation.scalar_type(*scalar_type)) {
                        (Moved::Value(v), Some(st)) => ScalarTerm::value(v, st),
                        (Moved::Literal(val), Some(ScalarType::Integer(int_ty))) => {
                            ScalarTerm::Integer {
                                scalar_type: int_ty,
                                value: val,
                            }
                        }
                        _ => return false,
                    };
                    return actual == &expected;
                }
                // A const parameter substituted by a computed index expression
                // must map consistently to the exact same specialized subterm.
                if !self.template.values.get(*id).is_some_and(|row| {
                    matches!(
                        row.origin,
                        terminal_check_tables::values::ValueOrigin::MachineParameter { .. }
                    )
                }) {
                    return false;
                }
                if let Some((_, bound)) = var_map.iter().find(|(known, _)| known == id) {
                    *bound == actual
                } else {
                    var_map.push((*id, actual));
                    true
                }
            }
            (
                ScalarTerm::DeclarationApplication {
                    declaration: gen_decl,
                    arguments: gen_args,
                    ..
                },
                ScalarTerm::DeclarationApplication {
                    declaration: spec_decl,
                    arguments: spec_args,
                    ..
                },
            ) => {
                if gen_args.len() != spec_args.len() {
                    return false;
                }
                if let Some((_, mapped)) = op_map.iter().find(|(g, _)| g == gen_decl) {
                    if mapped != spec_decl {
                        return false;
                    }
                } else {
                    match (gen_decl, spec_decl) {
                        (
                            semantic_vocabulary::ClauseDeclaration::Source {
                                supplier: Some(_),
                                ..
                            },
                            semantic_vocabulary::ClauseDeclaration::Selected(_),
                        ) => {
                            op_map.push((*gen_decl, *spec_decl));
                        }
                        (g, s) if g == s => {
                            op_map.push((*g, *s));
                        }
                        _ => return false,
                    }
                }
                gen_args
                    .iter()
                    .zip(spec_args)
                    .all(|(g, s)| self.matches_instantiated_scalar(g, s, op_map, var_map))
            }
            (
                ScalarTerm::ExactIntegerAdd {
                    left: gl,
                    right: gr,
                    ..
                },
                ScalarTerm::ExactIntegerAdd {
                    left: sl,
                    right: sr,
                    ..
                },
            )
            | (
                ScalarTerm::ExactIntegerSubtract {
                    left: gl,
                    right: gr,
                    ..
                },
                ScalarTerm::ExactIntegerSubtract {
                    left: sl,
                    right: sr,
                    ..
                },
            )
            | (
                ScalarTerm::ExactIntegerMultiply {
                    left: gl,
                    right: gr,
                    ..
                },
                ScalarTerm::ExactIntegerMultiply {
                    left: sl,
                    right: sr,
                    ..
                },
            ) => {
                self.matches_instantiated_scalar(gl, sl, op_map, var_map)
                    && self.matches_instantiated_scalar(gr, sr, op_map, var_map)
            }
            (g, s) => g == s,
        }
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

    /// Whether the specialization's value row `mine` is the generic body's
    /// row `theirs`. A value of a type parameter there is, here, a value of
    /// the one concrete type the specialization has for that parameter
    /// (`Instantiation::types`); every other row is the same row.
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

    /// The specialization has the generic body's values and calls, except
    /// the value parameters it has bound. A concrete type may let the checker
    /// name additional storage observations after the original values.
    /// Those observations cannot become executable operands. Selecting a machine
    /// parameter changes only which machine a call names, and binding a
    /// value parameter only removes its formal, so anything else means
    /// `specialization` is not that body. A body that reads a value
    /// parameter as an operand differs here: the specialization evaluates a
    /// constant where the generic body reads its formal, so it has a value
    /// the generic body does not, and is refused.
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
                            .is_some_and(|mine| self.same_value(theirs, mine)),
                        // A value parameter is a formal there, whether or not
                        // the contract mentions it.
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
                RefusalReason::Unsupported,
                Construct::Machine,
                "the specialization's values and calls are not the generic body's",
            ))
        }
    }

    /// The selection for the machine parameter `invocation` calls in the
    /// generic body; `None` when that call names an ordinary machine.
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
        // A generic machine applied at this body's type parameters is held
        // to its own contract, which is the contract of the machine the
        // specialization calls: nothing is selected for it, and what a
        // proof cites of it is found in the specialization like any
        // callee's.
        if !self.generic.requirements.contains(&callee)
            || self.generic.applications.contains(&callee)
        {
            return Ok(None);
        }
        self.selections
            .iter()
            .find(|selection| selection.requirement == callee)
            .map(Some)
            .ok_or_else(|| {
                self.refuse(
                    RefusalReason::Unsupported,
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
        let unsupported = |detail| self.refuse(RefusalReason::Unsupported, concerns, detail);
        let entry = MachineId::new(1).ok_or_else(|| unsupported("machine identity"))?;
        let tables = selection
            .witness
            .tables
            .machines
            .get(entry)
            .ok_or_else(|| unsupported("the conformance witness has no machine"))?;
        let verdicts = &selection
            .refinement
            .machines
            .get(entry)
            .ok_or_else(|| unsupported("the conformance witness was not discharged"))?
            .verdicts;
        let lowered = crate::terminal_machine(&selection.witness.module.machines, entry, entry)?;
        let mut invocations = tables.invocations.iter();
        let (Some((invocation, row)), None) = (invocations.next(), invocations.next()) else {
            return Err(unsupported(
                "the conformance witness is not one call of the implementation",
            ));
        };
        let actuals = crate::scalar_actuals(&row.actuals);
        let forwards = actuals
            .iter()
            .enumerate()
            .all(|(position, actual)| actual.get() == position as u64 + 1)
            && actuals.len() == lowered.parameters.len();
        if !forwards {
            return Err(unsupported(
                "the conformance witness does not pass its formals on in order",
            ));
        }
        let result = match row.site {
            semantic_vocabulary::InvocationSite::Operation(operation) => {
                crate::operation_result(lowered, operation)
            }
            _ => None,
        };
        Ok(Witness {
            tables,
            verdicts,
            invocation,
            formals: actuals.len(),
            result,
        })
    }

    /// The certificate found for the first obligation of `tables` that
    /// `select` picks.
    pub(super) fn certificate<'t>(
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
                RefusalReason::Unsupported,
                concerns,
                "no single obligation to take a proof from",
            ));
        };
        match verdicts.get(obligation) {
            Some(Ok(Discharged::Certificate(evidence))) => Ok(evidence),
            // Nothing was proved once, so there is nothing to carry: the
            // obligation stays unproved here and nothing searches for it.
            _ => Err(self.refuse(
                RefusalReason::Unproved(UnprovedCause::NoDerivation),
                concerns,
                "no proof of this was found to carry",
            )),
        }
    }

    /// The proof to offer for one obligation of the specialization.
    pub(super) fn proof(
        &self,
        obligation: ObligationId,
        kind: &ObligationKind,
        goal: &Proposition,
        target: &Hypotheses,
    ) -> Checked<ProofNode> {
        let concerns = Construct::Obligation(obligation);
        let same: Box<dyn Fn(&ObligationKind) -> bool> = match *kind {
            ObligationKind::CallRequirement { invocation, .. } => {
                return self.call_requirement(invocation, goal, target, concerns);
            }
            // The published identity is this machine's own; the exit and
            // the clause say which guarantee it is.
            ObligationKind::NormalGuarantee { exit, clause, .. } => Box::new(move |other| {
                matches!(other, ObligationKind::NormalGuarantee { exit: e, clause: c, .. }
                    if *e == exit && *c == clause)
            }),
            ObligationKind::OperationSafety { .. }
            | ObligationKind::CollectionRequirement { .. }
            | ObligationKind::DataDomain { .. }
            | ObligationKind::RecordIndexCompatibility { .. } => {
                let kind = *kind;
                Box::new(move |other| *other == kind)
            }
            _ => {
                return Err(self.refuse(
                    RefusalReason::Unsupported,
                    concerns,
                    "obligation kind outside this route",
                ));
            }
        };
        let evidence = self.certificate(self.template, self.found, same, concerns)?;
        self.carried(evidence, target, concerns)
    }

    /// A certificate of the generic body, moved into the specialization for
    /// an obligation whose hypotheses are `target`. Values keep their
    /// identities; each cited hypothesis becomes the specialization's row
    /// with the same judgment. An absent public call fact must instead be
    /// derived by its selected member's existing refinement proof.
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
                // An entry `requires` clause is found by what it says once
                // moved, not by its position: the clauses are in canonical
                // order, which a literal in place of a value parameter can
                // change.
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
        .certificate(&evidence.certificate.proof)
        .map_err(|refused| {
            refused.unwrap_or_else(|| {
                self.refuse(
                    RefusalReason::Unsupported,
                    concerns,
                    "the generic body's proof names a value or rule that cannot be carried",
                )
            })
        })
    }

    /// Where the specialization assumes the entry `requires` clause that
    /// says `concluded`.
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

    /// Where, among `rows`, the specialization holds the hypothesis that the
    /// generic body's knowledge row `row` is: the row with the same
    /// justification, and the same place among the rows that share it.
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
        // ponytail: two scans of the knowledge tables per citation; a
        // per-justification column if machines grow.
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

    /// The specialization's call of `invocation`: its scalar actuals and the
    /// value it defines.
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
            _ => None,
        };
        Ok((crate::scalar_actuals(&row.actuals), result))
    }

    /// A public call may already expose the generic requirement's judgment.
    /// Otherwise its refinement proof must derive the actual input judgment.
    /// Clause positions in the public and implementing contracts need not agree.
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
            goal,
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
                    goal,
                    concerns,
                    |evidence| {
                        self.moved_from_witness(&witness, evidence, invocation, target, concerns)
                    },
                )
            }
            (Err(refusal), None) => Err(refusal),
        }
    }

    // Only a fact on this invocation with this exact moved proposition can
    // replace a cited call fact. An equal clause ordinal is not correspondence.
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
                proposition == concluded
                    && matches!(
                        self.tables.knowledge.get(*row).map(|row| row.justification),
                        Some(Justification::CalleeGuarantee { invocation: actual, .. })
                            if actual == invocation
                    )
            })
    }

    // Match an already-found certificate to the consumer's own judgment.
    // This reconstructs known proofs; it never starts a prover or changes a goal.
    pub(super) fn matching_proof(
        &self,
        verdicts: &IdTable<ObligationId, Checked<Discharged>>,
        obligations: impl Iterator<Item = ObligationId>,
        goal: &Proposition,
        concerns: Construct,
        moved: impl Fn(&Evidence) -> Checked<ProofNode>,
    ) -> Checked<ProofNode> {
        let mut matched = None;
        let mut refused = None;
        for obligation in obligations {
            let Some(Ok(Discharged::Certificate(evidence))) = verdicts.get(obligation) else {
                continue;
            };
            match moved(evidence) {
                Ok(proof) if proof.conclusion == *goal => {
                    if matched.replace(proof).is_some() {
                        return Err(self.refuse(
                            RefusalReason::Unsupported,
                            concerns,
                            "more than one certificate matches the call judgment",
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
                    "no carried certificate matches the call's exact judgment",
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
            goal,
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
        let unsupported = |detail| self.refuse(RefusalReason::Unsupported, concerns, detail);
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
                let row = evidence.assumptions.get(index).copied().ok_or_else(|| {
                    unsupported(
                        "the refinement proof cites a hypothesis its evidence does not list",
                    )
                })?;
                match witness
                    .tables
                    .knowledge
                    .get(row)
                    .map(|row| row.justification)
                {
                    // The requirement's `requires`, which the generic body
                    // proved of these actuals before this call.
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
                            concluded,
                            concerns,
                            |evidence| self.carried(evidence, target, concerns),
                        )
                        .map(Cited::Proof)
                    }
                    // This witness premise must actually be available at
                    // the consumer's call. A same-numbered public clause
                    // cannot replace a stronger implementation premise.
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
                    _ => Err(unsupported(
                        "the refinement proof cites something other than the two contracts",
                    )),
                }
            },
            // The witness has one operation, its call, which has no result
            // equation; a proof that cites one is not a refinement proof.
            axiom: &|_| Err(unsupported("the refinement proof cites an operation")),
        }
        .certificate(&evidence.certificate.proof)
        .map_err(|refused| {
            refused.unwrap_or_else(|| {
                unsupported("the refinement proof names a value that is not a formal or the result")
            })
        })
    }
}

/// A call's actuals standing for the callee's formals: the callee's `k`-th
/// scalar formal (callee value `k + 1`) is the caller's `k`-th scalar
/// actual. In a guarantee, the callee's result pseudo-value (the value after
/// its scalar formals) is `result`, the value the call defines
/// (calls_and_outcomes.md: "Normal guarantees refer to the actual result and
/// appropriate parameter versions."). A `requires` has no result, and a
/// clause naming one where none is given is refused.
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
                    .ok_or(crate::Unbound::Unsupported(
                        "call result is past the end of the caller's values",
                    ))?;
                if row.scalar_type != scalar_type {
                    return Err(crate::Unbound::Unsupported(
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
        Err(crate::Unbound::Unsupported(
            "clause term outside the scalar subset",
        ))
    }

    fn case(
        &mut self,
        _: semantic_vocabulary::PlaceId,
        _: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _: semantic_vocabulary::StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        Err(crate::Unbound::Unsupported(
            "clause form outside the scalar subset",
        ))
    }
}
