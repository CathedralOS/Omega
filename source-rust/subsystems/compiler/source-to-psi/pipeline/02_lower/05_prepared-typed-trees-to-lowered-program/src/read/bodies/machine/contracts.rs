#![deny(clippy::wildcard_enum_match_arm)]

use super::*;
use crate::publication::identity as foreign;

pub(in crate::read) type LoweredFormal = (ValueType, bool, Option<crate::body::Borrowed>);

impl<'t> Program<'t> {
    /// Read a clause callee's inputs and result in its own lifetime scope.
    pub(in crate::read) fn clause_signature_types<'a>(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        parameters: impl Iterator<Item = &'a StateParameter>,
        return_type: crate::source_state::types::TypeReferenceHandle,
    ) -> Checked<(Vec<LoweredFormal>, Option<ValueType>)> {
        // A clause may read a signature already checked on its own. Reuse
        // the same elided parameter ordinals on each reading of that owner.
        let key = owner.arena_index() as usize;
        let previous = self.elided_lifetimes.get_mut(&key).map(std::mem::take);
        let saved_elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Inputs(owner),
        );
        let saved_owner = std::mem::replace(&mut self.lifetime_owner, owner);
        let signature = (|| {
            let formals = parameters
                .map(|parameter| self.formal(id, parameter))
                .collect::<Checked<Vec<_>>>()?;
            self.elision = self.result_elision(
                owner,
                formals.iter().map(|(value, _, borrowed)| {
                    (
                        *value,
                        borrowed
                            .as_ref()
                            .map_or(crate::body::Regions::NONE, |borrowed| borrowed.regions),
                    )
                }),
            );
            let result = self.result_type(id, return_type)?;
            Ok((formals, result))
        })();
        self.elision = saved_elision;
        self.lifetime_owner = saved_owner;
        if let Some(count) = self.elided_lifetimes.get_mut(&key) {
            *count = (*count).max(previous.unwrap_or_default());
        }
        signature
    }

    /// Reads the parameters, return type, and contract clauses of one callable.
    /// `owner` owns the reserved `result` symbol; `declared` controls what an
    /// omitted `crashes` clause means; `binders` are trailing rigid value
    /// parameters; `bound` maps specialized value parameters to literals.
    pub(super) fn contract(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        formals: arena::HandleSpan<StateParameter>,
        return_type: crate::source_state::types::TypeReferenceHandle,
        contracts: arena::HandleSpan<crate::source_state::signature::SignatureContract>,
        declared: Declarer,
        binders: &[ValueBinder],
        bound: &[(SymbolHandle, semantic_vocabulary::ScalarTerm)],
    ) -> Checked<(Signature, MachineNames)> {
        let typed = self.typed;
        let formals = span(
            |span| typed.state_parameters.span(span),
            formals,
            id,
            "parameter span",
        )?;
        let contracts = span(
            |span| typed.signature_contracts.span(span),
            contracts,
            id,
            "contract span",
        )?;
        let outer_calls = self.reading_clause_calls.replace(Vec::new());
        let outer_phase = std::mem::replace(&mut self.clause_at_completion, false);
        let outer_premises = std::mem::take(&mut self.enclosing_requires);
        // An implementation member's contract is its requirement's; only a
        // machine outside implementations publishes the calls it names as
        // their applications.
        let denoting = self
            .entered_machine(owner)
            .is_some_and(|machine| typed.owned_conformance_realization(machine).is_none());
        let outer_denoting = std::mem::replace(&mut self.denoting, denoting);
        let read = self.contract_parts(
            id,
            owner,
            formals,
            return_type,
            contracts,
            declared,
            binders,
            bound,
        );
        self.denoting = outer_denoting;
        self.enclosing_requires = outer_premises;
        self.clause_at_completion = outer_phase;
        let calls = std::mem::replace(&mut self.reading_clause_calls, outer_calls)
            .expect("reading a signature opened a clause scope");
        let (signature, names) = read?;
        if !calls.is_empty() {
            self.clause_applications
                .push((id, signature.clone(), calls));
        }
        Ok((signature, names))
    }

    pub(in crate::read) fn contract_parts(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        formals: arena::RootRows<'_, StateParameter>,
        return_type: crate::source_state::types::TypeReferenceHandle,
        contracts: arena::RootRows<'_, crate::source_state::signature::SignatureContract>,
        declared: Declarer,
        binders: &[ValueBinder],
        bound: &[(SymbolHandle, semantic_vocabulary::ScalarTerm)],
    ) -> Checked<(Signature, MachineNames)> {
        let typed = self.typed;
        let total_formals = formals.len() + binders.len();
        let mut parameters = Vec::with_capacity(total_formals);
        let mut erased = Vec::new();
        let mut borrowed = Vec::new();
        let mut slots = Vec::with_capacity(total_formals);
        for (position, formal) in formals.iter().enumerate() {
            let (value_type, is_erased, reference) = self.formal(id, formal)?;
            parameters.push(value_type);
            if is_erased {
                erased.push(position);
            }
            let access = reference.as_ref().map(|reference| reference.access);
            let borrowed_regions = reference
                .as_ref()
                .map_or(crate::body::Regions::NONE, |reference| reference.regions);
            if let Some(reference) = reference {
                borrowed.push(crate::body::Borrowed {
                    position,
                    ..reference
                });
            }
            slots.push(Slot {
                symbol: formal.symbol,
                value_type,
                // A scalar name in a contract refers to its immutable input value.
                assignable: false,
                homed: false,
                erased: is_erased,
                borrowed: access,
                borrowed_regions,
            });
        }
        for binder in binders {
            let value_type = binder.value_type;
            parameters.push(value_type);
            slots.push(Slot {
                symbol: binder.symbol,
                value_type,
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            });
        }
        // Resolve elided result lifetimes from input lifetimes (`regions::Elision::Result`).
        let inputs = self.elision;
        if let crate::read::regions::Elision::Inputs(owner) = inputs {
            self.elision = self.result_elision(
                owner,
                slots
                    .iter()
                    .take(formals.len())
                    .map(|slot| (slot.value_type, slot.borrowed_regions)),
            );
        }
        let result = self.result_type(id, return_type);
        self.elision = inputs;
        let result = result?;
        let values = crate::body::formal_reference_values(
            slots.iter().map(|slot| (slot.value_type, slot.erased)),
            &borrowed,
            result,
        );
        // `result` gets the `ValueId` right after scalar parameters
        // (`Signature::result`); Stage 02 attaches it to the entry state.
        let scalar_formals = slots
            .iter()
            .filter(|slot| {
                slot.value_type.declared().is_some() && !slot.erased && slot.borrowed.is_none()
            })
            .count();
        let result_value = ValueId::new(scalar_formals as u64 + 1)
            .ok_or_else(|| foreign(id, "result identity"))?;
        // `requires` and crash guards observe entry inputs; `ensures` observes
        // inputs and completion storage. Bodyless machines attach `result` to
        // their single entry state, matching machines with bodies.
        let result_owner = if let Some(machine) = self.typed.machine_by_symbol(owner) {
            let Some([entry]) = self.typed.machine_states(machine).as_array() else {
                return Err(foreign(id, "machine result needs one entry"));
            };
            entry.symbol
        } else {
            owner
        };
        let required = ClauseScope {
            slots: &slots,
            values: &values,
            bound,
            owner: result_owner,
            result: ResultTerm::Absent("result in an entry clause"),
            subject: None,
            formal_fields: true,
            logical: None,
        };
        let exit = ClauseScope {
            formal_fields: true,
            result: match result {
                // Keep result qualification until an operator or cast consumes it.
                Some(ValueType::Scalar(scalar_type, qualification)) => {
                    ResultTerm::Named(result_value, scalar_type, qualification)
                }
                // Returned record fields use the result root allocated after structural parameters.
                Some(value_type @ ValueType::Record(_, _, _)) => ResultTerm::Structural(
                    crate::read::contracts::formal_place(id, &slots, slots.len())?,
                    value_type,
                ),
                Some(ValueType::Rigid(_)) => ResultTerm::Unsupported("result of a rigid type"),
                None => ResultTerm::Absent("result of a Unit machine"),
            },
            logical: None,
            ..required
        };
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut membership_requires = Vec::new();
        let mut membership_ensures = Vec::new();
        let mut termination_premises = Vec::new();
        let mut content_ensures = Vec::new();
        let mut requires_text = Vec::new();
        let mut ensures_text = Vec::new();
        let mut routes = Vec::new();
        let mut crash_clauses = false;
        let mut must_crash = false;
        // Read parameter and result domain predicates first so clause calls
        // inside authored `requires` and `ensures` see parameter domain
        // predicates in their `enclosing_requires` premises.
        let domains = self.signature_predicates(
            id,
            &required,
            &exit,
            result.map(|result| (result, result_value)),
        )?;
        let mut entry_premises: Vec<_> = domains
            .requires
            .iter()
            .map(|(clause, _)| clause.clone())
            .collect();
        for contract in contracts {
            if contract.binding.is_some() {
                return Err(foreign(id, "contract has an unexpected result binding"));
            }
            let facts = span(
                |span| typed.proof_facts.span(span),
                contract.facts,
                id,
                "fact span",
            )?;
            match contract.kind {
                // Drop trivial `true` clauses (including type equations that
                // evaluate to `true` for this specialization). Explicit
                // `requires` markers are tracked separately by `private_input_contracts`.
                SignatureContractKind::Requires => {
                    for fact in facts {
                        if self.typed.fact_restates_formal_domain(formals, fact) {
                            continue;
                        }
                        // Later `requires` clauses may assume earlier ones so
                        // calls inside clauses see established preconditions.
                        let saved_requires =
                            std::mem::replace(&mut self.enclosing_requires, entry_premises.clone());
                        let read =
                            if let crate::source_state::domain::ProofFact::Membership(membership) =
                                fact
                            {
                                let progress = self.is_progress_profile(membership);
                                self.runtime_membership(id, &required, membership).map(
                                    |(premise, clause)| {
                                        // A progress profile qualifies the
                                        // termination promise, not entry.
                                        if progress {
                                            termination_premises.extend(premise);
                                        } else {
                                            membership_requires.extend(premise);
                                        }
                                        clause
                                    },
                                )
                            } else {
                                self.contract_clause(id, &required, fact, true)
                            };
                        self.enclosing_requires = saved_requires;
                        if let Some((clause, text)) = read? {
                            if !entry_premises.contains(&clause) {
                                entry_premises.push(clause.clone());
                            }
                            requires.push(clause);
                            requires_text.push(text);
                        }
                    }
                }
                SignatureContractKind::Ensures => {
                    let saved_requires =
                        std::mem::replace(&mut self.enclosing_requires, entry_premises.clone());
                    let outer_phase = std::mem::replace(&mut self.clause_at_completion, true);
                    let read_ensures = (|| -> Checked<()> {
                        for fact in facts {
                            if let Some(equation) = self.content_equation(id, &exit, fact)? {
                                content_ensures.push(equation);
                                continue;
                            }
                            if let crate::source_state::domain::ProofFact::Membership(membership) =
                                fact
                            {
                                let (membership, clause) =
                                    self.runtime_membership(id, &exit, membership)?;
                                if let Some(membership) = membership {
                                    membership_ensures.push(membership);
                                }
                                if let Some((clause, text)) = clause {
                                    ensures.push(clause);
                                    ensures_text.push(text);
                                }
                                continue;
                            }
                            let before = self.unfolded_operands;
                            let unfolded = self.contract_clause(id, &exit, fact, false)?;
                            let unfolds = self.unfolded_operands != before;
                            let unfolded = unfolded.map(|(clause, text)| {
                                let position = ensures
                                    .iter()
                                    .position(|known| *known == clause)
                                    .unwrap_or(ensures.len());
                                if position == ensures.len() {
                                    ensures.push(clause);
                                    ensures_text.push(text);
                                }
                                position
                            });
                            // A clause over a closed member's call is also
                            // stated as written, with the call kept as its
                            // application, so a caller relates it to its own
                            // call of that member (contracts.md, "Repeated
                            // admitted pure calls to the same operation with
                            // identical unchanged arguments"). This applies to
                            // a selected call's header and to the contract of
                            // a machine outside implementations. The owner
                            // proves the unfolded clause; the two agree because
                            // a total, pure call denotes its body (domains.md,
                            // "Total, pure machines may appear as denotational
                            // terms inside propositions").
                            if let Some(unfolded) = unfolded
                                && unfolds
                                && (self.selected_header || self.denoting)
                            {
                                let outer = std::mem::replace(&mut self.denoting_application, true);
                                let written = self.contract_clause(id, &exit, fact, false);
                                self.denoting_application = outer;
                                if let Ok(Some((clause, text))) = written
                                    && !ensures.contains(&clause)
                                {
                                    if self.denoting && !self.selected_header {
                                        let position = |index: usize| {
                                            u32::try_from(index).map_err(|_| {
                                                foreign(id, "too many ensures clauses")
                                            })
                                        };
                                        self.restated_ensures.push((
                                            id,
                                            position(ensures.len())?,
                                            position(unfolded)?,
                                        ));
                                    }
                                    ensures.push(clause);
                                    ensures_text.push(text);
                                }
                            }
                        }
                        Ok(())
                    })();
                    self.enclosing_requires = saved_requires;
                    self.clause_at_completion = outer_phase;
                    read_ensures?;
                }
                // state_contracts.md: "Outcome-specific guarantees follow the
                // matching nominal result case separately from unconditional
                // guarantees." Each row is the guarantee that holds when the
                // result is that case, as a contract `match` arm reads it.
                SignatureContractKind::EnsuresForResultCase { result_case, .. } => {
                    let ResultTerm::Structural(root, value_type) = exit.result else {
                        return Err(crate::reject(
                            id,
                            SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                            "outcome-specific ensures on a result without cases",
                        ));
                    };
                    let record = self
                        .opened(id, Some(value_type), crate::read::authority::Access::Read)?
                        .ok_or_else(|| {
                            crate::reject(
                                id,
                                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                                "outcome-specific ensures on a result without cases",
                            )
                        })?;
                    let case = self.case_position(id, record, result_case)?;
                    let membership = semantic_vocabulary::Proposition::StructuralCaseMembership {
                        subject: semantic_vocabulary::StructuralCaseSubject::new(root, Vec::new()),
                        case: self.data_type(id, record.record())?.cases()[case].id,
                    };
                    let saved_requires =
                        std::mem::replace(&mut self.enclosing_requires, entry_premises.clone());
                    let outer_phase = std::mem::replace(&mut self.clause_at_completion, true);
                    let read_ensures = (|| -> Checked<()> {
                        for fact in facts {
                            if let Some((clause, text)) =
                                self.contract_clause(id, &exit, fact, false)?
                            {
                                ensures.push(semantic_vocabulary::Proposition::Implication {
                                    premise: Box::new(membership.clone()),
                                    conclusion: Box::new(clause),
                                });
                                ensures_text.push(text);
                            }
                        }
                        Ok(())
                    })();
                    self.enclosing_requires = saved_requires;
                    self.clause_at_completion = outer_phase;
                    read_ensures?;
                }
                // Each `crashes` clause names a cause (`Trap`/`Abort`) with
                // entry-time guard alternatives; an empty list means `true`
                // (effects.md, calls_and_outcomes.md). Guards cannot name `result`.
                SignatureContractKind::Crashes { cause, modality } => {
                    crash_clauses = true;
                    must_crash |= modality.is_guaranteed();
                    let cause = crash_cause(cause);
                    if facts.is_empty() {
                        routes.push((cause, CrashRouteGuard::Truth));
                    }
                    for fact in facts {
                        let guard = self.data_requirement(id, &required, fact)?;
                        routes.push((
                            cause,
                            CrashRouteGuard::Predicate(CrashPredicateTerm::new(guard)),
                        ));
                    }
                }
            }
        }
        // Append domain predicates from parameters and result (`predicates`),
        // deduplicating clauses already written on the callable.
        for (clause, text) in domains.requires {
            if !requires.contains(&clause) {
                requires.push(clause);
                requires_text.push(text);
            }
        }
        for (clause, text) in domains.ensures {
            if !ensures.contains(&clause) {
                ensures.push(clause);
                ensures_text.push(text);
            }
        }
        // Bind runtime-indexed record parameters and results to their erased
        // value-index arguments at entry and return.
        for (position, formal) in formals.iter().enumerate() {
            let slot = &slots[position];
            let ValueType::Record(record, _, _) = slot.value_type else {
                continue;
            };
            if slot.erased || self.record_value_indices(id, record)?.is_empty() {
                continue;
            }
            let reference = if slot.borrowed.is_some()
                && let TypeReferenceNode::Reference { referee, .. } = self
                    .typed
                    .type_reference_table
                    .type_reference(formal.type_reference)
            {
                *referee
            } else {
                formal.type_reference
            };
            let root = crate::read::contracts::formal_place(id, &slots, position)?;
            for clause in
                self.field_value_index_clauses(id, &required, root, &[], record, reference)?
            {
                if !requires.contains(&clause) {
                    requires.push(clause);
                    requires_text.push(crate::ClauseText::default());
                }
            }
            if slot.borrowed == Some(language_core::ReferenceAccess::Mutable) {
                for clause in
                    self.field_value_index_clauses(id, &exit, root, &[], record, reference)?
                {
                    if !ensures.contains(&clause) {
                        ensures.push(clause);
                        ensures_text.push(crate::ClauseText::default());
                    }
                }
            }
        }
        if let Some(ValueType::Record(record, _, _)) = result
            && !self.record_value_indices(id, record)?.is_empty()
            && let ResultTerm::Structural(root, _) = exit.result
        {
            for clause in
                self.field_value_index_clauses(id, &exit, root, &[], record, return_type)?
            {
                if !ensures.contains(&clause) {
                    ensures.push(clause);
                    ensures_text.push(crate::ClauseText::default());
                }
            }
        }
        // Omitted `crashes` means `crashes none` on public bodies, or requests
        // inference on private bodies (effects.md). Distinguish explicit
        // `crashes none` via `declares_no_crash_route`, not missing rows.
        let declares_none = match declared {
            Declarer::Machine {
                declares_no_crash_route,
                ..
            }
            | Declarer::Requirement {
                declares_no_crash_route,
            }
            | Declarer::RuntimeCallable {
                declares_no_crash_route,
            }
            | Declarer::Boundary {
                declares_no_crash_route,
            }
            | Declarer::Schema {
                declares_no_crash_route,
                ..
            } => declares_no_crash_route,
        };
        let crashes = match (declared, crash_clauses) {
            _ if declares_none && !crash_clauses => CrashCeiling::DeclaredNone,
            // Stage 01 already rejects this; refuse here as a safeguard.
            _ if declares_none => {
                return Err(crate::reject(
                    id,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    "`crashes none` beside a `crashes Cause` clause",
                ));
            }
            (_, true)
            | (
                Declarer::Machine {
                    is_public: true, ..
                },
                false,
            ) => CrashCeiling::Authored(canonical::routes(routes)),
            (Declarer::Boundary { .. }, false)
            | (
                Declarer::Schema {
                    is_boundary: true, ..
                },
                false,
            ) => {
                return Err(crate::reject(
                    id,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    "boundary requirement with an open crash ceiling",
                ));
            }
            (Declarer::Machine { .. }, false) => CrashCeiling::Inferred,
            // Omitted `crashes` on a bodyless requirement defers to the
            // selected implementation; `crashes none` requires crash-free ones (generics.md).
            (Declarer::Requirement { .. }, false)
            | (
                Declarer::Schema {
                    is_boundary: false, ..
                },
                false,
            ) => CrashCeiling::Inferred,
            (Declarer::RuntimeCallable { .. }, false) => {
                return Err(crate::reject(
                    id,
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    "runtime callable with an open crash ceiling",
                ));
            }
        };
        let (requires, requires_text) = if requires.is_empty() {
            (requires, requires_text)
        } else {
            let authored = requires.clone();
            let requires = canonical::clauses(requires, Repeated::Merge, id)?;
            let requires_text = if requires == authored {
                requires_text
            } else {
                // Reorder clause text to match canonicalized `requires` order.
                requires
                    .iter()
                    .map(|clause| {
                        authored
                            .iter()
                            .position(|candidate| candidate == clause)
                            .and_then(|position| requires_text.get(position).cloned())
                            .unwrap_or_default()
                    })
                    .collect()
            };
            (requires, requires_text)
        };
        if let Some(machine) = self.reading_template.take() {
            let body = self.template_body(id, &required, machine)?;
            self.template_bodies.push((id, body));
        }
        let names = MachineNames {
            formal_sources: if erased
                .iter()
                .any(|&index| matches!(parameters[index], ValueType::Record(..)))
                || borrowed
                    .iter()
                    .any(|reference| reference.proof_fields.len() > 1)
            {
                crate::body::formal_positions(&parameters, &erased, &borrowed)
                    .enumerate()
                    .flat_map(|(source, range)| range.map(move |_| source))
                    .collect()
            } else {
                Vec::new()
            },
            formals: formals
                .iter()
                .map(|formal| formal.name.as_str().to_owned())
                .chain(binders.iter().map(|binder| binder.name.clone()))
                .collect(),
            requires: requires_text,
            ensures: ensures_text,
            ..MachineNames::default()
        };
        Ok((
            Signature {
                operational: crate::body::OperationalCeilings {
                    must_crash,
                    ..Default::default()
                },
                parameters,
                erased,
                borrowed,
                result,
                membership_requires,
                termination_premises,
                membership_ensures,
                content_ensures,
                requires,
                ensures,
                reaches: crate::Ceiling::Inferred,
                // Callers set `invokes`, since machines and requirements read omission differently.
                invokes: crate::Ceiling::Inferred,
                crashes,
                // Callers set termination from the machine plan or requirement signature.
                termination: Termination::Silent,
                ranking: None,
            },
            names,
        ))
    }

    /// Reads a requirement's termination promise (termination.md). Its
    /// progress premises are its own `requires` clauses on progress
    /// profiles, which the signature reader publishes as
    /// `termination_premises`; an application instantiates them.
    pub(super) fn requirement_termination(&self, requirement: &StateSignature) -> Termination {
        match &requirement.termination_guarantee {
            TerminationGuarantee::NoGuarantee => Termination::Silent,
            TerminationGuarantee::Terminates { .. } => Termination::Promised,
        }
    }

    /// Whether `membership` names a progress profile, whose `requires`
    /// conditions termination instead of entry (termination.md).
    fn is_progress_profile(
        &self,
        membership: &crate::source_state::domain::ProofMembershipFact,
    ) -> bool {
        self.typed
            .domain_definition(membership.domain_symbol)
            .is_some_and(|domain| {
                domain.classification == Some(language_core::DomainClassification::ProgressProfile)
            })
    }

    /// Reads a machine's published termination promise (private ranks are read with the body).
    pub(super) fn termination(&self, machine: &Machine) -> Termination {
        match &machine.termination_plan.interface {
            TerminationInterface::InternalDerived
            | TerminationInterface::Published(TerminationGuarantee::NoGuarantee) => {
                Termination::Silent
            }
            TerminationInterface::Published(TerminationGuarantee::Terminates { .. }) => {
                Termination::Promised
            }
        }
    }

    /// Progress premises attach a provider's progress profile
    /// (termination.md). The signature reader publishes each one from its
    /// `requires` clause, or inherits it with the requirement's clauses when
    /// the implementation writes none. A published premise with neither
    /// clause has no subject to check.
    pub(super) fn published_premises(
        &self,
        id: MachineId,
        machine: &Machine,
        read_premises: usize,
    ) -> Checked<()> {
        if let TerminationInterface::Published(TerminationGuarantee::Terminates { premises }) =
            &machine.termination_plan.interface
            && premises.len() != read_premises
        {
            return Err(foreign(id, "termination under an unread progress premise"));
        }
        Ok(())
    }

    /// Returns true if `expression` is `true` or static type rules evaluate it
    /// to `true` (`clause_truth`).
    ///
    /// Rejects `requires` conjuncts evaluated to `false` (invalid type
    /// arguments, generics.md) and refuses false premises or guarantees.
    /// Rejects conjuncts left open by a rigid type parameter when not assumed
    /// by `assume_premises`.
    pub(in crate::read) fn states_nothing(
        &self,
        id: MachineId,
        expression: crate::source_state::expression::ExpressionHandle,
        requirement: bool,
    ) -> Checked<bool> {
        use crate::read::types::TypeTruth;
        use crate::source_state::expression::{BinaryOperator, ExpressionNode};
        let table = &self.typed.expression_table;
        if expression.is_valid()
            && matches!(table.expression(expression), ExpressionNode::Boolean(true))
        {
            return Ok(true);
        }
        let check_conjunct =
            |conjunct: crate::source_state::expression::ExpressionHandle| -> Checked<bool> {
                let text = || table.display_name(conjunct);
                let at = || crate::SourceOrigin::of(table.source_span(conjunct));
                match self.clause_truth(conjunct) {
                    Some(TypeTruth::Known(true)) => Ok(true),
                    Some(TypeTruth::Known(false)) if requirement && !self.premise_reading => {
                        Err(crate::reject(
                            id,
                            at(),
                            format!(
                                "the type arguments of this application do not meet its \
                             requirement `{}`: an application outside what its declaration \
                             admits is rejected, whatever value it is given",
                                text()
                            ),
                        ))
                    }
                    Some(TypeTruth::Known(false)) => Err(crate::reject(
                        id,
                        at(),
                        "type equation that is false for this application",
                    )),
                    Some(TypeTruth::Open) if requirement && !self.premise_reading => {
                        Err(crate::reject(
                            id,
                            at(),
                            format!(
                                "the generic body does not establish the requirement `{}` for its \
                             type parameter: its own requirements do not state that integer \
                             carrier family",
                                text()
                            ),
                        ))
                    }
                    Some(TypeTruth::Open) if requirement => Err(refuse_at(
                        id,
                        Unserved::Contract("integer carrier premise that is not a conjunction"),
                    )),
                    Some(TypeTruth::Open) => Err(refuse_at(
                        id,
                        Unserved::Contract(crate::read::types::OPEN_CARRIER_FAMILY),
                    )),
                    None => Ok(false),
                }
            };
        let is_splittable_and = |expr: crate::source_state::expression::ExpressionHandle| {
            if expr.is_valid()
                && let ExpressionNode::Binary(binary) = table.expression(expr)
                && binary.operator == BinaryOperator::And
                && self.clause_truth(expr).is_none()
            {
                Some((binary.left, binary.right))
            } else {
                None
            }
        };
        let Some((left, right)) = is_splittable_and(expression) else {
            return check_conjunct(expression);
        };
        let mut conjuncts = vec![right, left];
        let mut nothing = true;
        while let Some(conjunct) = conjuncts.pop() {
            if let Some((inner_left, inner_right)) = is_splittable_and(conjunct) {
                conjuncts.push(inner_right);
                conjuncts.push(inner_left);
                continue;
            }
            if !check_conjunct(conjunct)? {
                nothing = false;
            }
        }
        Ok(nothing)
    }

    /// Selects the carrier type for a borrowed parameter: slices keep their
    /// descriptor (with referent domains via `source_byte_view`), while plain
    /// references use the referent type.
    pub(in crate::read) fn borrowed_formal_carrier(
        &self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        referee: TypeReferenceHandle,
    ) -> Checked<(TypeReferenceHandle, BorrowedReferent)> {
        if self
            .source_scope
            .slice_application(self.typed, reference)
            .map_err(|reason| foreign(machine, reason))?
            .is_some()
        {
            Ok((reference, BorrowedReferent::Slice))
        } else {
            Ok((referee, BorrowedReferent::Value))
        }
    }

    pub(in crate::read) fn formal_value_type(
        &mut self,
        machine: MachineId,
        carrier: TypeReferenceHandle,
        referent: BorrowedReferent,
    ) -> Checked<ValueType> {
        // Byte views in domains add their predicates as entry requirements
        // (`signature_predicates`) so callers prove them and bodies may assume them.
        if referent == BorrowedReferent::Slice
            && let Some(value) = self.view_type_with_formal_access(machine, carrier, true)?
        {
            return Ok(value);
        }
        self.value_type(machine, carrier)
    }

    /// Reads one parameter's type, erased flag, and borrow info.
    ///
    /// Reference inputs carry their referent type and access separately.
    pub(in crate::read) fn formal(
        &mut self,
        id: MachineId,
        formal: &StateParameter,
    ) -> Checked<LoweredFormal> {
        if !formal.symbol.is_valid() {
            return Err(foreign(id, "parameter without a symbol"));
        }
        if formal.is_const {
            return Err(crate::reject(
                id,
                self.declared_at(formal.symbol),
                "const parameter belongs in the generic header rather than the value parameter list",
            ));
        }
        let reference = if formal.type_reference.is_valid()
            && let TypeReferenceNode::Reference {
                referee, access, ..
            } = self
                .typed
                .type_reference_table
                .type_reference(formal.type_reference)
        {
            Some((*referee, *access))
        } else {
            None
        };
        if formal.is_mutable && !reference.is_some_and(|(_, access)| access.is_exclusive()) {
            return Err(crate::reject(
                id,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "writable parameter binding",
            ));
        }
        let erased = match formal.relevance {
            language_core::BindingRelevance::Relevant => false,
            language_core::BindingRelevance::Erased => true,
        };
        let Some((referee, access)) = reference else {
            // Runtime machines carry indexed-data evidence as an unread erased
            // value; the mathematical signature checks it (`families::evidence_witness`).
            if erased && !self.mathematical && self.names_indexed_data(formal.type_reference) {
                if let Some(&owner) = self.symbols.get(id) {
                    self.complete_index_operators(id, owner, formal.type_reference)?;
                }
                return Ok((crate::read::families::evidence_witness(), true, None));
            }
            let value_type = self.value_type(id, formal.type_reference)?;
            if erased && value_type.policy().is_some() {
                return Err(crate::reject(
                    id,
                    self.declared_at(formal.symbol),
                    "erased parameter cannot carry a runtime arithmetic policy",
                ));
            }
            // Value-indexed data in mathematical signatures is proof evidence (`families`).
            let evidence = self.mathematical
                && (self.family_of(value_type).is_some()
                    || self
                        .symbols
                        .get(id)
                        .and_then(|symbol| self.typed.machine_by_symbol(*symbol))
                        .is_some_and(|machine| self.in_named_law(machine)));
            if erased
                && value_type.scalar().is_none()
                && !evidence
                && !matches!(value_type, ValueType::Record(_, Qualification::NONE, _))
            {
                return Err(refuse_at(
                    id,
                    Unserved::Parameter("erased parameter of a data type"),
                ));
            }
            return Ok((value_type, erased, None));
        };
        let unserved = |what| Err(refuse_at(id, Unserved::Parameter(what)));
        if erased && access != language_core::ReferenceAccess::Shared {
            return Err(crate::reject(
                id,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "writable erased reference parameter",
            ));
        }
        let (carrier, referent) =
            self.borrowed_formal_carrier(id, formal.type_reference, referee)?;
        // Keep the outer borrow region separate from nested referent lifetimes
        // so returned references cannot substitute a nested lifetime for it.
        let ordinary_region = if referent == BorrowedReferent::Slice {
            None
        } else {
            let identity = self
                .typed
                .normalized_type_identity_text(formal.type_reference);
            Some(self.borrowed_view_region(
                id,
                formal.type_reference,
                self.lifetime_owner,
                &identity,
            )?)
        };
        let value_type = self.formal_value_type(id, carrier, referent)?;
        let proof_fields = if !erased {
            Vec::new()
        } else if let Some(scalar) = value_type.scalar() {
            vec![(None, scalar)]
        } else if let ValueType::Record(record, ..) = value_type
            && let declared = self.data_type(id, record)?
            && declared.erased.is_empty()
            && let crate::StorageShape::Record(fields) = &declared.shape
            && !fields.is_empty()
        {
            fields
                .iter()
                .map(|field| {
                    field
                        .value_type
                        .scalar()
                        .map(|scalar| (Some(field.id), scalar))
                        .ok_or_else(|| {
                            refuse_at(
                                id,
                                Unserved::Parameter(
                                    "erased reference to a non-scalar record field",
                                ),
                            )
                        })
                })
                .collect::<Checked<Vec<_>>>()?
        } else {
            return unserved("erased reference to a referent without scalar observations");
        };
        // Borrowed inputs arrive initialized; stores through mutable borrows
        // still owe data invariants and restore them on normal return.
        let home = match value_type {
            ValueType::Rigid(_) | ValueType::Record(_, _, _) => None,
            ValueType::Scalar(scalar, _) => Some(
                Some(self.typed.normalized_type_identity_text(
                    if Self::has_builtin_scalar_storage(scalar) {
                        self.plain_scalar_reference(id, scalar)?
                    } else {
                        self.unqualified_type_reference(id, carrier)?
                    },
                ))
                .filter(|identity| !identity.is_empty())
                .ok_or_else(|| foreign(id, "referent type without an identity"))?,
            ),
        };
        let regions = match ordinary_region {
            Some(region) => self.intern_regions(vec![region]),
            None => {
                let tuple = self.region_tuple(value_type.regions());
                match tuple {
                    [_] => value_type.regions(),
                    [outer, ..] => {
                        let outer = *outer;
                        self.intern_regions(vec![outer])
                    }
                    [] => return Err(foreign(id, "view without its outer loan region")),
                }
            }
        };
        Ok((
            value_type,
            erased,
            Some(crate::body::Borrowed {
                proof_fields,
                position: 0,
                access,
                referent,
                regions,
                home,
            }),
        ))
    }

    /// Whether `scalar` has a registered builtin atom storage identity in the
    /// typed trees. Callables and width-parameterized integers have no builtin
    /// atom and instead use their declared or constructed source type reference.
    pub(in crate::read) fn has_builtin_scalar_storage(
        scalar: semantic_vocabulary::ScalarType,
    ) -> bool {
        !matches!(scalar, semantic_vocabulary::ScalarType::Callable(_))
            && !matches!(
                scalar,
                semantic_vocabulary::ScalarType::Integer(integer)
                    if matches!(
                        integer.width(),
                        Some(semantic_vocabulary::IntegerWidth::Parameter(_))
                    )
            )
    }

    /// Strips outer domain/policy constraints to reach the underlying carrier
    /// reference without altering the reader's `TypePurpose`.
    pub(in crate::read) fn unqualified_type_reference(
        &self,
        id: MachineId,
        mut handle: TypeReferenceHandle,
    ) -> Checked<TypeReferenceHandle> {
        let table = &self.typed.type_reference_table;
        if !table.contains_type_reference(handle) {
            return Err(foreign(id, "invalid constrained storage carrier"));
        }
        let first = handle;
        let TypeReferenceNode::Constrained { base_type, .. } = table.type_reference(handle) else {
            return Ok(handle);
        };
        handle = *base_type;
        if !table.contains_type_reference(handle) || handle == first {
            return Err(foreign(id, "invalid constrained storage carrier"));
        }
        let TypeReferenceNode::Constrained { base_type, .. } = table.type_reference(handle) else {
            return Ok(handle);
        };
        let mut visiting = vec![first, handle];
        handle = *base_type;
        loop {
            if !table.contains_type_reference(handle) || visiting.contains(&handle) {
                return Err(foreign(id, "invalid constrained storage carrier"));
            }
            if let TypeReferenceNode::Constrained { base_type, .. } = table.type_reference(handle) {
                visiting.push(handle);
                handle = *base_type;
            } else {
                return Ok(handle);
            }
        }
    }

    /// Resolves a plain scalar home storage type for a lender that has no
    /// builtin scalar atom (a callable or parameter-width integer), using its
    /// source type reference when present.
    pub(in crate::read) fn scalar_storage_for_reference(
        &mut self,
        id: MachineId,
        scalar: semantic_vocabulary::ScalarType,
        reference: Option<TypeReferenceHandle>,
    ) -> Checked<semantic_vocabulary::StructuralTypeId> {
        if let Some(reference) = reference {
            let plain = self.unqualified_type_reference(id, reference)?;
            return self.storage_type(id, plain, ValueType::plain(scalar));
        }
        self.plain_scalar_storage(id, scalar)
    }
}
