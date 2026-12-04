use super::*;

impl<'t> Program<'t> {
    /// The formals, result and clauses of one callable. `owner` is the
    /// symbol its reserved `result` is recorded against. `declared` says
    /// whose clauses they are, for what an absent `crashes` row means.
    /// `binders` are the value parameters a generic check form leaves rigid:
    /// each is a scalar formal after the authored ones, which a clause names
    /// by the binder's symbol like any formal. `bound` are the value
    /// parameters this reading has bound to literals instead.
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
        let mut parameters = Vec::with_capacity(formals.len());
        let mut erased = Vec::new();
        let mut borrowed = Vec::new();
        let mut slots = Vec::with_capacity(formals.len());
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
                // Retain the declared working-binding mode. Contract scalar
                // names use their immutable input ValueIds regardless of it.
                assignable: mutable_formal(formal, access),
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
        // An elided lifetime in the result is the one its inputs carry
        // (`regions::Elision::Result`).
        let inputs = self.elision;
        if let crate::read::regions::Elision::Inputs(owner) = inputs {
            self.elision = crate::read::regions::Elision::Result(owner);
        }
        let result = self.result_type(id, return_type);
        self.elision = inputs;
        let result = result?;
        let values = crate::body::formal_values(
            slots
                .iter()
                .map(|slot| (slot.value_type, slot.erased, slot.borrowed.is_some())),
            result,
        );
        // The result pseudo-value is the value right after the scalar
        // formals (`Signature::result`), owned by the machine's one state:
        // stage 02 records the entry state as the owner of a machine
        // contract's reserved `result`.
        let scalar_formals = slots
            .iter()
            .filter(|slot| {
                slot.value_type.declared().is_some() && !slot.erased && slot.borrowed.is_none()
            })
            .count();
        let result_value = ValueId::new(scalar_formals as u64 + 1)
            .ok_or_else(|| refuse_at(id, Unserved::Contract("result identity")))?;
        // Requirements and crash guards describe invocation entry, so they
        // observe the inputs, a formal's fields and elements included;
        // guarantees choose owned inputs or borrowed completion storage in
        // the shared clause binding.
        // A bodyless machine owns its signature and reach, but its entry
        // owns the reserved result, just as it does for a machine with a body.
        let result_owner = if let Some(machine) = self.typed.machine_by_symbol(owner) {
            let Some([entry]) = self.typed.machine_states(machine).as_array() else {
                return Err(refuse_at(
                    id,
                    Unserved::Contract("machine result needs one entry"),
                ));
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
                // Keep the result's qualification until an operator or cast
                // consumes it, just as for an input or a field.
                Some(ValueType::Scalar(scalar_type, qualification)) => {
                    ResultTerm::Named(result_value, scalar_type, qualification)
                }
                // A returned field belongs to the declared result root,
                // allocated after the structural formals by lowering.
                Some(value_type @ ValueType::Record(_, _, _)) => ResultTerm::Structural(
                    crate::read::contracts::formal_place(id, &slots, slots.len())?,
                    value_type,
                ),
                Some(ValueType::Rigid(_)) => ResultTerm::Absent("result of a rigid type"),
                None => ResultTerm::Absent("result of a Unit machine"),
            },
            logical: None,
            ..required
        };
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut membership_requires = Vec::new();
        let mut membership_ensures = Vec::new();
        let mut content_ensures = Vec::new();
        let mut requires_text = Vec::new();
        let mut ensures_text = Vec::new();
        let mut routes = Vec::new();
        let mut crash_clauses = false;
        let mut must_crash = false;
        for contract in contracts {
            if contract.binding.is_some() {
                return Err(refuse_at(id, Unserved::Contract("result binding")));
            }
            let facts = span(
                |span| typed.proof_facts.span(span),
                contract.facts,
                id,
                "fact span",
            )?;
            match contract.kind {
                // A literal `true` asks nothing of a caller and promises
                // nothing, so it adds no hypothesis. A written `requires`
                // still fixes the complete input contract; the declaration
                // marker is read separately by `private_input_contracts`.
                // So does a clause closed type equations decide as true:
                // `requires T == u32 || T == u64` in the machine generated
                // for `u32`.
                SignatureContractKind::Requires => {
                    for fact in facts {
                        if self.typed.fact_restates_formal_domain(formals, fact) {
                            continue;
                        }
                        // A clause calling a machine may rely on the clauses
                        // before it: every caller establishes them all, in
                        // order, so the called machine's own preconditions
                        // hold where its body is read.
                        let saved_requires =
                            std::mem::replace(&mut self.enclosing_requires, requires.clone());
                        let read =
                            if let crate::source_state::domain::ProofFact::Membership(membership) =
                                fact
                            {
                                self.runtime_membership(id, &required, membership).map(
                                    |(premise, clause)| {
                                        membership_requires.extend(premise);
                                        clause
                                    },
                                )
                            } else {
                                self.contract_clause(id, &required, fact, true)
                            };
                        self.enclosing_requires = saved_requires;
                        if let Some((clause, text)) = read? {
                            requires.push(clause);
                            requires_text.push(text);
                        }
                    }
                }
                SignatureContractKind::Ensures => {
                    let saved_requires =
                        std::mem::replace(&mut self.enclosing_requires, requires.clone());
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
                            if let Some((clause, text)) =
                                self.contract_clause(id, &exit, fact, false)?
                            {
                                ensures.push(clause);
                                ensures_text.push(text);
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
                        return Err(refuse_at(
                            id,
                            Unserved::Contract(
                                "outcome-specific ensures on a result without cases",
                            ),
                        ));
                    };
                    let record = self
                        .opened(id, Some(value_type), crate::read::authority::Access::Read)?
                        .ok_or_else(|| {
                            refuse_at(
                                id,
                                Unserved::Contract(
                                    "outcome-specific ensures on a result without cases",
                                ),
                            )
                        })?;
                    let case = self.case_position(id, record, result_case)?;
                    let membership = semantic_vocabulary::Proposition::StructuralCaseMembership {
                        subject: semantic_vocabulary::StructuralCaseSubject::new(root, Vec::new()),
                        case: self.data_type(id, record.record())?.cases()[case].id,
                    };
                    let saved_requires =
                        std::mem::replace(&mut self.enclosing_requires, requires.clone());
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
                // effects.md, "Guarded crashes": "Each `crashes` clause names
                // one cause (`Trap` or `Abort`); its route guards are
                // alternatives, and an empty route list means `true`." Route
                // guards describe invocation entry (calls_and_outcomes.md,
                // "Call contracts"), so they read the inputs as a `requires`
                // does and cannot name `result`.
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
        // A formal or a result in a domain with predicates states them as
        // entry clauses and guarantees (`predicates`); a clause the
        // callable also wrote itself is stated once.
        let domains = self.signature_predicates(
            id,
            &required,
            &exit,
            result.map(|result| (result, result_value)),
        )?;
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
        // A runtime-indexed record formal or result ties its erased value-index
        // fields to the application's actual arguments at entry and return.
        for (position, formal) in formals.iter().enumerate() {
            let slot = &slots[position];
            let ValueType::Record(record, _, _) = slot.value_type else {
                continue;
            };
            if slot.erased || self.record_value_indices(id, record)?.is_empty() {
                continue;
            }
            let reference = match self
                .typed
                .type_reference_table
                .type_reference(formal.type_reference)
            {
                TypeReferenceNode::Reference { referee, .. } if slot.borrowed.is_some() => *referee,
                _ => formal.type_reference,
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
        // effects.md: "On a public checked body omitted `crashes` means no
        // crash route, exactly as `crashes none`. Private checked bodies may
        // omit any of the three to request inference." An authored
        // `crashes none` leaves no contract row; the typed trees record it
        // as `declares_no_crash_route`, so it is told from an omission by
        // that fact and never by the missing rows.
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
            // Stage 01 rejects this header; refused here too rather than
            // trusted to have been.
            _ if declares_none => {
                return Err(refuse_at(
                    id,
                    Unserved::Contract("`crashes none` beside a `crashes Cause` clause"),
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
                return Err(refuse_at(
                    id,
                    Unserved::Contract("boundary requirement with an open crash ceiling"),
                ));
            }
            (Declarer::Machine { .. }, false) => CrashCeiling::Inferred,
            // generics.md, "Requirements and conformance evidence": on a
            // bodyless requirement "omitted `crashes` defers to its published
            // routes", the selected member's, while `crashes none` admits
            // only crash-free members.
            (Declarer::Requirement { .. }, false)
            | (
                Declarer::Schema {
                    is_boundary: false, ..
                },
                false,
            ) => CrashCeiling::Inferred,
            (Declarer::RuntimeCallable { .. }, false) => {
                return Err(refuse_at(
                    id,
                    Unserved::Contract("runtime callable with an open crash ceiling"),
                ));
            }
        };
        let authored = requires.clone();
        let requires = canonical::clauses(requires, Repeated::Merge, id)?;
        // Each clause's text follows it into canonical order. A repeated
        // clause was refused above, so each canonical clause is exactly one
        // authored clause.
        let requires_text = requires
            .iter()
            .map(|clause| {
                authored
                    .iter()
                    .position(|candidate| candidate == clause)
                    .and_then(|position| requires_text.get(position).cloned())
                    .unwrap_or_default()
            })
            .collect();
        if let Some(machine) = self.reading_template.take() {
            let body = self.template_body(id, &required, machine)?;
            self.template_bodies.push((id, body));
        }
        let names = MachineNames {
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
                membership_ensures,
                content_ensures,
                requires,
                ensures,
                reaches: crate::Ceiling::Inferred,
                // The declaration's own reader states this axis: a machine
                // and a requirement keep their `invokes` rows in different
                // tables and read omission differently.
                invokes: crate::Ceiling::Inferred,
                crashes,
                // A requirement's termination is its selected member's to
                // keep; a machine's is read from its plan by its caller.
                termination: Termination::Silent,
                ranking: None,
            },
            names,
        ))
    }

    /// A requirement publishes its authored promise even when the selected
    /// body omits the clause (termination.md). Conditional promises need
    /// their actual premise evidence; existing body checks prove a bare promise.
    pub(super) fn requirement_termination(
        &self,
        id: MachineId,
        requirement: &StateSignature,
    ) -> Checked<Termination> {
        match &requirement.termination_guarantee {
            TerminationGuarantee::NoGuarantee => Ok(Termination::Silent),
            TerminationGuarantee::Terminates { premises } if premises.is_empty() => {
                Ok(Termination::Promised)
            }
            TerminationGuarantee::Terminates { .. } => Err(refuse_at(
                id,
                Unserved::Contract("requirement termination needs its actual progress premises"),
            )),
        }
    }

    /// Read only the published promise here. The body reader retains the
    /// separately resolved private witness after its formal slots exist.
    pub(super) fn termination(&self, id: MachineId, machine: &Machine) -> Checked<Termination> {
        let plan = &machine.termination_plan;
        let promised = match &plan.interface {
            TerminationInterface::InternalDerived
            | TerminationInterface::Published(TerminationGuarantee::NoGuarantee) => false,
            TerminationInterface::Published(TerminationGuarantee::Terminates { premises }) => {
                // termination.md, "Opaque progress profiles": a premise
                // attaches a provider's progress profile to a subject.
                if !premises.is_empty() {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("termination under a progress premise"),
                    ));
                }
                true
            }
        };
        Ok(if promised {
            Termination::Promised
        } else {
            Termination::Silent
        })
    }

    /// Whether a clause states nothing: it is the Boolean literal `true`,
    /// or static type propositions decide it as true (`clause_truth`).
    ///
    /// A `requires` conjunct they decide as false is rejected: the type
    /// arguments are outside what the declaration admits (generics.md,
    /// "Integer carrier constraints": "Failure rejects the domain
    /// application"), whatever value is given. A generic check form's own
    /// premise decided false, and a guarantee decided false, are refused:
    /// the machine could never be entered or return, and nothing about its
    /// body would mean anything.
    ///
    /// A conjunct left open by a rigid type parameter is an obligation the
    /// generic body calling with it does not establish: its own premises
    /// (`assume_premises`) do not say it. It is rejected, a distinct
    /// obligation from any value predicate beside it. A generic check form's
    /// own premise left open is one `assume_premises` could not take, and is
    /// refused by name.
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
        let mut conjuncts = vec![expression];
        let mut stated = Vec::new();
        while let Some(conjunct) = conjuncts.pop() {
            if conjunct.is_valid()
                && let ExpressionNode::Binary(binary) = table.expression(conjunct)
                && binary.operator == BinaryOperator::And
                && self.clause_truth(conjunct).is_none()
            {
                conjuncts.push(binary.right);
                conjuncts.push(binary.left);
                continue;
            }
            stated.push(conjunct);
        }
        let mut nothing = true;
        for conjunct in stated {
            let text = || table.display_name(conjunct);
            let at = || crate::SourceOrigin::of(table.source_span(conjunct));
            match self.clause_truth(conjunct) {
                Some(TypeTruth::Known(true)) => {}
                Some(TypeTruth::Known(false)) if requirement && !self.premise_reading => {
                    return Err(crate::reject(
                        id,
                        at(),
                        format!(
                            "the type arguments of this application do not meet its \
                             requirement `{}`: an application outside what its declaration \
                             admits is rejected, whatever value it is given",
                            text()
                        ),
                    ));
                }
                Some(TypeTruth::Known(false)) => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("type equation that is false for this application"),
                    ));
                }
                Some(TypeTruth::Open) if requirement && !self.premise_reading => {
                    return Err(crate::reject(
                        id,
                        at(),
                        format!(
                            "the generic body does not establish the requirement `{}` for its \
                             type parameter: its own requirements do not state that integer \
                             carrier family",
                            text()
                        ),
                    ));
                }
                Some(TypeTruth::Open) if requirement => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("integer carrier premise that is not a conjunction"),
                    ));
                }
                Some(TypeTruth::Open) => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract(crate::read::types::OPEN_CARRIER_FAMILY),
                    ));
                }
                None => nothing = false,
            }
        }
        Ok(nothing)
    }

    /// A slice formal carries its borrowed descriptor. A loan of a stored
    /// value uses the referent's carrier. The executable signature and calling
    /// ABI use this same choice when they read the formal's type. A slice in
    /// a domain (`@[u8] in Path`) is still a slice: the domain is displayed
    /// on the referent, and a reference's domains are its referent's
    /// (`source_byte_view`).
    pub(in crate::read) fn borrowed_formal_carrier(
        &self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        referee: TypeReferenceHandle,
    ) -> Checked<(TypeReferenceHandle, BorrowedReferent)> {
        if self
            .source_scope
            .slice_application(self.typed, reference)
            .map_err(|reason| refuse_at(machine, Unserved::Type(reason)))?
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
        // A byte view in a domain is served on a formal: the signature
        // states the domain's predicate of the formal's bytes as an entry
        // requirement (`signature_predicates`), so every call owes it of the
        // view it passes and the body may rely on it.
        if referent == BorrowedReferent::Slice
            && let Some(value) = self.view_type_with_formal_access(machine, carrier, true)?
        {
            return Ok(value);
        }
        self.value_type(machine, carrier)
    }

    /// A formal's type, whether it is `[erased]`, and the reference it is
    /// passed by. An erased formal is scalar: an erased record travels in
    /// Terminal Psi's proof-term lane (`erased_proof_formals`), which a later
    /// slice serves.
    ///
    /// A formal of type `@T` or `@mutable T` is read as its referent type `T`
    /// with the reference beside it (`Borrowed`), for a builtin scalar or a
    /// plain record `T`. Stage 01 marks `x: @mutable T` mutable for the
    /// reference's exclusivity; that is the reference's access, not a `mutable`
    /// binding. The outer reference lifetime is retained separately from
    /// the referent's regions. A `@write T` formal remains unsupported.
    ///
    /// A `mutable` formal that holds its own value is read like any other: the
    /// binding mode says only that the body may assign and store into its
    /// own copy (`mutable_formal`), so it changes nothing a caller sees.
    /// Two kinds stay refused by name: an `[erased]` one, which names a
    /// term and has no storage to assign, and one of a type parameter,
    /// whose replaced value no slice disposes of yet.
    pub(in crate::read) fn formal(
        &mut self,
        id: MachineId,
        formal: &StateParameter,
    ) -> Checked<(ValueType, bool, Option<crate::body::Borrowed>)> {
        if !formal.symbol.is_valid() {
            return Err(refuse_at(
                id,
                Unserved::Spelling("parameter without a symbol"),
            ));
        }
        if formal.is_const {
            return Err(refuse_at(id, Unserved::Parameter("const parameter")));
        }
        let reference = match formal.type_reference.is_valid().then(|| {
            self.typed
                .type_reference_table
                .type_reference(formal.type_reference)
        }) {
            Some(TypeReferenceNode::Reference {
                referee, access, ..
            }) => Some((*referee, *access)),
            _ => None,
        };
        let erased = match formal.relevance {
            language_core::BindingRelevance::Relevant => false,
            language_core::BindingRelevance::Erased => true,
        };
        let Some((referee, access)) = reference else {
            // A machine that runs carries such evidence as an erased witness
            // nothing reads; what the evidence is, the mathematical
            // signature checks (`families::evidence_witness`).
            if erased && !self.mathematical && self.names_indexed_data(formal.type_reference) {
                if let Some(&owner) = self.symbols.get(id) {
                    self.complete_index_operators(id, owner, formal.type_reference)?;
                }
                return Ok((crate::read::families::evidence_witness(), true, None));
            }
            let value_type = self.value_type(id, formal.type_reference)?;
            if formal.is_mutable {
                let unserved = |what| Err(refuse_at(id, Unserved::Parameter(what)));
                if erased {
                    return unserved("mutable erased parameter");
                }
                if matches!(value_type, ValueType::Rigid(_)) {
                    return unserved("mutable parameter of a type parameter");
                }
            }
            if erased && value_type.policy().is_some() {
                return Err(refuse_at(
                    id,
                    Unserved::Parameter("erased parameter of a policy-qualified type"),
                ));
            }
            // An erased value of data indexed by values is evidence that
            // the mathematical signature reads (`families`).
            let evidence = self.mathematical
                && (self.family_of(value_type).is_some()
                    || self
                        .symbols
                        .get(id)
                        .and_then(|symbol| self.typed.machine_by_symbol(*symbol))
                        .is_some_and(|machine| self.in_named_law(machine)));
            if erased && value_type.scalar().is_none() && !evidence {
                return Err(refuse_at(
                    id,
                    Unserved::Parameter("erased parameter of a data type"),
                ));
            }
            return Ok((value_type, erased, None));
        };
        let unserved = |what| Err(refuse_at(id, Unserved::Parameter(what)));
        if erased {
            return unserved("erased reference parameter");
        }
        let (carrier, referent) =
            self.borrowed_formal_carrier(id, formal.type_reference, referee)?;
        // Retain the outer loan itself, independently of nested views in
        // its referent. A returned reference cannot borrow only a pointer
        // word or substitute a referent's nested lifetime for this one.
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
        // Stage 01 sets `is_mutable` for an exclusive reference; a shared
        // one marked mutable would be a `mutable` binding of the carrier.
        if access == language_core::ReferenceAccess::Shared
            && formal.is_mutable
            && referent != BorrowedReferent::Slice
        {
            return unserved("mutable binding of a shared reference");
        }
        let value_type = self.formal_value_type(id, carrier, referent)?;
        // Incoming data is already established, whether lent shared or
        // exclusively. Stores through an exclusive loan owe the same data
        // clauses as owned stores; the existing storage windows require
        // restoration at normal handback. No predicate is waived here.
        let home = match value_type {
            ValueType::Rigid(_) => None,
            ValueType::Scalar(_, qualification) if qualification.policy.is_some() => {
                return unserved("reference to a policy-qualified integer");
            }
            ValueType::Record(_, _, _) => None,
            ValueType::Scalar(scalar, _) => Some(
                Some(self.typed.normalized_type_identity_text(match scalar {
                    semantic_vocabulary::ScalarType::Integer(integer)
                        if matches!(
                            integer.width(),
                            Some(semantic_vocabulary::IntegerWidth::Parameter(_))
                        ) =>
                    {
                        carrier
                    }
                    _ => self.plain_scalar_reference(id, scalar)?,
                }))
                .filter(|identity| !identity.is_empty())
                .ok_or_else(|| {
                    refuse_at(id, Unserved::Spelling("referent type without an identity"))
                })?,
            ),
        };
        let outer = match ordinary_region {
            Some(region) => region,
            None => *self
                .region_tuple(value_type.regions())
                .first()
                .ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Parameter("view without its outer loan region"),
                    )
                })?,
        };
        let regions = self.intern_regions(vec![outer]);
        Ok((
            value_type,
            false,
            Some(crate::body::Borrowed {
                position: 0,
                access,
                referent,
                regions,
                home,
            }),
        ))
    }
}
