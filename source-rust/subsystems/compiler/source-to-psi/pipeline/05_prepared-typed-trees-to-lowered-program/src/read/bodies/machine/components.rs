use super::*;

impl<'t> Program<'t> {
    pub(crate) fn prepare_call_components(
        &mut self,
        bodies: &arena::IdTable<MachineId, Body>,
        runtime_entry: Option<MachineId>,
    ) -> Checked<crate::components::Components> {
        self.settle_callback_termination_signatures(bodies)?;
        let typed = self.typed;
        let symbols = &self.symbols;
        let describe = |machine: MachineId| {
            let symbol = symbols
                .get(machine)
                .copied()
                .filter(|symbol| symbol.is_valid())?;
            let at = typed.symbols.symbol_source_span(symbol).map_or(
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                crate::SourceOrigin::of,
            );
            Some((typed.symbols.display_path(symbol, "::"), at))
        };
        crate::prepare_call_components(
            bodies,
            &mut self.signatures,
            &self.theorem_parameters,
            self.machine_rows
                .iter()
                .map(|(machine, row)| (machine, row.context.const_scope.as_slice())),
            self.publication,
            runtime_entry,
            &describe,
        )
    }

    pub(super) fn boundary_conformer_call_refusal(
        &self,
        id: MachineId,
        machine: &Machine,
        requirement: SymbolHandle,
        formation: &str,
    ) -> terminal_check_tables::Refusal {
        let mut refusal = refuse_at(
            id,
            Unserved::Machine("a boundary conformer is callable only through its provider slot"),
        );
        let active = if self
            .typed
            .symbols
            .symbols()
            .nodes()
            .is_valid(self.lifetime_owner)
        {
            self.typed.symbols.display_path(self.lifetime_owner, "::")
        } else {
            "no active source declaration".to_owned()
        };
        refusal.detail.push_str(&format!(
            "; declaration `{}` ({:?}); requirement `{}`; {formation}; active source `{active}`; declared at {:?}",
            self.typed.symbols.display_path(machine.symbol, "::"),
            machine.symbol,
            self.typed.symbols.display_path(requirement, "::"),
            self.declared_at(machine.symbol),
        ));
        refusal
    }

    pub(in crate::read) fn unapplied_map_body(&self, symbol: SymbolHandle) -> bool {
        self.typed
            .owned_conformance_realization(symbol)
            .is_some_and(|(owner, _)| {
                !owner.type_parameters.is_empty() || !owner.lifetime_parameters.is_empty()
            })
    }

    /// A conformance with type or const parameters has no closed runtime body
    /// until Stage 04 specializes a capture for its arguments. A conformance
    /// parameterized only by lifetimes already owns its executable body.
    pub(in crate::read) fn unapplied_type_map_body(&self, symbol: SymbolHandle) -> bool {
        self.typed
            .owned_conformance_realization(symbol)
            .is_some_and(|(owner, _)| !owner.type_parameters.is_empty())
    }

    /// A universal body already knows which map supplies a lexical sibling.
    /// The sibling receives exactly the map binders present at this call.
    pub(in crate::read) fn shares_enclosing_map(
        &self,
        caller: MachineId,
        member: SymbolHandle,
    ) -> bool {
        self.rigid
            && self
                .symbols
                .get(caller)
                .and_then(|caller| self.typed.enclosing_source_conformance(*caller))
                .zip(self.typed.enclosing_source_conformance(member))
                .is_some_and(|(source, selected)| {
                    !source.type_parameters.is_empty() && source.symbol == selected.symbol
                })
    }

    pub(in crate::read) fn is_generic_template(&self, machine: &Machine) -> bool {
        crate::is_generic_template(self.typed, machine)
    }

    pub(in crate::read) fn generic_parameters(
        &self,
        id: MachineId,
        machine: &Machine,
    ) -> Checked<Vec<&'t crate::source_state::data::TypeParameter>> {
        let own = self.typed.machine_type_parameters(machine);
        let unserved = |what| refuse_at(id, Unserved::Machine(what));
        if own.is_empty() != machine.type_parameters.is_empty() {
            return Err(unserved("type parameter span"));
        }
        let Some(owner) = self.typed.enclosing_source_conformance(machine.symbol) else {
            return Ok(own.into_iter().collect());
        };
        let enclosing = self.typed.conformance_type_parameters(owner);
        if enclosing.is_empty() != owner.type_parameters.is_empty()
            || enclosing.iter().any(|parameter| {
                !crate::read::type_parameters::can_check_implementation_parameter(
                    self.typed, parameter,
                )
            })
        {
            return Err(unserved(
                "generic map body needs its complete eligible telescope",
            ));
        }
        Ok(enclosing.into_iter().chain(own).collect())
    }

    pub(super) fn generic_scope(
        &mut self,
        id: MachineId,
        machine: &'t Machine,
    ) -> Checked<Vec<(SymbolHandle, ValueType)>> {
        let parameters = self.generic_parameters(id, machine)?;
        if !self.mathematical {
            return Ok(crate::read::type_parameters::rigid_type_scope(parameters));
        }
        let named_law = self.in_named_law(machine);
        let mut scope = Vec::new();
        for parameter in parameters {
            use crate::source_state::data::TypeParameterKind;
            let carrier = match parameter.kind {
                TypeParameterKind::Type => true,
                TypeParameterKind::Value { type_reference } if named_law => self
                    .typed
                    .mathematical_sort_argument(type_reference)
                    .is_some(),
                _ => false,
            };
            if !carrier {
                continue;
            }
            let symbol = parameter.symbol;
            let position = self
                .mathematical_type_binders
                .iter()
                .position(|known| *known == symbol)
                .unwrap_or_else(|| {
                    let position = self.mathematical_type_binders.len();
                    self.mathematical_type_binders.push(symbol);
                    position
                });
            let rigid = u32::try_from(position).map_err(|_| {
                refuse_at(
                    id,
                    Unserved::Machine("too many mathematical type parameters"),
                )
            })?;
            scope.push((
                symbol,
                ValueType::Rigid(terminal_check_tables::values::RigidType(rigid)),
            ));
        }
        Ok(scope)
    }

    /// A helper with no written input requirement can use what every caller
    /// guarantees. A written `requires true` must still support every input.
    /// Its declaration marker survives when normalization removes the literal
    /// fact; an empty clause list alone cannot distinguish the two contracts.
    /// Every subject declaration is read; a callable used as a value or an
    /// unserved selection refuses the whole route. Only direct calls remain
    /// for those helpers. A reached dependency need not include every caller,
    /// so its helpers and static requirement implementations keep their envelope.
    pub(crate) fn private_input_contracts(
        &self,
        entry: Option<MachineId>,
        diagnostic: MachineId,
    ) -> Checked<Vec<MachineId>> {
        let mut private = Vec::new();
        let mut fixed = self.symbols.map(|_, _| false);
        for id in entry
            .iter()
            .chain(
                self.fixed_contracts
                    .iter()
                    .map(crate::read::FixedContract::machine),
            )
            .chain(&self.requirements)
            .chain(
                self.selections
                    .iter()
                    .map(|selection| &selection.implementation),
            )
        {
            *fixed.get_mut(*id).ok_or_else(|| {
                refuse_at(*id, Unserved::Machine("input boundary without a machine"))
            })? = true;
        }
        let mut subjects = self.symbols.map(|_, _| false);
        for &id in &self.subject_machines {
            *subjects.get_mut(id).ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Machine("verification subject without a machine"),
                )
            })? = true;
        }
        // A nested helper can be named only from its declaring machine's
        // scope. An unchecked dependency body can hide a caller there, so
        // mark every lexical scope that still contains a deferred body.
        let witness_subjects = match &self.local_summary_scope {
            Some(crate::read::LocalSummaryScope::Witness(subjects)) => Some(subjects.as_slice()),
            _ => None,
        };
        let incomplete_scopes = &self.shared.incomplete_scopes;
        for (id, symbol) in self.symbols.iter() {
            if fixed.get(id) == Some(&true) {
                continue;
            }
            let Some(machine) = self.typed.machine_by_symbol(*symbol) else {
                continue;
            };
            let is_subject = subjects.get(id) == Some(&true)
                || match witness_subjects {
                    Some(scope_subjects) => crate::source_state::source_subjects::contains(
                        self.typed,
                        *symbol,
                        scope_subjects,
                        self.purpose,
                    )
                    .map_err(|reason| refuse_at(id, Unserved::Declaration(reason)))?,
                    None => false,
                };
            if !is_subject {
                let scope = self.typed.symbols.get(*symbol).parent;
                if incomplete_scopes.contains_key(&scope)
                    || self
                        .typed
                        .machine_by_symbol(scope)
                        .is_none_or(|owner| owner.body_status != MachineBodyStatus::Complete)
                {
                    continue;
                }
            }
            let contracts = span(
                |span| self.typed.signature_contracts.span(span),
                machine.contracts,
                id,
                "contract span",
            )?;
            if !machine.is_public
                && self
                    .typed
                    .owned_conformance_realization(self.typed.lifetime_declaration_owner(*symbol))
                    .is_none()
                && machine.satisfies.is_empty()
                && !contracts.iter().any(|clause| {
                    clause.kind == SignatureContractKind::Requires
                        && clause.keyword_source_span.is_some()
                })
            {
                private.push(id);
            }
        }
        // Build/preparation code and declaration sidecars can refer to a
        // subject helper without becoming one of this module's callers.
        // Any such use keeps the input boundary open. A reached subset is
        // never mistaken for the helper's complete possible-use set.
        if private.is_empty() {
            return Ok(private);
        }
        let mut targets = Vec::with_capacity(private.len() * 2);
        for id in &private {
            let symbol = *terminal_check_tables::row(&self.symbols, *id, *id, Construct::Machine)?;
            targets.push(symbol);
            let (_, state) = self.declaration(*id, symbol)?;
            targets.push(state.symbol);
        }
        let invalid = || {
            refuse_at(
                diagnostic,
                Unserved::Machine("private input use with an invalid symbol"),
            )
        };
        if targets.iter().any(|symbol| !symbol.is_valid()) {
            return Err(invalid());
        }
        // A conformance witness checks only one implementation's refinement of
        // its requirement; sibling implementations that also call the same
        // private helper are checked in the main closure (which still enforces
        // `referenced_outside`) and in their own witnesses.
        if witness_subjects.is_some() {
            return Ok(private);
        }
        let lowered =
            crate::declare::references::LoweredSymbols::new(self.symbols.values().copied())
                .ok_or_else(invalid)?;
        // The closure and every witness of this program ask the same walk.
        let references = self.shared.declaration_references(self.typed);
        private.retain(|id| {
            let symbol = *self.symbols.get(*id).expect("candidate was read above");
            let state = self
                .declaration(*id, symbol)
                .expect("candidate declaration was checked")
                .1;
            [symbol, state.symbol]
                .iter()
                .all(|symbol| !references.referenced_outside(*symbol, &lowered))
        });
        Ok(private)
    }

    /// Prepare the bodies whose checked outcomes are available to this source
    /// unit. Public visibility does not move an exact local call across the
    /// unit boundary (state_contracts.md, "Local call summaries"). A
    /// dependency's public machines, abstract requirements and selected
    /// implementations still retain their separately checked interface
    /// contracts; a dependency's private helpers keep the summaries their own
    /// package's callers see when that package is checked as the subject. A
    /// private applied body can supply a result summary after its own returns
    /// have been checked.
    ///
    /// Scalar result inference currently adds ordinary contract clauses, so
    /// its roster remains private-only: stronger local facts must not silently
    /// become a public promise. That publication limitation does not restrict
    /// local outcome inference, which does not add a contract clause.
    pub(crate) fn local_summary_bodies(
        &self,
        entry: Option<MachineId>,
    ) -> Checked<LocalSummaryBodies> {
        let mut boundary = self.symbols.map(|_, _| (false, false));
        for id in entry.iter().chain(&self.requirements).chain(
            self.selections
                .iter()
                .map(|selection| &selection.implementation),
        ) {
            *boundary.get_mut(*id).ok_or_else(|| {
                refuse_at(
                    *id,
                    Unserved::Machine("local summary boundary without a machine"),
                )
            })? = (true, true);
        }
        for contract in &self.fixed_contracts {
            let id = *contract.machine();
            let current = boundary.get_mut(id).ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Machine("local contract boundary without a machine"),
                )
            })?;
            current.0 = true;
            current.1 |= matches!(contract, crate::read::FixedContract::Interface(_));
        }
        let mut local = LocalSummaryBodies {
            outcomes: Vec::with_capacity(self.subject_machines.len()),
            result_contracts: Vec::with_capacity(self.subject_machines.len()),
        };
        let mut complete_subject = self.symbols.map(|_, _| false);
        for &id in &self.subject_machines {
            *complete_subject.get_mut(id).ok_or_else(|| {
                refuse_at(id, Unserved::Machine("local subject without a machine"))
            })? = true;
        }
        for (id, &symbol) in self.symbols.iter() {
            let &(outcome_boundary, result_boundary) = boundary.get(id).ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Machine("local body without a contract boundary"),
                )
            })?;
            if outcome_boundary && result_boundary {
                continue;
            }
            let complete = complete_subject.get(id) == Some(&true);
            let local_subject = match &self.local_summary_scope {
                Some(scope) if !complete => crate::source_state::source_subjects::contains(
                    self.typed,
                    symbol,
                    scope.subjects(),
                    self.purpose,
                )
                .map_err(|reason| refuse_at(id, Unserved::Declaration(reason)))?,
                _ => complete,
            };
            let Some(machine) = self.typed.machine_by_symbol(symbol) else {
                continue;
            };
            // A dependency's private helper can be called only from its own
            // package, so each of those calls is an exact checked call inside
            // the dependency's verification unit. Importing the package must
            // not change that membership: the app that reaches `codes` sees
            // the same summary of its private `read` as `omega --check` on
            // the package root does. The helper's body is read and checked in
            // this compilation, so its summary is still proved, not trusted.
            let dependency_helper = !local_subject
                && !machine.is_public
                && machine.body_is_present
                && machine.body_status == MachineBodyStatus::Complete;
            if !local_subject && !dependency_helper {
                continue;
            }
            // Application copies are private symbols even when their source
            // declaration is public or belongs to an implementation.
            let template = crate::template_of(self.typed, symbol);
            let declaration = self.required_machine(
                id,
                template.unwrap_or(symbol),
                "local body's originating declaration",
            )?;
            if machine.satisfies.is_empty()
                && declaration.satisfies.is_empty()
                && self
                    .typed
                    .owned_conformance_realization(
                        self.typed.lifetime_declaration_owner(declaration.symbol),
                    )
                    .is_none()
            {
                // A conformance witness reads the implementation's private
                // helpers as subjects of its own unit: the implementation's
                // nested `machine ok() -> i32 { 0i32 }` is an exact checked
                // call there (`wiki/spec/language/state_contracts.md`, "Local
                // call summaries"). The implementation itself keeps its
                // requirement's contract, excluded above.
                let witness_subject = complete
                    || dependency_helper
                    || matches!(
                        self.local_summary_scope,
                        Some(crate::read::LocalSummaryScope::Witness(_))
                    );
                let outcome_subject = witness_subject;
                if !outcome_boundary && outcome_subject && template.is_none() {
                    local.outcomes.push(id);
                }
                let application = template.is_some()
                    || self.applied.binary_search_by_key(&id, |row| row.0).is_ok();
                if !result_boundary
                    && !machine.is_public
                    && !declaration.is_public
                    && (witness_subject
                        || (application
                            && machine.body_is_present
                            && machine.body_status == MachineBodyStatus::Complete))
                {
                    local.result_contracts.push(id);
                }
            }
        }
        Ok(local)
    }
}
