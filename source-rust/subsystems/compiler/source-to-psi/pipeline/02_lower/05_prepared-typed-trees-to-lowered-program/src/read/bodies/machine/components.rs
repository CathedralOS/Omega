use super::*;
use crate::publication::identity as foreign;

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
        // conformances.md, "Binding a machine to a requirement": a declared
        // conformer of a boundary requirement cannot be called by name at all.
        let mut refusal = crate::reject(
            id,
            self.declared_at(machine.symbol),
            "a boundary conformer is callable only through its provider slot",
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
        if own.is_empty() != machine.type_parameters.is_empty() {
            return Err(foreign(id, "type parameter span"));
        }
        let Some(owner) = self.typed.enclosing_source_conformance(machine.symbol) else {
            return Ok(own.into_iter().collect());
        };
        let enclosing = self.typed.conformance_type_parameters(owner);
        if enclosing.is_empty() != owner.type_parameters.is_empty() {
            return Err(foreign(id, "conformance type parameter span"));
        }
        if enclosing.iter().any(|parameter| {
            !crate::read::type_parameters::can_check_implementation_parameter(self.typed, parameter)
        }) {
            return Err(refuse_at(
                id,
                Unserved::Machine("generic map body needs its complete eligible telescope"),
            ));
        }
        let mut combined = Vec::with_capacity(enclosing.len() + own.len());
        combined.extend(enclosing);
        combined.extend(own);
        Ok(combined)
    }

    pub(super) fn generic_scope(
        &mut self,
        id: MachineId,
        machine: &'t Machine,
    ) -> Checked<Vec<(SymbolHandle, ValueType)>> {
        let parameters = self.generic_parameters(id, machine)?;
        if parameters.is_empty() {
            return Ok(Vec::new());
        }
        if !self.mathematical {
            return Ok(crate::read::type_parameters::rigid_type_scope(parameters));
        }
        let named_law = self.in_named_law(machine);
        let mut scope = Vec::with_capacity(parameters.len());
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
            let rigid = u32::try_from(position)
                .map_err(|_| foreign(id, "too many mathematical type parameters"))?;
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
    ) -> Checked<(Vec<MachineId>, Vec<MachineId>)> {
        let mut private = Vec::new();
        let mut private_helpers = Vec::new();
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
            *fixed
                .get_mut(*id)
                .ok_or_else(|| foreign(*id, "input boundary without a machine"))? = true;
        }
        let mut subjects = self.symbols.map(|_, _| false);
        for &id in &self.subject_machines {
            *subjects
                .get_mut(id)
                .ok_or_else(|| foreign(id, "verification subject without a machine"))? = true;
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
                    .map_err(|reason| foreign(id, reason))?,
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
            {
                private_helpers.push(id);
                if !contracts.iter().any(|clause| {
                    clause.kind == SignatureContractKind::Requires
                        && clause.keyword_source_span.is_some()
                }) {
                    private.push(id);
                }
            }
        }
        // Build/preparation code and declaration sidecars can refer to a
        // subject helper without becoming one of this module's callers.
        // Any such use keeps the input boundary open. A reached subset is
        // never mistaken for the helper's complete possible-use set.
        if private_helpers.is_empty() {
            return Ok((private, private_helpers));
        }
        let invalid = || foreign(diagnostic, "private input use with an invalid symbol");
        // A conformance witness checks only one implementation's refinement of
        // its requirement; sibling implementations that also call the same
        // private helper are checked in the main closure (which still enforces
        // `referenced_outside`) and in their own witnesses.
        if witness_subjects.is_some() {
            let mut any_invalid = false;
            for id in &private_helpers {
                let symbol =
                    *terminal_check_tables::row(&self.symbols, *id, *id, Construct::Machine)?;
                let (_, state) = self.declaration(*id, symbol)?;
                if !symbol.is_valid() || !state.symbol.is_valid() {
                    any_invalid = true;
                }
            }
            if any_invalid {
                return Err(invalid());
            }
            if !private_helpers.windows(2).all(|pair| pair[0] < pair[1]) {
                private_helpers.sort_unstable();
                private_helpers.dedup();
            }
            return Ok((private, private_helpers));
        }
        let mut targets = Vec::with_capacity(private_helpers.len() * 2);
        let mut any_invalid = false;
        for id in &private_helpers {
            let symbol = *terminal_check_tables::row(&self.symbols, *id, *id, Construct::Machine)?;
            let (_, state) = self.declaration(*id, symbol)?;
            if !symbol.is_valid() || !state.symbol.is_valid() {
                any_invalid = true;
            }
            targets.push(symbol);
            targets.push(state.symbol);
        }
        if any_invalid {
            return Err(invalid());
        }
        let sym_key = |symbol: SymbolHandle| (symbol.generation(), symbol.arena_index());
        let mut lowered_root_keys: Vec<(u32, u32)> =
            self.symbols.values().copied().map(sym_key).collect();
        if lowered_root_keys.len() > 1 {
            lowered_root_keys.sort_unstable();
            lowered_root_keys.dedup();
        }
        let has_root =
            |symbol: SymbolHandle| lowered_root_keys.binary_search(&sym_key(symbol)).is_ok();
        let mut lowered_symbols: Vec<SymbolHandle> = self.symbols.values().copied().collect();
        for machine in self.typed.machines() {
            if machine.is_public || has_root(machine.symbol) {
                continue;
            }
            let mut scope = self.typed.symbols.get(machine.symbol).parent;
            while scope.is_valid() {
                if incomplete_scopes.contains_key(&scope) {
                    break;
                }
                if let Some(owner) = self.typed.machine_by_symbol(scope) {
                    if owner.body_status != MachineBodyStatus::Complete {
                        break;
                    }
                    if has_root(scope) {
                        lowered_symbols.push(machine.symbol);
                        break;
                    }
                }
                let parent = self.typed.symbols.get(scope).parent;
                if parent == scope {
                    break;
                }
                scope = parent;
            }
        }
        let lowered =
            crate::declare::references::LoweredSymbols::new(lowered_symbols).ok_or_else(invalid)?;
        let referenced_outside =
            crate::declare::references::DeclarationReferences::targets_referenced_outside(
                self.typed, &targets, &lowered,
            );
        if referenced_outside.is_empty() {
            if !private_helpers.windows(2).all(|pair| pair[0] < pair[1]) {
                private_helpers.sort_unstable();
                private_helpers.dedup();
            }
            return Ok((private, private_helpers));
        }
        private_helpers.retain(|id| {
            let symbol = *self.symbols.get(*id).expect("candidate was read above");
            let state = self
                .declaration(*id, symbol)
                .expect("candidate declaration was checked")
                .1;
            [symbol, state.symbol]
                .iter()
                .all(|symbol| referenced_outside.binary_search(&sym_key(*symbol)).is_err())
        });
        if !private_helpers.windows(2).all(|pair| pair[0] < pair[1]) {
            private_helpers.sort_unstable();
            private_helpers.dedup();
        }
        private.retain(|id| private_helpers.binary_search(id).is_ok());
        Ok((private, private_helpers))
    }

    /// Select exact local calls whose bodies contribute to operational outcome analysis.
    pub(crate) fn local_outcome_bodies(&self, entry: Option<MachineId>) -> Checked<Vec<MachineId>> {
        let mut boundary = self.symbols.map(|_, _| false);
        for id in entry.iter().chain(&self.requirements).chain(
            self.selections
                .iter()
                .map(|selection| &selection.implementation),
        ) {
            *boundary
                .get_mut(*id)
                .ok_or_else(|| foreign(*id, "local summary boundary without a machine"))? = true;
        }
        for contract in &self.fixed_contracts {
            let id = *contract.machine();
            *boundary
                .get_mut(id)
                .ok_or_else(|| foreign(id, "local contract boundary without a machine"))? = true;
        }
        let mut outcomes = Vec::with_capacity(self.subject_machines.len());
        let mut complete_subject = self.symbols.map(|_, _| false);
        for &id in &self.subject_machines {
            *complete_subject
                .get_mut(id)
                .ok_or_else(|| foreign(id, "local subject without a machine"))? = true;
        }
        for (id, &symbol) in self.symbols.iter() {
            let is_boundary = boundary
                .get(id)
                .ok_or_else(|| foreign(id, "local body without a contract boundary"))?;
            if *is_boundary {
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
                .map_err(|reason| foreign(id, reason))?,
                _ => complete,
            };
            let Some(machine) = self.typed.machine_by_symbol(symbol) else {
                continue;
            };
            // A checked private dependency body has the same operational
            // outcomes here as when the dependency is checked on its own.
            let dependency_helper = !local_subject
                && !machine.is_public
                && machine.body_is_present
                && machine.body_status == MachineBodyStatus::Complete;
            if !local_subject && !dependency_helper {
                continue;
            }
            if !machine.satisfies.is_empty()
                || crate::template_of(self.typed, symbol).is_some()
                || self
                    .typed
                    .owned_conformance_realization(self.typed.lifetime_declaration_owner(symbol))
                    .is_some()
            {
                continue;
            }
            if complete
                || dependency_helper
                || matches!(
                    self.local_summary_scope,
                    Some(crate::read::LocalSummaryScope::Witness(_))
                )
            {
                outcomes.push(id);
            }
        }
        Ok(outcomes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;

    #[test]
    fn boundary_conformer_call_refusal_reports_violation() {
        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let syms = symbols.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("impl_fn")),
                (SymbolKind::Machine, SymbolNameRef::Static("req_fn")),
            ],
        );
        let typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("nonzero machine id");
        let machine = Machine {
            symbol: syms.handle_at(0),
            ..Default::default()
        };
        let refusal = program.boundary_conformer_call_refusal(
            id,
            &machine,
            syms.handle_at(1),
            "named callee admission",
        );
        assert_eq!(refusal.reason, RefusalReason::Violation);
        assert!(
            refusal
                .detail
                .contains("a boundary conformer is callable only through its provider slot")
        );
    }
}
