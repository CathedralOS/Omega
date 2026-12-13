use super::*;
use crate::publication::identity as foreign;

impl<'t> Program<'t> {
    /// The member's body contract is an independent obligation of the
    /// refinement witness. Its identity is excluded from named-call lookup,
    /// so a recursive call cannot discover an unadvertised direct entry.
    pub fn implementation(
        &mut self,
        symbol: SymbolHandle,
        declaring_trait: SymbolHandle,
        requirement: SymbolHandle,
    ) -> Checked<MachineId> {
        self.requirement_body(
            symbol,
            declaring_trait,
            requirement,
            Reading::Implementation,
        )
    }

    /// Root the machine identified by an exact supply. An owning boundary
    /// conformer exposes its required entry. A row selecting a plain machine
    /// uses its own entry and owes a separate refinement witness.
    pub fn provider(
        &mut self,
        symbol: SymbolHandle,
        declaring_trait: SymbolHandle,
        requirement: SymbolHandle,
    ) -> Checked<MachineId> {
        self.requirement_body(symbol, declaring_trait, requirement, Reading::Provider)
    }

    pub(super) fn requirement_body(
        &mut self,
        symbol: SymbolHandle,
        declaring_trait: SymbolHandle,
        requirement: SymbolHandle,
        reading: Reading,
    ) -> Checked<MachineId> {
        let id = self.next_identity()?;
        if self.type_purpose == crate::read::storage_metadata::TypePurpose::StorageDescription {
            return Err(foreign(id, "machine admission after storage metadata"));
        }
        let (machine, _) = self.declaration(id, symbol)?;
        let bound = self
            .conformer_requirement(id, machine)?
            .map(|(owner, required)| (owner, required.symbol));
        if let Some((owner, required)) = bound
            && (owner != declaring_trait || !self.applies_requirement(required, requirement))
        {
            return Err(foreign(
                id,
                "conformance witness cannot rebind a declared requirement",
            ));
        }
        if bound.is_some() {
            if matches!(reading, Reading::Provider)
                && symbol.is_valid()
                && let Some(&known) = self
                    .machines_by_symbol
                    .get(&(symbol.arena_index() as usize))
                    .and_then(|candidates| {
                        candidates.iter().find(|&&known| {
                            Some(known) != self.implementation_body
                                && self.symbols.get(known) == Some(&symbol)
                                && self.row_is_read(known)
                        })
                    })
            {
                return Ok(known);
            }
            let own_witness = matches!(reading, Reading::Implementation);
            let id = self.read_machine(id, symbol, reading)?;
            if own_witness {
                self.implementation_body = Some(id);
            }
            Ok(id)
        } else if self.rigid && matches!(reading, Reading::Implementation) {
            let id = self.read_machine(id, symbol, reading)?;
            self.implementation_body = Some(id);
            Ok(id)
        } else {
            self.machine(symbol)
        }
    }

    /// Reads the signature of `symbol` as a new machine and records it,
    /// returning its identity; `diagnostic` locates a refusal made before
    /// the identity is reserved. The scope of whichever machine was being
    /// read is put back afterwards: a callee is discovered in the middle of
    /// its caller's body.
    pub(super) fn read_machine(
        &mut self,
        diagnostic: MachineId,
        symbol: SymbolHandle,
        reading: Reading,
    ) -> Checked<MachineId> {
        if self.type_purpose == crate::read::storage_metadata::TypePurpose::StorageDescription {
            return Err(foreign(
                diagnostic,
                "machine admission after storage metadata",
            ));
        }
        if self.unapplied_type_map_body(symbol)
            && !matches!(reading, Reading::GenericEntry)
            && !(self.rigid && matches!(&reading, Reading::Applied(_)))
            && !(self.rigid && matches!(reading, Reading::Implementation))
        {
            return Err(refuse_at(
                diagnostic,
                Unserved::Machine("generic map body needs its complete selected application"),
            ));
        }
        let id = self.read_row(symbol, |program, id| {
            program.machine_row(id, symbol, &reading)
        })?;
        if matches!(reading, Reading::GenericEntry | Reading::Alternative(_)) {
            let (machine, _) = self.declaration(id, symbol)?;
            let parameters = self.typed.machine_type_parameters(machine);
            if !parameters.is_empty()
                && parameters.iter().all(|parameter| {
                    matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Type
                            | crate::source_state::data::TypeParameterKind::Const { .. }
                            | crate::source_state::data::TypeParameterKind::Value { .. }
                    )
                })
            {
                // The signature scope holds every type slot in declaration order,
                // including the map arguments inherited by a private helper.
                let arguments =
                    terminal_check_tables::row(&self.machine_rows, id, id, Construct::Machine)?
                        .context
                        .scope
                        .iter()
                        .map(|(_, value)| *value)
                        .collect();
                self.register_application(id, arguments, None);
            }
        }
        self.closed_argument_requirements(id, symbol)?;
        Ok(id)
    }

    /// Reading a contract can discover another application before the caller
    /// finishes. Indexed densely by `MachineId` and by template `SymbolHandle`.
    pub(super) fn register_application(
        &mut self,
        machine: MachineId,
        arguments: Vec<ValueType>,
        caller: Option<MachineId>,
    ) {
        let symbol = self.symbols.get(machine).copied();
        self.applied.insert(machine, symbol, arguments, caller);
    }

    /// The rows of machine `id`, `symbol` read as `reading`.
    pub(super) fn machine_row(
        &mut self,
        id: MachineId,
        symbol: SymbolHandle,
        reading: &Reading,
    ) -> Checked<MachineRow> {
        let outer = std::mem::take(&mut self.scope);
        if self.rigid && matches!(reading, Reading::Applied(_)) {
            self.scope.extend(
                outer
                    .iter()
                    .copied()
                    .filter(|(_, value)| matches!(value, ValueType::Rigid(_))),
            );
        }
        let outer_source = self.source_scope.clone();
        if matches!(
            reading,
            Reading::Closed | Reading::Implementation | Reading::Provider
        ) {
            self.source_scope = Default::default();
        }
        if let Reading::Alternative(_) = reading
            && let Some(alternative) = &self.alternative
        {
            let (machine, _) = self.declaration(id, symbol)?;
            let bindings = self
                .typed
                .machine_type_parameters(machine)
                .iter()
                .zip(&alternative.arguments)
                .filter_map(|(parameter, argument)| match argument {
                    crate::read::AlternativeArgument::Written(reference)
                        if crate::source_state::domain::index_argument_is_closed(
                            self.typed, *reference,
                        ) =>
                    {
                        Some((parameter.symbol, *reference))
                    }
                    _ => None,
                })
                .collect();
            self.source_scope = self.extended_source_scope(bindings);
        }
        let outer_widths = std::mem::take(&mut self.const_scope);
        let outer_open_widths = std::mem::take(&mut self.open_widths);
        let outer_extents = std::mem::take(&mut self.open_extents);
        let outer_rigid_carriers = std::mem::take(&mut self.rigid_carriers);
        let outer_open_qualification = std::mem::take(&mut self.open_qualification_params);
        if matches!(reading, Reading::Applied(_)) && !outer_open_qualification.is_empty() {
            self.open_qualification_params
                .clone_from(&outer_open_qualification);
            let types = &self.typed.type_reference_table;
            let mut propagation_edges: Vec<(SymbolHandle, SymbolHandle)> = Vec::new();
            let mut current = Some(self.source_scope.as_ref());
            while let Some(scope_frame) = current {
                for &(binder, reference) in &scope_frame.substitutions {
                    if let Some(target) = unwrap_constrained_named_symbol(types, reference)
                        && target != binder
                    {
                        propagation_edges.push((target, binder));
                    }
                }
                current = scope_frame.parent.as_deref();
            }
            close_open_qualification_params(
                &mut self.open_qualification_params,
                &propagation_edges,
            );
        }
        // An elided lifetime in the signature is a fresh parameter of this
        // machine, which each call instantiates (`regions::Elision`). Reset
        // any count left by an earlier reading of the same template symbol.
        let previous_elisions = self
            .elided_lifetimes
            .get_mut(&(symbol.arena_index() as usize))
            .map(|count| std::mem::replace(count, 0));
        let elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Inputs(symbol),
        );
        let owner = std::mem::replace(&mut self.lifetime_owner, symbol);
        let read = self.signature(id, symbol, reading);
        self.lifetime_owner = owner;
        self.elision = elision;
        if let Some(count) = self
            .elided_lifetimes
            .get_mut(&(symbol.arena_index() as usize))
        {
            *count = (*count).max(previous_elisions.unwrap_or(0));
        }
        let scope = std::mem::replace(&mut self.scope, outer);
        let source_scope = std::mem::replace(&mut self.source_scope, outer_source);
        let widths = std::mem::replace(&mut self.const_scope, outer_widths);
        let open_widths = std::mem::replace(&mut self.open_widths, outer_open_widths);
        let open_extents = std::mem::replace(&mut self.open_extents, outer_extents);
        let rigid_carriers = std::mem::replace(&mut self.rigid_carriers, outer_rigid_carriers);
        let open_qualification_params = std::mem::replace(
            &mut self.open_qualification_params,
            outer_open_qualification,
        );
        let (signature, context) = read.map_err(|refusal| {
            let refusal = self.read_failure_at(refusal, symbol, "the signature");
            if self.collected.is_some()
                && !self
                    .refused_signatures
                    .iter()
                    .any(|(declaration, _)| *declaration == symbol)
            {
                self.refused_signatures.push((symbol, refusal.clone()));
            }
            refusal
        })?;
        self.admitted_declarations.include(symbol);
        if matches!(
            reading,
            Reading::GenericEntry | Reading::Alternative(_) | Reading::Applied(_)
        ) || (self.rigid && matches!(reading, Reading::Implementation))
        {
            let (machine, _) = self.declaration(id, symbol)?;
            // The signature already retained each logical parameter's contract
            // and header position. Only unresolved source binders belong here.
            let callable_parameters = self.typed.machine_callable_parameters(machine);
            let binders = self
                .generic_parameters(id, machine)?
                .into_iter()
                .chain(callable_parameters.iter())
                .filter(|parameter| {
                    !matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Proof { .. }
                    )
                })
                .filter(|parameter| {
                    // A closed type argument has no free binder in the checked machine.
                    !(matches!(reading, Reading::Applied(_))
                        && parameter.kind == crate::source_state::data::TypeParameterKind::Type
                        && source_scope
                            .argument_for_parameter(parameter.symbol)
                            .is_some_and(|actual| {
                                actual
                                    .scope
                                    .argument_is_closed(self.typed, actual.reference)
                            }))
                })
                .map(|parameter| parameter.symbol);
            let mut known: Vec<(u32, u32)> = self
                .generic_binders
                .iter()
                .map(|binder| (binder.arena_index(), binder.generation()))
                .collect();
            known.sort_unstable();
            known.dedup();
            for binder in binders {
                let key = (binder.arena_index(), binder.generation());
                if let Err(insert_at) = known.binary_search(&key) {
                    known.insert(insert_at, key);
                    self.generic_binders.push(binder);
                }
            }
        }
        Ok(MachineRow {
            signature,
            context: MachineContext {
                scope,
                source_scope,
                const_scope: widths,
                rigid_carriers,
                open_qualification_params,
                open_widths,
                open_extents,
                ..context
            },
        })
    }

    /// Read the generic callee at the actual type tuple. Its body supplies
    /// inferred effects through the ordinary closure reader, while its
    /// template remains an independent checking obligation.
    pub(in crate::read) fn application(
        &mut self,
        caller: MachineId,
        symbol: SymbolHandle,
        supplied: ApplicationTypes<'_>,
    ) -> Checked<MachineId> {
        let (mut arguments, mut bindings, map_arguments) = match supplied {
            ApplicationTypes::Machine(types, bindings) => (types, bindings, None),
            ApplicationTypes::SelectedMap(arguments) => (Vec::new(), Vec::new(), arguments),
        };
        if let Some(map) = self.typed.enclosing_source_conformance(symbol) {
            let parameters = self.typed.conformance_type_parameters(map);
            let mut enclosing = Vec::with_capacity(parameters.len() + arguments.len());
            if let Some(written) = map_arguments {
                if !self.rigid || parameters.len() != written.len() {
                    return Err(foreign(
                        caller,
                        "symbolic map argument roster differs from its constructor",
                    ));
                }
                for (parameter, &reference) in parameters.iter().zip(written) {
                    match parameter.kind {
                        crate::source_state::data::TypeParameterKind::Type => {
                            enclosing.push(self.value_type(caller, reference)?);
                            bindings.push((parameter.symbol, reference));
                        }
                        crate::source_state::data::TypeParameterKind::Const { type_reference }
                        | crate::source_state::data::TypeParameterKind::Value { type_reference }
                            if self
                                .typed
                                .static_record_schema(type_reference, map.symbol)
                                .is_some() =>
                        {
                            bindings.push((parameter.symbol, reference));
                        }
                        _ => {}
                    }
                }
            } else {
                let scope = self
                    .machine_context(caller)
                    .map(|row| &row.scope)
                    .ok_or_else(|| foreign(caller, "map member lost its calling scope"))?;
                for parameter in parameters {
                    let (_, value) = scope
                        .iter()
                        .find(|(binder, _)| *binder == parameter.symbol)
                        .ok_or_else(|| {
                            foreign(
                                caller,
                                "map member has no supplied type for its enclosing binder",
                            )
                        })?;
                    enclosing.push(*value);
                }
            }
            enclosing.append(&mut arguments);
            arguments = enclosing;
        } else if map_arguments.is_some() {
            return Err(foreign(caller, "named member lost its supplying map"));
        }
        if let Some(id) = self.applied.find_for_symbol(symbol, |applied| {
            self.same_type_arguments(applied, &arguments)
        }) {
            return Ok(id);
        }
        // Exact recurrence reuses the tuple above. A new tuple cannot revisit
        // its introducing template: expanding changing-type recursion has no
        // established finite body closure. Every stored parent is an earlier
        // machine, so this walk cannot itself follow a cycle.
        let has_caller = self.symbols.get(caller).is_some();
        let mut ancestor = has_caller.then_some(caller);
        while let Some(current) = ancestor {
            if self.machine_symbol(current)? == symbol
                && !self
                    .machine_context(current)
                    .map(|row| &row.scope)
                    .is_some_and(|scope| {
                        let enclosing: Vec<_> = scope.iter().map(|(_, value)| *value).collect();
                        self.same_type_arguments(&enclosing, &arguments)
                    })
            {
                return Err(refuse_at(
                    caller,
                    Unserved::Call("recursive generic type application changes its arguments"),
                ));
            }
            let Some(parent) = self.applied.caller_of(current) else {
                break;
            };
            ancestor = parent;
            if ancestor.is_some_and(|parent| parent >= current) {
                return Err(foreign(
                    caller,
                    "type application has an invalid caller ancestry",
                ));
            }
        }
        let diagnostic = self.next_identity()?;
        let scope = self.extended_source_scope(bindings);
        let outer = std::mem::replace(&mut self.source_scope, scope);
        let read = self.read_machine(diagnostic, symbol, Reading::Applied(arguments.clone()));
        self.source_scope = outer;
        let id = read?;
        self.register_application(id, arguments, has_caller.then_some(caller));
        let inherited = self.typed.machine_by_symbol(symbol).is_some_and(|machine| {
            self.typed
                .machine_type_parameters(machine)
                .iter()
                .all(|parameter| {
                    self.typed.symbols.get(parameter.symbol).parent != symbol
                        && self.generic_binders.contains(&parameter.symbol)
                })
        });
        // A nested helper reached under its owner's rigid binders has no
        // independent application tuple. The ordinary private-input check
        // still requires a complete caller set and an omitted entry contract.
        let lexical_helper = inherited
            && self.rigid
            && self
                .typed
                .machine_by_symbol(self.typed.symbols.get(symbol).parent)
                .is_some();
        if !lexical_helper {
            // The body is read under its own public input contract. Reading it
            // for effect inference does not let caller facts narrow that boundary.
            self.fixed_contracts
                .push(if self.unapplied_map_body(symbol) {
                    crate::read::FixedContract::Interface(id)
                } else {
                    crate::read::FixedContract::Inputs(id)
                });
        }
        if !inherited {
            self.applications.push(id);
        }
        Ok(id)
    }

    /// Whether `applied` is `requirement` itself or one closed application
    /// of it: a generic member's instance (`keep<u8>`) is bound to the
    /// requirement `keep<T>` it was prepared from.
    pub(in crate::read) fn applies_requirement(
        &self,
        applied: SymbolHandle,
        requirement: SymbolHandle,
    ) -> bool {
        applied == requirement
            || self
                .typed
                .closed_requirement_application(applied)
                .is_some_and(|closed| closed.template == requirement)
    }

    /// The requirement `requirement` as `declaring_trait` declares it.
    pub(in crate::read) fn declared_requirement(
        &self,
        id: MachineId,
        declaring_trait: SymbolHandle,
        requirement: SymbolHandle,
    ) -> Checked<&'t StateSignature> {
        let typed = self.typed;
        if let Some(closed) = typed.closed_requirement_application(requirement) {
            if closed.declaring_trait != declaring_trait
                || !typed
                    .trait_machine_signature(closed.template)
                    .is_some_and(|(owner, _)| owner.symbol == declaring_trait)
            {
                return Err(foreign(
                    id,
                    "the applied requirement belongs to another trait",
                ));
            }
            typed
                .require_closed_requirement_call_application(requirement, closed.application)
                .map_err(|reason| foreign(id, reason))?;
            return Ok(closed.signature);
        }
        typed
            .trait_definition_by_symbol(declaring_trait)
            .and_then(|declaration| {
                typed
                    .trait_machine_signatures(declaration)
                    .iter()
                    .find(|signature| signature.symbol == requirement)
            })
            .ok_or_else(|| foreign(id, "requirement that its trait does not declare"))
    }

    /// Both sides of a generic witness read applications in the same source
    /// binder scope as the machine whose contract they compare.
    pub(super) fn retain_rigid_scope(&mut self) {
        let mut source = (*self.source_scope).clone();
        source
            .rigid_parameters
            .extend(self.scope.iter().filter_map(|(binder, value)| {
                self.logical_parameter(*value).is_some().then_some(*binder)
            }));
        self.source_scope = std::sync::Arc::new(source);
    }

    /// An inherited clause was written against the trait's parameters and operations.
    /// Read it using the type arguments and members of this implementation's map.
    pub(super) fn with_member_conformance<T>(
        &mut self,
        member: SymbolHandle,
        read: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<T> {
        let typed = self.typed;
        let realization = typed.owned_conformance_realization(member);
        let conformance = realization.map(|(owner, _)| owner.symbol);
        let outer = std::mem::replace(&mut self.witness_conformance, conformance);
        // Even an open implementation supplies the trait's arguments. Its
        // relation may itself be applied at the implementation's type binders.
        let result = if self.rigid
            && let Some((_, row)) = realization
            && let Some(receiver) = typed.owned_conformance_requirement_scope(
                member,
                row.declaring_trait,
                row.requirement,
            ) {
            let arguments = typed
                .trait_type_parameters(receiver.declaration)
                .iter()
                .map(|p| (p.symbol, receiver.parameter_argument(typed, p.symbol)))
                .collect();
            self.with_conformer_source_scope(arguments, read)
        } else {
            read(self)
        };
        self.witness_conformance = outer;
        result
    }
}

fn unwrap_constrained_named_symbol(
    types: &crate::source_state::types::TypeReferenceTable,
    mut reference: crate::source_state::types::TypeReferenceHandle,
) -> Option<SymbolHandle> {
    loop {
        if !reference.is_valid() || !types.contains_type_reference(reference) {
            return None;
        }
        match types.type_reference(reference) {
            crate::source_state::types::TypeReferenceNode::Constrained { base_type, .. } => {
                reference = *base_type;
            }
            crate::source_state::types::TypeReferenceNode::Named { symbol, .. } => {
                return Some(*symbol);
            }
            _ => return None,
        }
    }
}

fn symbol_sort_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

fn close_open_qualification_params(
    open_params: &mut Vec<SymbolHandle>,
    propagation_edges: &[(SymbolHandle, SymbolHandle)],
) {
    if open_params.is_empty() || propagation_edges.is_empty() {
        return;
    }
    let mut node_symbols: Vec<SymbolHandle> =
        Vec::with_capacity(open_params.len() + propagation_edges.len().saturating_mul(2));
    node_symbols.extend_from_slice(open_params);
    for &(target_symbol, binder_symbol) in propagation_edges {
        node_symbols.push(target_symbol);
        node_symbols.push(binder_symbol);
    }
    node_symbols.sort_unstable_by_key(|&symbol| symbol_sort_key(symbol));
    node_symbols.dedup();

    let node_count = node_symbols.len();
    let mut offsets = vec![0usize; node_count + 1];
    for &(target_symbol, _) in propagation_edges {
        if let Ok(target_node) = node_symbols
            .binary_search_by_key(&symbol_sort_key(target_symbol), |&symbol| {
                symbol_sort_key(symbol)
            })
        {
            offsets[target_node + 1] += 1;
        }
    }
    for node_index in 0..node_count {
        offsets[node_index + 1] += offsets[node_index];
    }
    let mut adjacency = vec![0usize; offsets[node_count]];
    let mut write_cursor = offsets[..node_count].to_vec();
    for &(target_symbol, binder_symbol) in propagation_edges {
        if let (Ok(target_node), Ok(binder_node)) = (
            node_symbols.binary_search_by_key(&symbol_sort_key(target_symbol), |&symbol| {
                symbol_sort_key(symbol)
            }),
            node_symbols.binary_search_by_key(&symbol_sort_key(binder_symbol), |&symbol| {
                symbol_sort_key(symbol)
            }),
        ) {
            let slot = write_cursor[target_node];
            adjacency[slot] = binder_node;
            write_cursor[target_node] = slot + 1;
        }
    }

    let mut visited = vec![false; node_count];
    let mut queue: Vec<usize> = Vec::with_capacity(node_count);
    for &seed_symbol in open_params.iter() {
        if let Ok(seed_node) = node_symbols
            .binary_search_by_key(&symbol_sort_key(seed_symbol), |&symbol| {
                symbol_sort_key(symbol)
            })
            && !visited[seed_node]
        {
            visited[seed_node] = true;
            queue.push(seed_node);
        }
    }

    let mut queue_head = 0usize;
    while queue_head < queue.len() {
        let active_node = queue[queue_head];
        queue_head += 1;
        for &binder_node in &adjacency[offsets[active_node]..offsets[active_node + 1]] {
            if !visited[binder_node] {
                visited[binder_node] = true;
                queue.push(binder_node);
                open_params.push(node_symbols[binder_node]);
            }
        }
    }
}

#[cfg(test)]
mod qualification_closure_tests {
    use super::*;

    fn sym(raw: u32) -> SymbolHandle {
        SymbolHandle::from_parts(raw, 1)
    }

    #[test]
    fn closes_transitive_qualification_chain_and_ignores_unreachable_cycle() {
        let mut open_params = vec![sym(10)];
        let edges = vec![
            (sym(10), sym(20)),
            (sym(20), sym(30)),
            (sym(30), sym(40)),
            (sym(20), sym(30)), // duplicate edge
            (sym(40), sym(10)), // back-edge to seed
            (sym(90), sym(91)), // unreachable cycle
            (sym(91), sym(90)),
        ];
        close_open_qualification_params(&mut open_params, &edges);
        assert_eq!(open_params, vec![sym(10), sym(20), sym(30), sym(40)]);
    }

    #[test]
    fn applied_machine_table_handles_inline_and_open_symbol_spill() {
        let mut table = crate::read::AppliedMachineTable::default();
        let template_a = sym(100);
        let template_b = sym(200);
        let scalar_a = ValueType::Scalar(
            semantic_vocabulary::ScalarType::Boolean,
            crate::body::Qualification::NONE,
        );
        let scalar_b = ValueType::Scalar(
            semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .unwrap(),
            ),
            crate::body::Qualification::NONE,
        );

        let root_machine = MachineId::new(1).unwrap();
        table.insert(root_machine, Some(template_a), vec![scalar_a], None);
        assert!(table.contains_machine(root_machine));
        assert!(table.is_root_application(root_machine));
        assert_eq!(table.caller_of(root_machine), Some(None));

        // Spill past the inline-16 threshold in non-monotonic machine ID order.
        for offset in (2u64..=24u64).rev() {
            let machine = MachineId::new(offset).unwrap();
            let template = if offset % 2 == 0 {
                template_b
            } else {
                sym(300 + offset as u32)
            };
            let args = if offset == 18 {
                vec![scalar_b]
            } else {
                vec![scalar_a]
            };
            table.insert(machine, Some(template), args, Some(root_machine));
        }

        assert!(table.is_using_open_symbol_slots());
        assert!(table.is_root_application(root_machine));
        assert!(!table.is_root_application(MachineId::new(18).unwrap()));
        assert_eq!(
            table.caller_of(MachineId::new(18).unwrap()),
            Some(Some(root_machine))
        );
        assert_eq!(table.caller_of(MachineId::new(999).unwrap()), None);
        assert!(!table.contains_machine(MachineId::new(999).unwrap()));

        assert_eq!(
            table.find_for_symbol(template_a, |args| args == [scalar_a]),
            Some(root_machine)
        );
        assert_eq!(
            table.find_for_symbol(template_b, |args| args == [scalar_b]),
            Some(MachineId::new(18).unwrap())
        );
        assert_eq!(
            table.find_for_symbol(template_a, |args| args == [scalar_b]),
            None
        );
    }
}
