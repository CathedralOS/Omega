use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::data::{DataMember, TypeParameter};
use crate::source_resolved::data_definitions::DataDefinitions;
use crate::source_resolved::trait_definition::ConformanceRowSource;
use crate::source_resolved::type_aliases::TypeAliasDefinition;
use crate::source_resolved::types::TypeReference;
use crate::source_symbols::{SymbolLookup, SymbolTable};
use arena::{OrderedRootArena, RetainedArena as Arena};
use language_core::is_self_receiver;
use symbols::SymbolHandle;

/*
    Owner binders retain their declaration identities in attached signatures
    and bodies. Method-local names shadow them without rebinding the owner's
    telescope. This supplies a lexical type scope, not an implicit receiver,
    value argument, or new machine-local generic parameter.
*/
pub(in crate::names) fn declaration_type_scope(
    local_parameters: &[TypeParameter],
    owner_parameters: &[TypeParameter],
) -> Vec<TypeParameter> {
    if owner_parameters.is_empty() {
        return local_parameters.to_vec();
    }
    if local_parameters.is_empty() {
        return owner_parameters.to_vec();
    }
    let mut parameters = Vec::with_capacity(local_parameters.len() + owner_parameters.len());
    parameters.extend_from_slice(local_parameters);
    extend_declaration_type_scope(&mut parameters, owner_parameters);
    parameters
}

fn extend_declaration_type_scope(
    parameters: &mut Vec<TypeParameter>,
    owner_parameters: &[TypeParameter],
) {
    if owner_parameters.is_empty() {
        return;
    }
    let local_count = parameters.len();
    for owner in owner_parameters {
        if !parameters[..local_count]
            .iter()
            .any(|local| local.name == owner.name)
        {
            parameters.push(owner.clone());
        }
    }
}

/*
    Machine evidence has its own durable binder roster. Reuse these exact
    handles wherever source signatures need the complete lexical type scope.
*/
pub(in crate::names) fn evidence_type_parameters(
    bounds: &[crate::source_resolved::machine::GenericConformanceBound],
) -> impl Iterator<Item = TypeParameter> + '_ {
    bounds.iter().map(|bound| TypeParameter {
        symbol: bound.binder,
        name: bound.binder_name.clone(),
        kind: crate::source_resolved::data::TypeParameterKind::Implementation,
        bounds: Default::default(),
    })
}

/*
    Resolve the construction ordinal and finalized declaration through the same
    exact row owner. Inline member machines are root declarations; their symbol
    parent is not the conformance's lexical ownership roster.
*/
pub(crate) fn owned_conformance_realization(
    program: &SymbolResolvedTrees,
    row: &crate::source_resolved::trait_definition::ConformanceRow,
) -> Result<SymbolHandle, &'static str> {
    if !row.source.owns_realization() {
        return Err("referenced conformance row has no owned realization");
    }
    let provisional = row
        .provisional_realization_ordinal
        .filter(|ordinal| *ordinal < program.machines.len())
        .map(|ordinal| &program.machines[ordinal])
        .map(|machine| machine.symbol);
    if row.provisional_realization_ordinal.is_some() && provisional.is_none() {
        return Err("owned conformance realization has an invalid construction ordinal");
    }
    let retained = row.realization_machine;
    let selected = if retained.is_valid() {
        provisional
            .is_none_or(|symbol| symbol == retained)
            .then_some(retained)
    } else {
        provisional.filter(|symbol| symbol.is_valid())
    }
    .ok_or("owned conformance realization lost its exact enclosing capture scope")?;
    if program.machines.unique_by_symbol(selected).is_none() {
        return Err(
            "internal compiler error: conformance implementation does not map to a unique machine declaration",
        );
    }
    Ok(selected)
}

/*
    Publish authored containment when declaration symbols first exist. This is
    independent of requirement-overload normalization: a provisional row still
    has to agree with any retained realization. Every later scope consumer reads
    this same inverse relationship instead of reconstructing it from all maps.
*/
pub(in crate::names) fn record_declaration_owners(
    program: &SymbolResolvedTrees,
    symbols: &mut SymbolTable,
) -> Result<(), Vec<diagnostics::Diagnostic>> {
    if program.conformances.is_empty() {
        return Ok(());
    }
    let mut ownership = Vec::new();
    let mut seen = arena::HandleSet::new();
    let mut diagnostics = Vec::new();
    for conformance in program.conformances.iter() {
        for row in conformance
            .rows
            .iter()
            .filter(|row| row.source.owns_realization())
        {
            let machine = match owned_conformance_realization(program, row) {
                Ok(machine) => machine,
                Err(reason) => {
                    diagnostics.push(diagnostics::Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    ));
                    continue;
                }
            };
            if !seen.insert(machine) {
                diagnostics.push(
                    diagnostics::Diagnostic::error(
                        "owned conformance realization has ambiguous enclosing capture scope",
                    )
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::InvalidConformanceMember,
                    ),
                );
            } else {
                ownership.push((machine, conformance.symbol));
            }
        }
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    for (declaration, owner) in ownership {
        symbols
            .record_declaration_owner(declaration, owner)
            .map_err(|reason| {
                vec![
                    diagnostics::Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    ),
                ]
            })?;
    }
    Ok(())
}

/*
    Exact namespace owning this machine, if it is a retained map member.
    A second row cannot lend its capture or normalization domain to the first.
*/
pub(crate) fn owned_conformance_namespace(
    program: &SymbolResolvedTrees,
    machine: SymbolHandle,
) -> Result<SymbolHandle, &'static str> {
    let owner = program.symbols.get(machine).declaration_owner;
    if !owner.is_valid() {
        return Ok(owner);
    }
    for conformance in program
        .conformances
        .iter()
        .filter(|map| map.symbol == owner)
    {
        for row in conformance
            .rows
            .iter()
            .filter(|row| row.source.owns_realization())
        {
            if owned_conformance_realization(program, row)? == machine {
                return Ok(owner);
            }
        }
    }
    Ok(SymbolHandle::invalid())
}

#[inline]
fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

struct FlatSymbolMap<V> {
    slots: Vec<Option<(SymbolHandle, V)>>,
    len: usize,
}

impl<V> Default for FlatSymbolMap<V> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }
}

impl<V> FlatSymbolMap<V> {
    fn get(&self, key: SymbolHandle) -> Option<&V> {
        use std::hash::BuildHasher;
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(key) as usize) & mask;
        loop {
            match &self.slots[slot] {
                Some((existing_key, value)) if *existing_key == key => return Some(value),
                Some(_) => slot = (slot + 1) & mask,
                None => return None,
            }
        }
    }

    fn get_mut(&mut self, key: SymbolHandle) -> Option<&mut V> {
        use std::hash::BuildHasher;
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(key) as usize) & mask;
        loop {
            match &self.slots[slot] {
                Some((existing_key, _)) if *existing_key == key => {
                    return self.slots[slot].as_mut().map(|(_, value)| value);
                }
                Some(_) => slot = (slot + 1) & mask,
                None => return None,
            }
        }
    }

    fn contains_key(&self, key: SymbolHandle) -> bool {
        self.get(key).is_some()
    }

    fn insert(&mut self, key: SymbolHandle, value: V) {
        use std::hash::BuildHasher;
        if (self.len + 1) * 10 > self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(key) as usize) & mask;
        loop {
            match &mut self.slots[slot] {
                Some((existing_key, existing_value)) if *existing_key == key => {
                    *existing_value = value;
                    return;
                }
                Some(_) => slot = (slot + 1) & mask,
                None => {
                    self.slots[slot] = Some((key, value));
                    self.len += 1;
                    return;
                }
            }
        }
    }

    fn grow(&mut self) {
        use std::hash::BuildHasher;
        let new_capacity = (self.slots.len() * 2).max(4);
        let mut new_slots: Vec<Option<(SymbolHandle, V)>> = Vec::with_capacity(new_capacity);
        new_slots.resize_with(new_capacity, || None);
        let mask = new_capacity - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot = (arena::BuildIndexHasher.hash_one(entry.0) as usize) & mask;
            while new_slots[slot].is_some() {
                slot = (slot + 1) & mask;
            }
            new_slots[slot] = Some(entry);
        }
        self.slots = new_slots;
    }
}

/*
    Static declaration context of owned map rows and nested machines. These
    exact binders are visible during formation without becoming runtime captures
    or fresh invocation parameters. Referenced map rows capture nothing.
*/
pub(in crate::names) struct DeclarationTypeScopes {
    owned: FlatSymbolMap<Vec<TypeParameter>>,
}

impl DeclarationTypeScopes {
    pub(in crate::names) fn of(
        program: &SymbolResolvedTrees,
    ) -> Result<Self, Vec<diagnostics::Diagnostic>> {
        let mut owned = FlatSymbolMap::default();
        let mut diagnostics = Vec::new();
        for conformance in program.conformances.iter() {
            for row in conformance
                .rows
                .iter()
                .filter(|row| row.source.owns_realization())
            {
                let machine = match owned_conformance_realization(program, row) {
                    Ok(machine) => machine,
                    Err(reason) => {
                        diagnostics.push(diagnostics::Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        ));
                        continue;
                    }
                };
                if owned.contains_key(machine) {
                    diagnostics.push(
                        diagnostics::Diagnostic::error(
                            "owned conformance realization has ambiguous enclosing capture scope",
                        )
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::InvalidConformanceMember,
                        ),
                    );
                    continue;
                }
                let implementation_parameters =
                    program.data_type_parameters(conformance.type_parameters);
                let parameters = if row.source == ConformanceRowSource::TraitDefault
                    && let Some(declaring) = program.trait_definition(row.declaring_trait)
                {
                    declaration_type_scope(
                        program.trait_type_parameters(declaring),
                        implementation_parameters,
                    )
                } else {
                    implementation_parameters.to_vec()
                };
                owned.insert(machine, parameters);
            }
        }
        for machine in program
            .machines
            .iter()
            .filter(|machine| machine.lexical_parent.is_valid())
        {
            let parent = program.machines.get(machine.lexical_parent);
            let parent_parameters = program.machine_type_parameters(parent);
            let parent_owned = owned.get(parent.symbol);
            let parent_attached = program
                .data_definition_by_symbol(parent.attached_data_symbol)
                .map_or(&[][..], |data| {
                    program.data_type_parameters(data.type_parameters)
                });
            if parent_parameters.is_empty()
                && parent.conformance_bounds.is_empty()
                && parent_owned.is_none_or(Vec::is_empty)
                && parent_attached.is_empty()
            {
                continue;
            }
            let mut parameters = parent_parameters.to_vec();
            parameters.extend(evidence_type_parameters(&parent.conformance_bounds));
            if let Some(inherited) = parent_owned {
                extend_declaration_type_scope(&mut parameters, inherited);
            }
            if !parent_attached.is_empty() {
                extend_declaration_type_scope(&mut parameters, parent_attached);
            }
            if let Some(inherited) = owned.get_mut(machine.symbol) {
                extend_declaration_type_scope(inherited, &parameters);
            } else {
                owned.insert(machine.symbol, parameters);
            }
        }
        if diagnostics.is_empty() {
            Ok(Self { owned })
        } else {
            Err(diagnostics)
        }
    }

    pub(in crate::names) fn parameters(&self, machine: SymbolHandle) -> &[TypeParameter] {
        self.owned.get(machine).map(Vec::as_slice).unwrap_or(&[])
    }
}

#[derive(Clone, Copy)]
pub(in crate::names) struct AttachedMachine {
    pub(in crate::names) owner: SymbolHandle,
    pub(in crate::names) machine: SymbolHandle,
    pub(in crate::names) entry: SymbolHandle,
}

/*
    The attached-machine roster together with the by-owner index every
    ambient-method lookup re-derives: the walk used to bucket the roster
    through a thread-local keyed on the slice address; carrying the index in
    the roster makes the built-once index a value the caller owns.
*/
pub(in crate::names) struct AttachedMachines {
    pub(in crate::names) list: Vec<AttachedMachine>,
    owners: Vec<((u32, u32), u32, u32)>,
    positions: Vec<usize>,
}

impl AttachedMachines {
    /* Roster positions of machines attached to `owner`, in roster order. */
    pub(in crate::names) fn positions_for_owner(&self, owner: SymbolHandle) -> &[usize] {
        let key = symbol_key(owner);
        match self
            .owners
            .binary_search_by_key(&key, |(owner, _, _)| *owner)
        {
            Ok(slot) => {
                let (_, start, end) = self.owners[slot];
                &self.positions[start as usize..end as usize]
            }
            Err(_) => &[],
        }
    }
}

pub(in crate::names) fn attached_machines(program: &SymbolResolvedTrees) -> AttachedMachines {
    let list = attached_machine_list(program);
    let mut pairs: Vec<((u32, u32), usize)> = list
        .iter()
        .enumerate()
        .map(|(index, entry)| (symbol_key(entry.owner), index))
        .collect();
    if !pairs.windows(2).all(|pair| pair[0].0 <= pair[1].0) {
        // Stable sort keeps each owner's positions in roster order.
        pairs.sort_by_key(|(owner, _)| *owner);
    }
    let mut owners: Vec<((u32, u32), u32, u32)> = Vec::new();
    let mut positions = Vec::with_capacity(pairs.len());
    for (owner, position) in pairs {
        let start = positions.len() as u32;
        positions.push(position);
        match owners.last_mut() {
            Some((last, _, end)) if *last == owner => *end = start + 1,
            _ => owners.push((owner, start, start + 1)),
        }
    }
    AttachedMachines {
        list,
        owners,
        positions,
    }
}

fn attached_machine_list(program: &SymbolResolvedTrees) -> Vec<AttachedMachine> {
    let mut closed_ordinals: Vec<bool> = Vec::new();
    let mut closed_symbols = arena::HandleSet::<symbols::Symbol>::new();
    for row in program.conformances.iter().flat_map(|c| &c.rows) {
        if row.source.owns_realization() {
            if let Some(index) = row.provisional_realization_ordinal {
                if index < program.machines.len() {
                    if closed_ordinals.is_empty() {
                        closed_ordinals.resize(program.machines.len(), false);
                    }
                    closed_ordinals[index] = true;
                }
            } else if row.realization_machine.is_valid() {
                closed_symbols.insert(row.realization_machine);
            }
        }
    }
    program
        .machines
        .iter()
        .enumerate()
        .filter_map(|(ordinal, machine)| {
            let closed_realization = closed_ordinals.get(ordinal).copied().unwrap_or(false)
                || (!closed_symbols.is_empty() && closed_symbols.contains(&machine.symbol));
            (!closed_realization
                && machine.symbol.is_valid()
                && machine.attached_data_symbol.is_valid())
            .then(|| AttachedMachine {
                owner: machine.attached_data_symbol,
                machine: machine.symbol,
                entry: program
                    .machine_state_handles(machine.states)
                    .first()
                    .map(|state| program.machine_state(*state).symbol)
                    .unwrap_or_else(SymbolHandle::invalid),
            })
        })
        .collect()
}

/*
    The role a generic binder gives the static argument written for it
    (`wiki/spec/language/modules.md#builtin-type-names`): a type binder
    reads a type, `const N: u64` or a runtime value binder reads a value,
    a callable binder reads a machine, an implementation binder reads an
    operation record, and the remaining binders select a declaration.
*/
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::names) enum BinderRole {
    Type,
    Value,
    Callable,
    Implementation,
    Declaration,
}

impl BinderRole {
    pub(in crate::names) fn of(
        symbols: &SymbolTable,
        kind: &crate::source_resolved::data::TypeParameterKind,
    ) -> Self {
        use crate::source_resolved::data::TypeParameterKind;
        match kind {
            TypeParameterKind::Type | TypeParameterKind::SomeType => Self::Type,
            TypeParameterKind::Const { type_reference } => {
                if type_reference_names_trait(symbols, type_reference) {
                    Self::Implementation
                } else {
                    Self::Value
                }
            }
            TypeParameterKind::Value { .. } => Self::Value,
            TypeParameterKind::Machine { .. } | TypeParameterKind::Proof { .. } => Self::Callable,
            TypeParameterKind::Implementation => Self::Implementation,
            TypeParameterKind::Proposition { .. } => Self::Declaration,
        }
    }
}

fn type_reference_names_trait(
    symbols: &SymbolTable,
    reference: &crate::source_resolved::types::TypeReference,
) -> bool {
    use crate::source_resolved::types::TypeReference;
    use symbols::SymbolKind;
    match reference {
        TypeReference::Named { symbol, name, .. } => {
            let target = if symbol.is_valid() {
                *symbol
            } else {
                crate::names::lookup::top_level_symbol_for_source(symbols, SymbolKind::Trait, name)
            };
            target.is_valid()
                && symbols.symbols().nodes().is_valid(target)
                && symbols.get(target).kind == SymbolKind::Trait
        }
        TypeReference::Generic(application) => {
            let target = if application.base_symbol.is_valid() {
                application.base_symbol
            } else {
                crate::names::lookup::top_level_symbol_for_source(
                    symbols,
                    SymbolKind::Trait,
                    &application.base_name,
                )
            };
            target.is_valid()
                && symbols.symbols().nodes().is_valid(target)
                && symbols.get(target).kind == SymbolKind::Trait
        }
        TypeReference::AliasUse { expansion, .. } => type_reference_names_trait(symbols, expansion),
        _ => false,
    }
}

/*
    Binder roles of machines, trait requirements, and indexed domain families in declaration order.
    A call or domain application reads its named arguments in the role each
    slot declares. A generic domain carrier is implicit at use sites.
*/
pub(in crate::names) struct BinderRoles {
    declarations: Vec<(SymbolHandle, u32, u32)>,
    roles: Vec<BinderRole>,
}

impl BinderRoles {
    pub(in crate::names) fn of(program: &SymbolResolvedTrees, symbols: &SymbolTable) -> Self {
        let mut declarations =
            Vec::with_capacity(program.machines.len() + program.domain_definitions.len());
        let mut roles = Vec::new();
        for machine in program.machines.iter() {
            let binders = program.machine_type_parameters(machine);
            if !machine.symbol.is_valid() || binders.is_empty() {
                continue;
            }
            let start = roles.len() as u32;
            // The installer names its registrar and private callback slot before
            // the first declared type parameter. Both select declarations.
            if matches!(
                machine.name.as_str(),
                "X86StaticInterruptScope::run" | "X86StaticInterruptScope::run_with_state"
            ) && symbols.sealed_declaration(machine.symbol, machine.name.as_str())
                == Some(
                    language_core::sealed_intrinsics::SealedIntrinsic::StaticInterrupt(
                        language_core::static_interrupts::StaticInterruptOperation::Install,
                    ),
                )
            {
                roles.extend([BinderRole::Declaration; 2]);
            }
            roles.extend(
                binders
                    .iter()
                    .map(|binder| BinderRole::of(symbols, &binder.kind)),
            );
            declarations.push((machine.symbol, start, roles.len() as u32));
        }
        for definition in &program.traits {
            for requirement in program.trait_machine_signatures(definition.machines) {
                let binders = program.data_type_parameters(requirement.type_parameters);
                if requirement.symbol.is_valid() && !binders.is_empty() {
                    let start = roles.len() as u32;
                    roles.extend(
                        binders
                            .iter()
                            .map(|binder| BinderRole::of(symbols, &binder.kind)),
                    );
                    declarations.push((requirement.symbol, start, roles.len() as u32));
                }
            }
        }
        for domain in &program.domain_definitions {
            let binders = program.data_type_parameters(domain.type_parameters);
            let indices = domain.index_binders(binders);
            if domain.symbol.is_valid() && !indices.is_empty() {
                let start = roles.len() as u32;
                roles.extend(
                    indices
                        .iter()
                        .map(|binder| BinderRole::of(symbols, &binder.kind)),
                );
                declarations.push((domain.symbol, start, roles.len() as u32));
            }
        }
        if !declarations
            .windows(2)
            .all(|pair| pair[0].0.arena_index() <= pair[1].0.arena_index())
        {
            declarations.sort_unstable_by_key(|(symbol, _, _)| symbol.arena_index());
        }
        Self {
            declarations,
            roles,
        }
    }

    /*
        The role of the binder at `position` of the machine a call selected,
        whether the call names the machine or one of its states. A target
        with no known telescope, or a position past its binders, selects a
        declaration and never a role.
    */
    pub(in crate::names) fn role(
        &self,
        symbols: &SymbolTable,
        target: SymbolHandle,
        position: usize,
    ) -> BinderRole {
        if !target.is_valid() {
            return BinderRole::Declaration;
        }
        let selected = symbols.get(target);
        let declaration = match selected.kind {
            symbols::SymbolKind::State
                if symbols.get(selected.parent).kind == symbols::SymbolKind::Trait =>
            {
                target
            }
            symbols::SymbolKind::State => selected.parent,
            symbols::SymbolKind::Machine => target,
            _ => return BinderRole::Declaration,
        };
        self.for_declaration(declaration)
            .get(position)
            .copied()
            .unwrap_or(BinderRole::Declaration)
    }

    pub(in crate::names) fn for_declaration(&self, declaration: SymbolHandle) -> &[BinderRole] {
        let Ok(row) = self
            .declarations
            .binary_search_by_key(&declaration.arena_index(), |(symbol, _, _)| {
                symbol.arena_index()
            })
        else {
            return &[];
        };
        let (symbol, start, end) = self.declarations[row];
        if symbol != declaration {
            return &[];
        }
        &self.roles[start as usize..end as usize]
    }
}

struct FlatTraitRequirements {
    traits: Vec<((u32, u32), u32, u32)>,
    symbols: Vec<SymbolHandle>,
}

impl FlatTraitRequirements {
    fn get(&self, owner: SymbolHandle) -> Option<&[SymbolHandle]> {
        let key = symbol_key(owner);
        let slot = self
            .traits
            .binary_search_by_key(&key, |(trait_key, _, _)| *trait_key)
            .ok()?;
        let (_, start, end) = self.traits[slot];
        Some(&self.symbols[start as usize..end as usize])
    }
}

/// A lexical call names a requirement declared by this trait or one of its parents.
pub(in crate::names) struct TraitLexicalScopes {
    machine_traits: Vec<((u32, u32), SymbolHandle)>,
    requirements: FlatTraitRequirements,
}

/*
    Declaration-derived lookup tables shared across statement, contract,
    callable, and local-binding passes. All four depend only on settled
    declaration headers, so pure body completion batches read one published set.
*/
pub(crate) struct DeclarationScopeIndex {
    pub(in crate::names) declaration_type_scopes: DeclarationTypeScopes,
    pub(in crate::names) trait_lexical_scopes: TraitLexicalScopes,
    pub(in crate::names) attached_machines: AttachedMachines,
    pub(in crate::names) binder_roles: BinderRoles,
}

impl DeclarationScopeIndex {
    pub(crate) fn build(
        program: &SymbolResolvedTrees,
        symbols: &SymbolTable,
    ) -> Result<Self, Vec<diagnostics::Diagnostic>> {
        Ok(Self {
            declaration_type_scopes: DeclarationTypeScopes::of(program)?,
            trait_lexical_scopes: TraitLexicalScopes::of(program, symbols),
            attached_machines: attached_machines(program),
            binder_roles: BinderRoles::of(program, symbols),
        })
    }
}

#[derive(Clone, Default)]
pub(crate) struct RetainedDeclarationScopes(
    pub(crate) Option<std::sync::Arc<DeclarationScopeIndex>>,
);

impl std::fmt::Debug for RetainedDeclarationScopes {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("RetainedDeclarationScopes")
    }
}

impl record_storage::Record for RetainedDeclarationScopes {
    fn write(
        &self,
        _: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        Ok(())
    }

    fn read<Context>(
        _: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        Ok(Self::default())
    }
}

impl TraitLexicalScopes {
    pub(in crate::names) fn of(program: &SymbolResolvedTrees, symbols: &SymbolTable) -> Self {
        let mut trait_entries: Vec<((u32, u32), u32, u32)> =
            Vec::with_capacity(program.traits.len());
        let mut requirement_symbols: Vec<SymbolHandle> = Vec::new();
        let mut visited = arena::HandleSet::<symbols::Symbol>::new();
        let mut seen_requirements = arena::HandleSet::<symbols::Symbol>::new();
        let mut collected = Vec::new();
        for trait_definition in program.traits.iter() {
            let start = requirement_symbols.len() as u32;
            if trait_definition.symbol.is_valid() {
                if trait_definition.refines.is_none()
                    && program
                        .trait_requirements(trait_definition.requires)
                        .is_empty()
                {
                    let signatures = program.trait_machine_signatures(trait_definition.machines);
                    if signatures.len() <= 1 {
                        if let Some(requirement) = signatures.first()
                            && requirement.symbol.is_valid()
                        {
                            requirement_symbols.push(requirement.symbol);
                        }
                    } else {
                        seen_requirements.clear();
                        for requirement in signatures {
                            if requirement.symbol.is_valid()
                                && seen_requirements.insert(requirement.symbol)
                            {
                                requirement_symbols.push(requirement.symbol);
                            }
                        }
                    }
                } else {
                    visited.clear();
                    seen_requirements.clear();
                    collected.clear();
                    collect_trait_requirements(
                        program,
                        trait_definition,
                        &mut visited,
                        &mut seen_requirements,
                        &mut collected,
                    );
                    requirement_symbols.extend_from_slice(&collected);
                }
            }
            let end = requirement_symbols.len() as u32;
            trait_entries.push((symbol_key(trait_definition.symbol), start, end));
        }
        // Keep last definition on duplicate trait symbol keys to match HashMap::collect semantics.
        if !trait_entries.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            trait_entries.sort_by_key(|(key, _, _)| *key);
            let mut write = 0usize;
            for read in 0..trait_entries.len() {
                if write > 0 && trait_entries[write - 1].0 == trait_entries[read].0 {
                    trait_entries[write - 1] = trait_entries[read];
                } else {
                    trait_entries[write] = trait_entries[read];
                    write += 1;
                }
            }
            trait_entries.truncate(write);
        }
        let requirements = FlatTraitRequirements {
            traits: trait_entries,
            symbols: requirement_symbols,
        };
        let mut trait_by_implementation: Vec<((u32, u32), SymbolHandle)> = program
            .conformances
            .iter()
            .map(|implementation| {
                (
                    symbol_key(implementation.symbol),
                    implementation.trait_symbol,
                )
            })
            .collect();
        if !trait_by_implementation
            .windows(2)
            .all(|pair| pair[0].0 < pair[1].0)
        {
            trait_by_implementation.sort_by_key(|(key, _)| *key);
            let mut write = 0usize;
            for read in 0..trait_by_implementation.len() {
                if write > 0
                    && trait_by_implementation[write - 1].0 == trait_by_implementation[read].0
                {
                    trait_by_implementation[write - 1] = trait_by_implementation[read];
                } else {
                    trait_by_implementation[write] = trait_by_implementation[read];
                    write += 1;
                }
            }
            trait_by_implementation.truncate(write);
        }
        let mut machine_traits: Vec<((u32, u32), SymbolHandle)> = Vec::new();
        for machine in program.machines.iter() {
            let root = machine.lexical_root(&program.machines);
            let declaring = root.trait_default_origin.declaring_trait;
            let owner = if declaring.is_valid() {
                Some(declaring)
            } else if trait_by_implementation.is_empty() {
                None
            } else {
                let declaration_owner = symbols.get(root.symbol).declaration_owner;
                if !declaration_owner.is_valid() {
                    None
                } else {
                    let owner_key = symbol_key(declaration_owner);
                    trait_by_implementation
                        .binary_search_by_key(&owner_key, |(key, _)| *key)
                        .ok()
                        .map(|index| trait_by_implementation[index].1)
                }
            };
            if let Some(owner) = owner.filter(|owner| owner.is_valid()) {
                machine_traits.push((symbol_key(machine.symbol), owner));
            }
        }
        if !machine_traits.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            machine_traits.sort_by_key(|(key, _)| *key);
            let mut write = 0usize;
            for read in 0..machine_traits.len() {
                if write > 0 && machine_traits[write - 1].0 == machine_traits[read].0 {
                    machine_traits[write - 1] = machine_traits[read];
                } else {
                    machine_traits[write] = machine_traits[read];
                    write += 1;
                }
            }
            machine_traits.truncate(write);
        }
        Self {
            requirements,
            machine_traits,
        }
    }

    pub(in crate::names) fn machine_requirements(
        &self,
        machine: SymbolHandle,
    ) -> LexicalRequirements<'_> {
        let key = symbol_key(machine);
        let owner = self
            .machine_traits
            .binary_search_by_key(&key, |(entry, _)| *entry)
            .ok()
            .map(|index| self.machine_traits[index].1)
            .unwrap_or_default();
        self.requirements_of(owner)
    }

    /*
        The bare requirement names visible in `owner`'s lexical scope; an
        invalid owner sees none.
    */
    pub(in crate::names) fn requirements_of(&self, owner: SymbolHandle) -> LexicalRequirements<'_> {
        LexicalRequirements {
            owner,
            requirements: Some(&self.requirements),
        }
    }
}

fn collect_trait_requirements(
    program: &SymbolResolvedTrees,
    trait_definition: &crate::source_resolved::trait_definition::TraitDefinition,
    visited: &mut arena::HandleSet<symbols::Symbol>,
    seen_requirements: &mut arena::HandleSet<symbols::Symbol>,
    requirements: &mut Vec<SymbolHandle>,
) {
    let trait_symbol = trait_definition.symbol;
    if !trait_symbol.is_valid() || !visited.insert(trait_symbol) {
        return;
    }
    for requirement in program.trait_machine_signatures(trait_definition.machines) {
        if requirement.symbol.is_valid() && seen_requirements.insert(requirement.symbol) {
            requirements.push(requirement.symbol);
        }
    }
    // A transparent refinement adds no requirement of its own: every
    // requirement a binder bounded by it can call is its base's
    // (conformances.md, "Transparent refinements").
    for parent in program
        .trait_requirements(trait_definition.requires)
        .iter()
        .chain(trait_definition.refines.iter())
    {
        if let Some(parent) = program.trait_definition(parent.symbol) {
            collect_trait_requirements(program, parent, visited, seen_requirements, requirements);
        }
    }
}

/*
    Requirements a receiverless call may name inside one trait's lexical scope:
    a requirement contract written in the trait, or a default body the trait
    authored. Default synthesis instantiates that body onto each conforming
    carrier, but the body stays the trait's text, so its bare names keep the
    trait's scope rather than the carrier's
    ([complete rows](../../../../../../../wiki/spec/language/conformances.md#complete-row-identity):
    "Default bodies call other requirements through this same selected map").
    Selection names the requirement declaration itself; each instantiation's
    conformance row is chosen later, after the authored-selection ledger
    records the requirement as the trait author's own selection.
*/
#[derive(Clone, Copy)]
pub(in crate::names) struct LexicalRequirements<'program> {
    /* The trait whose own requirements are visible; invalid outside a trait. */
    owner: SymbolHandle,
    /* The callable requirements visible through each trait. */
    requirements: Option<&'program FlatTraitRequirements>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::names) enum RequirementLookup {
    Unique(SymbolHandle),
    Ambiguous,
    NotFound,
}

impl LexicalRequirements<'_> {
    pub(in crate::names) fn none() -> Self {
        Self {
            owner: SymbolHandle::invalid(),
            requirements: None,
        }
    }

    pub(in crate::names) fn has_scopes(&self) -> bool {
        self.requirements.is_some()
    }

    /*
        The trait's own requirement wins, as its own declaration shadows an
        inherited one of the same name. An overloaded or inherited-ambiguous
        requirement family still shadows outer free declarations so Stage 03
        can select among the trait's own rows by operand types without leaking
        to an unrelated root machine.
    */
    pub(in crate::names) fn lookup(&self, symbols: &SymbolTable, name: &str) -> RequirementLookup {
        self.lookup_in(symbols, self.owner, name)
    }

    pub(in crate::names) fn lookup_in(
        &self,
        symbols: &SymbolTable,
        owner: SymbolHandle,
        name: &str,
    ) -> RequirementLookup {
        if !owner.is_valid() {
            return RequirementLookup::NotFound;
        }
        let Some(requirements) = self.requirements.and_then(|scopes| scopes.get(owner)) else {
            let direct = symbols
                .child_handles(owner)
                .into_iter()
                .flatten()
                .filter(|&member| {
                    symbols.get(member).kind == symbols::SymbolKind::State
                        && symbols.name(member) == name
                        && symbols.symbol_source_is_selected(member)
                });
            return unique_requirement_lookup(direct);
        };
        // A targeted refinement clause has its own symbol for checking its
        // text. Only the base requirement it narrows can be called.
        let mut own_first: Option<SymbolHandle> = None;
        let mut any_first: Option<SymbolHandle> = None;
        let mut any_ambiguous = false;
        for &member in requirements {
            if symbols.name(member) != name || !symbols.symbol_source_is_selected(member) {
                continue;
            }
            if symbols.get(member).parent == owner {
                if own_first.is_some() {
                    return RequirementLookup::Ambiguous;
                }
                own_first = Some(member);
            } else if own_first.is_none() {
                if any_first.is_some() {
                    any_ambiguous = true;
                } else {
                    any_first = Some(member);
                }
            }
        }
        if let Some(member) = own_first {
            RequirementLookup::Unique(member)
        } else if any_ambiguous {
            RequirementLookup::Ambiguous
        } else if let Some(member) = any_first {
            RequirementLookup::Unique(member)
        } else {
            RequirementLookup::NotFound
        }
    }

    pub(in crate::names) fn select_in(
        &self,
        symbols: &SymbolTable,
        owner: SymbolHandle,
        name: &str,
    ) -> SymbolHandle {
        match self.lookup_in(symbols, owner, name) {
            RequirementLookup::Unique(selected) => selected,
            RequirementLookup::Ambiguous | RequirementLookup::NotFound => SymbolHandle::invalid(),
        }
    }
}

fn unique_requirement_lookup(
    mut matching: impl Iterator<Item = SymbolHandle>,
) -> RequirementLookup {
    match (matching.next(), matching.next()) {
        (Some(selected), None) => RequirementLookup::Unique(selected),
        (Some(_), Some(_)) => RequirementLookup::Ambiguous,
        (None, _) => RequirementLookup::NotFound,
    }
}

/// Names introduced by the stable package bindings in lexical scope.
pub(in crate::names) fn with_openings<'a, 'b>(
    parameters: &'a [crate::source_resolved::data::TypeParameter],
    types: &crate::source_resolved::types::TypeReferenceArena,
    annotations: impl IntoIterator<Item = &'b crate::source_resolved::types::TypeReference>,
) -> std::borrow::Cow<'a, [crate::source_resolved::data::TypeParameter]> {
    use crate::source_resolved::data::{TypeParameter, TypeParameterKind};
    if types.package_openings.is_empty() {
        return std::borrow::Cow::Borrowed(parameters);
    }
    let mut scoped = std::borrow::Cow::Borrowed(parameters);
    for reference in annotations {
        for opened in types.annotation_openings(reference) {
            if opened.symbol.is_valid() {
                scoped.to_mut().push(TypeParameter {
                    symbol: opened.symbol,
                    name: opened.name.clone(),
                    kind: TypeParameterKind::SomeType,
                    bounds: Default::default(),
                });
            }
        }
    }
    scoped
}

pub(in crate::names) fn with_local_openings<'a>(
    parameters: &'a [crate::source_resolved::data::TypeParameter],
    types: &crate::source_resolved::types::TypeReferenceArena,
    statements: &[crate::source_resolved::statement::Statement],
) -> std::borrow::Cow<'a, [crate::source_resolved::data::TypeParameter]> {
    use crate::source_resolved::statement::Statement;
    with_openings(
        parameters,
        types,
        statements.iter().filter_map(|statement| match statement {
            Statement::LocalData(local) => Some(&local.type_reference),
            _ => None,
        }),
    )
}

pub(in crate::names) struct MachineScope<'program> {
    pub(in crate::names) symbol: SymbolHandle,
    /* Bare requirement names of the trait this scope is lexically inside. */
    pub(in crate::names) lexical_requirements: LexicalRequirements<'program>,
    pub(in crate::names) attached_machines: &'program AttachedMachines,
    /* Each callee's binder roles, which decide how a static argument reads. */
    pub(in crate::names) binder_roles: &'program BinderRoles,
    pub(in crate::names) type_parameters: &'program [crate::source_resolved::data::TypeParameter],
    pub(in crate::names) attached_data_symbol: SymbolHandle,
    pub(in crate::names) inherited_data_members:
        Option<&'program [crate::source_resolved::data::DataMember]>,
    pub(in crate::names) owned_data: &'program [crate::source_resolved::machine::OwnedData],
    /*
        Only the already-stamped prefix of the current state's statements.
        Local receiver types cannot come from a later declaration or from the
        binding whose initializer is currently being resolved.
    */
    pub(in crate::names) prior_statements:
        &'program [crate::source_resolved::statement::Statement],
    /// The declared result's nominal data owner while resolving its
    /// contract. This selects fields, never a runtime value or permission.
    pub(in crate::names) contract_result_data: SymbolHandle,
    /*
        All top-level data definitions and the shared member arena -- lets the
        receiver walk resolve a NESTED member chain's declared field types
        (`self.p.a` -> `p: PairD` -> `a: BoxI`). Empty for scopes built outside
        body resolution (field-initializer resolution), where nested method
        receivers do not occur.
    */
    pub(in crate::names) data_definitions: &'program DataDefinitions,
    /* Alias headers supply argument roles, never runtime receiver members. */
    pub(in crate::names) type_aliases: &'program OrderedRootArena<TypeAliasDefinition>,
    pub(in crate::names) conformances:
        &'program OrderedRootArena<crate::source_resolved::trait_definition::Conformance>,
    pub(in crate::names) traits:
        &'program OrderedRootArena<crate::source_resolved::trait_definition::TraitDefinition>,
    pub(in crate::names) operand_owners:
        &'program Arena<crate::source_resolved::types::OperandLifetimeOwner>,
    pub(in crate::names) data_members: &'program Arena<DataMember>,
    pub(in crate::names) data_type_parameters: &'program Arena<TypeParameter>,
    pub(in crate::names) data_payload_fields:
        &'program Arena<crate::source_resolved::data::DataField>,
    pub(in crate::names) type_constraints:
        &'program Arena<crate::source_resolved::types::DomainConstraint>,
}

/*
    The reference bundle every contract-time `MachineScope` shares. The four
    scope literals in `symbols/contracts` differ only in the fields this
    constructor takes; the rest are constants.
*/
pub(in crate::names) struct ContractScopeContext<'program> {
    pub(in crate::names) attached_machines: &'program AttachedMachines,
    pub(in crate::names) binder_roles: &'program BinderRoles,
    pub(in crate::names) data_definitions: &'program DataDefinitions,
    pub(in crate::names) type_aliases: &'program OrderedRootArena<TypeAliasDefinition>,
    pub(in crate::names) conformances:
        &'program OrderedRootArena<crate::source_resolved::trait_definition::Conformance>,
    pub(in crate::names) traits:
        &'program OrderedRootArena<crate::source_resolved::trait_definition::TraitDefinition>,
    pub(in crate::names) operand_owners:
        &'program Arena<crate::source_resolved::types::OperandLifetimeOwner>,
    pub(in crate::names) data_members: &'program Arena<DataMember>,
    pub(in crate::names) data_type_parameters: &'program Arena<TypeParameter>,
    pub(in crate::names) data_payload_fields:
        &'program Arena<crate::source_resolved::data::DataField>,
    pub(in crate::names) type_constraints:
        &'program Arena<crate::source_resolved::types::DomainConstraint>,
}

impl<'program> ContractScopeContext<'program> {
    pub(in crate::names) fn scope(
        &self,
        symbol: SymbolHandle,
        lexical_requirements: LexicalRequirements<'program>,
        type_parameters: &'program [crate::source_resolved::data::TypeParameter],
        attached_data_symbol: SymbolHandle,
        inherited_data_members: Option<&'program [DataMember]>,
        owned_data: &'program [crate::source_resolved::machine::OwnedData],
    ) -> MachineScope<'program> {
        MachineScope {
            symbol,
            lexical_requirements,
            attached_machines: self.attached_machines,
            binder_roles: self.binder_roles,
            type_parameters,
            attached_data_symbol,
            inherited_data_members,
            owned_data,
            prior_statements: &[],
            contract_result_data: symbols::SymbolHandle::invalid(),
            data_definitions: self.data_definitions,
            type_aliases: self.type_aliases,
            conformances: self.conformances,
            traits: self.traits,
            operand_owners: self.operand_owners,
            data_members: self.data_members,
            data_type_parameters: self.data_type_parameters,
            data_payload_fields: self.data_payload_fields,
            type_constraints: self.type_constraints,
        }
    }
}

impl<'program> MachineScope<'program> {
    pub(in crate::names) fn declaration_scope(
        &self,
        declaration: SymbolHandle,
        parameters: &'program [TypeParameter],
    ) -> Self {
        Self {
            symbol: declaration,
            lexical_requirements: LexicalRequirements::none(),
            type_parameters: parameters,
            attached_data_symbol: SymbolHandle::invalid(),
            inherited_data_members: None,
            owned_data: &[],
            prior_statements: &[],
            contract_result_data: symbols::SymbolHandle::invalid(),
            ..*self
        }
    }

    /*
        A copied type operand's existing input receipt owns its names. An
        omitted/ambiguous header or malformed span supplies no lexical context.
    */
    pub(in crate::names) fn supplied_scope(
        &self,
        owner: crate::source_resolved::types::OperandLifetimeOwnerHandle,
    ) -> Option<Self> {
        let declaration = self.operand_owners.get(owner).declaration;
        if !declaration.is_valid() {
            return None;
        }
        let mut declarations = self
            .conformances
            .iter()
            .filter(|header| header.symbol == declaration)
            .map(|header| header.type_parameters)
            .chain(
                self.traits
                    .iter()
                    .filter(|header| header.symbol == declaration)
                    .map(|header| header.type_parameters),
            );
        let type_parameters = declarations.next()?;
        if declarations.next().is_some() {
            return None;
        }
        let parameters = self.data_type_parameters.span_or_empty(type_parameters);
        if parameters.len() != type_parameters.count() as usize {
            return None;
        }
        Some(self.declaration_scope(declaration, parameters))
    }
}

impl MachineScope<'_> {
    pub(in crate::names) fn attached_call_target(
        &self,
        symbols: &SymbolTable,
        owner: SymbolHandle,
        target: &crate::source_resolved::name::DiagnosticName,
    ) -> SymbolHandle {
        if !owner.is_valid() || symbols.get(owner).kind != symbols::SymbolKind::Data {
            return SymbolHandle::invalid();
        }
        let owner_attachments = self.attached_machines.positions_for_owner(owner);
        if owner_attachments.is_empty() {
            return SymbolHandle::invalid();
        }
        let mut owner_machines: Option<crate::tables::HandleSet<symbols::Symbol>> = None;
        let mut qualified_scratch = String::new();
        for attachment in owner_attachments
            .iter()
            .map(|index| &self.attached_machines.list[*index])
        {
            let state = attachment.entry;
            if !state.is_valid() || symbols.name(state) != target.as_str() {
                continue;
            }
            let owner_machines = owner_machines.get_or_insert_with(|| {
                owner_attachments
                    .iter()
                    .map(|index| self.attached_machines.list[*index].machine)
                    .collect()
            });
            let path = symbols.display_path(attachment.machine, "::");
            let selects = |path: &str| match symbols
                .lookup_top_level_by_name_and_kinds_from_source_matching(
                    path,
                    &[symbols::SymbolKind::Machine],
                    target.source_span(),
                    |candidate| owner_machines.contains(&candidate),
                ) {
                SymbolLookup::Unique(candidate) => candidate == attachment.machine,
                SymbolLookup::Ambiguous { first, second } => {
                    attachment.machine == first || attachment.machine == second
                }
                SymbolLookup::NotFound => false,
            };
            let mut visible = selects(&path);
            if !visible {
                for import in symbols.prelude_module_paths(target.source_span().source_id) {
                    let mut prefix_end = 0;
                    for member in import.split("::") {
                        prefix_end += member.len();
                        qualified_scratch.clear();
                        qualified_scratch.push_str(&import[..prefix_end]);
                        qualified_scratch.push_str("::");
                        qualified_scratch.push_str(&path);
                        if selects(&qualified_scratch) {
                            visible = true;
                            break;
                        }
                        prefix_end += 2;
                    }
                    if visible {
                        break;
                    }
                }
            }
            if visible {
                return state;
            }
        }
        SymbolHandle::invalid()
    }

    pub(in crate::names) fn field_type_reference(
        &self,
        symbols: &SymbolTable,
        field_symbol: SymbolHandle,
    ) -> Option<&crate::source_resolved::types::TypeReference> {
        if symbols.get(self.symbol).kind == symbols::SymbolKind::Variant
            && symbols.get(field_symbol).parent == self.symbol
        {
            let payload = self
                .inherited_data_members?
                .iter()
                .find_map(|member| match member {
                    DataMember::Variant(variant) if variant.symbol == self.symbol => {
                        Some(variant.payload)
                    }
                    _ => None,
                })?;
            return self
                .data_payload_fields
                .span_or_empty(payload)
                .iter()
                .find(|field| field.symbol == field_symbol)
                .map(|field| &field.type_reference);
        }
        if let Some(data_members) = self.inherited_data_members {
            for member in data_members {
                let crate::source_resolved::data::DataMember::Field(field) = member else {
                    continue;
                };
                if field.symbol == field_symbol
                    || (field_symbol.is_valid()
                        && field.name.as_str() == symbols.name(field_symbol))
                {
                    return Some(&field.type_reference);
                }
            }
        }

        self.owned_data
            .iter()
            .find(|owned_data| owned_data.symbol == field_symbol)
            .map(|owned_data| &owned_data.type_reference)
    }

    /*
        Walk a `self`-rooted member chain of SPELLED names (`["self", "p", "a"]`)
        through the declared field types and return the exact type symbol AFTER the last
        segment (`"BoxI"` for `self.p.a` where `a: BoxI`). Each hop's field type
        must be a plain `Named` type: shell-wrapped intermediates (`@mutable`,
        constrained, arrays) return `None` -- conservative, so an unsupported
        nested receiver keeps the existing loud unresolved-call error rather
        than silently binding 0. `None` unless the root is `self` and every hop
        resolves. Used by the nested-receiver symbol stamping (rung 2b of the
        receiver-place staircase).
    */
    pub(in crate::names) fn nested_self_chain_type(&self, chain: &[&str]) -> Option<SymbolHandle> {
        let (root, hops) = chain.split_first()?;
        if !is_self_receiver(root) {
            return None;
        }
        let mut current_symbol = self.attached_data_symbol;
        if !current_symbol.is_valid() {
            return None;
        }
        for hop in hops {
            let definition = self.data_definitions.by_symbol(current_symbol)?;
            let field = self
                .data_members
                .span_or_empty(definition.storage.members)
                .iter()
                .find_map(|member| match member {
                    DataMember::Field(field) if field.name.as_str() == *hop => Some(field),
                    _ => None,
                })?;
            current_symbol = match &field.type_reference {
                TypeReference::Named { symbol, .. } if symbol.is_valid() => *symbol,
                _ => return None,
            };
        }
        Some(current_symbol)
    }
}
