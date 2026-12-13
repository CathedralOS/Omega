/*
    Closed conformance blocks: exact requirement rows, and routing of the
    requirement calls conformance member bodies make.

    Each closed block's rows resolve against the trait catalog, including
    inherited defaults and same-named overloads. Calls an inline member makes
    to inherited requirements select this block's rows, never an ambient
    attached machine sharing the leaf name. Every trait default instantiation
    dispatches its authoring trait's requirements through its own
    implementation's rows.
*/

use crate::declaration_selection::ResolvedAuthoredCallBinding;
use crate::resolver::SelectedMachines;
use crate::selections::body_calls::retarget_machine_calls;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::expression::StaticMachineArgument;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::signature::StateSignature;
use crate::source_resolved::state::State;
use crate::source_resolved::trait_definition::{Conformance, ConformanceRow, ConformanceRowSource};
use crate::source_resolved::types::{TypeConstraint, TypeReference};
use crate::source_symbols::SymbolLookup;
use diagnostics::Diagnostic;
use std::sync::Arc;
use symbols::{SymbolHandle, SymbolKind};

const EMPTY_BUCKET_SLOT: u32 = u32::MAX;

struct FlatSymbolMap<Value> {
    entries: Vec<(SymbolHandle, Value)>,
    buckets: Vec<u32>,
}

impl<Value> Default for FlatSymbolMap<Value> {
    fn default() -> Self {
        Self::new()
    }
}

impl<Value> FlatSymbolMap<Value> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    fn with_capacity(expected_entries: usize) -> Self {
        if expected_entries == 0 {
            return Self::new();
        }
        let bucket_capacity = expected_entries
            .saturating_mul(2)
            .max(8)
            .next_power_of_two();
        Self {
            entries: Vec::with_capacity(expected_entries),
            buckets: vec![EMPTY_BUCKET_SLOT; bucket_capacity],
        }
    }

    fn hash_symbol_handle(symbol: SymbolHandle) -> usize {
        let packed = (symbol.arena_index() as u64) | ((symbol.generation() as u64) << 32);
        let mixed = packed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 32)) as usize
    }

    fn get(&self, key: SymbolHandle) -> Option<&Value> {
        if self.buckets.is_empty() {
            return None;
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_symbol_handle(key) & bucket_mask;
        for _ in 0..self.buckets.len() {
            let entry_slot = self.buckets[bucket_index];
            if entry_slot == EMPTY_BUCKET_SLOT {
                return None;
            }
            let (entry_key, entry_value) = &self.entries[entry_slot as usize];
            if *entry_key == key {
                return Some(entry_value);
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
        None
    }

    fn contains_key(&self, key: SymbolHandle) -> bool {
        self.get(key).is_some()
    }

    fn insert(&mut self, key: SymbolHandle, value: Value) {
        self.ensure_bucket_capacity_for_insert();
        let bucket_mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_symbol_handle(key) & bucket_mask;
        loop {
            let entry_slot = self.buckets[bucket_index];
            if entry_slot == EMPTY_BUCKET_SLOT {
                let new_entry_slot =
                    u32::try_from(self.entries.len()).expect("FlatSymbolMap entry count overflow");
                self.entries.push((key, value));
                self.buckets[bucket_index] = new_entry_slot;
                return;
            }
            let (entry_key, entry_value) = &mut self.entries[entry_slot as usize];
            if *entry_key == key {
                *entry_value = value;
                return;
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
    }

    fn insert_if_absent(&mut self, key: SymbolHandle, value: Value) {
        self.insert_if_absent_with(key, || value);
    }

    fn insert_if_absent_with(&mut self, key: SymbolHandle, build_value: impl FnOnce() -> Value) {
        self.ensure_bucket_capacity_for_insert();
        let bucket_mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_symbol_handle(key) & bucket_mask;
        loop {
            let entry_slot = self.buckets[bucket_index];
            if entry_slot == EMPTY_BUCKET_SLOT {
                let new_entry_slot =
                    u32::try_from(self.entries.len()).expect("FlatSymbolMap entry count overflow");
                self.entries.push((key, build_value()));
                self.buckets[bucket_index] = new_entry_slot;
                return;
            }
            if self.entries[entry_slot as usize].0 == key {
                return;
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
    }

    fn ensure_bucket_capacity_for_insert(&mut self) {
        let next_entry_count = self.entries.len() + 1;
        if self.buckets.is_empty() || next_entry_count * 10 > self.buckets.len() * 7 {
            let next_bucket_capacity = if self.buckets.is_empty() {
                8
            } else {
                self.buckets.len() * 2
            };
            let mut next_buckets = vec![EMPTY_BUCKET_SLOT; next_bucket_capacity];
            let bucket_mask = next_bucket_capacity - 1;
            for (entry_index, (entry_key, _)) in self.entries.iter().enumerate() {
                let mut bucket_index = Self::hash_symbol_handle(*entry_key) & bucket_mask;
                while next_buckets[bucket_index] != EMPTY_BUCKET_SLOT {
                    bucket_index = (bucket_index + 1) & bucket_mask;
                }
                next_buckets[bucket_index] =
                    u32::try_from(entry_index).expect("FlatSymbolMap entry index overflow");
            }
            self.buckets = next_buckets;
        }
    }
}

struct TraitCatalog<'program> {
    entries: Vec<TraitCatalogEntry<'program>>,
    by_symbol: FlatSymbolMap<usize>,
    requirement_parameters: FlatSymbolMap<usize>,
}

impl<'program> TraitCatalog<'program> {
    fn build(program: &'program SymbolResolvedTrees) -> Self {
        let mut entries = Vec::with_capacity(program.traits.len());
        let mut by_symbol = FlatSymbolMap::with_capacity(program.traits.len());
        let mut requirement_parameters = FlatSymbolMap::new();
        for trait_definition in program.traits.iter() {
            let entry_index = entries.len();
            by_symbol.insert_if_absent(trait_definition.symbol, entry_index);
            let parents = program
                .trait_requirements(trait_definition.requires)
                .iter()
                .map(|parent| parent.symbol)
                .collect();
            let signatures = program.trait_machine_signatures(trait_definition.machines);
            let mut requirements = Vec::with_capacity(signatures.len());
            for (ordinal, requirement) in signatures.iter().enumerate() {
                requirement_parameters
                    .insert_if_absent(requirement.symbol, requirement.parameters.len());
                requirements.push(RequirementCatalogEntry {
                    ordinal,
                    declaring_trait: trait_definition.symbol,
                    declaring_trait_name: &trait_definition.name,
                    requirement: requirement.symbol,
                    requirement_name: &requirement.name,
                    is_default: requirement.is_default,
                    signature: requirement,
                });
            }
            entries.push(TraitCatalogEntry {
                symbol: trait_definition.symbol,
                parents,
                requirements,
            });
        }
        Self {
            entries,
            by_symbol,
            requirement_parameters,
        }
    }

    fn get(&self, symbol: SymbolHandle) -> Option<&TraitCatalogEntry<'program>> {
        self.by_symbol
            .get(symbol)
            .map(|&entry_index| &self.entries[entry_index])
    }

    fn parameter_count(&self, requirement: SymbolHandle) -> usize {
        self.requirement_parameters
            .get(requirement)
            .copied()
            .unwrap_or(0)
    }
}

struct TraitCatalogEntry<'program> {
    symbol: SymbolHandle,
    parents: Vec<SymbolHandle>,
    requirements: Vec<RequirementCatalogEntry<'program>>,
}

#[derive(Clone, Copy)]
struct RequirementCatalogEntry<'program> {
    ordinal: usize,
    declaring_trait: SymbolHandle,
    declaring_trait_name: &'program DiagnosticName,
    requirement: SymbolHandle,
    requirement_name: &'program DiagnosticName,
    is_default: bool,
    signature: &'program StateSignature,
}

/*
    Returns each machine's new ordinal (`None` for a dropped synthesized
    default that no row selected), so ordinal-keyed sidecars such as deferred
    machine bodies stay joined to the same declaration.
*/
pub(crate) fn normalize_closed_conformance_blocks(
    program: &mut SymbolResolvedTrees,
) -> Result<Vec<Option<usize>>, Diagnostic> {
    if program.conformances.is_empty() {
        return Ok((0..program.machines.len()).map(Some).collect());
    }
    let normalized = {
        let trait_catalog = TraitCatalog::build(program);
        program
            .conformances
            .iter()
            .map(|conformance| {
                normalize_one(
                    program,
                    conformance
                        .alias
                        .as_ref()
                        .map_or("<unnamed implementation>", DiagnosticName::as_str),
                    conformance.trait_name.as_str(),
                    conformance.trait_symbol,
                    &conformance.rows,
                    &trait_catalog,
                )
            })
            .collect::<Result<Vec<_>, _>>()?
    };
    let synthesized_default_candidates = program
        .conformances
        .iter()
        .flat_map(|conformance| {
            conformance
                .rows
                .iter()
                .filter(|row| row.source == ConformanceRowSource::TraitDefault)
                .filter_map(|row| {
                    let ordinal = row.provisional_realization_ordinal?;
                    (ordinal < program.machines.len()).then(|| program.machines[ordinal].symbol)
                })
        })
        .collect::<Vec<_>>();

    let mut normalized = normalized.into_iter();
    program.conformances.for_each_mut(|conformance| {
        conformance.rows = normalized
            .next()
            .expect("one normalized row map per conformance");
    });
    let mut ordinals = Vec::with_capacity(program.machines.len());
    if synthesized_default_candidates.is_empty() {
        ordinals.extend((0..program.machines.len()).map(Some));
    } else {
        let selected_realizations =
            SymbolKeySet::from_handles(program.conformances.iter().flat_map(|conformance| {
                conformance
                    .rows
                    .iter()
                    .map(|row| row.realization_machine)
                    .filter(|symbol| symbol.is_valid())
            }));
        let discarded_roots = SymbolKeySet::from_handles(
            synthesized_default_candidates
                .into_iter()
                .filter(|symbol| !selected_realizations.contains(*symbol)),
        );
        if discarded_roots.is_empty() {
            ordinals.extend((0..program.machines.len()).map(Some));
        } else {
            let mut discarded_symbols = Vec::new();
            let mut discarded_keys = Vec::new();
            for machine in program.machines.iter() {
                if discarded_roots.contains(machine.lexical_root(&program.machines).symbol) {
                    discarded_symbols.push(machine.symbol);
                    discarded_keys
                        .push((machine.symbol.arena_index(), machine.symbol.generation()));
                }
            }
            let discarded = SymbolKeySet::from_keys(discarded_keys);
            if discarded.is_empty() {
                ordinals.extend((0..program.machines.len()).map(Some));
            } else {
                let mut retained_count = 0;
                program.machines.retain(|machine| {
                    let retain = !discarded.contains(machine.symbol);
                    ordinals.push(retain.then_some(retained_count));
                    retained_count += usize::from(retain);
                    retain
                });
                for declaration in discarded_symbols {
                    program.symbols.clear_declaration_owner(declaration);
                }
            }
        }
    }
    for machine in program.machines.iter() {
        if machine.lexical_parent.is_valid() && !program.machines.contains(machine.lexical_parent) {
            return Err(Diagnostic::error(
                "retained nested machine lost its enclosing declaration",
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
        }
    }
    Ok(ordinals)
}

struct SymbolKeySet {
    keys: Vec<(u32, u32)>,
}

impl SymbolKeySet {
    fn from_handles(handles: impl IntoIterator<Item = SymbolHandle>) -> Self {
        Self::from_keys(
            handles
                .into_iter()
                .map(|handle| (handle.arena_index(), handle.generation()))
                .collect(),
        )
    }

    fn from_keys(mut keys: Vec<(u32, u32)>) -> Self {
        if keys.len() > 1 && !keys.windows(2).all(|pair| pair[0] < pair[1]) {
            keys.sort_unstable();
            keys.dedup();
        }
        Self { keys }
    }

    fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    fn contains(&self, handle: SymbolHandle) -> bool {
        !self.keys.is_empty()
            && self
                .keys
                .binary_search(&(handle.arena_index(), handle.generation()))
                .is_ok()
    }
}

#[derive(Clone)]
struct RequirementRoute {
    requirement: SymbolHandle,
    realization_state: SymbolHandle,
    /*
        The requirement's authored formals. A call passing one operand more
        is a selector call (`Trait::member(selector, data...)`), which
        dispatches at runtime instead of naming this block's row.
    */
    parameter_count: usize,
}

#[derive(Clone)]
struct ConformanceRoutingPlan {
    machine: SymbolHandle,
    routes: Arc<[RequirementRoute]>,
    /* Present when `machine` instantiates a trait default body. */
    default_body: Option<DefaultBodyScope>,
}

/*
    What a default body may not name: the rows its implementation supplies
    beyond the authoring trait's requirement surface.
*/
#[derive(Clone)]
struct DefaultBodyScope {
    declaring_trait: SymbolHandle,
    /* The named implementation this instantiation serves, for diagnostics. */
    implementation: String,
    hidden_names: Vec<DiagnosticName>,
}

impl DefaultBodyScope {
    fn new<'name>(
        declaring_trait: SymbolHandle,
        implementation: String,
        trait_catalog: &TraitCatalog<'_>,
        conformance_names: impl IntoIterator<Item = &'name DiagnosticName>,
    ) -> Self {
        let mut surface = Vec::new();
        collect_requirement_closure(
            declaring_trait,
            trait_catalog,
            &mut Vec::new(),
            &mut surface,
        );
        let mut hidden_names = Vec::<DiagnosticName>::new();
        for name in conformance_names {
            if !surface
                .iter()
                .any(|requirement| requirement.requirement_name.as_str() == name.as_str())
                && !hidden_names
                    .iter()
                    .any(|hidden| hidden.as_str() == name.as_str())
            {
                hidden_names.push(name.clone());
            }
        }
        Self {
            declaring_trait,
            implementation,
            hidden_names,
        }
    }
}

/*
    A call through a named implementation (`Ascending::before(left, right)`)
    selects that implementation's row for the requirement it names. The row's
    public requirement remains the call target until typed preparation closes
    and retains the selected map. Replacing it with the private realization
    here would erase that source selection before its contract can be checked.
    A requirement name that matches no row, or several inherited rows, leaves
    the call unresolved so checking rejects it rather than choosing one.
    Constant initializers bind that same public requirement during constant
    finalization, before their authored selection is recorded.
*/
pub(crate) fn route_named_implementation_calls(
    program: &mut SymbolResolvedTrees,
    work: &SelectedMachines,
    headers_rewalked: bool,
    first_signature_contract: usize,
) {
    if program.conformances.is_empty() {
        return;
    }
    let has_new_contracts =
        program.tables.declarations.signature_contracts.len() > first_signature_contract;
    if !headers_rewalked && work.is_empty() && !has_new_contracts {
        return;
    }
    let mut implementation_rows: FlatSymbolMap<Vec<(DiagnosticName, SymbolHandle)>> =
        FlatSymbolMap::with_capacity(program.conformances.len());
    for conformance in &program.conformances {
        if conformance.rows.is_empty() {
            continue;
        }
        implementation_rows.insert_if_absent_with(conformance.symbol, || {
            conformance
                .rows
                .iter()
                .map(|row| (row.requirement_name.clone(), row.requirement))
                .collect()
        });
    }
    if implementation_rows.entries.is_empty() {
        return;
    }
    let mut select_requirement = |site: &super::body_calls::CallSite<'_>| {
        named_implementation_requirement(&implementation_rows, site)
    };
    let contract_start = if headers_rewalked {
        0
    } else {
        first_signature_contract
    };
    let mut walk = super::body_calls::CallRetargetWalk::default();
    super::body_calls::retarget_signature_contract_calls(
        program,
        contract_start,
        &mut walk,
        &mut select_requirement,
    );
    let machines = program
        .machines
        .iter()
        .filter(|machine| headers_rewalked || work.contains(machine.symbol))
        .map(|machine| machine.symbol)
        .collect::<Vec<_>>();
    for machine in machines {
        super::body_calls::retarget_machine_calls(
            program,
            machine,
            work.contains(machine),
            &mut walk,
            &mut select_requirement,
        );
    }
}

/*
    A named value selects the same public member as a call through that
    implementation. Resolve it before recording its authored path selections;
    the separate typed application still owns the complete public signature.
    Restrict work to this resolution's actual expression frontier.
*/
pub(crate) fn bind_named_implementation_values(
    program: &mut SymbolResolvedTrees,
    work: &[crate::source_resolved::expression::ExpressionHandle],
) -> Result<(), Diagnostic> {
    use crate::source_resolved::expression::ExpressionNode;
    use crate::source_symbols::JoinedPath;

    if program.conformances.is_empty() || work.is_empty() {
        return Ok(());
    }
    let mut routing: Option<ProvisionalBodyCallRouting<'_>> = None;
    let mut selected = Vec::new();
    for &expression in work {
        let table = &program.tables.bodies.expressions;
        let ExpressionNode::Name(path) = table.expression(expression) else {
            continue;
        };
        if path.static_application.is_valid() || !path.head_symbol.is_valid() {
            continue;
        }
        let at = table.source_span(expression);
        let refuse = |reason: &str| {
            Diagnostic::error(reason)
                .with_source_span(at)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidConformanceMember)
        };
        let nodes = program.symbols.symbols().nodes();
        if !nodes.is_valid(path.head_symbol) {
            return Err(refuse("named implementation value has a stale declaration"));
        }
        let root_kind = program.symbols.get(path.head_symbol).kind;
        if path.symbol.is_valid()
            || !matches!(root_kind, SymbolKind::Module | SymbolKind::Conformance)
        {
            continue;
        }
        let names = table.name_path_members(path.members);
        if names.is_empty() || names.len() != path.members.count() as usize {
            return Err(refuse("named implementation value has a stale member path"));
        }
        let Some((member, namespace_names)) =
            names.split_last().filter(|(_, prefix)| !prefix.is_empty())
        else {
            // A bare namespace remains an ordinary static operand or receiver.
            continue;
        };
        let namespace_source = source_text::SourceSpan::new(
            namespace_names[0].source_span().source_id,
            source_text::Span::new(
                namespace_names[0].source_span().span.start,
                namespace_names
                    .last()
                    .expect("nonempty namespace")
                    .source_span()
                    .span
                    .end,
            ),
        );
        let namespace = match program
            .symbols
            .lookup_top_level_by_name_and_kinds_from_source_matching(
                &namespace_names.joined_path(),
                &[SymbolKind::Conformance],
                namespace_source,
                |_| true,
            ) {
            SymbolLookup::Unique(namespace) => namespace,
            SymbolLookup::Ambiguous { .. } => {
                return Err(refuse(
                    "named implementation value has an ambiguous namespace",
                ));
            }
            SymbolLookup::NotFound if root_kind == SymbolKind::Module => continue,
            SymbolLookup::NotFound => {
                return Err(refuse(
                    "named implementation value lost its selected namespace",
                ));
            }
        };
        // The canonical source lookup owns visibility. The retained root
        // still owns this path: a same-spelled map under another module or
        // behind a value binding cannot replace it.
        let mut namespace_path = Vec::new();
        let mut current = namespace;
        for _ in namespace_names {
            if !nodes.is_valid(current) {
                return Err(refuse(
                    "named implementation namespace has a stale declaration",
                ));
            }
            namespace_path.push(current);
            if current == path.head_symbol {
                break;
            }
            current = program.symbols.namespace_parent(current);
        }
        if namespace_path.last() != Some(&path.head_symbol) {
            return Err(refuse(
                "named implementation value changed its selected root",
            ));
        }
        namespace_path.reverse();
        let namespace_start = namespace_names.len() - namespace_path.len();
        let binding = routing
            .get_or_insert_with(|| ProvisionalBodyCallRouting::new(program))
            .named_member_binding(namespace, None, member)
            .map_err(|reason| refuse(&reason))?;
        if !nodes.is_valid(binding.original) {
            return Err(refuse(
                "named implementation value differs from its exact requirement row",
            ));
        }
        let member_symbols = table.name_path_member_symbols(path.member_symbols);
        if member_symbols.len() != names.len()
            || member_symbols
                .iter()
                .any(|symbol| symbol.is_valid() && !nodes.is_valid(*symbol))
            || member_symbols[..namespace_start]
                .iter()
                .any(|symbol| symbol.is_valid())
            || member_symbols[namespace_start..namespace_names.len()]
                .iter()
                .zip(&namespace_path)
                .any(|(retained, selected)| retained.is_valid() && retained != selected)
            || member_symbols
                .last()
                .is_some_and(|symbol| symbol.is_valid())
        {
            return Err(refuse(
                "named implementation value has stale or mismatched path selections",
            ));
        }
        namespace_path.push(binding.original);
        selected.push((
            expression,
            path.member_symbols,
            namespace_start,
            namespace_path,
        ));
    }
    for (expression, members, start, namespace_path) in selected {
        let table = &mut program.tables.bodies.expressions;
        for (position, &declaration) in namespace_path.iter().enumerate() {
            let offset = u32::try_from(start + position).map_err(|_| {
                Diagnostic::error("named implementation path offset overflow")
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
            })?;
            table.set_name_path_member_symbol_at_offset(members, offset, declaration);
        }
        let requirement = *namespace_path.last().expect("selected public member");
        let ExpressionNode::Name(path) = table.expression_mut(expression) else {
            unreachable!("selected named value changed expression kind");
        };
        path.symbol = requirement;
    }
    Ok(())
}

fn named_implementation_requirement(
    implementation_rows: &FlatSymbolMap<Vec<(DiagnosticName, SymbolHandle)>>,
    site: &super::body_calls::CallSite<'_>,
) -> Option<SymbolHandle> {
    if !site.receiver_symbol.is_valid() {
        return None;
    }
    let rows = implementation_rows.get(site.receiver_symbol)?;
    Some(
        named_requirement(
            rows.iter().map(|(name, requirement)| (name, *requirement)),
            site.member.as_str(),
        )
        .unwrap_or_else(|_| SymbolHandle::invalid()),
    )
}

fn named_requirement<'name>(
    rows: impl Iterator<Item = (&'name DiagnosticName, SymbolHandle)>,
    member: &str,
) -> Result<SymbolHandle, &'static str> {
    let mut matches = rows.filter(|(name, _)| name.as_str() == member);
    let selected = matches
        .next()
        .map(|(_, requirement)| requirement)
        .ok_or("has no matching requirement row")?;
    if matches.next().is_some() {
        return Err("has more than one matching requirement row");
    }
    Ok(selected)
}

/*
    Calls a conformance's own member bodies make to its requirements select
    that conformance's exact rows, never an ambient attached machine that
    happens to share the leaf name.

    An inline member sees the implemented trait. A default sees the trait
    where it was declared. Name resolution selects a requirement or a nearer
    lexical declaration before this pass. Only requirement symbols can select
    a row. A default that names a row outside its trait's surface is rejected
    here, where that implementation is known: the
    trait author cannot see what a particular implementation adds.
    A machine named by a selection row remains that ordinary machine: it has no
    enclosing conformance context and may be shared by several blocks.
*/
pub(crate) fn route_conformance_requirement_calls(
    program: &mut SymbolResolvedTrees,
    work: &SelectedMachines,
    headers_rewalked: bool,
) -> Result<(), Vec<Diagnostic>> {
    if program.conformances.is_empty() {
        return Ok(());
    }
    let relevant_owners = (!headers_rewalked).then(|| {
        SymbolKeySet::from_handles(
            program
                .machines
                .iter()
                .filter(|machine| work.contains(machine.symbol))
                .map(|machine| machine.lexical_root(&program.machines).symbol),
        )
    });
    if let Some(owners) = &relevant_owners
        && (owners.is_empty()
            || !program.conformances.iter().any(|conformance| {
                conformance.rows.iter().any(|row| {
                    row.source.owns_realization() && owners.contains(row.realization_machine)
                })
            }))
    {
        return Ok(());
    }
    let plans = {
        let trait_catalog = TraitCatalog::build(program);
        let mut plans = FlatSymbolMap::new();
        for conformance in program.conformances.iter().filter(|conformance| {
            relevant_owners.as_ref().is_none_or(|owners| {
                conformance.rows.iter().any(|row| {
                    row.source.owns_realization() && owners.contains(row.realization_machine)
                })
            })
        }) {
            for plan in
                conformance_routing_plans(program, conformance, &conformance.rows, &trait_catalog)
            {
                plans.insert(plan.machine, plan);
            }
        }
        plans
    };
    let bodies = program
        .machines
        .iter()
        .filter(|machine| headers_rewalked || work.contains(machine.symbol))
        .filter_map(|machine| {
            let owner = machine.lexical_root(&program.machines).symbol;
            Some((machine.symbol, plans.get(owner)?))
        })
        .collect::<Vec<_>>();

    let mut hidden_calls = Vec::new();
    let mut walk = super::body_calls::CallRetargetWalk::default();
    for (machine, plan) in bodies {
        retarget_machine_calls(
            program,
            machine,
            work.contains(machine),
            &mut walk,
            &mut |site| {
                let routed = plan.binding(site).map(|binding| binding.selected);
                if routed.is_none()
                    && !site.requirement_application.is_valid()
                    && !site.target_symbol.is_valid()
                    && site.local_receiver
                    && let Some(scope) = &plan.default_body
                    && scope
                        .hidden_names
                        .iter()
                        .any(|hidden| hidden.as_str() == site.member.as_str())
                {
                    hidden_calls.push((
                        scope.declaring_trait,
                        scope.implementation.clone(),
                        site.member.clone(),
                    ));
                }
                routed
            },
        );
    }
    let diagnostics = hidden_calls
    .into_iter()
    .filter(|(_, _, call)| {
        program
            .symbols
            .find_top_level_declaration_or_operator_family_from_source(
                call.as_str(),
                &[
                    symbols::SymbolKind::Machine,
                    symbols::SymbolKind::Operator,
                    symbols::SymbolKind::BuiltinFunction,
                ],
                call.source_span(),
            )
            .is_none()
    })
    .map(|(declaring_trait, implementation, call)| {
        let trait_name = program.symbols.display_path(declaring_trait, "::");
        Diagnostic::error(format!(
            "default method in trait `{trait_name}` calls `{}`, which is not a requirement of `{trait_name}` or its supertraits (when instantiating `{implementation}`)",
            call.as_str()
        ))
        .with_source_span(call.source_span())
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidConformanceMember)
    })
    .collect::<Vec<_>>();
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

#[inline]
fn requirement_sort_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

impl ConformanceRoutingPlan {
    fn binding(
        &self,
        site: &super::body_calls::CallSite<'_>,
    ) -> Option<ResolvedAuthoredCallBinding> {
        if site.requirement_application.is_valid() {
            return None;
        }
        let target_key = requirement_sort_key(site.target_symbol);
        let start = self
            .routes
            .partition_point(|route| requirement_sort_key(route.requirement) < target_key);
        let route = self.routes[start..]
            .iter()
            .take_while(|route| route.requirement == site.target_symbol)
            .find(|route| site.argument_count != route.parameter_count + 1)?;
        Some(ResolvedAuthoredCallBinding {
            selected: route.realization_state,
            original: route.requirement,
        })
    }
}

fn conformance_routing_plans(
    program: &SymbolResolvedTrees,
    conformance: &Conformance,
    rows: &[ConformanceRow],
    trait_catalog: &TraitCatalog<'_>,
) -> Vec<ConformanceRoutingPlan> {
    if rows.is_empty() {
        return Vec::new();
    }
    let mut routes_vec: Vec<RequirementRoute> = rows
        .iter()
        .filter(|row| row.realization_state.is_valid())
        .map(|row| RequirementRoute {
            requirement: row.requirement,
            realization_state: row.realization_state,
            parameter_count: trait_catalog.parameter_count(row.requirement),
        })
        .collect();
    if routes_vec.len() > 1 {
        routes_vec.sort_by_key(|route| requirement_sort_key(route.requirement));
    }
    let routes: Arc<[RequirementRoute]> = routes_vec.into();
    rows.iter()
        .filter(|row| row.source.owns_realization() && row.realization_machine.is_valid())
        .map(|row| {
            let declaring_trait = program
                .machine(row.realization_machine)
                .map_or_else(SymbolHandle::invalid, |machine| {
                    machine.trait_default_origin.declaring_trait
                });
            ConformanceRoutingPlan {
                machine: row.realization_machine,
                routes: Arc::clone(&routes),
                default_body: declaring_trait.is_valid().then(|| {
                    DefaultBodyScope::new(
                        declaring_trait,
                        conformance
                            .alias
                            .as_ref()
                            .map_or_else(String::new, |name| name.as_str().to_owned()),
                        trait_catalog,
                        rows.iter().map(|row| &row.requirement_name),
                    )
                }),
            }
        })
        .collect()
}

/*
    Source dependencies can need a member body before executable call routing.
    Prepare the same declaration-owned plans against one immutable program.
    Only reached conformances are normalized; unrelated unfinished rows do not
    become dependencies. The caller checks retained typed selections separately.
*/
pub(crate) struct ProvisionalBodyCallRouting<'program> {
    program: &'program SymbolResolvedTrees,
    trait_catalog: Option<TraitCatalog<'program>>,
    owner_namespaces: FlatSymbolMap<SymbolHandle>,
    conformances: FlatSymbolMap<PreparedConformanceRouting>,
}

struct PreparedConformanceRouting {
    rows: Vec<ConformanceRow>,
    plans: Vec<ConformanceRoutingPlan>,
}

impl<'program> ProvisionalBodyCallRouting<'program> {
    pub(crate) fn new(program: &'program SymbolResolvedTrees) -> Self {
        Self {
            program,
            trait_catalog: None,
            owner_namespaces: FlatSymbolMap::new(),
            conformances: FlatSymbolMap::new(),
        }
    }

    pub(crate) fn binding(
        &mut self,
        machine: SymbolHandle,
        site: &super::body_calls::CallSite<'_>,
    ) -> Result<Option<ResolvedAuthoredCallBinding>, String> {
        let machine = self.program.machine(machine).map_or(machine, |body| {
            body.lexical_root(&self.program.machines).symbol
        });
        let namespace = if let Some(&namespace) = self.owner_namespaces.get(machine) {
            namespace
        } else {
            let namespace = crate::names::owned_conformance_namespace(self.program, machine)?;
            self.owner_namespaces.insert(machine, namespace);
            namespace
        };
        if !namespace.is_valid() {
            return Ok(None);
        }
        let conformance = self.prepared_conformance(namespace)?;
        let mut selected = conformance
            .plans
            .iter()
            .filter(|plan| plan.machine == machine);
        let plan = selected
            .next()
            .ok_or("source call has no owned implementation body")?;
        if selected.next().is_some() {
            return Err("source call has ambiguous owned implementation bodies".into());
        }
        Ok(plan.binding(site))
    }

    /*
        A named map selects a public requirement, while its exact row supplies
        the separate body demand. Keep that source identity before and after
        executable routing, including calls in constant initializers.
    */
    pub(crate) fn named_binding(
        &mut self,
        site: &super::body_calls::CallSite<'_>,
        static_arguments: &[StaticMachineArgument],
    ) -> Result<Option<ResolvedAuthoredCallBinding>, String> {
        let program = self.program;
        let target = program.symbols.get(site.target_symbol);
        let parent_kind = program.symbols.get(target.parent).kind;
        let (implementation, explicit_requirement) =
            if program.symbols.get(site.receiver_symbol).kind == SymbolKind::Conformance {
                (site.receiver_symbol, None)
            } else if target.kind == SymbolKind::State && parent_kind == SymbolKind::Trait {
                let Some(argument) = static_arguments.last() else {
                    return Ok(None);
                };
                if program.symbols.get(argument.symbol).kind != SymbolKind::Conformance {
                    return Ok(None);
                }
                (argument.symbol, Some(site.target_symbol))
            } else {
                return Ok(None);
            };
        self.named_member_binding(implementation, explicit_requirement, site.member)
            .map(Some)
    }

    fn named_member_binding(
        &mut self,
        implementation: SymbolHandle,
        explicit_requirement: Option<SymbolHandle>,
        member: &DiagnosticName,
    ) -> Result<ResolvedAuthoredCallBinding, String> {
        let program = self.program;
        let rows = &self.prepared_conformance(implementation)?.rows;
        let requirement = if let Some(requirement) = explicit_requirement {
            requirement
        } else {
            named_requirement(
                rows.iter()
                    .map(|row| (&row.requirement_name, row.requirement)),
                member.as_str(),
            )
            .map_err(|reason| {
                format!(
                    "named implementation `{}` {reason} for `{}`",
                    program.symbols.display_path(implementation, "::"),
                    member,
                )
            })?
        };
        let mut matches = rows.iter().filter(|row| row.requirement == requirement);
        let selected = matches
            .next()
            .map(|row| row.realization_state)
            .filter(|state| state.is_valid())
            .unwrap_or(requirement);
        if matches.next().is_some() {
            return Err("named implementation call has ambiguous exact requirement rows".into());
        }
        Ok(ResolvedAuthoredCallBinding {
            selected,
            original: requirement,
        })
    }

    fn prepared_conformance(
        &mut self,
        namespace: SymbolHandle,
    ) -> Result<&PreparedConformanceRouting, String> {
        if !self.conformances.contains_key(namespace) {
            self.prepare_namespace(namespace)?;
        }
        self.conformances
            .get(namespace)
            .ok_or_else(|| "source call has no prepared implementation declaration".into())
    }

    fn prepare_namespace(&mut self, namespace: SymbolHandle) -> Result<(), String> {
        let mut conformances = self
            .program
            .conformances
            .iter()
            .filter(|candidate| candidate.symbol == namespace);
        let conformance = conformances
            .next()
            .ok_or("source call has no owning implementation declaration")?;
        if conformances.next().is_some() {
            return Err("source call has ambiguous owning implementation declarations".into());
        }
        let program = self.program;
        let trait_catalog = self
            .trait_catalog
            .get_or_insert_with(|| TraitCatalog::build(program));
        let rows = normalize_one(
            self.program,
            conformance
                .alias
                .as_ref()
                .map_or("<unnamed implementation>", DiagnosticName::as_str),
            conformance.trait_name.as_str(),
            conformance.trait_symbol,
            &conformance.rows,
            trait_catalog,
        )
        .map_err(|diagnostic| diagnostic.message)?;
        let plans = conformance_routing_plans(self.program, conformance, &rows, trait_catalog);
        self.conformances
            .insert(namespace, PreparedConformanceRouting { rows, plans });
        Ok(())
    }
}

fn normalize_one(
    program: &SymbolResolvedTrees,
    subject_name: &str,
    trait_name: &str,
    trait_symbol: SymbolHandle,
    authored_rows: &[ConformanceRow],
    trait_catalog: &TraitCatalog<'_>,
) -> Result<Vec<ConformanceRow>, Diagnostic> {
    let root = trait_catalog.get(trait_symbol).ok_or_else(|| {
        Diagnostic::error(format!(
            "closed conformance `{subject_name} satisfies {trait_name}` names unknown trait `{trait_name}`"
        ))
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidConformanceMember)
    })?;
    let mut requirements = Vec::new();
    collect_requirement_closure(
        root.symbol,
        trait_catalog,
        &mut Vec::new(),
        &mut requirements,
    );

    const UNIT_TYPE: TypeReference = TypeReference::Unit;
    let mut normalized = Vec::with_capacity(requirements.len());
    let mut qualifiers = Vec::new();
    let mut candidates = Vec::new();
    let mut matching = Vec::new();
    let mut expected_refs = Vec::new();
    let mut supplied_refs = Vec::new();
    for authored in authored_rows
        .iter()
        .filter(|row| row.source != ConformanceRowSource::TraitDefault)
        .chain(
            authored_rows
                .iter()
                .filter(|row| row.source == ConformanceRowSource::TraitDefault),
        )
    {
        let use_qualifiers = authored.source == ConformanceRowSource::Inline;
        qualifiers.clear();
        if use_qualifiers {
            let member = authored
                .provisional_realization_ordinal
                .filter(|ordinal| *ordinal < program.machines.len())
                .map(|ordinal| &program.machines[ordinal])
                .or_else(|| program.machines.by_symbol(authored.realization_machine));
            qualifiers.extend(
                member
                    .into_iter()
                    .flat_map(|machine| program.machine_trait_conformances(machine.satisfies))
                    .filter(|edge| edge.requirement.as_ref() == Some(&authored.requirement_name))
                    .map(|edge| edge.symbol),
            );
            // A member's own `satisfies Trait::name` names the slot
            // it fills. When every such qualifier names a trait
            // outside this implementation's requirement closure, the
            // member fills no slot here; an empty list would instead
            // read as unqualified and let an equal name substitute a
            // different requirement owner.
            if qualifiers.iter().any(|qualifier| {
                requirements.iter().any(|requirement| {
                    requirement.declaring_trait == *qualifier
                        && *requirement.requirement_name == authored.requirement_name
                })
            }) {
                qualifiers.retain(|qualifier| {
                    requirements.iter().any(|requirement| {
                        requirement.declaring_trait == *qualifier
                            && *requirement.requirement_name == authored.requirement_name
                    })
                });
            }
        }
        candidates.clear();
        candidates.extend(
            requirements
                .iter()
                .filter(|instance| {
                    let requirement = *instance;
                    *requirement.requirement_name == authored.requirement_name
                        && if use_qualifiers {
                            qualifiers.is_empty()
                                || qualifiers.contains(&requirement.declaring_trait)
                        } else if authored.source == ConformanceRowSource::Reference {
                            requirement.declaring_trait == authored.declaring_trait
                        } else {
                            authored.declaring_trait_name.as_str().is_empty()
                                || *requirement.declaring_trait_name
                                    == authored.declaring_trait_name
                                || program
                                    .symbols
                                    .display_path(requirement.declaring_trait, "::")
                                    == authored.declaring_trait_name.as_str()
                        }
                        && authored
                            .provisional_requirement_ordinal
                            .is_none_or(|ordinal| requirement.ordinal == ordinal)
                })
                .copied(),
        );
        let realizations = resolve_realizations(program, authored, None);
        matching.clear();
        if !candidates.is_empty()
            && !realizations.is_empty()
            && !(candidates.len() == 1 && realizations.len() == 1)
        {
            let realizations_complete = realizations.len() == 1
                || authored.provisional_realization_ordinal.is_some()
                || authored.realization_machine.is_valid()
                || authored.authored_realization_source_span.is_none();
            if realizations_complete {
                let shaped_realizations: Vec<_> = realizations
                    .iter()
                    .map(|&(machine, state)| {
                        (
                            machine,
                            state,
                            result_dispatch_shape(program, state.return_type.as_ref()),
                        )
                    })
                    .collect();
                for &candidate in &candidates {
                    let requirement_shape =
                        result_dispatch_shape(program, candidate.signature.return_type.as_ref());
                    for &(machine, state, ref shape) in &shaped_realizations {
                        if shape == &requirement_shape {
                            matching.push((candidate, machine, state));
                        }
                    }
                }
            } else {
                for &candidate in &candidates {
                    let requirement_shape =
                        result_dispatch_shape(program, candidate.signature.return_type.as_ref());
                    for (machine, state) in
                        resolve_realizations(program, authored, Some(&requirement_shape))
                    {
                        matching.push((candidate, machine, state));
                    }
                }
            }
        }
        // Two overloads can share result domains while accepting different
        // types. If several rows remain, compare their declared input and
        // result types to identify one slot; later checking still judges
        // the selected member's complete refinement obligations.
        if matching.len() > 1 {
            let mut write = 0;
            for read in 0..matching.len() {
                let (requirement, machine, state) = matching[read];
                let expected = program.state_parameters(requirement.signature.parameters);
                let supplied = program.state_parameters(state.parameters);
                if expected.len() != supplied.len()
                    || expected.iter().zip(supplied).any(|(left, right)| {
                        left.is_const != right.is_const || left.relevance != right.relevance
                    })
                {
                    continue;
                }
                expected_refs.clear();
                expected_refs.extend(expected.iter().map(|parameter| &parameter.type_reference));
                expected_refs.push(
                    requirement
                        .signature
                        .return_type
                        .as_ref()
                        .unwrap_or(&UNIT_TYPE),
                );
                supplied_refs.clear();
                supplied_refs.extend(supplied.iter().map(|parameter| &parameter.type_reference));
                supplied_refs.push(state.return_type.as_ref().unwrap_or(&UNIT_TYPE));
                if super::callable_inference::same_type_refs_in_binders(
                    program,
                    expected_refs.iter().copied(),
                    supplied_refs.iter().copied(),
                    program.data_type_parameters(requirement.signature.type_parameters),
                    program.data_type_parameters(machine.type_parameters),
                    authored.requirement_name.source_span(),
                )? {
                    matching[write] = (requirement, machine, state);
                    write += 1;
                }
            }
            matching.truncate(write);
        }
        let (requirement, machine, state) = match (
            candidates.as_slice(),
            realizations.as_slice(),
            matching.as_slice(),
        ) {
            ([], _, _) => {
                let qualified = if authored.declaring_trait_name.as_str().is_empty() {
                    authored.requirement_name.as_str().to_owned()
                } else {
                    format!(
                        "{}::{}",
                        authored.declaring_trait_name, authored.requirement_name
                    )
                };
                return Err(Diagnostic::error(format!(
                    "closed conformance `{subject_name} satisfies {trait_name}` has no inherited requirement slot `{qualified}`"
                ))
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidConformanceMember));
            }
            ([requirement], [(machine, state)], _) => (*requirement, *machine, *state),
            (_, _, [(requirement, machine, state)]) => (*requirement, *machine, *state),
            _ => {
                let inherited_collision = authored.declaring_trait_name.as_str().is_empty()
                    && candidates.first().is_some_and(|first| {
                        candidates
                            .iter()
                            .skip(1)
                            .any(|candidate| candidate.declaring_trait != first.declaring_trait)
                    });
                if inherited_collision {
                    return Err(Diagnostic::error(format!(
                        "closed conformance `{subject_name} satisfies {trait_name}` member `{}` is ambiguous across inherited traits; use `DeclaringTrait::{}`",
                        authored.requirement_name, authored.requirement_name
                    ))
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::InvalidConformanceMember,
                    )
                    .with_source_span(authored.requirement_name.source_span()));
                }
                return Err(Diagnostic::error(format!(
                    "in `{subject_name} satisfies {trait_name}`, member `{}` does not match a unique inherited overload; qualify the declaring trait and match its full signature",
                    authored.requirement_name
                ))
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidConformanceMember)
                .with_source_span(authored.requirement_name.source_span()));
            }
        };

        if normalized.iter().any(|row: &ConformanceRow| {
            row.declaring_trait == requirement.declaring_trait
                && row.requirement == requirement.requirement
        }) {
            if authored.source == ConformanceRowSource::TraitDefault {
                continue;
            }
            return Err(Diagnostic::error(format!(
                "closed conformance `{subject_name} satisfies {trait_name}` fills `{}::{}` more than once",
                requirement.declaring_trait_name, requirement.requirement_name
            ))
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidConformanceMember)
            .with_source_span(authored.requirement_name.source_span()));
        }

        let mut row = authored.clone();
        row.declaring_trait = requirement.declaring_trait;
        row.declaring_trait_name = requirement.declaring_trait_name.clone();
        row.requirement = requirement.requirement;
        row.provisional_requirement_ordinal = None;
        row.realization_machine = machine.symbol;
        row.realization_state = state.symbol;
        row.provisional_realization_ordinal = None;
        normalized.push(row);
    }

    for requirement in requirements {
        if normalized.iter().any(|row| {
            row.declaring_trait == requirement.declaring_trait
                && row.requirement == requirement.requirement
        }) {
            continue;
        }
        if !requirement.is_default {
            return Err(Diagnostic::error(format!(
                "closed conformance `{subject_name} satisfies {trait_name}` is incomplete: missing `{}::{}`",
                requirement.declaring_trait_name, requirement.requirement_name
            ))
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidConformanceMember));
        }
        normalized.push(ConformanceRow {
            declaring_trait: requirement.declaring_trait,
            declaring_trait_name: requirement.declaring_trait_name.clone(),
            requirement: requirement.requirement,
            requirement_name: requirement.requirement_name.clone(),
            provisional_requirement_ordinal: None,
            realization_machine: SymbolHandle::invalid(),
            realization_state: SymbolHandle::invalid(),
            realization_name: DiagnosticName::generated(format!(
                "{}::{}#default",
                requirement.declaring_trait_name, requirement.requirement_name
            )),
            authored_realization_source_span: None,
            provisional_realization_ordinal: None,
            source: ConformanceRowSource::TraitDefault,
        });
    }

    normalized.sort_by_key(|row| {
        (
            row.declaring_trait.arena_index(),
            row.requirement.arena_index(),
        )
    });
    Ok(normalized)
}

fn collect_requirement_closure<'program>(
    trait_symbol: SymbolHandle,
    catalog: &TraitCatalog<'program>,
    visited: &mut Vec<SymbolHandle>,
    output: &mut Vec<RequirementCatalogEntry<'program>>,
) {
    if !trait_symbol.is_valid() || visited.contains(&trait_symbol) {
        return;
    }
    visited.push(trait_symbol);
    let Some(entry) = catalog.get(trait_symbol) else {
        return;
    };
    for &requirement in &entry.requirements {
        if !output.iter().any(|existing| {
            existing.declaring_trait == requirement.declaring_trait
                && existing.requirement == requirement.requirement
        }) {
            output.push(requirement);
        }
    }
    for parent in &entry.parents {
        collect_requirement_closure(*parent, catalog, visited, output);
    }
}

fn result_dispatch_shape(
    program: &SymbolResolvedTrees,
    return_type: Option<&TypeReference>,
) -> String {
    let Some(return_type) = return_type else {
        return String::new();
    };
    let mut result_dispatch = Vec::new();
    collect_result_dispatch(program, return_type, &mut result_dispatch, &mut Vec::new());
    match result_dispatch.len() {
        0 => String::new(),
        1 => result_dispatch.pop().expect("single dispatch term"),
        _ => {
            result_dispatch.sort();
            result_dispatch.dedup();
            result_dispatch.join("&")
        }
    }
}

fn collect_result_dispatch(
    program: &SymbolResolvedTrees,
    type_reference: &TypeReference,
    terms: &mut Vec<String>,
    alias_stack: &mut Vec<SymbolHandle>,
) {
    match type_reference {
        TypeReference::AliasUse { expansion, .. } => {
            collect_result_dispatch(program, expansion, terms, alias_stack);
        }
        TypeReference::Reference(reference) => collect_result_dispatch(
            program,
            program.child_type_reference(reference.referee),
            terms,
            alias_stack,
        ),
        TypeReference::Constrained(constrained) => {
            collect_result_dispatch(
                program,
                program.child_type_reference(constrained.base_type),
                terms,
                alias_stack,
            );
            for constraint in program
                .tables
                .types
                .constraints
                .span_or_empty(constrained.constraints)
            {
                match constraint {
                    TypeConstraint::ArithmeticDomain(domain) => {
                        terms.push(format!("arithmetic:{}", domain.name()));
                    }
                    TypeConstraint::Domain(domain) => {
                        let symbol = program
                            .symbols
                            .find_top_level_by_name_and_kinds_from_source(
                                domain.name.as_str(),
                                &[symbols::SymbolKind::Domain],
                                domain.name.source_span(),
                            )
                            .unwrap_or_else(SymbolHandle::invalid);
                        collect_declared_result_dispatch(
                            program,
                            symbol,
                            domain.name.as_str(),
                            terms,
                            alias_stack,
                        );
                    }
                    TypeConstraint::Named(_) => {}
                }
            }
        }
        super::leaf_carrier_type_reference_pattern!() => {}
    }
}

fn collect_declared_result_dispatch(
    program: &SymbolResolvedTrees,
    symbol: SymbolHandle,
    name: &str,
    terms: &mut Vec<String>,
    alias_stack: &mut Vec<SymbolHandle>,
) {
    let Some(definition) = program.domain_definition_by_symbol(symbol) else {
        terms.push(format!("declared:{name}"));
        return;
    };
    if alias_stack.contains(&definition.symbol) {
        return;
    }
    if let Some(alias) = definition.alias.as_ref() {
        alias_stack.push(definition.symbol);
        for constituent in &alias.constituents {
            let constituent_name = program
                .domain_definition_by_symbol(constituent.domain_symbol)
                .map(|candidate| candidate.name.as_str())
                .unwrap_or("<unresolved-domain>");
            collect_declared_result_dispatch(
                program,
                constituent.domain_symbol,
                constituent_name,
                terms,
                alias_stack,
            );
        }
        alias_stack.pop();
        return;
    }
    if let Some((parent_name, _)) = definition.name.as_str().rsplit_once("::")
        && let Some(parent_symbol) = program
            .tables
            .declarations
            .proof_facts
            .span_or_empty(definition.facts)
            .iter()
            .find_map(|fact| match fact {
                crate::source_resolved::domain::ProofFact::Membership(membership)
                    if program
                        .domain_definition_by_symbol(membership.domain_symbol)
                        .is_some_and(|parent| parent.name.as_str() == parent_name) =>
                {
                    Some(membership.domain_symbol)
                }
                _ => None,
            })
    {
        alias_stack.push(definition.symbol);
        collect_declared_result_dispatch(program, parent_symbol, parent_name, terms, alias_stack);
        alias_stack.pop();
    }
    terms.push(format!("declared:{}", definition.name));
}

fn resolve_realizations<'program>(
    program: &'program SymbolResolvedTrees,
    row: &ConformanceRow,
    requirement_shape: Option<&str>,
) -> Vec<(
    &'program crate::source_resolved::machine::Machine,
    &'program State,
)> {
    /*
        A machine realizes the row when it has the row's identity, an entry
        state, and the requirement's result shape. The shape renders strings,
        so a row named only by spelling realizes just the machines its name
        filter or namespace lookup asks about, never the whole catalog. Every
        filter is a pure test of one machine, so the candidates and their
        catalog order are the same as testing every machine first.
    */
    let realize = |machine: &'program crate::source_resolved::machine::Machine| {
        if row.realization_machine.is_valid() && machine.symbol != row.realization_machine {
            return None;
        }
        let state_handles = program.machine_state_handles(machine.states);
        let state = if row.realization_state.is_valid() {
            state_handles
                .iter()
                .map(|handle| program.machine_state(*handle))
                .find(|state| state.symbol == row.realization_state)
        } else {
            let leaf = machine
                .name
                .as_str()
                .rsplit_once("::")
                .map_or(machine.name.as_str(), |(_, leaf)| leaf);
            crate::names::select_machine_entry(leaf, |name| {
                state_handles
                    .iter()
                    .map(|handle| program.machine_state(*handle))
                    .find(|state| state.name.as_str() == name)
            })
        }?;
        requirement_shape
            .is_none_or(|shape| result_dispatch_shape(program, state.return_type.as_ref()) == shape)
            .then_some((machine, state))
    };
    let realizes_symbol = |symbol: SymbolHandle| -> bool {
        if let Some(machine) = program.machines.unique_by_symbol(symbol) {
            return realize(machine).is_some();
        }
        if program.machines.by_symbol(symbol).is_none() {
            return false;
        }
        program
            .machines
            .iter()
            .any(|machine| machine.symbol == symbol && realize(machine).is_some())
    };
    if let Some(ordinal) = row.provisional_realization_ordinal {
        return (ordinal < program.machines.len())
            .then(|| &program.machines[ordinal])
            .and_then(realize)
            .into_iter()
            .collect();
    }
    if row.realization_machine.is_valid() {
        if let Some(machine) = program.machines.unique_by_symbol(row.realization_machine) {
            return realize(machine).into_iter().collect();
        }
        if program
            .machines
            .by_symbol(row.realization_machine)
            .is_none()
        {
            return Vec::new();
        }
        return program.machines.iter().filter_map(realize).collect();
    }
    let Some(reference) = row.authored_realization_source_span else {
        return program
            .machines
            .iter()
            .filter(|machine| machine.name == row.realization_name)
            .filter_map(realize)
            .collect();
    };
    let selected = program
        .symbols
        .lookup_signature_free_top_level_from_source_matching(
            row.realization_name.as_str(),
            &[SymbolKind::Machine],
            reference,
            realizes_symbol,
        );
    match selected {
        SymbolLookup::Unique(symbol) => {
            if let Some(machine) = program.machines.unique_by_symbol(symbol) {
                return realize(machine).into_iter().collect();
            }
            program
                .machines
                .iter()
                .filter(|machine| machine.symbol == symbol)
                .filter_map(realize)
                .collect()
        }
        SymbolLookup::Ambiguous { first, second } => {
            if let (Some(a), Some(b)) = (
                program.machines.unique_by_symbol(first),
                program.machines.unique_by_symbol(second),
            ) {
                let mut results = Vec::with_capacity(2);
                if let Some(pair) = realize(a) {
                    results.push(pair);
                }
                if a.symbol != b.symbol
                    && let Some(pair) = realize(b)
                {
                    results.push(pair);
                }
                return results;
            }
            program
                .machines
                .iter()
                .filter(|machine| machine.symbol == first || machine.symbol == second)
                .filter_map(realize)
                .collect()
        }
        SymbolLookup::NotFound => Vec::new(),
    }
}

#[cfg(test)]
mod flat_symbol_map_tests {
    use super::FlatSymbolMap;
    use symbols::SymbolHandle;

    #[test]
    fn flat_symbol_map_keep_first_overwrite_and_rehash_preserve_distinct_generations() {
        let mut map = FlatSymbolMap::new();
        assert!(map.buckets.is_empty());
        assert_eq!(map.get(SymbolHandle::from_parts(1, 1)), None);

        let first_generation = SymbolHandle::from_parts(7, 1);
        let second_generation = SymbolHandle::from_parts(7, 2);
        map.insert_if_absent(first_generation, 10usize);
        map.insert_if_absent(first_generation, 99usize);
        map.insert_if_absent(second_generation, 20usize);
        assert_eq!(map.get(first_generation), Some(&10));
        assert_eq!(map.get(second_generation), Some(&20));

        map.insert(first_generation, 30usize);
        assert_eq!(map.get(first_generation), Some(&30));

        for index in 0..64u32 {
            let symbol = SymbolHandle::from_parts(100 + index, 1);
            map.insert_if_absent(symbol, index as usize);
        }
        assert_eq!(map.get(first_generation), Some(&30));
        assert_eq!(map.get(second_generation), Some(&20));
        for index in 0..64u32 {
            let symbol = SymbolHandle::from_parts(100 + index, 1);
            assert_eq!(map.get(symbol), Some(&(index as usize)));
            assert!(!map.contains_key(SymbolHandle::from_parts(100 + index, 2)));
        }
    }

    #[test]
    fn requirement_route_binary_search_preserves_first_matching_arity() {
        use super::{RequirementRoute, requirement_sort_key};

        let req_a = SymbolHandle::from_parts(5, 1);
        let req_b = SymbolHandle::from_parts(12, 1);
        let req_c = SymbolHandle::from_parts(2, 1);
        let mut routes = [
            RequirementRoute {
                requirement: req_b,
                realization_state: SymbolHandle::from_parts(200, 1),
                parameter_count: 1,
            },
            RequirementRoute {
                requirement: req_a,
                realization_state: SymbolHandle::from_parts(100, 1),
                parameter_count: 2,
            },
            RequirementRoute {
                requirement: req_c,
                realization_state: SymbolHandle::from_parts(300, 1),
                parameter_count: 0,
            },
            RequirementRoute {
                requirement: req_a,
                realization_state: SymbolHandle::from_parts(101, 1),
                parameter_count: 1,
            },
        ];
        routes.sort_by_key(|route| requirement_sort_key(route.requirement));
        let find = |target: SymbolHandle, argument_count: usize| {
            let key = requirement_sort_key(target);
            let start =
                routes.partition_point(|route| requirement_sort_key(route.requirement) < key);
            routes[start..]
                .iter()
                .take_while(|route| route.requirement == target)
                .find(|route| argument_count != route.parameter_count + 1)
                .map(|route| route.realization_state)
        };
        // Normal call with 2 args matches first `req_a` (parameter_count = 2 -> selector is 3).
        assert_eq!(find(req_a, 2), Some(SymbolHandle::from_parts(100, 1)));
        // Call with 3 args skips first `req_a` (selector arity 2 + 1) and matches second `req_a`.
        assert_eq!(find(req_a, 3), Some(SymbolHandle::from_parts(101, 1)));
        assert_eq!(find(req_c, 0), Some(SymbolHandle::from_parts(300, 1)));
        assert_eq!(find(req_c, 1), None);
    }
}
