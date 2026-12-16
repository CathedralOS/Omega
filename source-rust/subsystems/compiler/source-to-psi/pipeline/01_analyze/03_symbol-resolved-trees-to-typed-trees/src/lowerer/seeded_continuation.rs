use super::{
    Lowerer, TypingCohort, append_authored_service_reach_rows, close_typed_cohort,
    lower_evidence_forwarding, lower_symbol_resolved_trees, type_resolved_cohort,
};
use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
use crate::source_inputs::SourceMap;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::machine::MachineBodyStatus;
use crate::source_state::TypedTrees;
use crate::source_symbols::SourceScopedTopLevelBinding;
use diagnostics::{Diagnostic, TypingRefusalKind};
use semantic_vocabulary::SemanticDomainId;
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Debug, Clone, PartialEq, Eq)]
enum SeededContinuationError {
    RetainedResolvedRootsChanged,
    CrossPairedResolvedBase,
    AuthoredSelectionPrefixChanged,
    Lowering(Diagnostic),
}

#[derive(Debug, Clone, Eq, record_storage::Record)]
pub struct SeededTypingBase {
    resolved: Arc<SymbolResolvedTrees>,
    typed: Arc<TypedTrees>,
}

/// A prechecked base narrowed to its own exact selection. Only the
/// declaration projection and its paired allocations are reusable. Each
/// extension still installs its current bindings and source coordinates.
#[derive(Clone)]
pub struct ProjectedTypingBase(SeededTypingBase);

impl ProjectedTypingBase {
    pub fn typed(&self) -> &TypedTrees {
        self.0.typed()
    }

    pub fn matches(&self, masked: &SourceMap) -> bool {
        self.0
            .typed
            .symbols
            .source_map()
            .is_some_and(|base| base.equivalent_selected_for_base_reuse(masked))
    }

    pub fn activate(
        self,
        sources: Arc<SourceMap>,
        current_sources: Arc<SourceMap>,
        bindings: Vec<SourceScopedTopLevelBinding>,
    ) -> Result<SeededTypingBase, Vec<Diagnostic>> {
        if self
            .0
            .typed
            .symbols
            .source_map()
            .is_none_or(|base| !base.selected_files().eq(sources.selected_files()))
        {
            return Err(vec![
                Diagnostic::error(
                    "projected base activation changed its selected source coordinates",
                )
                .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
            ]);
        }
        self.0
            .activate_projected(sources, current_sources, bindings, true)
    }
}

impl PartialEq for SeededTypingBase {
    fn eq(&self, other: &Self) -> bool {
        (Arc::ptr_eq(&self.resolved, &other.resolved) || self.resolved == other.resolved)
            && (Arc::ptr_eq(&self.typed, &other.typed) || self.typed == other.typed)
    }
}

impl SeededTypingBase {
    pub fn from_parts(resolved: Arc<SymbolResolvedTrees>, typed: Arc<TypedTrees>) -> Self {
        Self { resolved, typed }
    }

    pub fn read_resolved_deduplicated<Context>(
        shared_symbols: &crate::source_symbols::SymbolTable,
        sources: &Arc<SourceMap>,
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Arc<SymbolResolvedTrees>, record_storage::RecordError> {
        let mut resolved = SymbolResolvedTrees::read_deduplicated_symbols(shared_symbols, input)?;
        if resolved.symbols.source_map().is_none() {
            resolved.replace_sources(Arc::clone(sources));
        }
        Ok(Arc::new(resolved))
    }

    pub fn resolved(&self) -> &SymbolResolvedTrees {
        &self.resolved
    }

    pub fn shared_resolved(&self) -> Arc<SymbolResolvedTrees> {
        Arc::clone(&self.resolved)
    }

    pub fn replace_sources(&mut self, sources: Arc<SourceMap>) {
        Arc::make_mut(&mut self.resolved).replace_sources(Arc::clone(&sources));
        Arc::make_mut(&mut self.typed).replace_sources(sources);
    }

    pub fn activate_body_completion(
        mut self,
        activation: crate::source_resolved::continuations::ResolvedSourceActivation,
    ) -> Result<Self, Vec<Diagnostic>> {
        let (predecessor, successor) = activation.into_parts();
        if !Arc::ptr_eq(&predecessor, &self.resolved) && predecessor != self.resolved {
            return Err(vec![
                Diagnostic::error(
                    "internal compiler error: incremental typing input does not match the recorded resolved predecessor",
                )
                .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
            ]);
        }
        self.resolved = successor;
        self.typed = self
            .typed
            .with_replaced_symbols(self.resolved.symbols.clone());
        Ok(self)
    }

    pub fn append_resolved(
        self,
        source: crate::source_resolved::continuations::RebasedSeededSymbolResolvedTrees,
    ) -> Result<Self, Vec<Diagnostic>> {
        lower_seeded_extension(source, self).map_err(|reason| match reason {
            SeededContinuationError::Lowering(diagnostic) => vec![diagnostic],
            reason => vec![
                Diagnostic::error(format!(
                    "internal compiler error: incremental declaration typing could not extend existing source: {reason:?}"
                ))
                .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
            ],
        })
    }

    /// Narrow this retained typing to the program written in `sources`'
    /// selected files, then give its symbols `current_sources`.
    ///
    /// The retained base was typed once for every source it holds. The
    /// program being compiled keeps the declarations of its selected
    /// files and the declarations the compiler derived for them; the
    /// resolved roots, service rows and evidence forwardings follow the
    /// typed declarations that remain, so a later continuation extends
    /// exactly this program. A selection that still names a declaration
    /// of an unselected file is the caller's to reject.
    pub fn activate_sources(
        self,
        sources: Arc<SourceMap>,
        current_sources: Arc<SourceMap>,
        bindings: Vec<SourceScopedTopLevelBinding>,
    ) -> Result<Self, Vec<Diagnostic>> {
        self.project_sources(&sources)?.activate_projected(
            sources,
            current_sources,
            bindings,
            false,
        )
    }

    /// Form the projection on the base itself, before binding any extension.
    pub fn into_prechecked_projection(self) -> Result<ProjectedTypingBase, Vec<Diagnostic>> {
        let sources = self.typed.symbols.source_map().ok_or_else(|| {
            vec![
                Diagnostic::error("prechecked projection requires source coordinates")
                    .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
            ]
        })?;
        self.project_sources(&sources).map(ProjectedTypingBase)
    }

    fn project_sources(mut self, sources: &SourceMap) -> Result<Self, Vec<Diagnostic>> {
        self.prepare_allocations()?;
        let mut resolved = Arc::unwrap_or_clone(self.resolved);
        if resolved
            .symbols
            .source_map()
            .is_none_or(|previous| !sources.retains_source_storage(&previous))
        {
            return Err(vec![
                Diagnostic::error(
                    "source activation does not retain its paired source coordinates",
                )
                .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
            ]);
        }
        // A selected continuation owns its typed program by now, so the
        // projection narrows it in place. A base still shared with a
        // retained source is copied here, once, and left unchanged.
        let typed = crate::source_state::declaration_projection::project_source_declarations(
            Arc::unwrap_or_clone(self.typed),
            sources,
        );
        let selection = crate::source_state::references::DeclarationSelection::from_program(&typed);
        macro_rules! select_roots {
            ($($field:ident),+ $(,)?) => {
                $(resolved.roots.$field.retain(|root| selection.contains(root.symbol));)+
            };
        }
        select_roots!(
            const_declarations,
            data_definitions,
            type_aliases,
            domain_definitions,
            machines,
            measures,
            propositions,
            mathematical_definitions,
            traits,
            conformances,
            wire_schemas,
        );
        let retained_owner = |mut owner: SymbolHandle| {
            while owner.is_valid() {
                if selection.contains(owner) {
                    return true;
                }
                owner = resolved.symbols.get(owner).parent;
            }
            false
        };
        resolved
            .authored_service_reach_rows
            .retain(|row| retained_owner(row.owner));
        resolved
            .evidence_forwardings
            .retain(|row| selection.contains(row.machine_symbol));
        resolved
            .generic_binding_overlaps
            .retain(|row| selection.contains(row.machine));
        Ok(Self {
            resolved: Arc::new(resolved),
            typed: Arc::new(typed),
        })
    }

    fn activate_projected(
        self,
        sources: Arc<SourceMap>,
        current_sources: Arc<SourceMap>,
        bindings: Vec<SourceScopedTopLevelBinding>,
        rebind_projected_base: bool,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut typed = Arc::unwrap_or_clone(self.typed);
        let mut resolved = Arc::unwrap_or_clone(self.resolved);
        let previous_symbols = std::mem::take(&mut typed.symbols);
        let symbols = if rebind_projected_base {
            previous_symbols
                .begin_projected_source_activation(sources, current_sources, bindings)
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
                    ]
                })?
                .finish()
        } else if Arc::ptr_eq(&sources, &current_sources) || sources == current_sources {
            previous_symbols
                .begin_source_activation(current_sources, bindings)
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
                    ]
                })?
                .finish()
        } else {
            previous_symbols
                .begin_two_step_source_activation(sources, current_sources, bindings)
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
                    ]
                })?
                .finish()
        };
        resolved.symbols = symbols.clone();
        typed.symbols = symbols;
        Ok(Self {
            resolved: Arc::new(resolved),
            typed: Arc::new(typed),
        })
    }

    pub fn complete_bodies(
        self,
        source: crate::source_resolved::continuations::RebasedResolvedBodyCompletion,
    ) -> Result<Self, Vec<Diagnostic>> {
        lower_body_completion(source, self).map_err(|error| vec![error])
    }

    pub fn prepare_allocations(
        &mut self,
    ) -> Result<crate::source_resolved::continuations::ResolvedAllocationExtension, Vec<Diagnostic>>
    {
        let update = crate::source_resolved::continuations::ResolvedAllocationExtension::new(
            Arc::clone(&self.resolved),
            &self.typed.symbols,
            &self.typed.semantic_domains,
            &self.typed.service_reach_rows,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
            ]
        })?;
        self.resolved = update.successor();
        Ok(update)
    }

    pub fn resolved_base_for_extension(
        &mut self,
    ) -> Result<Arc<SymbolResolvedTrees>, Vec<Diagnostic>> {
        self.prepare_allocations()?;
        Ok(Arc::clone(&self.resolved))
    }

    pub fn typed(&self) -> &TypedTrees {
        &self.typed
    }

    pub fn shared_typed(&self) -> Arc<TypedTrees> {
        Arc::clone(&self.typed)
    }

    pub fn typed_mut(&mut self) -> &mut TypedTrees {
        Arc::make_mut(&mut self.typed)
    }

    pub fn into_typed(self) -> TypedTrees {
        Arc::unwrap_or_clone(self.typed)
    }
}

pub fn lower_symbol_resolved_trees_to_seeded_base(
    resolved: impl Into<Arc<SymbolResolvedTrees>>,
) -> Result<SeededTypingBase, Diagnostic> {
    let resolved = resolved.into();
    let typed = lower_symbol_resolved_trees(&resolved)?;
    Ok(SeededTypingBase {
        resolved,
        typed: Arc::new(typed),
    })
}

fn lower_seeded_extension(
    source: crate::source_resolved::continuations::RebasedSeededSymbolResolvedTrees,
    retained: SeededTypingBase,
) -> Result<SeededTypingBase, SeededContinuationError> {
    let (source, resolved_base) = source.into_typing_continuation_parts();
    if !Arc::ptr_eq(&resolved_base, &retained.resolved) && resolved_base != retained.resolved {
        return Err(SeededContinuationError::CrossPairedResolvedBase);
    }
    if !resolved_root_prefix_is_retained(&source, &resolved_base) {
        return Err(SeededContinuationError::RetainedResolvedRootsChanged);
    }
    let destination_ledger = retained.typed.authored_declaration_selections();
    if !source
        .authored_declaration_selections()
        .rows()
        .starts_with_shared(destination_ledger.rows())
    {
        return Err(SeededContinuationError::AuthoredSelectionPrefixChanged);
    }

    let cohort = TypingCohort::continuing(&resolved_base, &retained.typed);
    if let Err(error) = super::validate_resolved_semantics_in(&source, &cohort) {
        return Err(SeededContinuationError::Lowering(error));
    }
    let mut candidate = Arc::unwrap_or_clone(retained.typed);
    if let Err(error) = join_resolved_semantics(&source, &resolved_base, &mut candidate) {
        return Err(SeededContinuationError::Lowering(error));
    }
    let mut lowerer = Lowerer {
        typed_trees: candidate,
        source_trees: &source,
        generic_origins: crate::types::type_reference::generic_origins::GenericOriginIndex::build(
            &source,
        ),
        source_owner: SymbolHandle::invalid(),
        type_reference_exposure: Some(AuthoredDeclarationSelectionExposure::PrivateImplementation),
        admits_contract_policy_operators: false,
        local_types: Default::default(),
        pending_type_parameters: Vec::new(),
        pending_blocks: Vec::new(),
        block_captures: Vec::new(),
        pending_case_pattern_fields: std::collections::VecDeque::new(),
    };
    if let Err(error) = type_resolved_cohort(&mut lowerer, &cohort, &[]) {
        return Err(SeededContinuationError::Lowering(error));
    }
    for forwarding in source
        .evidence_forwardings
        .iter()
        .skip(resolved_base.evidence_forwardings.len())
    {
        lowerer
            .typed_trees
            .evidence_forwardings
            .push(lower_evidence_forwarding(
                forwarding,
                &lowerer.typed_trees.proof_output_calls,
            ));
    }
    if let Err(error) = close_typed_cohort(&mut lowerer, &cohort) {
        return Err(SeededContinuationError::Lowering(error));
    }
    let typed = lowerer.typed_trees;
    Ok(SeededTypingBase {
        resolved: source,
        typed: Arc::new(typed),
    })
}

fn lower_body_completion(
    source: crate::source_resolved::continuations::RebasedResolvedBodyCompletion,
    retained: SeededTypingBase,
) -> Result<SeededTypingBase, Diagnostic> {
    let crate::source_resolved::continuations::RebasedResolvedBodyCompletion {
        successor: source,
        predecessor,
        selected,
    } = source;
    if !Arc::ptr_eq(&predecessor, &retained.resolved) && predecessor != retained.resolved {
        return Err(Diagnostic::error(
            "internal compiler error: incremental body completion does not match the previous resolved state",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    }
    if retained.typed.symbols != predecessor.symbols {
        return Err(Diagnostic::error(
            "internal compiler error: incremental typing found changed predecessor symbols",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    }
    if !source
        .authored_declaration_selections()
        .rows()
        .starts_with_shared(retained.typed.authored_declaration_selections().rows())
    {
        return Err(Diagnostic::error(
            "internal compiler error: incremental typing lost the typed selection table prefix",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    }
    let Some(completions) = retained_body_completions(&predecessor, &source, &selected) else {
        return Err(Diagnostic::error(
            "internal compiler error: incremental body completion changed existing declarations or unselected bodies",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    };
    if !resolved_normalized_prefix_is_retained(&predecessor, &source) {
        return Err(Diagnostic::error(
            "internal compiler error: incremental body completion changed existing statements, transition targets, or types",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    }
    let cohort = TypingCohort::continuing(&predecessor, &retained.typed).completing(&selected);
    super::validate_resolved_semantics_in(&source, &cohort)?;
    let mut candidate = Arc::unwrap_or_clone(retained.typed);
    join_resolved_semantics(&source, &predecessor, &mut candidate)?;
    let mut lowerer = Lowerer {
        typed_trees: candidate,
        source_trees: &source,
        generic_origins: crate::types::type_reference::generic_origins::GenericOriginIndex::build(
            &source,
        ),
        source_owner: SymbolHandle::invalid(),
        type_reference_exposure: Some(AuthoredDeclarationSelectionExposure::PrivateImplementation),
        admits_contract_policy_operators: false,
        local_types: Default::default(),
        pending_type_parameters: Vec::new(),
        pending_blocks: Vec::new(),
        block_captures: Vec::new(),
        pending_case_pattern_fields: std::collections::VecDeque::new(),
    };
    type_resolved_cohort(&mut lowerer, &cohort, &completions)?;
    for forwarding in source
        .evidence_forwardings
        .iter()
        .skip(predecessor.evidence_forwardings.len())
    {
        lowerer
            .typed_trees
            .evidence_forwardings
            .push(lower_evidence_forwarding(
                forwarding,
                &lowerer.typed_trees.proof_output_calls,
            ));
    }
    close_typed_cohort(&mut lowerer, &cohort)?;
    let typed = lowerer.typed_trees;
    Ok(SeededTypingBase {
        resolved: source,
        typed: Arc::new(typed),
    })
}

fn resolved_normalized_prefix_is_retained(
    base: &SymbolResolvedTrees,
    candidate: &SymbolResolvedTrees,
) -> bool {
    let old_statements = &base.tables.bodies.statements;
    let new_statements = &candidate.tables.bodies.statements;
    let old_types = &base.tables.types.references;
    let new_types = &candidate.tables.types.references;
    new_statements.statement_count() >= old_statements.statement_count()
        && new_statements.transition_target_count() >= old_statements.transition_target_count()
        && new_types.type_reference_count() >= old_types.type_reference_count()
        && (1..=old_statements.statement_count()).all(|ordinal| {
            let Ok(ordinal) = u32::try_from(ordinal) else {
                return false;
            };
            let handle =
                crate::source_resolved::statement::StatementHandle::from_arena_index(ordinal);
            old_statements.statement(handle) == new_statements.statement(handle)
        })
        && (1..=old_statements.transition_target_count()).all(|ordinal| {
            let Ok(ordinal) = u32::try_from(ordinal) else {
                return false;
            };
            let handle =
                crate::source_resolved::statement::TransitionTargetHandle::from_arena_index(
                    ordinal,
                );
            old_statements.transition_target(handle) == new_statements.transition_target(handle)
        })
        && (1..=old_types.type_reference_count()).all(|ordinal| {
            let Ok(ordinal) = u32::try_from(ordinal) else {
                return false;
            };
            let handle =
                crate::source_resolved::types::TypeReferenceHandle::from_arena_index(ordinal);
            old_types.type_reference(handle) == new_types.type_reference(handle)
        })
}

struct SelectedMachineSet {
    by_slot: Vec<(SymbolHandle, u32)>,
    overflow: Vec<(SymbolHandle, usize)>,
}

impl SelectedMachineSet {
    fn from_unique(selected: &[SymbolHandle]) -> Option<Self> {
        let mut set = Self {
            by_slot: Vec::new(),
            overflow: Vec::new(),
        };
        for (ordinal, &symbol) in selected.iter().enumerate() {
            if !set.insert_unique(symbol, ordinal) {
                return None;
            }
        }
        Some(set)
    }

    fn insert_unique(&mut self, symbol: SymbolHandle, ordinal: usize) -> bool {
        if symbol.is_valid()
            && let Ok(ordinal_plus_one) = u32::try_from(ordinal + 1)
        {
            let slot = symbol.arena_index() as usize;
            if self.by_slot.len() <= slot {
                self.by_slot.resize(slot + 1, (SymbolHandle::invalid(), 0));
            }
            let (recorded, entry) = self.by_slot[slot];
            if entry == 0 {
                self.by_slot[slot] = (symbol, ordinal_plus_one);
                return true;
            }
            if recorded == symbol {
                return false;
            }
        }
        if self
            .overflow
            .iter()
            .any(|(existing, _)| *existing == symbol)
        {
            return false;
        }
        self.overflow.push((symbol, ordinal));
        true
    }

    fn get(&self, symbol: SymbolHandle) -> Option<usize> {
        if symbol.is_valid()
            && let Some(&(recorded, ordinal_plus_one)) =
                self.by_slot.get(symbol.arena_index() as usize)
            && ordinal_plus_one != 0
            && recorded == symbol
        {
            return Some((ordinal_plus_one - 1) as usize);
        }
        self.overflow
            .iter()
            .find_map(|&(existing, ordinal)| (existing == symbol).then_some(ordinal))
    }
}

fn machine_has_same_header(
    old: &crate::source_resolved::machine::Machine,
    new: &crate::source_resolved::machine::Machine,
) -> bool {
    let crate::source_resolved::machine::Machine {
        assembly_target_requirement: old_asm,
        symbol: old_symbol,
        lexical_parent: old_parent,
        name: old_name,
        generic_data_origin: old_generic_origin,
        trait_default_origin: old_trait_origin,
        attached_data: old_attached_data,
        attached_data_symbol: old_attached_data_symbol,
        attached_domain_symbol: old_attached_domain_symbol,
        attached_data_application: old_attached_data_application,
        spelling: old_spelling,
        is_public: old_is_public,
        interface_exposure: old_exposure,
        supply_mode: old_supply_mode,
        body_is_present: old_body_is_present,
        body_status: _,
        structural_type_equations_pending: old_equations_pending,
        has_structural_type_equations: old_has_equations,
        termination_plan:
            source_declarations::MachineTerminationPlan {
                interface: old_term_interface,
                checked_summary: old_term_summary,
                implementation_witness: _,
            },
        service_reach_row: old_service_reach_row,
        service_reach_is_installation_bound: old_service_reach_bound,
        admitted_same_stack_bytes: old_stack_bytes,
        declares_no_crash_route: old_no_crash,
        suspends_keyword_source_spans: old_suspends_spans,
        blocks_keyword_source_spans: old_blocks_spans,
        compiler_selection_partition: old_partition,
        storage:
            crate::source_resolved::machine::MachineStorage {
                lifetime_parameters: old_lifetimes,
                type_parameters: old_type_params,
                declared_type_equations: old_declared_equations,
                owned_data: _,
                satisfies: _,
                conformance_bounds: old_bounds,
                ranking_subjects: _,
                ranking_view: _,
                selected_ranking_view: _,
                ranking_view_arguments: _,
                ranking_range: _,
                invokes: old_invokes,
                suspends: old_suspends,
                blocks: old_blocks,
                suspend_modality: old_suspend_modality,
                block_modality: old_block_modality,
                contracts: old_contracts,
                states: _,
            },
    } = old;
    let crate::source_resolved::machine::Machine {
        assembly_target_requirement: new_asm,
        symbol: new_symbol,
        lexical_parent: new_parent,
        name: new_name,
        generic_data_origin: new_generic_origin,
        trait_default_origin: new_trait_origin,
        attached_data: new_attached_data,
        attached_data_symbol: new_attached_data_symbol,
        attached_domain_symbol: new_attached_domain_symbol,
        attached_data_application: new_attached_data_application,
        spelling: new_spelling,
        is_public: new_is_public,
        interface_exposure: new_exposure,
        supply_mode: new_supply_mode,
        body_is_present: new_body_is_present,
        body_status: _,
        structural_type_equations_pending: new_equations_pending,
        has_structural_type_equations: new_has_equations,
        termination_plan:
            source_declarations::MachineTerminationPlan {
                interface: new_term_interface,
                checked_summary: new_term_summary,
                implementation_witness: _,
            },
        service_reach_row: new_service_reach_row,
        service_reach_is_installation_bound: new_service_reach_bound,
        admitted_same_stack_bytes: new_stack_bytes,
        declares_no_crash_route: new_no_crash,
        suspends_keyword_source_spans: new_suspends_spans,
        blocks_keyword_source_spans: new_blocks_spans,
        compiler_selection_partition: new_partition,
        storage:
            crate::source_resolved::machine::MachineStorage {
                lifetime_parameters: new_lifetimes,
                type_parameters: new_type_params,
                declared_type_equations: new_declared_equations,
                owned_data: _,
                satisfies: _,
                conformance_bounds: new_bounds,
                ranking_subjects: _,
                ranking_view: _,
                selected_ranking_view: _,
                ranking_view_arguments: _,
                ranking_range: _,
                invokes: new_invokes,
                suspends: new_suspends,
                blocks: new_blocks,
                suspend_modality: new_suspend_modality,
                block_modality: new_block_modality,
                contracts: new_contracts,
                states: _,
            },
    } = new;
    old_asm == new_asm
        && old_symbol == new_symbol
        && old_parent == new_parent
        && old_name == new_name
        && old_generic_origin == new_generic_origin
        && old_trait_origin == new_trait_origin
        && old_attached_data == new_attached_data
        && old_attached_data_symbol == new_attached_data_symbol
        && old_attached_domain_symbol == new_attached_domain_symbol
        && old_attached_data_application == new_attached_data_application
        && old_spelling == new_spelling
        && old_is_public == new_is_public
        && old_exposure == new_exposure
        && old_supply_mode == new_supply_mode
        && old_body_is_present == new_body_is_present
        && old_equations_pending == new_equations_pending
        && old_has_equations == new_has_equations
        && old_term_interface == new_term_interface
        && old_term_summary == new_term_summary
        && old_service_reach_row == new_service_reach_row
        && old_service_reach_bound == new_service_reach_bound
        && old_stack_bytes == new_stack_bytes
        && old_no_crash == new_no_crash
        && old_suspends_spans == new_suspends_spans
        && old_blocks_spans == new_blocks_spans
        && old_partition == new_partition
        && old_lifetimes == new_lifetimes
        && old_type_params == new_type_params
        && old_declared_equations == new_declared_equations
        && old_bounds == new_bounds
        && old_invokes == new_invokes
        && old_suspends == new_suspends
        && old_blocks == new_blocks
        && old_suspend_modality == new_suspend_modality
        && old_block_modality == new_block_modality
        && old_contracts == new_contracts
}

fn owned_data_has_same_header(
    old: &crate::source_resolved::machine::OwnedData,
    new: &crate::source_resolved::machine::OwnedData,
) -> bool {
    let crate::source_resolved::machine::OwnedData {
        symbol: old_symbol,
        name: old_name,
        type_reference: old_type,
        initial_value: _,
    } = old;
    let crate::source_resolved::machine::OwnedData {
        symbol: new_symbol,
        name: new_name,
        type_reference: new_type,
        initial_value: _,
    } = new;
    old_symbol == new_symbol && old_name == new_name && old_type == new_type
}

fn trait_conformance_has_same_header(
    old: &crate::source_resolved::machine::TraitConformance,
    new: &crate::source_resolved::machine::TraitConformance,
) -> bool {
    let crate::source_resolved::machine::TraitConformance {
        symbol: old_symbol,
        name: old_name,
        lifetime_arguments: old_lifetimes,
        arguments: old_arguments,
        requirement: old_requirement,
        alias: old_alias,
        external_binding: old_external_binding,
        via_expression: _,
        external_binding_source_span: old_external_span,
    } = old;
    let crate::source_resolved::machine::TraitConformance {
        symbol: new_symbol,
        name: new_name,
        lifetime_arguments: new_lifetimes,
        arguments: new_arguments,
        requirement: new_requirement,
        alias: new_alias,
        external_binding: new_external_binding,
        via_expression: _,
        external_binding_source_span: new_external_span,
    } = new;
    old_symbol == new_symbol
        && old_name == new_name
        && old_lifetimes == new_lifetimes
        && old_arguments == new_arguments
        && old_requirement == new_requirement
        && old_alias == new_alias
        && old_external_binding == new_external_binding
        && old_external_span == new_external_span
}

/// Validation already visits retained declarations in source order. Keep that
/// order for body typing even when the request lists machines out of order.
fn retained_body_completions(
    base: &SymbolResolvedTrees,
    candidate: &SymbolResolvedTrees,
    selected: &[SymbolHandle],
) -> Option<Vec<SymbolHandle>> {
    if candidate.machines.len() < base.machines.len() || selected.len() > base.machines.len() {
        return None;
    }
    let selected_set = SelectedMachineSet::from_unique(selected)?;
    let mut completions = Vec::with_capacity(selected.len());
    let mut matched_selected = vec![false; selected.len()];
    let mut unique_matched = 0usize;
    for (old, new) in base.machines.iter().zip(candidate.machines.iter()) {
        let Some(ordinal) = selected_set.get(old.symbol) else {
            if old != new {
                return None;
            }
            if base
                .machine_state_handles(old.states)
                .iter()
                .any(|state| base.machine_state(*state) != candidate.machine_state(*state))
                || base.machine_owned_data(old.owned_data)
                    != candidate.machine_owned_data(new.owned_data)
                || base.machine_trait_conformances(old.satisfies)
                    != candidate.machine_trait_conformances(new.satisfies)
            {
                return None;
            }
            continue;
        };
        completions.push(new.symbol);
        if !std::mem::replace(&mut matched_selected[ordinal], true) {
            unique_matched += 1;
        }
        if old.body_status != MachineBodyStatus::Deferred
            || new.body_status != MachineBodyStatus::Complete
            || !machine_has_same_header(old, new)
        {
            return None;
        }
        let old_states = base.machine_state_handles(old.states);
        let new_states = candidate.machine_state_handles(new.states);
        if !new_states.starts_with(old_states) {
            return None;
        }
        for &state in old_states {
            let old_state = base.machine_state(state);
            if !candidate.machine_state(state).has_same_header_as(old_state) {
                return None;
            }
        }
        let old_owned = base.machine_owned_data(old.owned_data);
        let new_owned = candidate.machine_owned_data(new.owned_data);
        if old_owned.len() != new_owned.len()
            || !old_owned
                .iter()
                .zip(new_owned)
                .all(|(old, new)| owned_data_has_same_header(old, new))
        {
            return None;
        }
        let old_conformances = base.machine_trait_conformances(old.satisfies);
        let new_conformances = candidate.machine_trait_conformances(new.satisfies);
        if old_conformances.len() != new_conformances.len()
            || !old_conformances
                .iter()
                .zip(new_conformances)
                .all(|(old, new)| trait_conformance_has_same_header(old, new))
        {
            return None;
        }
    }
    if unique_matched != selected.len() {
        return None;
    }
    let retained = candidate.const_declarations.len() >= base.const_declarations.len()
        && candidate
            .const_declarations
            .iter()
            .take(base.const_declarations.len())
            .eq(base.const_declarations.iter())
        && candidate.data_definitions.len() >= base.data_definitions.len()
        && candidate
            .data_definitions
            .iter()
            .take(base.data_definitions.len())
            .eq(base.data_definitions.iter())
        && candidate.traits.len() >= base.traits.len()
        && candidate
            .traits
            .iter()
            .take(base.traits.len())
            .eq(base.traits.iter())
        && retained_declaration_families_are_exact(base, candidate);
    retained.then_some(completions)
}

fn join_resolved_semantics(
    source: &SymbolResolvedTrees,
    base: &SymbolResolvedTrees,
    candidate: &mut TypedTrees,
) -> Result<(), Diagnostic> {
    if !source
        .service_reaches
        .definitions()
        .starts_with_shared(base.service_reaches.definitions())
        || candidate.service_reaches.definitions().len() != base.service_reaches.definitions().len()
    {
        return Err(Diagnostic::error(
            "internal compiler error: incremental typing changed existing service definitions",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    }
    if !source
        .service_reach_rows
        .starts_with(&base.service_reach_rows)
        || !source
            .service_reach_rows
            .starts_with(&candidate.service_reach_rows)
    {
        return Err(Diagnostic::error(
            "internal compiler error: incremental typing changed existing service-row IDs",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    }
    if !source.semantic_domains.starts_with(&base.semantic_domains) {
        return Err(Diagnostic::error(
            "internal compiler error: incremental typing changed existing semantic domains",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    }
    if !source
        .external_bindings
        .starts_with(&base.external_bindings)
        || !source
            .external_bindings
            .starts_with(&candidate.external_bindings)
    {
        return Err(Diagnostic::error(
            "internal compiler error: incremental typing changed existing external-binding IDs",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    }
    if !source
        .evidence_forwardings
        .starts_with(&base.evidence_forwardings)
    {
        return Err(Diagnostic::error(
            "internal compiler error: incremental typing changed existing evidence forwardings",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    }
    for row in &base.authored_service_reach_rows {
        if source
            .authored_service_reach_rows
            .owned_by(row.owner)
            .next()
            != Some(row)
        {
            return Err(Diagnostic::error(
                "internal compiler error: incremental typing changed a declared service limit",
            )
            .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
        }
    }
    if source
        .semantic_domains
        .starts_with(&candidate.semantic_domains)
    {
        if source.semantic_domains.len() != candidate.semantic_domains.len() {
            candidate.semantic_domains = source.semantic_domains.clone();
        }
    } else {
        for ordinal in 1..=source.semantic_domains.len() {
            let identity = SemanticDomainId(ordinal as u32);
            let Some(name) = source.semantic_domains.name(identity) else {
                return Err(Diagnostic::error(
                    "internal compiler error: incremental typing lost a domain identity",
                )
                .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
            };
            if candidate.semantic_domains.intern(name) != identity {
                return Err(Diagnostic::error(
                    "internal compiler error: incremental typing conflicts with a prepared domain identity",
                )
                .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
            }
        }
    }
    candidate.symbols = source.symbols.clone();
    if source.service_reach_rows.len() != candidate.service_reach_rows.len() {
        candidate.service_reach_rows = source.service_reach_rows.clone();
    }
    if source.external_bindings.identities().len() != candidate.external_bindings.identities().len()
    {
        candidate.external_bindings = source.external_bindings.clone();
    }
    candidate
        .retain_authored_declaration_selections(source.authored_declaration_selections().clone());
    append_authored_service_reach_rows(candidate, source, &base.authored_service_reach_rows);
    Ok(())
}

fn resolved_root_prefix_is_retained(
    source: &SymbolResolvedTrees,
    base: &SymbolResolvedTrees,
) -> bool {
    macro_rules! retains {
    ($($family:ident),* $(,)?) => {
        $(source.$family.iter().take(base.$family.len()).eq(base.$family.iter()))&&*
    };
}
    retains!(
        const_declarations,
        data_definitions,
        type_aliases,
        domain_definitions,
        machines,
        measures,
        propositions,
        mathematical_definitions,
        traits,
        conformances,
        wire_schemas,
    )
}

fn retained_declaration_families_are_exact(
    base: &SymbolResolvedTrees,
    candidate: &SymbolResolvedTrees,
) -> bool {
    candidate.type_aliases == base.type_aliases
        && candidate.domain_definitions == base.domain_definitions
        && candidate.measures == base.measures
        && candidate.propositions == base.propositions
        && candidate.mathematical_definitions == base.mathematical_definitions
        && candidate.conformances == base.conformances
        && candidate.wire_schemas == base.wire_schemas
}

#[cfg(test)]
mod tests {
    use super::SelectedMachineSet;
    use symbols::SymbolHandle;

    #[test]
    fn selected_machine_set_rejects_duplicates_and_separates_generations() {
        let first = SymbolHandle::from_parts(3, 1);
        let second_gen = SymbolHandle::from_parts(3, 2);
        let invalid = SymbolHandle::invalid();
        let set = SelectedMachineSet::from_unique(&[first, second_gen, invalid])
            .expect("distinct handles must be accepted");
        assert_eq!(set.get(first), Some(0));
        assert_eq!(set.get(second_gen), Some(1));
        assert_eq!(set.get(invalid), Some(2));
        assert_eq!(set.get(SymbolHandle::from_parts(3, 3)), None);
        assert_eq!(set.get(SymbolHandle::from_parts(4, 1)), None);

        assert!(SelectedMachineSet::from_unique(&[first, first]).is_none());
        assert!(SelectedMachineSet::from_unique(&[second_gen, second_gen]).is_none());
        assert!(SelectedMachineSet::from_unique(&[invalid, invalid]).is_none());
    }
}
