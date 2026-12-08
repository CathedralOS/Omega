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
        mut self,
        sources: Arc<SourceMap>,
        current_sources: Arc<SourceMap>,
        bindings: Vec<SourceScopedTopLevelBinding>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut resolved = Arc::unwrap_or_clone(self.resolved_base_for_extension()?);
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
        let mut typed = crate::source_state::declaration_projection::project_source_declarations(
            Arc::unwrap_or_clone(self.typed),
            &sources,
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
        let previous_symbols = std::mem::take(&mut typed.symbols);
        let symbols = if Arc::ptr_eq(&sources, &current_sources) || sources == current_sources {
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
                .begin_source_activation(sources, bindings.clone())
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch),
                    ]
                })?
                .finish()
                .begin_source_activation(current_sources, bindings)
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
        pending_blocks: Vec::new(),
        block_captures: Vec::new(),
        pending_case_pattern_fields: std::collections::VecDeque::new(),
    };
    if let Err(error) = type_resolved_cohort(&mut lowerer, &cohort) {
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
        resolved: Arc::new(source),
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
    if !resolved_completion_retains_declarations(&predecessor, &source, &selected) {
        return Err(Diagnostic::error(
            "internal compiler error: incremental body completion changed existing declarations or unselected bodies",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    }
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
        pending_blocks: Vec::new(),
        block_captures: Vec::new(),
        pending_case_pattern_fields: std::collections::VecDeque::new(),
    };
    type_resolved_cohort(&mut lowerer, &cohort)?;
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

fn resolved_completion_retains_declarations(
    base: &SymbolResolvedTrees,
    candidate: &SymbolResolvedTrees,
    selected: &[SymbolHandle],
) -> bool {
    if candidate.machines.len() < base.machines.len() {
        return false;
    }
    let Some(selected_set) = SelectedMachineSet::from_unique(selected) else {
        return false;
    };
    let mut matched_selected = vec![false; selected.len()];
    let mut unique_matched = 0usize;
    for (old, new) in base.machines.iter().zip(candidate.machines.iter()) {
        let Some(ordinal) = selected_set.get(old.symbol) else {
            if old != new {
                return false;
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
                return false;
            }
            continue;
        };
        if !std::mem::replace(&mut matched_selected[ordinal], true) {
            unique_matched += 1;
        }
        if old.body_status != MachineBodyStatus::Deferred
            || new.body_status != MachineBodyStatus::Complete
        {
            return false;
        }
        let mut header = new.clone();
        header.body_status = old.body_status;
        header.termination_plan.implementation_witness =
            old.termination_plan.implementation_witness.clone();
        header.ranking_subjects = old.ranking_subjects;
        header.ranking_view = old.ranking_view;
        header.selected_ranking_view = old.selected_ranking_view;
        header.ranking_view_arguments = old.ranking_view_arguments;
        header.ranking_range = old.ranking_range;
        header.states = old.states;
        header.owned_data = old.owned_data;
        header.satisfies = old.satisfies;
        if header != *old {
            return false;
        }
        let old_states = base.machine_state_handles(old.states);
        let new_states = candidate.machine_state_handles(new.states);
        if !new_states.starts_with(old_states) {
            return false;
        }
        for &state in old_states {
            let old_state = base.machine_state(state);
            if !candidate.machine_state(state).has_same_header_as(old_state) {
                return false;
            }
        }
        let old_owned = base.machine_owned_data(old.owned_data);
        let new_owned = candidate.machine_owned_data(new.owned_data);
        if old_owned.len() != new_owned.len() {
            return false;
        }
        for (old, new) in old_owned.iter().zip(new_owned) {
            let mut header = new.clone();
            header.initial_value = old.initial_value;
            if header != *old {
                return false;
            }
        }
        let old_conformances = base.machine_trait_conformances(old.satisfies);
        let new_conformances = candidate.machine_trait_conformances(new.satisfies);
        if old_conformances.len() != new_conformances.len() {
            return false;
        }
        for (old, new) in old_conformances.iter().zip(new_conformances) {
            let mut header = new.clone();
            header.via_expression = old.via_expression;
            if header != *old {
                return false;
            }
        }
    }
    if unique_matched != selected.len() {
        return false;
    }
    candidate.const_declarations.len() >= base.const_declarations.len()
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
        && retained_declaration_families_are_exact(base, candidate)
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
        candidate.semantic_domains = source.semantic_domains.clone();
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
    candidate.service_reach_rows = source.service_reach_rows.clone();
    candidate.external_bindings = source.external_bindings.clone();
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
