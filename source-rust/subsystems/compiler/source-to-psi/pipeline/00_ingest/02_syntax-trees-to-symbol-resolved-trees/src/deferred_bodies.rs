/*
    Complete selected implementations under one prepared declaration frontier.

    Generated declarations append a new source stratum. Authored bodies instead
    complete existing owners: their source and declaration identities must not be
    rebuilt or passed off as new roots. This carrier keeps those transitions
    separate and retains the actual pending syntax until a consumer demands it.
*/

use crate::constants::initializer_dependencies::ResolvedMachineBodyDemand;
use crate::constants::initializer_dependencies::collect_machine_body_demand;
use crate::declarations::declaration_selection::ConstantSelection;
use crate::declarations::machine_equations::{self, SourceLinks};
use crate::lowering::lowerer::{ConstResolutionMode, Lowerer};
use crate::lowering::machine::{PendingMachineBody, complete_machine_body};
use crate::names::assign_constant_expression_symbols;
use crate::resolver::SelectedMachines;
use crate::source_resolved::continuations::{
    RebasedResolvedBodyCompletion, ResolvedSourceActivation,
};
use crate::source_resolved::expression::ExpressionHandle;
use crate::source_resolved::types::OperandLifetimeOwnerHandle;
use crate::source_resolved::{
    AuthoredDeclarationSelections, AuthoredSelectionExtensionFrontier,
    AuthoredSelectionExtensionRebaseError, SymbolResolvedTrees,
};
use diagnostics::Diagnostic;
use std::mem::take;
use std::sync::Arc;
use symbols::SymbolHandle;
use syntax_trees::SyntaxTrees;
use syntax_trees::item::ItemHandle;
use syntax_trees::types::TypeReferenceHandle;

// Build from current machine ordinals after any conformance remapping.
// Preserves the first pending body for each full symbol.
struct PendingPositions {
    entries: Vec<((u32, u32), usize)>,
    has_duplicates: bool,
}

impl PendingPositions {
    #[inline]
    fn key(symbol: SymbolHandle) -> (u32, u32) {
        (symbol.arena_index(), symbol.generation())
    }

    fn new(trees: &SymbolResolvedTrees, pending: &[PendingMachineBody]) -> Self {
        let mut by_symbol = Vec::with_capacity(pending.len());
        let mut is_sorted = true;
        let mut has_adjacent_dup = false;
        let mut prev_key: Option<(u32, u32)> = None;
        for (position, body) in pending.iter().enumerate() {
            let key = Self::key(trees.machines[body.machine_ordinal].symbol);
            if let Some(prev) = prev_key {
                if key < prev {
                    is_sorted = false;
                } else if key == prev {
                    has_adjacent_dup = true;
                }
            }
            prev_key = Some(key);
            by_symbol.push((key, position));
        }
        let original_len = by_symbol.len();
        if !is_sorted {
            by_symbol.sort_unstable();
            by_symbol.dedup_by_key(|(key, _)| *key);
        } else if has_adjacent_dup {
            by_symbol.dedup_by_key(|(key, _)| *key);
        }
        let has_duplicates = by_symbol.len() != original_len;
        Self {
            entries: by_symbol,
            has_duplicates,
        }
    }

    fn demanded_position(&self, symbol: SymbolHandle) -> Result<usize, Vec<Diagnostic>> {
        self.position(symbol).ok_or_else(|| {
            vec![
                Diagnostic::error("constant dependency has no retained deferred implementation")
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
            ]
        })
    }

    fn position(&self, symbol: SymbolHandle) -> Option<usize> {
        let key = Self::key(symbol);
        self.entries
            .binary_search_by_key(&key, |(existing, _)| *existing)
            .ok()
            .map(|index| self.entries[index].1)
    }
}

/*
    An inferred callable type makes its defining uses declaration inputs.
    Demand those existing bodies (and their lexical children) through the
    ordinary completion owner; selection itself grants no checking evidence.
*/
pub(super) fn complete_callable_type_dependencies(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
) -> Result<(), Vec<Diagnostic>> {
    if lowerer.pending_callable_types.is_empty() || lowerer.pending_machine_bodies.is_empty() {
        return Ok(());
    }
    let program = &lowerer.symbol_resolved_trees;
    let mut demanded = Vec::with_capacity(program.machines.len());
    let mut by_symbol: Vec<Option<(SymbolHandle, bool)>> = Vec::new();
    let mut any_demanded = false;
    // Lowering stores lexical parents before their nested declarations.
    for machine in program.machines.iter() {
        let inherited = if machine.lexical_parent.is_valid() {
            let parent = program.machines.get(machine.lexical_parent).symbol;
            by_symbol
                .get(parent.arena_index() as usize)
                .copied()
                .flatten()
                .filter(|(known, _)| *known == parent)
                .map(|(_, demand)| demand)
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "callable type inference lost its preceding lexical declaration owner",
                        )
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        ),
                    ]
                })?
        } else {
            false
        };
        let demand = inherited
            || program
                .machine_type_parameters(machine)
                .iter()
                .any(crate::selections::callable_inference::pending);
        if demand {
            any_demanded = true;
        }
        demanded.push(demand);
        let slot = machine.symbol.arena_index() as usize;
        if by_symbol.len() <= slot {
            by_symbol.resize(slot + 1, None);
        }
        by_symbol[slot] = Some((machine.symbol, demand));
    }
    if !any_demanded {
        return Ok(());
    }
    let original_pending = take(&mut lowerer.pending_machine_bodies);
    let mut pending = Vec::new();
    let mut remaining = Vec::with_capacity(original_pending.len());
    for body in original_pending {
        if demanded[body.machine_ordinal] {
            pending.push(body);
        } else {
            remaining.push(body);
        }
    }
    lowerer.pending_machine_bodies = remaining;
    if pending.is_empty() {
        return Ok(());
    }
    let mut completed = Vec::with_capacity(pending.len());
    for body in &pending {
        complete_machine_body(lowerer, syntax, body).map_err(|error| vec![error])?;
        completed.push(lowerer.symbol_resolved_trees.machines[body.machine_ordinal].symbol);
    }
    crate::names::assign_body_symbols(lowerer, &completed)?;
    Ok(())
}

#[derive(Default)]
struct SymbolSlotSet {
    slots: Vec<SymbolHandle>,
    order: Vec<SymbolHandle>,
}

impl SymbolSlotSet {
    fn contains(&self, symbol: SymbolHandle) -> bool {
        symbol.is_valid()
            && self
                .slots
                .get(symbol.arena_index() as usize)
                .is_some_and(|recorded| *recorded == symbol)
    }

    fn insert(&mut self, symbol: SymbolHandle) -> bool {
        if !symbol.is_valid() {
            return false;
        }
        let slot = symbol.arena_index() as usize;
        if self.slots.len() <= slot {
            self.slots.resize(slot + 1, SymbolHandle::invalid());
        }
        if self.slots[slot] == symbol {
            return false;
        }
        self.slots[slot] = symbol;
        self.order.push(symbol);
        true
    }

    fn extend(&mut self, symbols: impl IntoIterator<Item = SymbolHandle>) {
        for symbol in symbols {
            self.insert(symbol);
        }
    }
}

/// Inline-64 + overflow-bitset membership table for dense `SourceId`s.
#[derive(Default)]
struct SourceIdSet {
    inline: u64,
    overflow: Vec<u64>,
    non_empty: bool,
}

impl SourceIdSet {
    fn from_slice(sources: &[source_text::SourceId]) -> Self {
        let mut set = Self::default();
        for &source in sources {
            set.insert(source);
        }
        set
    }

    fn is_empty(&self) -> bool {
        !self.non_empty
    }

    fn clear(&mut self) {
        self.inline = 0;
        self.overflow.fill(0);
        self.non_empty = false;
    }

    fn insert(&mut self, id: source_text::SourceId) -> bool {
        let bit = id.0;
        if bit < 64 {
            let mask = 1u64 << bit;
            let inserted = (self.inline & mask) == 0;
            self.inline |= mask;
            self.non_empty = true;
            inserted
        } else {
            let word_index = (bit - 64) / 64;
            let bit_index = (bit - 64) % 64;
            if word_index >= self.overflow.len() {
                self.overflow.resize(word_index + 1, 0);
            }
            let mask = 1u64 << bit_index;
            let inserted = (self.overflow[word_index] & mask) == 0;
            self.overflow[word_index] |= mask;
            self.non_empty = true;
            inserted
        }
    }

    fn contains(&self, id: source_text::SourceId) -> bool {
        if !self.non_empty {
            return false;
        }
        let bit = id.0;
        if bit < 64 {
            (self.inline & (1u64 << bit)) != 0
        } else {
            let word_index = (bit - 64) / 64;
            let bit_index = (bit - 64) % 64;
            self.overflow
                .get(word_index)
                .is_some_and(|&word| (word & (1u64 << bit_index)) != 0)
        }
    }
}

/*
    Receipt replay needs the original helper closure before a resolved frontier
    can publish. Complete that demand on its current owner: constructing a
    frontier first would replay receipts against Deferred implementations. This
    is dependency ordering, not receipt-based authorization or relaxed replay.
*/
pub(super) fn complete_initializer_receipt_dependencies(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
) -> Result<(), Vec<Diagnostic>> {
    if lowerer.pending_const_initializers.is_empty() {
        return Ok(());
    }
    let roots = lowerer
        .pending_const_initializers
        .iter()
        .map(|initializer| initializer.authored)
        .collect::<Vec<_>>();
    assign_constant_expression_symbols(
        &mut lowerer.symbol_resolved_trees,
        roots.iter().copied(),
        lowerer.declaration_scopes.as_deref(),
    );
    loop {
        let demand =
            collect_machine_body_demand(&lowerer.symbol_resolved_trees, &[], &roots, None)
                .map_err(|message| {
                    vec![Diagnostic::error(message).with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    )]
                })?;
        if demand.deferred_machines.is_empty() {
            return Ok(());
        }
        let positions = PendingPositions::new(
            &lowerer.symbol_resolved_trees,
            &lowerer.pending_machine_bodies,
        );
        let mut taken_slot_order = vec![None; lowerer.pending_machine_bodies.len()];
        let mut ordered_count = 0usize;
        for &symbol in &demand.deferred_machines {
            let position = positions.position(symbol).ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "initializer receipt dependency has no retained deferred implementation",
                    )
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
                ]
            })?;
            if taken_slot_order[position].is_none() {
                taken_slot_order[position] = Some(ordered_count);
                ordered_count += 1;
            }
        }
        let completed_filter = positions
            .has_duplicates
            .then(|| SelectedMachines::new(&demand.deferred_machines));
        let original_pending = take(&mut lowerer.pending_machine_bodies);
        let mut pending_slots: Vec<Option<PendingMachineBody>> =
            (0..ordered_count).map(|_| None).collect();
        let mut remaining = Vec::with_capacity(original_pending.len() - ordered_count);
        for (index, body) in original_pending.into_iter().enumerate() {
            if let Some(order) = taken_slot_order[index] {
                pending_slots[order] = Some(body);
            } else if completed_filter.as_ref().is_none_or(|completed| {
                !completed
                    .contains(lowerer.symbol_resolved_trees.machines[body.machine_ordinal].symbol)
            }) {
                remaining.push(body);
            }
        }
        lowerer.pending_machine_bodies = remaining;
        for body in pending_slots.into_iter().flatten() {
            complete_machine_body(lowerer, syntax, &body).map_err(|error| vec![error])?;
        }
        crate::names::assign_body_symbols(lowerer, &demand.deferred_machines)?;
    }
}

#[derive(Debug, Clone, record_storage::Record)]
pub struct DeferredResolvedFrontier {
    pub(super) syntax: Arc<SyntaxTrees>,
    pub(super) trees: Arc<SymbolResolvedTrees>,
    pub(super) pending: Vec<PendingMachineBody>,
    pub(super) pending_type_inputs: Vec<(SymbolHandle, TypeReferenceHandle)>,
    /*
        Body demand resumes this exact declaration allocation. Reconstructing
        these associations from spelling would capture fresh invocation binders.
    */
    pub(super) supplied_operand_owners: Vec<(ItemHandle, OperandLifetimeOwnerHandle)>,
    pub(super) declaration_inputs: Vec<(
        ItemHandle,
        crate::lowering::operand_owners::DeclarationInput,
    )>,
    pub(super) selection: ConstantSelection<'static>,
    pub(super) sources: Option<Arc<crate::source_inputs::SourceMap>>,
    pub(super) bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    pub(super) hoist_counter: u32,
    pub(super) const_resolution_mode: ConstResolutionMode,
    pub(super) structural_type_equations_pending: bool,
    /*
        Only template links survive publication. Application links name scratch
        rows and are recorded afresh for each demanded implementation batch.
    */
    pub(super) equation_sources: Option<SourceLinks>,
    pub(super) declaration_scopes: crate::names::scopes::RetainedDeclarationScopes,
}

impl PartialEq for DeferredResolvedFrontier {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            syntax,
            trees,
            pending,
            pending_type_inputs,
            supplied_operand_owners,
            declaration_inputs,
            selection,
            sources,
            bindings,
            hoist_counter,
            const_resolution_mode,
            structural_type_equations_pending,
            equation_sources,
            declaration_scopes: _,
        } = self;
        (Arc::ptr_eq(syntax, &other.syntax) || syntax == &other.syntax)
            && (Arc::ptr_eq(trees, &other.trees) || trees == &other.trees)
            && pending.len() == other.pending.len()
            && pending
                .iter()
                .zip(&other.pending)
                .all(|(left, right)| left.same_syntax(right, &syntax.text, &other.syntax.text))
            && pending_type_inputs == &other.pending_type_inputs
            && supplied_operand_owners == &other.supplied_operand_owners
            && declaration_inputs == &other.declaration_inputs
            && selection == &other.selection
            && sources == &other.sources
            && bindings == &other.bindings
            && hoist_counter == &other.hoist_counter
            && const_resolution_mode == &other.const_resolution_mode
            && structural_type_equations_pending == &other.structural_type_equations_pending
            && match (equation_sources, &other.equation_sources) {
                (Some(left), Some(right)) => {
                    left.same_syntax(right, &syntax.text, &other.syntax.text)
                }
                (None, None) => true,
                _ => false,
            }
    }
}
impl Eq for DeferredResolvedFrontier {}

/// Which authored bodies the caller needs from this declaration frontier.
#[derive(Clone, Copy)]
pub enum DeferredBodyScope {
    All,
    BuildAndToolchain,
    BuildOnly,
    SelectedFiles,
}

impl DeferredResolvedFrontier {
    #[cfg(any(test, feature = "test-support"))]
    pub(super) fn into_complete_trees(mut self) -> Result<SymbolResolvedTrees, Vec<Diagnostic>> {
        loop {
            let selected = self.pending_machines_in(DeferredBodyScope::All)?;
            if selected.is_empty() {
                return Ok(Arc::unwrap_or_clone(self.trees));
            }
            self = self.advance_machine_bodies(&selected)?;
        }
    }

    /// Consume this frontier, dropping retained `SyntaxTrees` and deferred
    /// resolution state and returning the owned `SymbolResolvedTrees`.
    pub fn into_trees(self) -> SymbolResolvedTrees {
        Arc::unwrap_or_clone(self.trees)
    }

    pub fn trees(&self) -> &SymbolResolvedTrees {
        &self.trees
    }

    /* Share the canonical resolved predecessor with its typed checkpoint. */
    pub fn shared_trees(&self) -> Arc<SymbolResolvedTrees> {
        Arc::clone(&self.trees)
    }

    pub fn replace_sources(&mut self, sources: Arc<crate::source_inputs::SourceMap>) {
        Arc::make_mut(&mut self.trees).replace_sources(Arc::clone(&sources));
        self.sources = Some(sources);
    }

    /// Encode this frontier while deduplicating `trees` against `shared_resolved`,
    /// deduplicating `sources` against `shared_sources`, and omitting `syntax`
    /// when no pending bodies, type inputs, or equation sources remain.
    pub fn write_deduplicated(
        &self,
        shared_resolved: &Arc<SymbolResolvedTrees>,
        shared_sources: Option<&crate::source_inputs::SourceMap>,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        use record_storage::Record;
        let omit_syntax = self.pending.is_empty()
            && self.pending_type_inputs.is_empty()
            && self.equation_sources.is_none();
        let reuse_trees = Arc::ptr_eq(&self.trees, shared_resolved)
            || self.trees.as_ref() == shared_resolved.as_ref();
        let reuse_sources = match (&self.sources, shared_sources) {
            (Some(mine), Some(shared)) => mine.as_ref() == shared,
            _ => false,
        };
        output.record(|output| {
            omit_syntax.write(output)?;
            if !omit_syntax {
                self.syntax.write(output)?;
            }
            reuse_trees.write(output)?;
            if !reuse_trees {
                self.trees.write(output)?;
            }
            self.pending.write(output)?;
            self.pending_type_inputs.write(output)?;
            self.supplied_operand_owners.write(output)?;
            self.declaration_inputs.write(output)?;
            self.selection.write(output)?;
            reuse_sources.write(output)?;
            if !reuse_sources {
                self.sources.write(output)?;
            }
            self.bindings.write(output)?;
            self.hoist_counter.write(output)?;
            self.const_resolution_mode.write(output)?;
            self.structural_type_equations_pending.write(output)?;
            self.equation_sources.write(output)?;
            self.declaration_scopes.write(output)
        })
    }

    pub fn read_deduplicated<Context>(
        shared_resolved: &Arc<SymbolResolvedTrees>,
        shared_sources: Option<&Arc<crate::source_inputs::SourceMap>>,
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        use record_storage::Record;
        input.record(|input| {
            let omit_syntax = bool::read(input)?;
            let syntax = if omit_syntax {
                Arc::default()
            } else {
                Arc::<SyntaxTrees>::read(input)?
            };
            let reuse_trees = bool::read(input)?;
            let trees = if reuse_trees {
                Arc::clone(shared_resolved)
            } else {
                let mut decoded = SymbolResolvedTrees::read(input)?;
                if let Some(sources) = shared_sources {
                    decoded.replace_sources(Arc::clone(sources));
                }
                Arc::new(decoded)
            };
            let pending = Record::read(input)?;
            let pending_type_inputs = Record::read(input)?;
            let supplied_operand_owners = Record::read(input)?;
            let declaration_inputs = Record::read(input)?;
            let selection = Record::read(input)?;
            let reuse_sources = bool::read(input)?;
            let sources = if reuse_sources {
                shared_sources.cloned()
            } else {
                Record::read(input)?
            };
            Ok(Self {
                syntax,
                trees,
                pending,
                pending_type_inputs,
                supplied_operand_owners,
                declaration_inputs,
                selection,
                sources,
                bindings: Record::read(input)?,
                hoist_counter: Record::read(input)?,
                const_resolution_mode: Record::read(input)?,
                structural_type_equations_pending: Record::read(input)?,
                equation_sources: Record::read(input)?,
                declaration_scopes: Record::read(input)?,
            })
        })
    }

    /*
        Replace lookup membership without filtering declaration vectors: pending
        syntax still names their original ordinals. The paired typing owner
        admits the exact predecessor before invoking this operation.
    */
    pub fn activate_sources(
        mut self,
        sources: Arc<crate::source_inputs::SourceMap>,
        bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    ) -> Result<(Self, ResolvedSourceActivation), Vec<Diagnostic>> {
        let activation = ResolvedSourceActivation::new(
            self.shared_trees(),
            Arc::clone(&sources),
            bindings.clone(),
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
            ]
        })?;
        self.trees = activation.successor();
        self.selection = self
            .selection
            .activate_sources(Arc::clone(&sources), bindings.clone())?;
        self.sources = Some(sources);
        self.bindings = bindings;
        self.declaration_scopes = Default::default();
        Ok((self, activation))
    }

    /*
        Reserve the paired typing owner's allocation suffix before resolution
        allocates more symbols, domain identities or service rows. This adds no
        declarations or evidence; existing references retain their exact IDs.
    */
    pub fn with_prepared_allocations(
        mut self,
        update: crate::source_resolved::continuations::ResolvedAllocationExtension,
    ) -> Result<Self, Vec<Diagnostic>> {
        let (predecessor, successor) = update.into_parts();
        if self.trees != predecessor {
            return Err(vec![
                Diagnostic::error(
                    "prepared allocation join does not match the exact deferred resolved predecessor",
                )
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
            ]);
        }
        self.trees = successor;
        Ok(self)
    }

    pub fn pending_machines(&self) -> impl Iterator<Item = SymbolHandle> + '_ {
        self.pending
            .iter()
            .map(|pending| self.trees.machines[pending.machine_ordinal].symbol)
    }

    pub fn completed_machines(&self) -> impl Iterator<Item = SymbolHandle> + '_ {
        self.trees
            .machines
            .iter()
            .filter(|machine| {
                machine.body_status == crate::source_resolved::machine::MachineBodyStatus::Complete
            })
            .map(|machine| machine.symbol)
    }

    pub fn pending_machines_in(
        &self,
        scope: DeferredBodyScope,
    ) -> Result<Vec<SymbolHandle>, Vec<Diagnostic>> {
        use source_admission::SourceOrigin;
        use source_provenance::DependencyScope;

        let symbols = &self.trees.symbols;
        let selected = match scope {
            DeferredBodyScope::All => self.pending_machines().collect(),
            DeferredBodyScope::BuildAndToolchain => self
                .pending_machines()
                .filter(|symbol| {
                    symbols
                        .symbol_provenance_source_span(*symbol)
                        .and_then(|span| symbols.source_file(span))
                        .is_some_and(|file| {
                            file.origin == SourceOrigin::Toolchain
                                || file.dependency_scope == DependencyScope::Build
                        })
                })
                .collect(),
            DeferredBodyScope::BuildOnly => self
                .pending_machines()
                .filter(|symbol| {
                    symbols
                        .symbol_provenance_source_span(*symbol)
                        .and_then(|span| symbols.source_file(span))
                        .is_some_and(|file| file.dependency_scope == DependencyScope::Build)
                })
                .collect(),
            DeferredBodyScope::SelectedFiles => {
                let sources = self.sources.as_ref().ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "internal compiler error: selecting deferred bodies requires the incremental compilation's accepted source files",
                        )
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        ),
                    ]
                })?;
                self.pending_machines()
                    .filter(|symbol| {
                        symbols
                            .symbol_provenance_source_span(*symbol)
                            .is_some_and(|span| sources.source_is_selected(span.source_id))
                    })
                    .collect()
            }
        };
        Ok(selected)
    }

    pub fn pending_machines_in_sources(
        &self,
        sources: &[source_text::SourceId],
    ) -> Vec<SymbolHandle> {
        if sources.is_empty() {
            return Vec::new();
        }
        let source_set = SourceIdSet::from_slice(sources);
        let symbols = &self.trees.symbols;
        self.pending_machines()
            .filter(|symbol| {
                symbols
                    .symbol_provenance_source_span(*symbol)
                    .is_some_and(|span| source_set.contains(span.source_id))
            })
            .collect()
    }

    /*
        Discover exact executable-body demand from resolved machines and
        expressions. Deferred implementations stop traversal and remain owned
        here; complete the reported batch and repeat until none remain before
        admitting the returned machine roster for typing or execution.
    */
    pub fn body_demand(
        &self,
        machine_roots: &[SymbolHandle],
        expression_roots: &[ExpressionHandle],
        selections: Option<&AuthoredDeclarationSelections>,
    ) -> Result<ResolvedMachineBodyDemand, Vec<Diagnostic>> {
        let demand =
            collect_machine_body_demand(&self.trees, machine_roots, expression_roots, selections)
                .map_err(|message| {
                vec![
                    Diagnostic::error(message).with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    ),
                ]
            })?;
        if !demand.deferred_machines.is_empty() {
            let positions = PendingPositions::new(&self.trees, &self.pending);
            for &symbol in &demand.deferred_machines {
                positions.demanded_position(symbol)?;
            }
        }
        Ok(demand)
    }

    /// Return the next batch of still-pending machine bodies required by `roots`,
    /// expanding trait providers, `ProviderDefaults`, domain/access/content/layout
    /// conformances, and operators referenced by the demanded closure.
    pub fn demand_closure_batch(
        &self,
        roots: &[SymbolHandle],
        provider_conformances: &[(std::path::PathBuf, source_text::Span)],
        subject_sources: &[source_text::SourceId],
        selections: Option<&AuthoredDeclarationSelections>,
    ) -> Result<Vec<SymbolHandle>, Vec<Diagnostic>> {
        let initial_demand = collect_machine_body_demand(&self.trees, roots, &[], selections)
            .map_err(|message| {
                vec![
                    Diagnostic::error(message).with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    ),
                ]
            })?;
        if self.pending.is_empty() && initial_demand.deferred_machines.is_empty() {
            return Ok(Vec::new());
        }
        let positions = PendingPositions::new(&self.trees, &self.pending);
        let symbols = &self.trees.symbols;
        let mut next = Vec::new();
        let mut selected = vec![false; self.pending.len()];
        for symbol in initial_demand.deferred_machines {
            let position = positions.demanded_position(symbol)?;
            if !std::mem::replace(&mut selected[position], true) {
                next.push(symbol);
            }
        }
        if self.pending.is_empty() {
            return Ok(next);
        }

        let mut completed_machines = SymbolSlotSet::default();
        for machine in self.trees.machines.iter() {
            if machine.body_is_present
                && machine.body_status
                    == crate::source_resolved::machine::MachineBodyStatus::Complete
            {
                completed_machines.insert(machine.symbol);
            }
        }
        let mut visited_machines = SymbolSlotSet::default();
        visited_machines.extend(initial_demand.machines);
        let mut demanded_traits = SymbolSlotSet::default();
        demanded_traits.extend(initial_demand.traits);
        let mut demanded_types = SymbolSlotSet::default();
        demanded_types.extend(initial_demand.type_declarations);

        let is_provider_conformance = |symbol: SymbolHandle| -> bool {
            if provider_conformances.is_empty() {
                return false;
            }
            let Some(span) = symbols.symbol_source_span(symbol) else {
                return false;
            };
            let Some(file) = symbols.source_file(span) else {
                return false;
            };
            provider_conformances
                .iter()
                .any(|(path, target_span)| *path == file.path && *target_span == span.span)
        };

        let subject_source_set = SourceIdSet::from_slice(subject_sources);
        if !subject_source_set.is_empty() {
            for data in self.trees.data_definitions.iter() {
                if symbols
                    .symbol_provenance_source_span(data.symbol)
                    .is_some_and(|span| subject_source_set.contains(span.source_id))
                {
                    demanded_types.insert(data.symbol);
                }
            }
        }
        // Boundary declarations and their Calling headers enter Stage 05 checking
        // unconditionally; include their referenced types so domain Content/access
        // projections (such as `Extent in Granted`) are completed on demand.
        for trait_def in self.trees.traits.iter() {
            if !trait_def.is_boundary {
                continue;
            }
            for signature in self
                .trees
                .trait_machine_signatures(trait_def.storage.machines)
            {
                for param in self.trees.state_parameters(signature.parameters) {
                    collect_type_head_symbols(
                        &self.trees,
                        &param.type_reference,
                        &mut demanded_types,
                    );
                }
                if let Some(return_type) = &signature.return_type {
                    collect_type_head_symbols(&self.trees, return_type, &mut demanded_types);
                }
            }
        }

        let type_head_symbol =
            |reference: &crate::source_resolved::types::TypeReference| -> Option<SymbolHandle> {
                use crate::source_resolved::types::TypeReference;
                match reference {
                    TypeReference::Named { symbol, .. } => symbol.is_valid().then_some(*symbol),
                    TypeReference::Generic(app) => {
                        app.base_symbol.is_valid().then_some(app.base_symbol)
                    }
                    _ => None,
                }
            };

        let mut traits_with_selected_provider = SymbolSlotSet::default();
        let selected_provider_conformances = if provider_conformances.is_empty() {
            Vec::new()
        } else {
            let mut flags = Vec::with_capacity(self.trees.conformances.len());
            for conf in self.trees.conformances.iter() {
                let selected_provider = is_provider_conformance(conf.symbol);
                flags.push(selected_provider);
                if selected_provider {
                    traits_with_selected_provider.insert(conf.trait_symbol);
                }
            }
            flags
        };

        let mut conformance_by_symbol: Vec<Option<(SymbolHandle, usize)>> = Vec::new();
        let mut conformance_index_built = false;

        let mut processed_domains = vec![false; self.trees.domain_definitions.len()];
        let mut processed_conformances = vec![false; self.trees.conformances.len()];
        let mut float_source_set = SourceIdSet::default();
        let mut new_float_source_set = SourceIdSet::default();
        let mut float_visited_cursor = 0usize;
        let mut trait_source_set = SourceIdSet::default();
        let mut trait_sources_cursor = 0usize;
        let mut prev_demanded_traits_len = 0usize;
        let mut naturals_cursor = 0usize;
        let mut naturals_found = false;
        let mut naturals_scanned = false;
        let mut first_iteration = true;
        let mut next_roots: Vec<SymbolHandle> = Vec::new();

        // Secondary edges (domains, conformances, provider defaults, natural-fuel
        // lemmas, and float realizations) may land on machines already completed
        // before typing resolved operator selections. Walk newly discovered
        // completed machines to a fixed point so their typed operator callees
        // and transitive secondary edges are demanded in the same batch.
        loop {
            new_float_source_set.clear();
            for &symbol in &visited_machines.order[float_visited_cursor..] {
                if symbols.sealed_intrinsic(symbol)
                    == Some(
                        language_core::sealed_intrinsics::SealedIntrinsic::FloatOperationRequirement,
                    )
                    && let Some(span) = symbols.symbol_provenance_source_span(symbol)
                    && float_source_set.insert(span.source_id)
                {
                    new_float_source_set.insert(span.source_id);
                }
            }
            float_visited_cursor = visited_machines.order.len();
            next_roots.clear();
            let mut demand_target = |symbol: SymbolHandle| {
                if !symbol.is_valid() {
                    return;
                }
                if let Some(position) = positions.position(symbol) {
                    if !std::mem::replace(&mut selected[position], true) {
                        next.push(symbol);
                    }
                } else if completed_machines.contains(symbol) && visited_machines.insert(symbol) {
                    next_roots.push(symbol);
                }
            };

            for (domain_index, domain) in self.trees.domain_definitions.iter().enumerate() {
                if processed_domains[domain_index] {
                    continue;
                }
                let in_subject = !subject_source_set.is_empty()
                    && symbols
                        .symbol_provenance_source_span(domain.symbol)
                        .is_some_and(|span| subject_source_set.contains(span.source_id));
                let target_demanded = type_head_symbol(&domain.target_type)
                    .is_some_and(|sym| demanded_types.contains(sym));
                if !(in_subject || target_demanded || demanded_types.contains(domain.symbol)) {
                    continue;
                }
                processed_domains[domain_index] = true;
                demanded_types.insert(domain.symbol);
                if let Some(policy) = &domain.access_policy {
                    if symbols.get(policy.symbol).kind == symbols::SymbolKind::Conformance {
                        if !conformance_index_built {
                            conformance_index_built = true;
                            for (conf_ordinal, row) in self.trees.conformances.iter().enumerate() {
                                if row.symbol.is_valid() {
                                    let slot = row.symbol.arena_index() as usize;
                                    if conformance_by_symbol.len() <= slot {
                                        conformance_by_symbol.resize(slot + 1, None);
                                    }
                                    if conformance_by_symbol[slot].is_none() {
                                        conformance_by_symbol[slot] =
                                            Some((row.symbol, conf_ordinal));
                                    }
                                }
                            }
                        }
                        let conf_opt = policy
                            .symbol
                            .is_valid()
                            .then(|| {
                                conformance_by_symbol
                                    .get(policy.symbol.arena_index() as usize)
                                    .copied()
                                    .flatten()
                                    .filter(|(recorded, _)| *recorded == policy.symbol)
                                    .map(|(_, conf_ordinal)| &self.trees.conformances[conf_ordinal])
                            })
                            .flatten();
                        if let Some(conf) = conf_opt {
                            for row in &conf.rows {
                                let target = if row.source.owns_realization() {
                                    crate::names::owned_conformance_realization(&self.trees, row)
                                        .unwrap_or(row.realization_machine)
                                } else {
                                    row.realization_machine
                                };
                                demand_target(target);
                            }
                        }
                    } else {
                        demand_target(policy.symbol);
                    }
                }
                if let Some(cleanup) = &domain.cleanup_selection {
                    demand_target(cleanup.symbol);
                }
                for &projection in &domain.content_projections {
                    demand_target(projection);
                }
            }

            for (conf_index, conf) in self.trees.conformances.iter().enumerate() {
                if processed_conformances[conf_index] {
                    continue;
                }
                // The resolved trait's own name: an authored conformance can name
                // its trait through a file alias such as `|abi|::CallingPolicy`.
                let trait_name = if conf.trait_symbol.is_valid() {
                    symbols.name(conf.trait_symbol)
                } else {
                    conf.trait_name.as_str()
                };
                let in_subject = !subject_source_set.is_empty()
                    && symbols
                        .symbol_provenance_source_span(conf.symbol)
                        .is_some_and(|span| subject_source_set.contains(span.source_id));
                let is_selected = selected_provider_conformances
                    .get(conf_index)
                    .copied()
                    .unwrap_or(false);
                let is_demanded = demanded_types.contains(conf.symbol);
                let trait_demanded = demanded_traits.contains(conf.trait_symbol);
                let policy_for_demanded_type =
                    matches!(trait_name, "AccessPolicy" | "Content" | "FixedLayout")
                        && self
                            .trees
                            .child_type_references(conf.arguments)
                            .first()
                            .and_then(type_head_symbol)
                            .is_some_and(|sym| demanded_types.contains(sym));
                let calling_policy = trait_name == "CallingPolicy";
                let include = in_subject
                    || is_selected
                    || is_demanded
                    || calling_policy
                    || policy_for_demanded_type
                    || (trait_demanded
                        && conf.type_parameters.is_empty()
                        && !traits_with_selected_provider.contains(conf.trait_symbol));
                if !include {
                    continue;
                }
                processed_conformances[conf_index] = true;
                for row in &conf.rows {
                    let target = if row.source.owns_realization() {
                        crate::names::owned_conformance_realization(&self.trees, row)
                            .unwrap_or(row.realization_machine)
                    } else {
                        row.realization_machine
                    };
                    demand_target(target);
                }
            }

            for &tr in &demanded_traits.order[trait_sources_cursor..] {
                if let Some(span) = symbols.symbol_source_span(tr) {
                    trait_source_set.insert(span.source_id);
                }
            }
            trait_sources_cursor = demanded_traits.order.len();
            let traits_grew = demanded_traits.order.len() > prev_demanded_traits_len;
            prev_demanded_traits_len = demanded_traits.order.len();

            // The laws the compiler states for a machine recursing at a computed
            // natural, that its fuel suffices and its recursive equation, cite
            // core's natural-order lemmas, which no call names. Their bodies are
            // demanded with the naturals.
            use language_core::core_vocabulary::CoreVocabulary;
            if !naturals_found {
                naturals_found = demanded_types.order[naturals_cursor..]
                    .iter()
                    .any(|&symbol| {
                        symbols.core_vocabulary(symbol) == Some(CoreVocabulary::ProofNatural)
                    });
                naturals_cursor = demanded_types.order.len();
            }
            let scan_provider_defaults = (first_iteration
                && (!subject_source_set.is_empty() || !demanded_traits.order.is_empty()))
                || traits_grew;
            let scan_naturals = naturals_found && !naturals_scanned;
            let scan_floats = !new_float_source_set.is_empty();
            first_iteration = false;
            if scan_naturals {
                naturals_scanned = true;
            }
            if scan_provider_defaults || scan_naturals || scan_floats {
                for machine in self.trees.machines.iter() {
                    if scan_provider_defaults
                        && machine.name.as_str().ends_with("::provider_defaults")
                    {
                        let same_source = (!subject_source_set.is_empty()
                            || !trait_source_set.is_empty())
                            && symbols
                                .symbol_provenance_source_span(machine.symbol)
                                .is_some_and(|span| {
                                    subject_source_set.contains(span.source_id)
                                        || trait_source_set.contains(span.source_id)
                                });
                        let parent_demanded =
                            demanded_traits.contains(symbols.get(machine.symbol).parent);
                        if same_source || parent_demanded {
                            demand_target(machine.symbol);
                        }
                    }
                    if scan_naturals
                        && symbols
                            .core_vocabulary(machine.symbol)
                            .is_some_and(CoreVocabulary::is_natural_fuel_lemma)
                    {
                        demand_target(machine.symbol);
                    }
                    // Target-realized checked float machines live beside the canonical
                    // float requirements they realize in bundled core and are selected by
                    // target realization rather than named directly by user code.
                    if scan_floats
                        && symbols
                            .symbol_provenance_source_span(machine.symbol)
                            .is_some_and(|span| new_float_source_set.contains(span.source_id))
                    {
                        demand_target(machine.symbol);
                    }
                }
            }

            if next_roots.is_empty() {
                break;
            }
            let demand = collect_machine_body_demand(&self.trees, &next_roots, &[], selections)
                .map_err(|message| {
                    vec![Diagnostic::error(message).with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    )]
                })?;
            for symbol in demand.deferred_machines {
                let position = positions.demanded_position(symbol)?;
                if !std::mem::replace(&mut selected[position], true) {
                    next.push(symbol);
                }
            }
            visited_machines.extend(demand.machines);
            demanded_traits.extend(demand.traits);
            demanded_types.extend(demand.type_declarations);
        }

        Ok(next)
    }

    /*
        Completion is transactional. A failed body cannot partly advance the
        retained frontier or change which source its next consumer receives.
    */
    pub fn complete_machine_bodies(
        self,
        selected: &[SymbolHandle],
    ) -> Result<ResolvedBodyCompletion, Vec<Diagnostic>> {
        let predecessor = Arc::clone(&self.trees);
        let frontier = predecessor.authored_selection_extension_frontier();
        let successor = self.advance_machine_bodies(selected)?;
        Ok(ResolvedBodyCompletion {
            successor,
            predecessor,
            frontier,
            selected: selected.to_vec(),
        })
    }

    /// Complete `selected` bodies and return the advanced frontier without
    /// retaining a separate predecessor snapshot. When this frontier uniquely
    /// owns its resolved trees and carries no pending structural-equation
    /// completion loop, the resolved arenas advance in place.
    pub fn advance_machine_bodies(
        self,
        selected: &[SymbolHandle],
    ) -> Result<Self, Vec<Diagnostic>> {
        let positions = PendingPositions::new(&self.trees, &self.pending);
        // An equation retry can replay this selection. Keep the bodies in
        // place and record only the first position for each requested symbol.
        let mut retired = vec![false; self.pending.len()];
        let mut order = Vec::with_capacity(selected.len().min(self.pending.len()));
        for &symbol in selected {
            let position = positions.position(symbol).ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "body completion selected a declaration with no pending implementation",
                    )
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
                ]
            })?;
            if !std::mem::replace(&mut retired[position], true) {
                order.push(position);
            }
        }
        let has_duplicates = positions.has_duplicates;
        drop(positions);
        // Only remapped aliases or newly discovered bodies require lookup by
        // symbol. Resolve aliases against the original declaration roster.
        let selected_keys = || {
            let mut keys: Vec<_> = selected
                .iter()
                .copied()
                .map(PendingPositions::key)
                .collect();
            if !keys.is_sorted() {
                keys.sort_unstable();
            }
            keys
        };
        let taken = has_duplicates.then(selected_keys);
        if let Some(keys) = &taken {
            for (remove, body) in retired.iter_mut().zip(&self.pending) {
                if !*remove {
                    let symbol = self.trees.machines[body.machine_ordinal].symbol;
                    *remove = keys.binary_search(&PendingPositions::key(symbol)).is_ok();
                }
            }
        }
        let Self {
            mut syntax,
            trees,
            pending: original_pending,
            mut pending_type_inputs,
            supplied_operand_owners,
            declaration_inputs,
            selection,
            sources,
            bindings,
            hoist_counter,
            const_resolution_mode,
            structural_type_equations_pending,
            equation_sources,
            declaration_scopes,
        } = self;
        let syntax_frontier = syntax.root_item_handles().len();
        let run = |lowerer: &mut Lowerer, syntax: &SyntaxTrees| -> Result<(), Vec<Diagnostic>> {
            append_generated_declarations(lowerer, syntax, syntax_frontier)?;
            let bodies = order.iter().map(|&position| &original_pending[position]);
            lower_selected_bodies(lowerer, syntax, bodies, selected)?;
            crate::resolver::finish_resolution(lowerer, syntax, selected)
        };
        let (mut lowerer, selection) = if equation_sources.is_some() {
            let seed = || -> Result<Lowerer, Vec<Diagnostic>> {
                let mut lowerer = Lowerer::new(sources.clone(), bindings.clone());
                lowerer.seed_resolved_base(Arc::clone(&trees))?;
                lowerer.supplied_operand_owners = supplied_operand_owners.clone();
                lowerer.declaration_inputs = declaration_inputs.clone();
                lowerer.constant_selection = Some(selection.clone());
                lowerer.hoist_counter = hoist_counter;
                lowerer.const_resolution_mode = const_resolution_mode;
                lowerer.structural_type_equations_pending = structural_type_equations_pending;
                lowerer.equation_sources = equation_sources.clone();
                lowerer.declaration_scopes = declaration_scopes.0.clone();
                Ok(lowerer)
            };
            let lowerer = machine_equations::resolve_completing_calls(&mut syntax, seed, run)?;
            (lowerer, selection)
        } else {
            let mut lowerer = Lowerer::new(sources.clone(), bindings.clone());
            lowerer.seed_resolved_base(trees)?;
            lowerer.supplied_operand_owners = supplied_operand_owners;
            lowerer.declaration_inputs = declaration_inputs;
            lowerer.constant_selection = Some(selection);
            lowerer.hoist_counter = hoist_counter;
            lowerer.const_resolution_mode = const_resolution_mode;
            lowerer.structural_type_equations_pending = structural_type_equations_pending;
            lowerer.declaration_scopes = declaration_scopes.0;
            run(&mut lowerer, &syntax)?;
            let selection = lowerer.take_constant_selection()?;
            (lowerer, selection)
        };
        let hoist_counter = lowerer.hoist_counter;
        let supplied_operand_owners = take(&mut lowerer.supplied_operand_owners);
        let declaration_inputs = take(&mut lowerer.declaration_inputs);
        let new_pending = take(&mut lowerer.pending_machine_bodies);
        let equation_sources = lowerer.equation_sources.take().map(|mut links| {
            links.expressions.clear();
            links.statements.clear();
            links
        });
        let declaration_scopes =
            crate::names::scopes::RetainedDeclarationScopes(lowerer.declaration_scopes.take());
        pending_type_inputs.extend(crate::lowering::type_inputs::bind(
            &lowerer.symbol_resolved_trees,
            &lowerer.pending_type_inputs,
        )?);
        let trees = Arc::new(lowerer.into_trees());
        let mut remaining_pending = original_pending;
        let mut removed = retired.into_iter();
        remaining_pending.retain(|_| !removed.next().expect("one flag per pending body"));
        if !new_pending.is_empty() {
            let taken = taken.unwrap_or_else(selected_keys);
            remaining_pending.extend(new_pending.into_iter().filter(|body| {
                taken
                    .binary_search(&PendingPositions::key(
                        trees.machines[body.machine_ordinal].symbol,
                    ))
                    .is_err()
            }));
        }
        if remaining_pending.len() <= remaining_pending.capacity() / 2 {
            remaining_pending.shrink_to_fit();
        }
        Ok(Self {
            syntax,
            trees,
            pending: remaining_pending,
            pending_type_inputs,
            supplied_operand_owners,
            declaration_inputs,
            selection,
            sources,
            bindings,
            hoist_counter,
            const_resolution_mode,
            structural_type_equations_pending,
            equation_sources,
            declaration_scopes,
        })
    }
}

fn collect_type_head_symbols(
    trees: &SymbolResolvedTrees,
    reference: &crate::source_resolved::types::TypeReference,
    out: &mut SymbolSlotSet,
) {
    use crate::source_resolved::types::{TypeConstraint, TypeReference};
    match reference {
        TypeReference::Named { symbol, .. } => {
            out.insert(*symbol);
        }
        TypeReference::Generic(app) => {
            out.insert(app.base_symbol);
            for child in trees.child_type_references(app.arguments) {
                collect_type_head_symbols(trees, child, out);
            }
        }
        TypeReference::Reference(reference) => {
            collect_type_head_symbols(trees, trees.child_type_reference(reference.referee), out);
        }
        TypeReference::Slice(slice) => {
            collect_type_head_symbols(trees, trees.child_type_reference(slice.element_type), out);
        }
        TypeReference::FixedArray(array) => {
            collect_type_head_symbols(trees, trees.child_type_reference(array.element_type), out);
        }
        TypeReference::Constrained(constrained) => {
            collect_type_head_symbols(
                trees,
                trees.child_type_reference(constrained.base_type),
                out,
            );
            for constraint in trees
                .tables
                .types
                .constraints
                .span_or_empty(constrained.constraints)
            {
                if let TypeConstraint::Domain(domain) = constraint {
                    for child in trees.child_type_references(domain.arguments) {
                        collect_type_head_symbols(trees, child, out);
                    }
                }
            }
        }
        TypeReference::AliasUse {
            expansion,
            application,
            ..
        } => {
            collect_type_head_symbols(trees, expansion, out);
            collect_type_head_symbols(trees, application, out);
        }
        TypeReference::Callable { .. }
        | TypeReference::ConstExpression(_)
        | TypeReference::Unit => {}
    }
}

fn append_generated_declarations(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
    frontier: usize,
) -> Result<(), Vec<Diagnostic>> {
    if syntax.root_item_handles().len() == frontier {
        return Ok(());
    }
    lowerer.defer_machine_bodies = true;
    for &item in syntax.root_item_handles().iter().skip(frontier) {
        crate::lowering::item::lower_item(lowerer, syntax, item).map_err(|error| vec![error])?;
    }
    crate::names::assign_declarations(lowerer, syntax)
}

pub(super) fn complete_entry_files(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
    files: &[source_text::SourceId],
) -> Result<(), Vec<Diagnostic>> {
    if files.is_empty() || lowerer.pending_machine_bodies.is_empty() {
        return Ok(());
    }
    let file_set = SourceIdSet::from_slice(files);
    let trees = &lowerer.symbol_resolved_trees;
    let mut seen = SymbolSlotSet::default();
    let mut selected = Vec::new();
    let mut bodies = Vec::new();
    let mut remaining = Vec::new();
    for body in take(&mut lowerer.pending_machine_bodies) {
        let symbol = trees.machines[body.machine_ordinal].symbol;
        if trees
            .symbols
            .symbol_provenance_source_span(symbol)
            .is_some_and(|span| file_set.contains(span.source_id))
        {
            if seen.insert(symbol) {
                selected.push(symbol);
                bodies.push(body);
            }
        } else {
            remaining.push(body);
        }
    }
    lowerer.pending_machine_bodies = remaining;
    if !selected.is_empty() {
        lower_selected_bodies(lowerer, syntax, &bodies, &selected)?;
    }
    Ok(())
}

fn lower_selected_bodies<'body>(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
    pending: impl IntoIterator<Item = &'body PendingMachineBody>,
    selected: &[SymbolHandle],
) -> Result<(), Vec<Diagnostic>> {
    for body in pending {
        complete_machine_body(lowerer, syntax, body).map_err(|error| vec![error])?;
    }
    crate::names::assign_body_symbols(lowerer, selected)
}

/*
    Private predecessor/successor pairing. Only the resolver can construct a
    completion; later typing rejoins it to its own retained predecessor.
*/
#[derive(Debug)]
pub struct ResolvedBodyCompletion {
    successor: DeferredResolvedFrontier,
    predecessor: Arc<SymbolResolvedTrees>,
    frontier: AuthoredSelectionExtensionFrontier,
    selected: Vec<SymbolHandle>,
}

impl ResolvedBodyCompletion {
    /*
        Before a typed checkpoint exists, the completed resolved frontier is
        itself the next owner. Once typing exists, use its completion join.
    */
    pub fn into_resolved_frontier(self) -> DeferredResolvedFrontier {
        self.successor
    }

    pub fn rebase_authored_selections_for_typed_completion(
        self,
        destination: &AuthoredDeclarationSelections,
    ) -> Result<
        (RebasedResolvedBodyCompletion, DeferredResolvedFrontier),
        (Self, AuthoredSelectionExtensionRebaseError),
    > {
        let Self {
            mut successor,
            predecessor,
            frontier,
            selected,
        } = self;
        let trees = Arc::unwrap_or_clone(successor.trees);
        match trees.rebase_authored_selection_extension(frontier, destination) {
            Ok(trees) => {
                successor.trees = Arc::new(trees);
                Ok((
                    RebasedResolvedBodyCompletion {
                        successor: successor.shared_trees(),
                        predecessor,
                        selected,
                    },
                    successor,
                ))
            }
            Err((trees, error)) => {
                successor.trees = Arc::new(trees);
                Err((
                    Self {
                        successor,
                        predecessor,
                        frontier,
                        selected,
                    },
                    error,
                ))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn completion_batches_preserve_retained_statements_and_predecessors() {
        let source_text = r#"
            machine first(value: u64) -> u64 {
                let incremented: u64 = value + 1;
                incremented
            }
            machine second(value: u64) -> u64 {
                let doubled: u64 = value + value;
                doubled
            }
        "#;
        let tokens = crate::frontend_fixture::Lexer::new(source_text)
            .tokenize()
            .unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add("completion/main.omg".into(), source_text.to_owned())
            .source_id;
        let syntax =
            crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
        let entry_frontier = crate::resolver::resolve_deferred_with_entry_files(
            crate::ResolutionRequest {
                syntax: syntax.clone(),
                sources: Some(std::sync::Arc::new(sources.clone())),
                top_level_bindings: Vec::new(),
                retained_base: None,
            },
            &[source_id],
        )
        .unwrap();
        assert_eq!(entry_frontier.pending_machines().count(), 0);
        let frontier = crate::resolver::resolve_deferred(crate::ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .unwrap();
        let pending: Vec<_> = frontier.pending_machines().collect();
        assert_eq!(pending.len(), 2);
        let initial = frontier.shared_trees();
        let initial_snapshot = initial.as_ref().clone();
        let first = frontier
            .complete_machine_bodies(&pending[..1])
            .unwrap()
            .into_resolved_frontier();
        assert_eq!(initial.as_ref(), &initial_snapshot);
        let predecessor = first.shared_trees();
        let predecessor_snapshot = predecessor.as_ref().clone();
        let machine = predecessor
            .machines
            .iter()
            .find(|machine| machine.symbol == pending[0])
            .unwrap();
        let state = predecessor.machine_state(predecessor.machine_state_handles(machine.states)[0]);
        let retained_nodes = state.statement_nodes;
        let retained_statements = crate::tables::body_statements(&predecessor)
            .statements(retained_nodes)
            .to_vec();
        assert!(!retained_statements.is_empty());
        let second = first
            .complete_machine_bodies(&pending[1..])
            .unwrap()
            .into_resolved_frontier();
        assert_eq!(predecessor.as_ref(), &predecessor_snapshot);
        assert_eq!(
            second
                .trees()
                .tables
                .bodies
                .statements
                .statements(retained_nodes),
            retained_statements
        );
        assert!(
            second.trees().tables.bodies.statements.statement_count()
                > predecessor.tables.bodies.statements.statement_count()
        );
        assert_eq!(second.pending_machines().count(), 0);
        for owner in pending.iter().copied() {
            let body_size = |trees: &crate::source_resolved::SymbolResolvedTrees| {
                let machine = trees
                    .machines
                    .iter()
                    .find(|row| row.symbol == owner)
                    .unwrap();
                let state = trees.machine_state(trees.machine_state_handles(machine.states)[0]);
                trees
                    .tables
                    .bodies
                    .statements
                    .statements(state.statement_nodes)
                    .len()
            };
            assert_eq!(body_size(second.trees()), body_size(entry_frontier.trees()));
        }
        let completed = second.shared_trees();
        let completed_snapshot = completed.as_ref().clone();
        assert!(second.complete_machine_bodies(&pending[..1]).is_err());
        assert_eq!(completed.as_ref(), &completed_snapshot);
    }

    #[test]
    fn incremental_single_machine_completion_matches_eager_resolution() {
        let source_text = r#"
            const OFFSET: u64 = 3u64;
            boundary trait Clock {
                machine tick() -> u64 reaches none;
            }
            data ClockStep = machine(x: u64) -> u64 reaches Clock;
            trait Reading {
                machine read(value: u64) -> u64;
                machine forward(value: u64) -> u64 { Reading::read(value) }
            }
            First satisfies Reading {
                machine read(value: u64) -> u64 { value + OFFSET }
            }
            data StepFn = machine(value: u64) -> u64;
            machine increment(value: u64) -> u64 { value + 1u64 }
            machine apply<const Step: StepFn>(value: u64) -> u64 {
                Step(value)
            }
            machine via_reader<const Reader: Reading>(value: u64) -> u64 {
                Reader::forward(value)
            }
            machine audited(value: u64) -> u64
            reaches Clock
            ensures result == increment(value)
            {
                let callback: ClockStep = audited;
                let routed: u64 = First::forward(value);
                let generic_routed: u64 = via_reader::<First>(routed);
                let stepped: u64 = apply::<increment>(generic_routed);
                callback(stepped)
            }
        "#;
        let tokens = crate::frontend_fixture::Lexer::new(source_text)
            .tokenize()
            .unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add(
                "incremental_equivalence/main.omg".into(),
                source_text.to_owned(),
            )
            .source_id;
        let syntax =
            crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
        let request = || crate::ResolutionRequest {
            syntax: syntax.clone(),
            sources: Some(std::sync::Arc::new(sources.clone())),
            top_level_bindings: Vec::new(),
            retained_base: None,
        };
        let eager =
            crate::resolver::resolve_deferred_with_entry_files(request(), &[source_id]).unwrap();
        assert_eq!(eager.pending_machines().count(), 0);

        let complete_one_by_one = |use_advance: bool| {
            let mut frontier = crate::resolver::resolve_deferred(request()).unwrap();
            assert!(frontier.pending_machines().count() >= 4);
            loop {
                let Some(machine) = frontier.pending_machines().next() else {
                    break;
                };
                frontier = if use_advance {
                    frontier.advance_machine_bodies(&[machine]).unwrap()
                } else {
                    let predecessor = frontier.shared_trees();
                    let snapshot = predecessor.as_ref().clone();
                    let next = frontier
                        .complete_machine_bodies(&[machine])
                        .unwrap()
                        .into_resolved_frontier();
                    assert_eq!(predecessor.as_ref(), &snapshot);
                    next
                };
            }
            frontier
        };

        let summary = |trees: &crate::source_resolved::SymbolResolvedTrees| {
            let mut machine_reaches = trees
                .machines
                .iter()
                .map(|machine| {
                    format!(
                        "{}:{:?}:{:?}",
                        machine.name.as_str(),
                        machine.body_status,
                        trees.service_reach_rows.services(machine.service_reach_row),
                    )
                })
                .collect::<Vec<_>>();
            machine_reaches.sort();
            let mut calls = trees
                .tables
                .bodies
                .expressions
                .iter_expressions()
                .filter_map(|(_, node)| match node {
                    crate::source_resolved::expression::ExpressionNode::Call(call) => {
                        Some(format!(
                            "{:?}:{}",
                            call.target.source_span(),
                            trees.symbols.display_path(call.target_symbol, "::"),
                        ))
                    }
                    _ => None,
                })
                .collect::<Vec<_>>();
            calls.sort();
            let mut selections = trees
                .authored_declaration_selections()
                .iter()
                .map(|row| {
                    format!(
                        "{:?}:{:?}:{:?}:{:?}",
                        row.source_span(),
                        row.exposure(),
                        row.kind(),
                        row.target(),
                    )
                })
                .collect::<Vec<_>>();
            selections.sort();
            (
                machine_reaches,
                calls,
                selections,
                trees.service_reaches.clone(),
                trees.authored_service_reach_rows.clone(),
                trees.evidence_forwardings.clone(),
                trees.generic_binding_overlaps.clone(),
                trees.pending_token_shape_comparisons.clone(),
            )
        };

        let expected = summary(eager.trees());
        for use_advance in [false, true] {
            let incremental = complete_one_by_one(use_advance);
            assert_eq!(summary(incremental.trees()), expected);
        }
    }

    #[test]
    fn repeated_completion_batches_do_not_duplicate_pending_token_shape_comparisons() {
        let source_text = r#"
            data Boxed { value: u64; }
            data TwoA = machine(arr: [u8; 1 + 1]) -> u64;
            data TwoB = machine(arr: [u8; 2]) -> u64;
            machine + add_a(left: Boxed, right: TwoA) -> Boxed { left }
            machine + add_b(left: Boxed, right: TwoB) -> Boxed { left }
            machine first(value: u64) -> u64 { value + 1u64 }
            machine second(value: u64) -> u64 { value + 2u64 }
        "#;
        let tokens = crate::frontend_fixture::Lexer::new(source_text)
            .tokenize()
            .unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add("token_comparisons/main.omg".into(), source_text.to_owned())
            .source_id;
        let syntax =
            crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
        let request = || crate::ResolutionRequest {
            syntax: syntax.clone(),
            sources: Some(std::sync::Arc::new(sources.clone())),
            top_level_bindings: Vec::new(),
            retained_base: None,
        };
        let eager =
            crate::resolver::resolve_deferred_with_entry_files(request(), &[source_id]).unwrap();
        let mut frontier = crate::resolver::resolve_deferred(request()).unwrap();
        let pending: Vec<_> = frontier.pending_machines().collect();
        assert_eq!(pending.len(), 4);
        // A remapped symbol can have multiple pending rows. Complete its first
        // body once, remove all aliases, and retain the untouched source order.
        let mut aliased = frontier.clone();
        aliased.pending.push(aliased.pending[3].clone());
        let reversed = [pending[3], pending[0]];
        let expected = frontier.clone().advance_machine_bodies(&reversed).unwrap();
        let actual = aliased
            .advance_machine_bodies(&[pending[3], pending[0], pending[3]])
            .unwrap();
        assert_eq!(actual.trees(), expected.trees());
        assert_eq!(actual.pending_machines().collect::<Vec<_>>(), pending[1..3]);
        for machine in pending {
            frontier = frontier
                .complete_machine_bodies(&[machine])
                .unwrap()
                .into_resolved_frontier();
        }
        assert_eq!(
            frontier.trees().pending_token_shape_comparisons,
            eager.trees().pending_token_shape_comparisons,
        );
        assert!(
            !frontier.trees().pending_token_shape_comparisons.is_empty(),
            "generic and concrete token bindings must queue one typed shape comparison"
        );
    }

    #[test]
    fn demand_closure_walks_already_completed_conformance_realizations() {
        let source_text = r#"
            trait Host {
                machine run(value: u64) -> u64;
            }
            Impl satisfies Host {
                machine run(value: u64) -> u64 {
                    helper(value)
                }
            }
            machine helper(value: u64) -> u64 {
                leaf(value)
            }
            machine leaf(value: u64) -> u64 {
                value
            }
            machine entry(value: u64) -> u64 {
                Host::run(value)
            }
        "#;
        let tokens = crate::frontend_fixture::Lexer::new(source_text)
            .tokenize()
            .unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add(
                "completed_conformance/main.omg".into(),
                source_text.to_owned(),
            )
            .source_id;
        let syntax =
            crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
        let mut frontier = crate::resolver::resolve_deferred(crate::ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .unwrap();
        let find_machine = |frontier: &super::DeferredResolvedFrontier, name: &str| {
            frontier
                .trees()
                .machines
                .iter()
                .find(|machine| machine.name.as_str() == name)
                .map(|machine| machine.symbol)
                .unwrap_or_else(|| panic!("missing machine `{name}`"))
        };
        let entry = find_machine(&frontier, "entry");
        let helper = find_machine(&frontier, "helper");
        let leaf = find_machine(&frontier, "leaf");
        let conformance = frontier
            .trees()
            .conformances
            .iter()
            .find(|conf| frontier.trees().symbols.name(conf.symbol) == "Impl")
            .expect("missing Impl conformance");
        let conformance_span = frontier
            .trees()
            .symbols
            .symbol_source_span(conformance.symbol)
            .expect("missing Impl span");
        let conformance_path = frontier
            .trees()
            .symbols
            .source_file(conformance_span)
            .expect("missing Impl file")
            .path
            .clone();
        let realization = conformance
            .rows
            .iter()
            .map(|row| {
                if row.source.owns_realization() {
                    crate::names::owned_conformance_realization(frontier.trees(), row)
                        .unwrap_or(row.realization_machine)
                } else {
                    row.realization_machine
                }
            })
            .next()
            .expect("missing Impl realization");
        // Complete `entry`, `Impl::run`, and `helper` while leaving `leaf`
        // deferred, matching a typed demand-closure pass after eager resolution.
        frontier = frontier
            .advance_machine_bodies(&[entry, realization, helper])
            .unwrap();
        let batch = frontier
            .demand_closure_batch(
                &[entry],
                &[(conformance_path, conformance_span.span)],
                &[],
                None,
            )
            .unwrap();
        assert_eq!(batch, vec![leaf]);
    }

    #[test]
    fn source_id_set_inline_overflow_and_clear() {
        let mut set = super::SourceIdSet::from_slice(&[
            source_text::SourceId(0),
            source_text::SourceId(63),
            source_text::SourceId(64),
            source_text::SourceId(195),
        ]);
        assert!(!set.is_empty());
        assert!(set.contains(source_text::SourceId(0)));
        assert!(set.contains(source_text::SourceId(63)));
        assert!(set.contains(source_text::SourceId(64)));
        assert!(set.contains(source_text::SourceId(195)));
        assert!(!set.contains(source_text::SourceId(1)));
        assert!(!set.contains(source_text::SourceId(65)));
        assert!(!set.insert(source_text::SourceId(64)));
        assert!(set.insert(source_text::SourceId(200)));
        assert!(set.contains(source_text::SourceId(200)));
        set.clear();
        assert!(set.is_empty());
        assert!(!set.contains(source_text::SourceId(0)));
        assert!(!set.contains(source_text::SourceId(195)));
    }
}
