//! Resolve declarations and type authored bodies. Retain both frontiers so Build queries
//! and generated source can resume from the same declarations and source identities.

use crate::compile_time_invocations::{DeferredRequestFrontier, PreCheckEvaluation};
use artifacts::compile_timings::{BoundaryCounts, CompileTimings, source as stages};
use declaration_scope::PackageDeclarationScope;

fn typed_node_count(typed: &typed_trees::TypedTrees) -> u64 {
    (typed.expression_table.expression_count()
        + typed.statement_table.statement_count()
        + typed.type_reference_table.type_reference_count()) as u64
}
use diagnostics::{Diagnostic, DiagnosticStage, DriverRefusalKind};
use std::sync::Arc;
use symbol_resolved_trees_to_typed_trees as typing;
use syntax_trees_to_symbol_resolved_trees as resolution;

mod activation;
mod core_store;
mod stage_source;
use activation::SourceContext;
pub(crate) use core_store::clear_in_process_cores;
pub use core_store::flush_pending_core_store_writes;

#[derive(Clone, Default, PartialEq, Eq)]
pub struct PrecheckedCoreScope {
    pub optimizations: optimization::PsiOptimizationSelections,
    pub target_profiles: Vec<String>,
}

mod authored_completion;
use authored_completion::AuthoredCompletions;

#[derive(Clone, Default)]
pub(super) enum BodyDemandRequest {
    #[default]
    Default,
    DeclarationEntryFiles(Vec<source_text::SourceId>),
    BuildDemand {
        entry_machine: source_text::SourceSpan,
        subject_files: Vec<source_text::SourceId>,
        provider_conformances: Vec<(std::path::PathBuf, source_text::Span)>,
        pending: super::compile_build::imports::DeferredBuildImports,
    },
    ProductDemand {
        subject_files: Vec<source_text::SourceId>,
        extra_files: Vec<source_text::SourceId>,
        provider_conformances: Vec<(std::path::PathBuf, source_text::Span)>,
    },
}

#[derive(Clone)]
pub struct ResolveAndTypeRequest {
    pub syntax: crate::SourceSyntax,
    pub source_items: Vec<(source_text::SourceId, crate::SourceItems)>,
    pub root_sources: Vec<source_text::SourceId>,
    pub frontends: SourceFrontends,
    pub build_helper_identity: &'static str,
    /// Whether this typing checks a Build or a Product. Retained typings are
    /// resumed only by a request of the same purpose.
    pub purpose: source_provenance::DependencyScope,
    pub sources: Arc<crate::source_inputs::SourceMap>,
    pub top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    pub selection_authority: Option<Arc<PackageDeclarationScope>>,
    pub core_scope: PrecheckedCoreScope,
    pub(super) body_demand: BodyDemandRequest,
}

#[derive(Clone)]
pub(crate) struct SourceTypingCheckpoint {
    state: CheckpointState,
    completions: AuthoredCompletions,
}

#[derive(Clone)]
enum CheckpointState {
    Seeded(Arc<SourceCompletionInput>),
    Finalized(Arc<FinalizedSource>),
}

/// A typing whose declarations and demanded bodies are already settled and
/// that will never resume deferred resolution. Dropping `DeferredResolvedFrontier`
/// and `SymbolResolvedTrees` here frees both `SyntaxTrees` and `SymbolResolvedTrees`
/// before Stage 04 preparation runs.
#[derive(Clone)]
struct FinalizedSource {
    typed: Arc<typed_trees::TypedTrees>,
    pending_pre_checks: Vec<PreCheckEvaluation>,
}

/// A typing paused before its remaining bodies complete. Its typed trees
/// already carry the refusal row of every evaluation request their
/// declarations hold: preparation records them, and so does each typed cohort
/// (`type_completed_bodies`).
#[derive(Clone)]
struct SourceCompletionInput {
    typing: typing::SeededTypingBase,
    pending_bodies: resolution::DeferredResolvedFrontier,
    pending_pre_checks: Vec<PreCheckEvaluation>,
    context: SourceContext,
    demand_completed: bool,
}

#[derive(Clone)]
pub(crate) struct CompletedSource {
    pub accounting: crate::compile_time_invocations::SourceCompletionAccounting,
    pub typed: crate::source_state::TypedTrees,
}

impl ResolveAndTypeRequest {
    /// A dual-purpose file is checked as Build source and as Product source. Its selected
    /// Build declaration has one owner in the joined forest. All its other declarations
    /// remain visible to each stage under that stage's own imports.
    pub(crate) fn with_build_entry(
        mut self,
        entry: Option<&source_admission::RetainedDeclaration>,
    ) -> Self {
        let Some(declaration) = entry else {
            return self;
        };
        let entry = declaration.source();
        use source_provenance::DependencyScope;
        let counterpart = self.sources.selected_files().find(|file| {
            file.dependency_scope == DependencyScope::Product
                && file.path == entry.path
                && file.source == entry.source
                && file.origin == entry.origin
                && file.package_root == entry.package_root
                && file.resolution_stratum == entry.resolution_stratum
                && entry
                    .package_identity
                    .is_none_or(|id| file.package_identity == Some(id))
        });
        let Some(product) = counterpart else {
            return self;
        };
        if self.syntax.deferred_unit(product.source_id).is_some() {
            let _ = self.syntax.materialize_deferred(
                &self.sources,
                &mut self.source_items,
                &mut CompileTimings::default(),
            );
        }
        let Some((_, roots)) = self
            .source_items
            .iter_mut()
            .find(|(id, _)| *id == product.source_id)
        else {
            return self;
        };
        let syntax = self.syntax.trees.as_ref();
        if let Some(handle) = roots.handles.iter().copied().find(|&handle| {
            syntax
                .root_item(handle)
                .as_machine()
                .is_some_and(|machine| {
                    machine.attached_data.is_none()
                        && machine.name.source_span().span == declaration.span()
                })
        }) {
            roots.handles.retain(|&item| item != handle);
            if self.syntax.trees.roots.items.contains(&handle) {
                Arc::make_mut(&mut self.syntax.trees)
                    .roots
                    .items
                    .retain(|&item| item != handle);
            }
        }
        self
    }

    pub(crate) fn prepare(
        self,
        timings: &mut CompileTimings,
    ) -> Result<SourceTypingCheckpoint, Vec<Diagnostic>> {
        let scope = eager_body_scope(self.purpose);
        self.prepare_with_body_scope(
            scope,
            resolution::DeferredBodyScope::BuildAndToolchain,
            true,
            timings,
        )
    }

    pub(crate) fn prepare_declarations(
        self,
        timings: &mut CompileTimings,
    ) -> Result<SourceTypingCheckpoint, Vec<Diagnostic>> {
        self.prepare_with_body_scope(
            resolution::DeferredBodyScope::BuildOnly,
            resolution::DeferredBodyScope::BuildOnly,
            false,
            timings,
        )
    }

    fn source_context(&self) -> SourceContext {
        SourceContext {
            bindings: self.top_level_bindings.clone(),
            declaration_scope: self.selection_authority.clone(),
            build_helper_identity: self.build_helper_identity.into(),
            purpose: self.purpose,
        }
    }

    fn prechecked_key(
        &self,
        context: &SourceContext,
        body_demand: &BodyDemandRequest,
    ) -> Option<([u8; 32], [u8; 32])> {
        let selection_digest = core_store::source_selection_digest(
            &self.root_sources,
            &self.source_items,
            &self.syntax,
        )?;
        core_store::prechecked_core_key_with_sources_digest(
            &self.sources,
            &selection_digest,
            context,
            &self.core_scope,
            body_demand,
        )
    }

    fn prechecked_selected_declaration_key(
        &self,
        context: &SourceContext,
        body_demand: &BodyDemandRequest,
    ) -> Option<[u8; 32]> {
        let selection_digest = core_store::source_selection_digest(
            &self.root_sources,
            &self.source_items,
            &self.syntax,
        )?;
        core_store::prechecked_selected_declaration_key(
            &self.sources,
            &selection_digest,
            context,
            &self.core_scope,
            body_demand,
        )
    }

    fn prepare_with_body_scope(
        mut self,
        eager_scope: resolution::DeferredBodyScope,
        followup_scope: resolution::DeferredBodyScope,
        retain_frontend: bool,
        timings: &mut CompileTimings,
    ) -> Result<SourceTypingCheckpoint, Vec<Diagnostic>> {
        let demand_completed = !matches!(self.body_demand, BodyDemandRequest::Default);
        let body_demand = std::mem::take(&mut self.body_demand);
        if matches!(body_demand, BodyDemandRequest::ProductDemand { .. }) {
            core_store::release_declaration_bases();
        }
        let context = self.source_context();
        let is_declaration_handoff =
            matches!(body_demand, BodyDemandRequest::DeclarationEntryFiles(_));
        let has_toolchain = core_store::has_toolchain_sources(&self.sources);
        let should_store_core = retain_frontend && !is_declaration_handoff && has_toolchain;
        let can_use_core_store = (retain_frontend || is_declaration_handoff) && has_toolchain;
        let lookup = (can_use_core_store && timings.is_enabled()).then(std::time::Instant::now);
        let core_key_and_digest = can_use_core_store
            .then(|| self.prechecked_key(&context, &body_demand))
            .flatten();
        let will_retain = retain_frontend && self.frontends.is_shared();
        let retain_full_core =
            will_retain && self.purpose == source_provenance::DependencyScope::Product;
        if let Some((key, sources_digest)) = core_key_and_digest
            && let Some(loaded) = core_store::load_prechecked_core_by_key(
                key,
                Some(sources_digest),
                &self.sources,
                retain_full_core,
            )
        {
            match loaded {
                core_store::LoadedPrecheckedCore::Finalized {
                    typed,
                    pending_pre_checks,
                } => {
                    return Ok(SourceTypingCheckpoint {
                        state: CheckpointState::Finalized(Arc::new(FinalizedSource {
                            typed,
                            pending_pre_checks,
                        })),
                        completions: Default::default(),
                    });
                }
                core_store::LoadedPrecheckedCore::Full(input) => {
                    let has_no_pending = input.pending_bodies.pending_machines().next().is_none();
                    if !will_retain && has_no_pending {
                        return Ok(SourceTypingCheckpoint {
                            state: CheckpointState::Finalized(Arc::new(FinalizedSource {
                                typed: input.typing.shared_typed(),
                                pending_pre_checks: input.pending_pre_checks.clone(),
                            })),
                            completions: Default::default(),
                        });
                    }
                    let source = SourceTypingCheckpoint {
                        state: CheckpointState::Seeded(input),
                        completions: Default::default(),
                    };
                    if will_retain {
                        self.frontends.retain(&source)?;
                    }
                    return Ok(source);
                }
            }
        }
        // Only time the unsuccessful lookup that led to new frontend work.
        // A finalized hit returns above without publishing any frontend phase.
        if let Some(started) = lookup {
            timings.add_completed(
                artifacts::compile_timings::StageMeta::new(
                    "prechecked core / missed lookup",
                    "SourceMap",
                    "CoreMiss",
                ),
                started.elapsed().as_micros(),
            );
        }
        let mut used_base = false;
        let activation = activation::select_retained_source(&self, &context, timings)?;
        let mut retained_requests = Ok(());
        if let Some(activation) = &activation {
            let requests = PreCheckEvaluation::require_recorded_requests(activation.typing.typed());
            if activation.pre_checks.is_empty() {
                // With no pending continuation, successor errors take precedence.
                retained_requests = requests;
            } else {
                requests?;
            }
            activation
                .remove_retained_syntax(Arc::make_mut(&mut self.syntax.trees), &self.source_items);
            self.syntax
                .drop_deferred_matching(|id| activation.contains_source(id));
            self.syntax
                .materialize_deferred(&self.sources, &mut self.source_items, timings)?;
        }
        let pre_check = PreCheckEvaluation::new(self.selection_authority.clone());
        let (mut typing, mut pending_bodies, mut pending_pre_checks, mut request_frontier) =
            if let Some(mut activation) = activation {
                let request_frontier = retained_requests
                    .is_ok()
                    .then(|| DeferredRequestFrontier::capture(activation.typing.typed()));
                let syntax = Arc::unwrap_or_clone(self.syntax.trees);
                let base = activation.typing.resolved_base_for_extension()?;
                let (typing, frontier) = extend_declarations(
                    activation.typing,
                    resolution::ExtensionRequest {
                        base,
                        syntax,
                        sources: Arc::clone(&self.sources),
                        // Activation already installed the complete binding set for these sources.
                        top_level_bindings: Vec::new(),
                    },
                    timings,
                )?;
                (typing, frontier, activation.pre_checks, request_frontier)
            } else if let Some((base_typing, base_pre_checks, remaining_syntax, base_requests)) =
                try_prepare_via_prechecked_base(
                    &mut self.syntax,
                    &mut self.source_items,
                    &self.root_sources,
                    &self.sources,
                    &self.core_scope,
                    &context,
                    (can_use_core_store, will_retain || is_declaration_handoff),
                    &body_demand,
                    &mut used_base,
                    timings,
                )?
            {
                if base_pre_checks.is_empty() {
                    retained_requests = base_requests;
                } else {
                    base_requests?;
                }
                let request_frontier = retained_requests
                    .is_ok()
                    .then(|| DeferredRequestFrontier::capture(base_typing.typed()));
                let mut base_typing = base_typing;
                let base = base_typing.resolved_base_for_extension()?;
                let (typing, frontier) = extend_declarations(
                    base_typing,
                    resolution::ExtensionRequest {
                        base,
                        syntax: remaining_syntax,
                        sources: Arc::clone(&self.sources),
                        top_level_bindings: Vec::new(),
                    },
                    timings,
                )?;
                (typing, frontier, base_pre_checks, request_frontier)
            } else {
                self.syntax
                    .materialize_deferred(&self.sources, &mut self.source_items, timings)?;
                let syntax = Arc::unwrap_or_clone(self.syntax.trees);
                let frontier = resolve_eager_bodies(
                    resolution::ResolutionRequest {
                        syntax,
                        sources: Some(Arc::clone(&self.sources)),
                        top_level_bindings: self.top_level_bindings,
                        retained_base: None,
                    },
                    eager_scope,
                    &body_demand,
                    timings,
                )?;
                let finalized_without_frontier = !will_retain
                    && !should_store_core
                    && (matches!(body_demand, BodyDemandRequest::DeclarationEntryFiles(_))
                        || frontier.pending_machines().next().is_none());
                if finalized_without_frontier {
                    let input_symbols = timings
                        .is_enabled()
                        .then(|| frontier.trees().symbols.symbols().nodes().len() as u64);
                    // Drop `SyntaxTrees` and deferred frontier scratch before typing,
                    // then move shared tables out of `SymbolResolvedTrees` by `mem::take`.
                    let resolved = frontier.into_trees();
                    let mut typed = timings
                        .record_result_counted(
                            stages::TYPE,
                            || {
                                typing::lower_symbol_resolved_trees_owned(resolved)
                                    .map_err(|diagnostic| vec![diagnostic])
                            },
                            |result| {
                                let input = input_symbols.unwrap_or(0);
                                match result {
                                    Ok(typed) => BoundaryCounts::new(
                                        input,
                                        "symbols",
                                        typed_node_count(typed),
                                        "typed_nodes",
                                    ),
                                    Err(_) => BoundaryCounts::input(input, "symbols"),
                                }
                            },
                        )
                        .map_err(|rows| DiagnosticStage::Typing.attribute(rows))?;
                    PreCheckEvaluation::defer_declared_requests(&mut typed)?;
                    retained_requests?;
                    let typed = Arc::new(typed);
                    let pending_pre_checks = vec![pre_check];
                    if let Some((key, sources_digest)) = core_key_and_digest {
                        core_store::store_finalized_core_with_key(
                            key,
                            sources_digest,
                            &self.sources,
                            &typed,
                            &pending_pre_checks,
                        );
                    }
                    return Ok(SourceTypingCheckpoint {
                        state: CheckpointState::Finalized(Arc::new(FinalizedSource {
                            typed,
                            pending_pre_checks,
                        })),
                        completions: Default::default(),
                    });
                }
                let typing = {
                    let input_symbols = timings
                        .is_enabled()
                        .then(|| frontier.trees().symbols.symbols().nodes().len() as u64);
                    timings
                        .record_result_counted(
                            stages::TYPE,
                            || {
                                typing::lower_symbol_resolved_trees_to_seeded_base(
                                    frontier.shared_trees(),
                                )
                                .map_err(|diagnostic| vec![diagnostic])
                            },
                            |result| {
                                let input = input_symbols.unwrap_or(0);
                                match result {
                                    Ok(seeded) => BoundaryCounts::new(
                                        input,
                                        "symbols",
                                        typed_node_count(seeded.typed()),
                                        "typed_nodes",
                                    ),
                                    Err(_) => BoundaryCounts::input(input, "symbols"),
                                }
                            },
                        )
                        .map_err(|rows| DiagnosticStage::Typing.attribute(rows))?
                };
                (typing, frontier, Vec::new(), None)
            };
        // Each typed cohort records the requests of the whole program it
        // returns (`type_completed_bodies_with_frontier`). Only a typing that
        // no cohort completed still needs its requests recorded here.
        let mut requests_recorded = false;
        match &body_demand {
            BodyDemandRequest::Default => loop {
                let build_bodies = pending_bodies.pending_machines_in(followup_scope)?;
                if build_bodies.is_empty() {
                    break;
                }
                pending_bodies =
                    pending_bodies.with_prepared_allocations(typing.prepare_allocations()?)?;
                let completed = timings
                    .record_result(stages::RESOLVE, || {
                        pending_bodies.complete_machine_bodies(&build_bodies)
                    })
                    .map_err(|rows| DiagnosticStage::Resolution.attribute(rows))?;
                let nodes_before = timings
                    .is_enabled()
                    .then(|| typed_node_count(typing.typed()));
                (typing, pending_bodies) = timings
                    .record_result_counted(
                        stages::TYPE,
                        || {
                            type_completed_bodies_with_frontier(
                                typing,
                                completed,
                                &mut request_frontier,
                            )
                        },
                        |result| match (nodes_before, result) {
                            (Some(before), Ok((typed, _))) => {
                                let delta = typed_node_count(typed.typed()).saturating_sub(before);
                                if delta > 0 {
                                    BoundaryCounts::output(delta, "typed_nodes")
                                } else {
                                    BoundaryCounts::none()
                                }
                            }
                            _ => BoundaryCounts::none(),
                        },
                    )
                    .map_err(|rows| DiagnosticStage::Typing.attribute(rows))?;
                requests_recorded = true;
            },
            _ => {
                (typing, pending_bodies, requests_recorded) = complete_demanded_typed_bodies(
                    typing,
                    pending_bodies,
                    &body_demand,
                    &mut request_frontier,
                    timings,
                )?;
            }
        }
        if !requests_recorded {
            match request_frontier {
                Some(frontier) => PreCheckEvaluation::defer_declared_requests_since(
                    typing.typed_mut(),
                    frontier,
                    &[],
                )?,
                None => PreCheckEvaluation::defer_declared_requests(typing.typed_mut())?,
            }
        }
        // The successor's requests are now recorded on its declarations, so
        // checking that they are would rescan the program to no effect.
        retained_requests?;
        pending_pre_checks.push(pre_check);
        let has_no_pending = pending_bodies.pending_machines().next().is_none();
        let input = Arc::new(SourceCompletionInput {
            typing,
            pending_bodies,
            pending_pre_checks,
            context,
            demand_completed,
        });
        let started = timings.is_enabled().then(std::time::Instant::now);
        if (!used_base || is_declaration_handoff)
            && let Some((key, sources_digest)) = core_key_and_digest
        {
            if is_declaration_handoff {
                core_store::store_finalized_core_with_key(
                    key,
                    sources_digest,
                    &self.sources,
                    &input.typing.shared_typed(),
                    &input.pending_pre_checks,
                );
            } else {
                core_store::store_prechecked_core_with_key(
                    key,
                    Some(sources_digest),
                    &self.sources,
                    &input,
                    retain_full_core,
                );
            }
        }
        if let Some(started) = started {
            timings.add_completed(
                artifacts::compile_timings::StageMeta::new(
                    "prechecked core / store",
                    "TypedTrees",
                    "PrecheckedCore",
                ),
                started.elapsed().as_micros(),
            );
        }
        if !will_retain && (has_no_pending || is_declaration_handoff) {
            let (typed, pending_pre_checks) = match Arc::try_unwrap(input) {
                Ok(owned) => (owned.typing.shared_typed(), owned.pending_pre_checks),
                Err(shared) => (
                    shared.typing.shared_typed(),
                    shared.pending_pre_checks.clone(),
                ),
            };
            return Ok(SourceTypingCheckpoint {
                state: CheckpointState::Finalized(Arc::new(FinalizedSource {
                    typed,
                    pending_pre_checks,
                })),
                completions: Default::default(),
            });
        }
        let source = SourceTypingCheckpoint {
            state: CheckpointState::Seeded(input),
            completions: Default::default(),
        };
        if will_retain {
            self.frontends.retain(&source)?;
        }
        Ok(source)
    }
}

/// The bodies a fresh typing resolves before its first typed cohort.
///
/// Every completion round after that cohort repeats whole-program typing
/// passes, whatever its size. A Build typing is kept in its invocation's
/// shared frontends, so it resolves only Build and toolchain bodies and leaves
/// the others deferred for whichever later typing resumes it. The only
/// consumer of a Product typing, `complete`, completes every body,
/// so the Product resolves them all here and types them in one cohort.
fn eager_body_scope(purpose: source_provenance::DependencyScope) -> resolution::DeferredBodyScope {
    use resolution::DeferredBodyScope;
    use source_provenance::DependencyScope;
    match purpose {
        DependencyScope::Product => DeferredBodyScope::All,
        DependencyScope::Build => DeferredBodyScope::BuildAndToolchain,
    }
}

fn initial_demand_roots<'request>(
    frontier: &resolution::DeferredResolvedFrontier,
    request: &'request BodyDemandRequest,
) -> (
    Vec<symbols::SymbolHandle>,
    &'request [(std::path::PathBuf, source_text::Span)],
    &'request [source_text::SourceId],
) {
    let trees = frontier.trees();
    let symbols = &trees.symbols;
    match request {
        BodyDemandRequest::Default => (Vec::new(), &[], &[]),
        BodyDemandRequest::DeclarationEntryFiles(files) => {
            let roots = frontier.pending_machines_in_sources(files);
            (roots, &[], files)
        }
        BodyDemandRequest::BuildDemand {
            entry_machine,
            subject_files,
            provider_conformances,
            ..
        } => {
            let mut roots = Vec::new();
            for symbol in frontier.pending_machines() {
                if symbols.symbol_source_span(symbol) == Some(*entry_machine) {
                    roots.push(symbol);
                }
            }
            let subject_roots = frontier.pending_machines_in_sources(subject_files);
            if roots.is_empty() {
                roots = subject_roots;
            } else {
                for symbol in subject_roots {
                    if !roots.contains(&symbol) {
                        roots.push(symbol);
                    }
                }
            }
            (roots, provider_conformances, subject_files)
        }
        BodyDemandRequest::ProductDemand {
            subject_files,
            extra_files,
            provider_conformances,
        } => {
            let mut roots = frontier.pending_machines_in_sources(subject_files);
            if !extra_files.is_empty() {
                let extra_roots = frontier.pending_machines_in_sources(extra_files);
                if roots.is_empty() {
                    roots = extra_roots;
                } else {
                    for symbol in extra_roots {
                        if !roots.contains(&symbol) {
                            roots.push(symbol);
                        }
                    }
                }
            }
            (roots, provider_conformances, subject_files)
        }
    }
}

/// The roots every completion round has demanded so far, in first-demand
/// order. Rounds repeat until nothing new is demanded, so membership is read
/// through a table indexed by symbol slot instead of rescanning every root an
/// earlier round completed.
#[derive(Default)]
struct CompletedRoots {
    order: Vec<symbols::SymbolHandle>,
    by_slot: Vec<symbols::SymbolHandle>,
}

impl CompletedRoots {
    fn insert(&mut self, symbol: symbols::SymbolHandle) -> bool {
        if symbol.is_valid() {
            let slot = symbol.arena_index() as usize;
            if self.by_slot.len() <= slot {
                self.by_slot
                    .resize(slot + 1, symbols::SymbolHandle::invalid());
            }
            let recorded = self.by_slot[slot];
            if recorded == symbol {
                return false;
            }
            if !recorded.is_valid() {
                self.by_slot[slot] = symbol;
                self.order.push(symbol);
                return true;
            }
        }
        // The invalid handle, or another generation of an occupied slot,
        // keeps the exact handle comparison of the ordered roster.
        if !self.order.contains(&symbol) {
            self.order.push(symbol);
            true
        } else {
            false
        }
    }
}

fn next_demand_batch_for_request(
    frontier: &resolution::DeferredResolvedFrontier,
    request: &BodyDemandRequest,
    completed_roots: &mut CompletedRoots,
    selections: Option<&source_declarations::source_selections::AuthoredDeclarationSelections>,
) -> Result<Vec<symbols::SymbolHandle>, Vec<Diagnostic>> {
    let (initial, provider_conformances, subject_sources) = initial_demand_roots(frontier, request);
    // Handoff rejoins Build selections to their typed occurrences and Product
    // declarations. Its inputs identify the authoring files. Executing the
    // selected Product later demands callee bodies in its own compilation.
    if matches!(request, BodyDemandRequest::DeclarationEntryFiles(_)) {
        return Ok(initial);
    }
    let require_imports = |batch: &[symbols::SymbolHandle]| {
        if let BodyDemandRequest::BuildDemand { pending, .. } = request {
            let symbols = &frontier.trees().symbols;
            pending.require(
                batch
                    .iter()
                    .filter_map(|&symbol| symbols.symbol_provenance_source_span(symbol)),
            )?;
        }
        Ok::<(), Vec<Diagnostic>>(())
    };
    if !initial.is_empty() {
        for symbol in &initial {
            completed_roots.insert(*symbol);
        }
        require_imports(&initial)?;
        return Ok(initial);
    }
    if completed_roots.order.is_empty() {
        // Seed from any already-completed machines in subject/entry sources
        // (and for ProductDemand, every already-completed machine so operator
        // selections inside previously materialized provider/sibling bodies
        // demand their deferred callees).
        if matches!(request, BodyDemandRequest::ProductDemand { .. }) {
            for symbol in frontier.completed_machines() {
                completed_roots.insert(symbol);
            }
        }
        let trees = frontier.trees();
        let symbols = &trees.symbols;
        for machine in trees.machines.iter() {
            let matches = match request {
                BodyDemandRequest::Default => false,
                BodyDemandRequest::DeclarationEntryFiles(files) => symbols
                    .symbol_provenance_source_span(machine.symbol)
                    .is_some_and(|span| files.contains(&span.source_id)),
                BodyDemandRequest::BuildDemand {
                    entry_machine,
                    subject_files,
                    ..
                } => {
                    symbols.symbol_source_span(machine.symbol) == Some(*entry_machine)
                        || symbols
                            .symbol_provenance_source_span(machine.symbol)
                            .is_some_and(|span| subject_files.contains(&span.source_id))
                }
                BodyDemandRequest::ProductDemand {
                    subject_files,
                    extra_files,
                    ..
                } => symbols
                    .symbol_provenance_source_span(machine.symbol)
                    .is_some_and(|span| {
                        subject_files.contains(&span.source_id)
                            || extra_files.contains(&span.source_id)
                    }),
            };
            if matches {
                completed_roots.insert(machine.symbol);
            }
        }
        require_imports(&completed_roots.order)?;
    }
    let mut batch = frontier.demand_closure_batch(
        &completed_roots.order,
        provider_conformances,
        subject_sources,
        selections,
    )?;
    if matches!(request, BodyDemandRequest::BuildDemand { .. }) {
        // One authored file may implement several stages, each with different imports.
        require_imports(&batch)?;
    } else if !batch.is_empty() {
        // Each batch pays for a demand-closure round, and the call graph only
        // reveals one layer per batch. Take the other pending bodies of each
        // demanded body's file with it: files are cohesive, so this turns tens
        // of one-body batches into a few file-sized ones while still leaving
        // the files nothing reaches unread.
        let symbols = &frontier.trees().symbols;
        let mut files = Vec::with_capacity(batch.len());
        for &symbol in &batch {
            if let Some(span) = symbols.symbol_provenance_source_span(symbol) {
                files.push(span.source_id);
            }
        }
        if !files.is_empty() {
            if files.len() > 1 {
                if !files.is_sorted_by_key(|id| id.0) {
                    files.sort_unstable_by_key(|id| id.0);
                }
                files.dedup();
            }
            let pending_in_files = frontier.pending_machines_in_sources(&files);
            if !pending_in_files.is_empty() {
                let mut in_batch = CompletedRoots::default();
                for &symbol in &batch {
                    in_batch.insert(symbol);
                }
                for symbol in pending_in_files {
                    if in_batch.insert(symbol) {
                        batch.push(symbol);
                    }
                }
            }
        }
    }
    for &symbol in &batch {
        completed_roots.insert(symbol);
    }
    Ok(batch)
}

fn complete_demanded_typed_bodies(
    mut typing: typing::SeededTypingBase,
    mut pending_bodies: resolution::DeferredResolvedFrontier,
    request: &BodyDemandRequest,
    request_frontier: &mut Option<DeferredRequestFrontier>,
    timings: &mut CompileTimings,
) -> Result<
    (
        typing::SeededTypingBase,
        resolution::DeferredResolvedFrontier,
        bool,
    ),
    Vec<Diagnostic>,
> {
    let mut completed_roots = CompletedRoots::default();
    let mut typed_cohort = false;
    loop {
        let selected = timings
            .record_result(stages::RESOLVE, || {
                next_demand_batch_for_request(
                    &pending_bodies,
                    request,
                    &mut completed_roots,
                    Some(typing.typed().authored_declaration_selections()),
                )
            })
            .map_err(|rows| DiagnosticStage::Resolution.attribute(rows))?;
        if selected.is_empty() {
            break;
        }
        pending_bodies = pending_bodies.with_prepared_allocations(typing.prepare_allocations()?)?;
        let resolved = timings
            .record_result(stages::RESOLVE, || {
                pending_bodies.complete_machine_bodies(&selected)
            })
            .map_err(|rows| DiagnosticStage::Resolution.attribute(rows))?;
        let nodes_before = timings
            .is_enabled()
            .then(|| typed_node_count(typing.typed()));
        (typing, pending_bodies) = timings
            .record_result_counted(
                stages::TYPE,
                || type_completed_bodies_with_frontier(typing, resolved, request_frontier),
                |result| match (nodes_before, result) {
                    (Some(before), Ok((typed, _))) => {
                        let delta = typed_node_count(typed.typed()).saturating_sub(before);
                        if delta > 0 {
                            BoundaryCounts::output(delta, "typed_nodes")
                        } else {
                            BoundaryCounts::none()
                        }
                    }
                    _ => BoundaryCounts::none(),
                },
            )
            .map_err(|rows| DiagnosticStage::Typing.attribute(rows))?;
        typed_cohort = true;
    }
    Ok((typing, pending_bodies, typed_cohort))
}

fn resolve_eager_bodies(
    request: resolution::ResolutionRequest,
    scope: resolution::DeferredBodyScope,
    body_demand: &BodyDemandRequest,
    timings: &mut CompileTimings,
) -> Result<resolution::DeferredResolvedFrontier, Vec<Diagnostic>> {
    let syntax_nodes = timings
        .is_enabled()
        .then(|| request.syntax.syntax_node_count() as u64);
    #[cfg(feature = "publication-profile")]
    let index_window = super::profile::start(timings.is_enabled(), "index_declarations");
    let mut frontier = timings
        .record_result_counted(
            stages::RESOLVE,
            || match body_demand {
                BodyDemandRequest::DeclarationEntryFiles(files) => {
                    resolution::resolve(resolution::EntryFileResolution {
                        request,
                        entry_files: files,
                    })
                }
                _ => resolution::resolve(request),
            },
            |result| {
                let input = syntax_nodes.unwrap_or(0);
                match result {
                    Ok(frontier) => BoundaryCounts::new(
                        input,
                        "syntax_nodes",
                        frontier.trees().symbols.symbols().nodes().len() as u64,
                        "symbols",
                    ),
                    Err(_) => BoundaryCounts::input(input, "syntax_nodes"),
                }
            },
        )
        .map_err(|rows| DiagnosticStage::Resolution.attribute(rows))?;
    #[cfg(feature = "publication-profile")]
    drop(index_window);
    if matches!(body_demand, BodyDemandRequest::Default) {
        loop {
            let selected = frontier.pending_machines_in(scope)?;
            if selected.is_empty() {
                return Ok(frontier);
            }
            let symbols_before = timings
                .is_enabled()
                .then(|| frontier.trees().symbols.symbols().nodes().len() as u64);
            frontier = timings
                .record_result_counted(
                    stages::RESOLVE,
                    || frontier.advance_machine_bodies(&selected),
                    |result| match (symbols_before, result) {
                        (Some(before), Ok(after)) => {
                            let delta = (after.trees().symbols.symbols().nodes().len() as u64)
                                .saturating_sub(before);
                            if delta > 0 {
                                BoundaryCounts::output(delta, "symbols")
                            } else {
                                BoundaryCounts::none()
                            }
                        }
                        _ => BoundaryCounts::none(),
                    },
                )
                .map_err(|rows| DiagnosticStage::Resolution.attribute(rows))?;
        }
    }
    let mut completed_roots = CompletedRoots::default();
    loop {
        let selected = timings
            .record_result(stages::RESOLVE, || {
                next_demand_batch_for_request(
                    &frontier,
                    body_demand,
                    &mut completed_roots,
                    matches!(
                        body_demand,
                        BodyDemandRequest::BuildDemand { .. }
                            | BodyDemandRequest::ProductDemand { .. }
                    )
                    .then_some(frontier.trees().authored_declaration_selections()),
                )
            })
            .map_err(|rows| DiagnosticStage::Resolution.attribute(rows))?;
        if selected.is_empty() {
            return Ok(frontier);
        }
        let symbols_before = timings
            .is_enabled()
            .then(|| frontier.trees().symbols.symbols().nodes().len() as u64);
        frontier = timings
            .record_result_counted(
                stages::RESOLVE,
                || frontier.advance_machine_bodies(&selected),
                |result| match (symbols_before, result) {
                    (Some(before), Ok(after)) => {
                        let delta = (after.trees().symbols.symbols().nodes().len() as u64)
                            .saturating_sub(before);
                        if delta > 0 {
                            BoundaryCounts::output(delta, "symbols")
                        } else {
                            BoundaryCounts::none()
                        }
                    }
                    _ => BoundaryCounts::none(),
                },
            )
            .map_err(|rows| DiagnosticStage::Resolution.attribute(rows))?;
    }
}

impl SourceTypingCheckpoint {
    fn complete_selected(
        input: Arc<SourceCompletionInput>,
        sources: Arc<crate::source_inputs::SourceMap>,
        bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
        timings: &mut CompileTimings,
    ) -> Result<typing::SeededTypingBase, Vec<Diagnostic>> {
        let mut typing = input.typing.clone();
        let pending_bodies = input
            .pending_bodies
            .clone()
            .with_prepared_allocations(typing.prepare_allocations()?)?;
        let (pending_bodies, activation) = pending_bodies.activate_sources(sources, bindings)?;
        typing = typing.activate_body_completion(activation)?;
        let mut request_frontier = Some(DeferredRequestFrontier::capture(typing.typed()));
        let (typing, _) = complete_pending_bodies(
            typing,
            pending_bodies,
            resolution::DeferredBodyScope::SelectedFiles,
            &mut request_frontier,
            timings,
        )?;
        Ok(typing)
    }

    pub(super) fn shared_typed(&self) -> Arc<typed_trees::TypedTrees> {
        match &self.state {
            CheckpointState::Seeded(input) => input.typing.shared_typed(),
            CheckpointState::Finalized(finalized) => Arc::clone(&finalized.typed),
        }
    }

    #[cfg(test)]
    pub(crate) fn typed(&self) -> &crate::source_state::TypedTrees {
        match &self.state {
            CheckpointState::Seeded(input) => input.typing.typed(),
            CheckpointState::Finalized(finalized) => &finalized.typed,
        }
    }

    #[cfg(test)]
    pub(super) fn pending_machine_count(&self) -> usize {
        match &self.state {
            CheckpointState::Seeded(input) => input.pending_bodies.pending_machines().count(),
            CheckpointState::Finalized(_) => 0,
        }
    }

    #[cfg(test)]
    pub(super) fn is_finalized(&self) -> bool {
        matches!(self.state, CheckpointState::Finalized(_))
    }

    pub(crate) fn into_typed(self) -> crate::source_state::TypedTrees {
        match self.state {
            CheckpointState::Seeded(input) => Arc::unwrap_or_clone(input).typing.into_typed(),
            CheckpointState::Finalized(finalized) => {
                Arc::unwrap_or_clone(Arc::unwrap_or_clone(finalized).typed)
            }
        }
    }

    pub(crate) fn complete(
        self,
        timings: &mut CompileTimings,
    ) -> Result<CompletedSource, Vec<Diagnostic>> {
        let Self { state, completions } = self;
        let input = match state {
            CheckpointState::Finalized(finalized) => {
                let FinalizedSource {
                    typed,
                    pending_pre_checks,
                } = Arc::unwrap_or_clone(finalized);
                PreCheckEvaluation::require_rejoined_authorities(&pending_pre_checks)?;
                return Ok(CompletedSource {
                    typed: Arc::unwrap_or_clone(typed),
                    accounting: Default::default(),
                });
            }
            CheckpointState::Seeded(input) => input,
        };
        if let Some(source) = completions.find(&input)? {
            return Ok(source);
        }
        // Only another clone of this checkpoint can ask for this completion
        // again, as registered tests do. Keep the input for that lookup only
        // then: a second owner of it makes the typing below a copy.
        let retained_input = completions.is_shared().then(|| Arc::clone(&input));
        let SourceCompletionInput {
            mut typing,
            mut pending_bodies,
            pending_pre_checks,
            demand_completed,
            ..
        } = Arc::unwrap_or_clone(input);
        if !demand_completed {
            let mut request_frontier = Some(DeferredRequestFrontier::capture(typing.typed()));
            (typing, pending_bodies) = complete_pending_bodies(
                typing,
                pending_bodies,
                resolution::DeferredBodyScope::All,
                &mut request_frontier,
                timings,
            )?;
        }
        drop(pending_bodies);
        // Preparation and every typed cohort since have recorded the
        // program's requests; only the continuations' authority remains.
        PreCheckEvaluation::require_rejoined_authorities(&pending_pre_checks)?;
        let source = CompletedSource {
            typed: typing.into_typed(),
            accounting: Default::default(),
        };
        if let Some(input) = retained_input {
            completions.retain(input, &source)?;
        }
        Ok(source)
    }

    /// Admit product policy while deferred machine bodies are still available,
    /// then complete any realization bodies demanded by selected or exported
    /// providers before finalizing `TypedTrees`.
    pub(crate) fn admit_and_complete<T>(
        self,
        timings: &mut CompileTimings,
        admit: impl FnOnce(
            &mut typed_trees::TypedTrees,
            &mut CompileTimings,
        ) -> Result<(T, Vec<symbols::SymbolHandle>), Vec<Diagnostic>>,
    ) -> Result<(CompletedSource, T), Vec<Diagnostic>> {
        let input = match self.state {
            CheckpointState::Finalized(finalized) => {
                let FinalizedSource {
                    typed,
                    pending_pre_checks,
                } = Arc::unwrap_or_clone(finalized);
                let mut typed = Arc::unwrap_or_clone(typed);
                let (admitted, _) = admit(&mut typed, timings)?;
                PreCheckEvaluation::require_rejoined_authorities(&pending_pre_checks)?;
                return Ok((
                    CompletedSource {
                        typed,
                        accounting: Default::default(),
                    },
                    admitted,
                ));
            }
            CheckpointState::Seeded(input) => {
                if !input.demand_completed {
                    let checkpoint = Self {
                        state: CheckpointState::Seeded(input),
                        completions: self.completions,
                    };
                    let mut completed = timings
                        .record_scope(stages::COMPLETE_SOURCE, |timings| {
                            checkpoint.complete(timings)
                        })?;
                    let (admitted, _) = admit(&mut completed.typed, timings)?;
                    return Ok((completed, admitted));
                }
                input
            }
        };
        let SourceCompletionInput {
            mut typing,
            mut pending_bodies,
            pending_pre_checks,
            ..
        } = Arc::unwrap_or_clone(input);
        let (admitted, selected_providers) = admit(typing.typed_mut(), timings)?;
        if !selected_providers.is_empty() && pending_bodies.pending_machines().next().is_some() {
            let mut provider_conformances: Vec<(std::path::PathBuf, source_text::Span)> =
                Vec::new();
            let mut extra_files = Vec::new();
            {
                let symbols = &pending_bodies.trees().symbols;
                for symbol in selected_providers {
                    if symbols.get(symbol).kind == symbols::SymbolKind::Conformance {
                        if let Some(span) = symbols.symbol_source_span(symbol)
                            && let Some(file) = symbols.source_file(span)
                            && !provider_conformances.iter().any(|(path, existing_span)| {
                                path.as_path() == file.path.as_path() && *existing_span == span.span
                            })
                        {
                            provider_conformances.push((file.path.clone(), span.span));
                        }
                    } else if let Some(span) = symbols
                        .symbol_provenance_source_span(symbol)
                        .or_else(|| symbols.symbol_source_span(symbol))
                        && !extra_files.contains(&span.source_id)
                    {
                        extra_files.push(span.source_id);
                    }
                }
            }
            if !provider_conformances.is_empty() || !extra_files.is_empty() {
                pending_bodies =
                    pending_bodies.with_prepared_allocations(typing.prepare_allocations()?)?;
                let request = BodyDemandRequest::ProductDemand {
                    subject_files: Vec::new(),
                    extra_files,
                    provider_conformances,
                };
                let mut request_frontier = None;
                (typing, pending_bodies, _) =
                    timings.record_scope(stages::COMPLETE_SOURCE, |timings| {
                        complete_demanded_typed_bodies(
                            typing,
                            pending_bodies,
                            &request,
                            &mut request_frontier,
                            timings,
                        )
                    })?;
            }
        }
        drop(pending_bodies);
        PreCheckEvaluation::require_rejoined_authorities(&pending_pre_checks)?;
        Ok((
            CompletedSource {
                typed: typing.into_typed(),
                accounting: Default::default(),
            },
            admitted,
        ))
    }
}

// Resolution retains pending syntax; typing receives only the completed trees.
// The driver joins their exact checkpoints before either stage resumes.
#[cfg(test)]
fn type_completed_bodies(
    typing: typing::SeededTypingBase,
    completed: resolution::ResolvedBodyCompletion,
) -> Result<
    (
        typing::SeededTypingBase,
        resolution::DeferredResolvedFrontier,
    ),
    Vec<Diagnostic>,
> {
    let mut request_frontier = None;
    type_completed_bodies_with_frontier(typing, completed, &mut request_frontier)
}

fn type_completed_bodies_with_frontier(
    typing: typing::SeededTypingBase,
    completed: resolution::ResolvedBodyCompletion,
    request_frontier: &mut Option<DeferredRequestFrontier>,
) -> Result<
    (
        typing::SeededTypingBase,
        resolution::DeferredResolvedFrontier,
    ),
    Vec<Diagnostic>,
> {
    let (source, frontier) = completed
        .rebase_authored_selections_for_typed_completion(
            typing.typed().authored_declaration_selections(),
        )
        .map_err(|(_, error)| {
            vec![
                Diagnostic::error(format!(
                    "authored-body completion could not join its retained typed selection ledger: {error:?}"
                ))
                .with_refusal_kind(DriverRefusalKind::RetainedSourceStateInvalid),
            ]
        })?;
    let completed_machines = source.selected.clone();
    let mut typing = typing.complete_bodies(source)?;
    // Completing a body can introduce evaluation work. Record it on the
    // declaration before retained source is narrowed or activated, so unused
    // helpers stay deferred and demanding one still raises its refusal.
    match *request_frontier {
        Some(prior) => PreCheckEvaluation::defer_declared_requests_since(
            typing.typed_mut(),
            prior,
            &completed_machines,
        )?,
        None => PreCheckEvaluation::defer_declared_requests(typing.typed_mut())?,
    }
    *request_frontier = Some(DeferredRequestFrontier::capture(typing.typed()));
    Ok((typing, frontier))
}

type PreparedPrecheckedBase = (
    typing::SeededTypingBase,
    Vec<PreCheckEvaluation>,
    syntax_trees::SyntaxTrees,
    Result<(), Vec<Diagnostic>>,
);

#[allow(clippy::too_many_arguments)]
fn try_prepare_via_prechecked_base(
    syntax: &mut crate::SourceSyntax,
    source_items: &mut [(source_text::SourceId, crate::SourceItems)],
    root_sources: &[source_text::SourceId],
    sources: &Arc<crate::source_inputs::SourceMap>,
    core_scope: &PrecheckedCoreScope,
    context: &SourceContext,
    (can_use_core_store, will_retain): (bool, bool),
    body_demand: &BodyDemandRequest,
    used_base: &mut bool,
    timings: &mut CompileTimings,
) -> Result<Option<PreparedPrecheckedBase>, Vec<Diagnostic>> {
    if !can_use_core_store {
        return Ok(None);
    }
    // A declaration handoff completes precisely the authoring files. Its
    // reusable toolchain prefix may contain no such file. Keep those bodies
    // deferred, just as EntryFileResolution does for a fresh forest.
    let declarations_only = match body_demand {
        BodyDemandRequest::DeclarationEntryFiles(entries) => {
            if entries.iter().any(|id| {
                sources
                    .get(*id)
                    .is_none_or(|file| file.origin.is_toolchain())
            }) {
                return Ok(None);
            }
            true
        }
        _ => false,
    };
    let mut root_packages = Vec::new();
    for &root_id in root_sources {
        if let Some(pkg) = sources.get(root_id).and_then(|file| file.package_identity)
            && !root_packages.contains(&pkg)
        {
            root_packages.push(pkg);
        }
    }
    let is_base_file = |file: &source_admission::SourceFile| -> bool {
        file.origin.is_toolchain()
            || (!declarations_only
                && file
                    .package_identity
                    .is_some_and(|pkg| !root_packages.contains(&pkg)))
    };
    let mut has_base = false;
    let mut has_user = false;
    for file in sources.selected_files() {
        if is_base_file(file) {
            has_base = true;
        } else {
            has_user = true;
        }
        if has_base && has_user {
            break;
        }
    }
    if !has_base || !has_user {
        return Ok(None);
    }
    let started = timings.is_enabled().then(std::time::Instant::now);
    let mut activation_sources = sources.as_ref().clone();
    activation_sources.retain_selected_sources(is_base_file);
    let activation_sources = Arc::new(activation_sources);
    let base_sources = sources.masked_for_base(is_base_file);
    let base_root_sources: Vec<_> = root_sources
        .iter()
        .copied()
        .filter(|id| activation_sources.source_is_selected(*id))
        .collect();
    let base_source_items: Vec<_> = source_items
        .iter()
        .filter(|(id, _)| activation_sources.source_is_selected(*id))
        .cloned()
        .collect();
    let Some(base_selection_digest) =
        core_store::source_selection_digest(&base_root_sources, &base_source_items, syntax)
    else {
        return Ok(None);
    };
    let base_selection_digest = if declarations_only {
        super::core_store::hash_domain(
            b"omega-handoff-toolchain-declarations-v1",
            &[&base_selection_digest],
        )
    } else {
        base_selection_digest
    };
    let base_bindings: Vec<_> = context
        .bindings
        .iter()
        .filter(|binding| activation_sources.source_is_selected(binding.reference_source()))
        .cloned()
        .collect();
    let Some(base_key) = core_store::prechecked_base_key(
        &base_sources,
        &base_selection_digest,
        &base_bindings,
        context.declaration_scope.as_deref(),
        context.build_helper_identity.as_ref(),
        context.purpose,
        core_scope,
    ) else {
        return Ok(None);
    };

    if let Some(started) = started {
        timings.add_completed(
            artifacts::compile_timings::StageMeta::new(
                "prechecked base / key",
                "SourceMap",
                "BaseKey",
            ),
            started.elapsed().as_micros(),
        );
    }
    // Compare the exact base projection on both paths. The active catalogue can
    // have a longer unselected tail. Rebind to it before extending the base.
    let started = timings.is_enabled().then(std::time::Instant::now);
    let base_sources_arc = Arc::new(base_sources);
    if let Some(loaded) = core_store::load_prechecked_base_by_key(
        base_key,
        &base_sources_arc,
        will_retain,
        declarations_only,
    ) {
        let mut pre_checks = loaded.pending_pre_checks;
        let rejoined = pre_checks.iter_mut().all(|pending| {
            pending
                .rejoin_source_authority(&activation_sources, context.declaration_scope.clone())
                .is_ok()
        });
        if rejoined {
            syntax.drop_deferred_matching(|id| activation_sources.source_is_selected(id));
            syntax.materialize_deferred(sources, source_items, timings)?;
            let typing = loaded.typing.activate(
                Arc::clone(&activation_sources),
                Arc::clone(sources),
                context.bindings.clone(),
            )?;
            let empty_syntax = Arc::new(syntax_trees::SyntaxTrees::new(syntax.trees.source_id));
            let mut remaining_syntax =
                Arc::unwrap_or_clone(std::mem::replace(&mut syntax.trees, empty_syntax));
            activation::remove_syntax_for_sources(
                &mut remaining_syntax,
                source_items,
                &activation_sources,
            );
            if let Some(started) = started {
                timings.add_completed(
                    artifacts::compile_timings::StageMeta::new(
                        "prechecked base / restore",
                        "BaseKey",
                        "SeededTypingBase",
                    ),
                    started.elapsed().as_micros(),
                );
            }
            *used_base = true;
            return Ok(Some((
                typing,
                pre_checks,
                remaining_syntax,
                loaded.recorded_requests,
            )));
        }
    }

    syntax.materialize_deferred(sources, source_items, timings)?;
    let mut remaining_sources = sources.as_ref().clone();
    remaining_sources.retain_selected_sources(|file| !is_base_file(file));
    let mut base_syntax = syntax.trees.as_ref().clone();
    activation::remove_syntax_for_sources(&mut base_syntax, source_items, &remaining_sources);

    let base_pre_check = PreCheckEvaluation::new(context.declaration_scope.clone());
    let base_demand = if declarations_only {
        BodyDemandRequest::DeclarationEntryFiles(Vec::new())
    } else {
        BodyDemandRequest::Default
    };
    let Ok(base_frontier) = resolve_eager_bodies(
        resolution::ResolutionRequest {
            syntax: base_syntax,
            sources: Some(Arc::clone(&base_sources_arc)),
            top_level_bindings: base_bindings.clone(),
            retained_base: None,
        },
        resolution::DeferredBodyScope::All,
        &base_demand,
        timings,
    ) else {
        return Ok(None);
    };
    let Ok(base_typing) =
        typing::lower_symbol_resolved_trees_to_seeded_base(base_frontier.shared_trees())
    else {
        return Ok(None);
    };
    let mut base_request_frontier = None;
    let mut base_typing = if declarations_only {
        base_typing
    } else {
        let Ok((completed, _)) = complete_pending_bodies(
            base_typing,
            base_frontier,
            resolution::DeferredBodyScope::All,
            &mut base_request_frontier,
            timings,
        ) else {
            return Ok(None);
        };
        completed
    };
    if base_request_frontier.is_none()
        && PreCheckEvaluation::defer_declared_requests(base_typing.typed_mut()).is_err()
    {
        return Ok(None);
    }
    let mut pre_checks = vec![base_pre_check];
    core_store::store_prechecked_base_with_key(
        base_key,
        &base_sources_arc,
        &base_typing,
        &pre_checks,
    );

    let original_checks = pre_checks.clone();
    if pre_checks.iter_mut().any(|pending| {
        pending
            .rejoin_source_authority(&activation_sources, context.declaration_scope.clone())
            .is_err()
    }) {
        return Ok(None);
    }
    let projected = base_typing.into_prechecked_projection()?;
    let recorded_requests = PreCheckEvaluation::require_recorded_requests(projected.typed());
    core_store::retain_prechecked_projection(
        base_key,
        &projected,
        &original_checks,
        &recorded_requests,
        will_retain,
        declarations_only,
    );
    let typing = projected.activate(
        Arc::clone(&activation_sources),
        Arc::clone(sources),
        context.bindings.clone(),
    )?;
    let empty_syntax = Arc::new(syntax_trees::SyntaxTrees::new(syntax.trees.source_id));
    let mut remaining_syntax =
        Arc::unwrap_or_clone(std::mem::replace(&mut syntax.trees, empty_syntax));
    activation::remove_syntax_for_sources(&mut remaining_syntax, source_items, &activation_sources);
    Ok(Some((
        typing,
        pre_checks,
        remaining_syntax,
        recorded_requests,
    )))
}

/// Resolve and type an appended source forest against its exact predecessor.
fn extend_declarations(
    typing: typing::SeededTypingBase,
    request: resolution::ExtensionRequest,
    timings: &mut CompileTimings,
) -> Result<
    (
        typing::SeededTypingBase,
        resolution::DeferredResolvedFrontier,
    ),
    Vec<Diagnostic>,
> {
    let syntax_nodes = timings
        .is_enabled()
        .then(|| request.syntax.syntax_node_count() as u64);
    let symbols_before = timings
        .is_enabled()
        .then(|| typing.typed().symbols.symbols().nodes().len() as u64);
    let nodes_before = timings
        .is_enabled()
        .then(|| typed_node_count(typing.typed()));
    #[cfg(feature = "publication-profile")]
    let index_window = super::profile::start(timings.is_enabled(), "index_extension");
    let extension = timings
        .record_result_counted(
            stages::RESOLVE,
            || resolution::resolve(request),
            |_| {
                syntax_nodes
                    .map(|count| BoundaryCounts::input(count, "syntax_nodes"))
                    .unwrap_or_default()
            },
        )
        .map_err(|rows| DiagnosticStage::Resolution.attribute(rows))?;
    #[cfg(feature = "publication-profile")]
    drop(index_window);
    timings
        .record_result_counted(
            stages::TYPE,
            || {
                let (source, frontier) = extension.rebase_for_typed_continuation(
                    typing.typed().authored_declaration_selections(),
                )?;
                Ok((typing.append_resolved(source)?, frontier))
            },
            |result| match (symbols_before, nodes_before, result) {
                (Some(prev_symbols), Some(prev_nodes), Ok((typed, frontier))) => {
                    let delta_symbols = (frontier.trees().symbols.symbols().nodes().len() as u64)
                        .saturating_sub(prev_symbols);
                    let delta_nodes = typed_node_count(typed.typed()).saturating_sub(prev_nodes);
                    let mut counts = BoundaryCounts::none();
                    if delta_symbols > 0 {
                        counts = counts.with_input(delta_symbols, "symbols");
                    }
                    if delta_nodes > 0 {
                        counts = counts.with_output(delta_nodes, "typed_nodes");
                    }
                    counts
                }
                _ => BoundaryCounts::none(),
            },
        )
        .map_err(|rows| DiagnosticStage::Typing.attribute(rows))
}

fn complete_pending_bodies(
    mut typing: typing::SeededTypingBase,
    mut pending_bodies: resolution::DeferredResolvedFrontier,
    scope: resolution::DeferredBodyScope,
    request_frontier: &mut Option<DeferredRequestFrontier>,
    timings: &mut CompileTimings,
) -> Result<
    (
        typing::SeededTypingBase,
        resolution::DeferredResolvedFrontier,
    ),
    Vec<Diagnostic>,
> {
    loop {
        let selected = pending_bodies.pending_machines_in(scope)?;
        if selected.is_empty() {
            break;
        }
        pending_bodies = pending_bodies.with_prepared_allocations(typing.prepare_allocations()?)?;
        let resolved = {
            timings
                .record_result(stages::RESOLVE, || {
                    pending_bodies.complete_machine_bodies(&selected)
                })
                .map_err(|rows| DiagnosticStage::Resolution.attribute(rows))?
        };
        let nodes_before = timings
            .is_enabled()
            .then(|| typed_node_count(typing.typed()));
        (typing, pending_bodies) = {
            timings
                .record_result_counted(
                    stages::TYPE,
                    || type_completed_bodies_with_frontier(typing, resolved, request_frontier),
                    |result| match (nodes_before, result) {
                        (Some(before), Ok((typed, _))) => {
                            let delta = typed_node_count(typed.typed()).saturating_sub(before);
                            if delta > 0 {
                                BoundaryCounts::output(delta, "typed_nodes")
                            } else {
                                BoundaryCounts::none()
                            }
                        }
                        _ => BoundaryCounts::none(),
                    },
                )
                .map_err(|rows| DiagnosticStage::Typing.attribute(rows))?
        };
    }
    Ok((typing, pending_bodies))
}

impl SourceCompletionInput {
    fn same_completion_input(&self, other: &Self) -> bool {
        self.typing == other.typing
            && self.context.same_input(&other.context)
            && self.pending_bodies == other.pending_bodies
            && self.pending_pre_checks.len() == other.pending_pre_checks.len()
            && self
                .pending_pre_checks
                .iter()
                .zip(&other.pending_pre_checks)
                .all(|(left, right)| left.same_pending_work(right))
    }
}

/// The admitted files and reusable frontend results for one invocation.
#[derive(Clone, Default)]
pub struct SourcePreparation {
    catalogue: Arc<std::sync::Mutex<crate::CompilationSources>>,
    pub frontends: SourceFrontends,
}

impl SourcePreparation {
    /// Release the invocation's retained parsed-unit table and source catalogue
    /// once project opening has finished assembling syntax for every target.
    pub fn release_catalogue(&self) {
        if let Ok(mut catalogue) = self.catalogue.lock() {
            catalogue.clear();
        }
    }

    /// Drop Build-stage typing snapshots while keeping reusable parses and the
    /// admitted source catalogue for packages and targets that the invocation
    /// still has to prepare.
    pub fn release_retained_frontends(&self) {
        self.frontends.clear();
    }

    pub fn catalogue(
        &self,
    ) -> Result<std::sync::MutexGuard<'_, crate::CompilationSources>, Vec<Diagnostic>> {
        self.catalogue.lock().map_err(|_| {
            vec![
                Diagnostic::error("source catalogue owner is poisoned")
                    .with_refusal_kind(DriverRefusalKind::RetainedSourceStateInvalid),
            ]
        })
    }

    /// Fork the admitted source coordinate prefix while keeping the shared
    /// parsed-unit table and retained frontend pool.
    pub fn fork_catalogue(&self) -> Result<Self, Vec<Diagnostic>> {
        let forked = self.catalogue()?.fork();
        Ok(Self {
            catalogue: Arc::new(std::sync::Mutex::new(forked)),
            frontends: self.frontends.clone(),
        })
    }
}

#[derive(Clone, Default)]
pub struct SourceFrontends {
    entries: Arc<std::sync::Mutex<Vec<Arc<SourceCompletionInput>>>>,
}
impl SourceFrontends {
    pub fn clear(&self) {
        if let Ok(mut entries) = self.entries.lock() {
            entries.clear();
            entries.shrink_to_fit();
        }
    }

    /// Whether another holder shares this frontend pool and could later resume
    /// a retained typing from it.
    fn is_shared(&self) -> bool {
        Arc::strong_count(&self.entries) > 1
    }

    fn snapshots(&self) -> Result<Vec<Arc<SourceCompletionInput>>, Vec<Diagnostic>> {
        self.entries
            .lock()
            .map(|entries| entries.clone())
            .map_err(|_| {
                vec![
                    Diagnostic::error("source frontend retention owner is poisoned")
                        .with_refusal_kind(DriverRefusalKind::RetainedSourceStateInvalid),
                ]
            })
    }
    pub(crate) fn retain(&self, source: &SourceTypingCheckpoint) -> Result<(), Vec<Diagnostic>> {
        let CheckpointState::Seeded(input) = &source.state else {
            return Ok(());
        };
        self.entries
            .lock()
            .map_err(|_| {
                vec![
                    Diagnostic::error("source frontend retention owner is poisoned")
                        .with_refusal_kind(DriverRefusalKind::RetainedSourceStateInvalid),
                ]
            })?
            .push(Arc::clone(input));
        Ok(())
    }
}

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod tests;
