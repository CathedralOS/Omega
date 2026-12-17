//! Checked semantic analysis for `omega source rewrite`.
//!
//! Reads the checked `Elaboration` tables of the primary closure and every
//! accepted generic check form (`AcceptedTerminalSource`), computing exact
//! least fixed points for termination, operational effects, crash causes, and
//! synchronous invocations across private checked bodies, plus exact checked
//! call-site operational envelopes for `redundant-call-markers`.
//!
//! Only authored `SourceOrigin::User` files in `SourceResolutionStratum::Base`
//! within the requested writable root package are eligible for edits. Every
//! public, boundary, conformance, assembly, or bodyless declaration stays
//! untouched, and any unresolved/unknown contract fails closed (never strips).

use crate::compile_product::{CompletedProductSource, ProductEntry, ProductPolicyInputs};
use crate::{CompileTimings, StageSource};
use diagnostics::Diagnostic;
use language_core::OperationalModality;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, CrashCause, InvocationSite, MachineId, TargetMachineCallable,
    Termination,
};
use source_admission::{RetainedDeclaration, SourceFile, SourceOrigin, SourceResolutionStratum};
use source_declarations::declaration_selection::{
    ExecutedEnumExclusion, ExecutedNativeBinding, ExecutedNativeExport, ExecutedProductSelection,
    ProductDeclarationRequest, ProductEntryBinding, RootBindingSelection,
};
use source_declarations::{MachineSupplyMode, TerminationGuarantee, TerminationInterface};
use source_text::{SourceId, SourceSpan, Span};
use std::borrow::Cow;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use symbols::SymbolHandle;
use terminal_check_tables::edges::Callee;
use terminal_check_tables::obligations::{CrashSite, ObligationKind};
use terminal_check_tables::program::Elaboration;
use terminal_psi::{
    CallOrigin, CallSite, OperationKind, TerminalCallableInvocation, TerminalCallableTermination,
    TerminalMachine, TerminalModule, Terminator,
};
use terminal_semantics::callable_values::{
    CallableValueQuery, resolve_callable_value, terminal_callable_values,
};
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::source_state::FrozenTypedTrees;
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::source_state::signature::{AuthoredInvocationTarget, SignatureContractKind};

pub use source_text::{SourceId as RewriteSourceId, Span as RewriteSpan};

/// Which exact rewrite rules to analyze in this compilation.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SourceRewriteQuery {
    pub redundant_call_markers: bool,
    pub redundant_terminates: bool,
    pub redundant_effect_clauses: bool,
    pub redundant_invokes: bool,
}

/// Exact authored construct reported as redundant by checked analysis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SourceRewriteFindingKind {
    CallMarker {
        call_span: Span,
        strip_suspend: bool,
        strip_block: bool,
    },
    MachineTerminatesOptOut {
        machine_span: Span,
    },
    MachineSuspendsOptOut {
        keyword_span: Span,
    },
    MachineBlocksOptOut {
        keyword_span: Span,
    },
    MachineCrashesOptOut {
        keyword_span: Span,
    },
    MachineInvokesClause {
        clause_span: Span,
    },
}

/// One checked rewrite finding anchored to an exact writable source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceRewriteFinding {
    pub source_id: SourceId,
    pub path: PathBuf,
    pub kind: SourceRewriteFindingKind,
    pub description: String,
}

/// Captured original text for a writable source file observed during analysis.
#[derive(Debug, Clone)]
pub struct SourceRewriteSnapshot {
    pub source_id: SourceId,
    pub path: PathBuf,
    pub source: Arc<str>,
}

/// Checked rewrite findings and exact source snapshots for one Product stage.
#[derive(Debug, Clone)]
pub struct SourceRewriteAnalysis {
    pub findings: Vec<SourceRewriteFinding>,
    pub snapshots: Vec<SourceRewriteSnapshot>,
}

/// Check the Product under its exact declared context and collect every
/// provably redundant construct matching `query` inside `writable_root`.
pub fn analyze_source_rewrites(
    source: StageSource<'_>,
    query: SourceRewriteQuery,
    writable_root: &Path,
    timings: &mut CompileTimings,
) -> Result<SourceRewriteAnalysis, Vec<Diagnostic>> {
    if (query.redundant_effect_clauses || query.redundant_terminates)
        && !query.redundant_call_markers
        && !query.redundant_invokes
        && crate::driver::side_table_pipeline::is_standalone_side_table_eligible(&source.product)
        && let Ok(analysis) =
            analyze_source_rewrites_from_side_tables(&source.parsed, query, writable_root, timings)
    {
        return Ok(analysis);
    }
    #[cfg(feature = "legacy-typed-trees")]
    {
        let subject = source.product.subject;
        let files = Arc::clone(&source.parsed.files);
        let (product, resolved) = source.resolve(timings)?;
        let mut accounting = Default::default();
        let checked = product.judge(
            resolved,
            ProductEntry::BuildBindings,
            &mut accounting,
            timings,
        )?;
        checked.admit_dependency_uses()?;
        analyze_checked_product(&checked, &files, query, writable_root, subject)
    }
    #[cfg(not(feature = "legacy-typed-trees"))]
    {
        analyze_source_rewrites_from_side_tables(&source.parsed, query, writable_root, timings)
    }
}

/// Staged edited source bytes plus sorted non-overlapping byte-range edits
/// `(old_start, old_end, replacement_len)` used to remap retained declaration
/// anchors during in-memory staged recheck.
#[derive(Debug, Clone)]
pub struct StagedSourceOverride {
    pub source_id: SourceId,
    pub updated_source: Arc<str>,
    pub edit_deltas: Vec<(usize, usize, usize)>,
}

/// Re-parse and re-check the full Product with staged edited source bytes
/// substituted in memory, before modifying any original file on disk.
pub fn recheck_staged_source_rewrites(
    source: StageSource<'_>,
    overrides: &[StagedSourceOverride],
    timings: &mut CompileTimings,
) -> Result<(), Vec<Diagnostic>> {
    let make_err = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]
    };

    let text_overrides: Vec<(SourceId, Arc<str>)> = overrides
        .iter()
        .map(|o| (o.source_id, Arc::clone(&o.updated_source)))
        .collect();
    let updated_files = source
        .parsed
        .files
        .with_replaced_sources(&text_overrides)
        .map_err(make_err)?;

    let mut deltas_by_source: Vec<(usize, &[(usize, usize, usize)])> = overrides
        .iter()
        .map(|o| (o.source_id.0, o.edit_deltas.as_slice()))
        .collect();
    if deltas_by_source.len() > 1 {
        if !deltas_by_source.is_sorted_by_key(|&(id, _)| id) {
            deltas_by_source.sort_by_key(|&(id, _)| id);
        }
        if deltas_by_source.windows(2).any(|w| w[0].0 == w[1].0) {
            let mut write = 0;
            for read in 1..deltas_by_source.len() {
                if deltas_by_source[write].0 == deltas_by_source[read].0 {
                    deltas_by_source[write] = deltas_by_source[read];
                } else {
                    write += 1;
                    deltas_by_source[write] = deltas_by_source[read];
                }
            }
            deltas_by_source.truncate(write + 1);
        }
    }
    let updated_by_identity: Vec<(&SourceFile, &[(usize, usize, usize)])> = overrides
        .iter()
        .filter_map(|o| {
            updated_files
                .selected_files()
                .find(|f| f.source_id == o.source_id)
                .map(|f| (f, o.edit_deltas.as_slice()))
        })
        .collect();

    let remap_span = |span: Span, edits: &[(usize, usize, usize)]| -> Result<Span, String> {
        remap_span_with_edits(span, edits)
    };

    let remap_source_span = |ss: SourceSpan| -> Result<SourceSpan, String> {
        let Ok(pos) = deltas_by_source.binary_search_by_key(&ss.source_id.0, |&(id, _)| id) else {
            return Ok(ss);
        };
        Ok(SourceSpan::new(
            ss.source_id,
            remap_span(ss.span, deltas_by_source[pos].1)?,
        ))
    };

    let remap_retained = |decl: &RetainedDeclaration| -> Result<RetainedDeclaration, String> {
        let orig = decl.source();
        for &(updated_file, edits) in &updated_by_identity {
            if updated_file.path == orig.path
                && updated_file.package_root == orig.package_root
                && updated_file.origin == orig.origin
                && updated_file.resolution_stratum == orig.resolution_stratum
                && updated_file.dependency_scope == orig.dependency_scope
            {
                let new_span = remap_span(decl.span(), edits)?;
                let mut new_file = orig.clone();
                new_file.source = Arc::clone(&updated_file.source);
                return RetainedDeclaration::from_retained_parts(new_file, new_span, decl.kind())
                    .map_err(|reason| reason.to_owned());
            }
        }
        Ok(decl.clone())
    };

    let remap_request =
        |req: &Arc<ProductDeclarationRequest>| -> Result<Arc<ProductDeclarationRequest>, String> {
            let mut cloned = (**req).clone();
            let mut err: Option<String> = None;
            cloned.remap_source_spans(|ss| match remap_source_span(ss) {
                Ok(mapped) => mapped,
                Err(e) => {
                    if err.is_none() {
                        err = Some(e);
                    }
                    ss
                }
            });
            if let Some(e) = err {
                return Err(e);
            }
            Ok(Arc::new(cloned))
        };

    let mut remapped_entries: Vec<ProductEntryBinding> =
        Vec::with_capacity(source.product.root_binding_requests.len());
    for entry in source.product.root_binding_requests {
        let mut cloned = entry.clone();
        cloned.source_span = remap_source_span(cloned.source_span).map_err(make_err)?;
        if let RootBindingSelection::Described(ref mut described) = cloned.implementation {
            described.declaration = remap_retained(&described.declaration).map_err(make_err)?;
        }
        remapped_entries.push(cloned);
    }

    let remapped_activation: Option<RetainedDeclaration> = source
        .product
        .policy
        .activation
        .map(remap_retained)
        .transpose()
        .map_err(make_err)?;

    let mut remapped_declared: Vec<Arc<ProductDeclarationRequest>> =
        Vec::with_capacity(source.product.policy.declared.len());
    for req in source.product.policy.declared {
        remapped_declared.push(remap_request(req).map_err(make_err)?);
    }

    let mut remapped_executed: Vec<ExecutedProductSelection> =
        Vec::with_capacity(source.product.policy.executed.len());
    for sel in source.product.policy.executed {
        let mut cloned = sel.clone();
        cloned.request = remap_request(&cloned.request).map_err(make_err)?;
        if let Some(ss) = cloned.selecting_machine {
            cloned.selecting_machine = Some(remap_source_span(ss).map_err(make_err)?);
        }
        if let Some(ref mut group) = cloned.test_group {
            for provider in &mut group.providers {
                provider.request = remap_request(&provider.request).map_err(make_err)?;
                if let Some(ss) = provider.selecting_machine {
                    provider.selecting_machine = Some(remap_source_span(ss).map_err(make_err)?);
                }
            }
        }
        remapped_executed.push(cloned);
    }

    let mut remapped_native_bindings: Vec<ExecutedNativeBinding> =
        Vec::with_capacity(source.product.policy.native_bindings.len());
    for nb in source.product.policy.native_bindings {
        let mut cloned = nb.clone();
        cloned.request = remap_request(&cloned.request).map_err(make_err)?;
        cloned.selecting_machine = remap_source_span(cloned.selecting_machine).map_err(make_err)?;
        remapped_native_bindings.push(cloned);
    }

    let mut remapped_native_exports: Vec<ExecutedNativeExport> =
        Vec::with_capacity(source.product.policy.native_exports.len());
    for ne in source.product.policy.native_exports {
        let mut cloned = ne.clone();
        cloned.request = remap_request(&cloned.request).map_err(make_err)?;
        cloned.selecting_machine = remap_source_span(cloned.selecting_machine).map_err(make_err)?;
        remapped_native_exports.push(cloned);
    }

    let mut remapped_exclusions: Vec<ExecutedEnumExclusion> =
        Vec::with_capacity(source.product.policy.exclusions.len());
    for ex in source.product.policy.exclusions {
        let mut cloned = ex.clone();
        cloned.request.source_span =
            remap_source_span(cloned.request.source_span).map_err(make_err)?;
        cloned.selecting_machine = remap_source_span(cloned.selecting_machine).map_err(make_err)?;
        remapped_exclusions.push(cloned);
    }

    let reparsed = crate::ParsedStageSources::parse(
        Arc::new(updated_files),
        source.parsed.roots.clone(),
        source.parsed.imports.clone(),
    )?;
    let mut staged = source;
    staged.parsed = Box::new(reparsed);
    staged.product.root_binding_requests = &remapped_entries;
    staged.product.policy = ProductPolicyInputs {
        activation_owner: staged.product.policy.activation_owner,
        activation: remapped_activation.as_ref(),
        declared: &remapped_declared,
        executed: &remapped_executed,
        native_bindings: &remapped_native_bindings,
        native_exports: &remapped_native_exports,
        exclusions: &remapped_exclusions,
    };
    crate::check_with_declaration_usage(staged, None, timings)?;
    Ok(())
}

/// Zero-`TypedTrees` rewrite analysis over frozen `SyntaxTrees` + Stage 06
/// checked `Elaboration` via the additive side-table pipeline.
///
/// Detects redundant `suspends?` / `blocks?` opt-out clauses on private user
/// machines inside `writable_root` whose checked `TerminalMachine` body never
/// suspends or blocks.
pub fn analyze_source_rewrites_from_side_tables(
    parsed: &crate::ParsedStageSources,
    query: SourceRewriteQuery,
    writable_root: &Path,
    timings: &mut CompileTimings,
) -> Result<SourceRewriteAnalysis, Vec<Diagnostic>> {
    use syntax_trees::item::Item;

    let mut syntax_copy = parsed.syntax.clone();
    let mut source_items = syntax_copy.take_selected_items(&parsed.files)?;
    syntax_copy.materialize_deferred(&parsed.files, &mut source_items, timings)?;
    let syntax = Arc::unwrap_or_clone(syntax_copy.trees);

    let mut request =
        crate::driver::side_table_pipeline::SideTablePipelineRequest::from_syntax_trees(
            syntax.clone(),
        );
    request.resolution.sources = Some(Arc::clone(&parsed.files));
    request.resolution.top_level_bindings = parsed.imports.clone();

    let checked = crate::driver::side_table_pipeline::check_syntax_via_side_tables(request)?;
    let module = &checked.checked.program().elaboration().module;
    let names = &checked.checked.program().elaboration().names;

    let writable_root =
        std::fs::canonicalize(writable_root).unwrap_or_else(|_| writable_root.to_path_buf());
    let mut findings = Vec::new();
    let mut snapshots = Vec::new();
    let mut seen_snapshot_ids = Vec::new();

    if query.redundant_effect_clauses || query.redundant_terminates {
        for &handle in &syntax.roots.items {
            let Item::Machine(machine) = syntax.root_item(handle) else {
                continue;
            };
            if machine.is_public || machine.boundary || machine.bodyless {
                continue;
            }
            let machine_name = machine.name.as_str(&syntax);
            let source_span = machine.name.source_span();
            let Some(file) = parsed.files.get(source_span.source_id) else {
                continue;
            };
            if file.origin != SourceOrigin::User
                || file.resolution_stratum != SourceResolutionStratum::Base
            {
                continue;
            }
            let file_canonical =
                std::fs::canonicalize(&file.path).unwrap_or_else(|_| file.path.clone());
            if !file_canonical.starts_with(&writable_root) && !file.path.starts_with(&writable_root)
            {
                continue;
            }
            let checked_machine = module.machines.iter().find(|term_machine| {
                names
                    .get(term_machine.id)
                    .is_some_and(|row| row.machine.as_str() == machine_name)
            });
            let body_has_calls = match checked_machine {
                Some(term_machine) => term_machine.blocks.iter().any(|block| {
                    block
                        .operations
                        .iter()
                        .any(|op| matches!(op.kind, OperationKind::Call { .. }))
                }),
                None => !syntax_machine_is_call_free_leaf(&syntax, machine),
            };
            if query.redundant_terminates
                && !machine.terminates_guarantee
                && machine.type_parameters.count() == 0
                && !body_has_calls
                && syntax.items.state_handles(machine.states).len() <= 1
                && syntax_machine_is_call_free_leaf(&syntax, machine)
            {
                findings.push(SourceRewriteFinding {
                    source_id: source_span.source_id,
                    path: file.path.clone(),
                    kind: SourceRewriteFindingKind::MachineTerminatesOptOut {
                        machine_span: source_span.span,
                    },
                    description: format!(
                        "remove unnecessary `terminates?` on private machine `{machine_name}`"
                    ),
                });
            }
            if query.redundant_effect_clauses
                && machine.suspends
                && machine.suspend_modality == OperationalModality::May
                && !body_has_calls
                && let Some(kw_span) = machine.suspends_keyword_source_spans.first()
            {
                findings.push(SourceRewriteFinding {
                    source_id: kw_span.source_id,
                    path: file.path.clone(),
                    kind: SourceRewriteFindingKind::MachineSuspendsOptOut {
                        keyword_span: kw_span.span,
                    },
                    description: format!(
                        "private machine `{machine_name}` declares `suspends?` but never suspends"
                    ),
                });
            }
            if query.redundant_effect_clauses
                && machine.blocks
                && machine.block_modality == OperationalModality::May
                && !body_has_calls
                && let Some(kw_span) = machine.blocks_keyword_source_spans.first()
            {
                findings.push(SourceRewriteFinding {
                    source_id: kw_span.source_id,
                    path: file.path.clone(),
                    kind: SourceRewriteFindingKind::MachineBlocksOptOut {
                        keyword_span: kw_span.span,
                    },
                    description: format!(
                        "private machine `{machine_name}` declares `blocks?` but never blocks"
                    ),
                });
            }
            if !seen_snapshot_ids.contains(&file.source_id) {
                seen_snapshot_ids.push(file.source_id);
                snapshots.push(SourceRewriteSnapshot {
                    source_id: file.source_id,
                    path: file.path.clone(),
                    source: Arc::clone(&file.source),
                });
            }
        }
    }

    Ok(SourceRewriteAnalysis {
        findings,
        snapshots,
    })
}

/// Fail-closed check over frozen `SyntaxTrees`: returns `true` only when every
/// statement in every state of `machine` is a pure scalar/local expression with
/// zero calls, transitions, or operational effects.
fn syntax_machine_is_call_free_leaf(
    syntax: &syntax_trees::SyntaxTrees,
    machine: &syntax_trees::item::Machine,
) -> bool {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::statement::StatementNode;

    fn expr_is_pure_leaf(
        syntax: &syntax_trees::SyntaxTrees,
        handle: syntax_trees::expression::ExpressionHandle,
    ) -> bool {
        if !handle.is_valid() {
            return true;
        }
        match syntax.expressions.expression(handle) {
            ExpressionNode::Integer(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Name { .. } => true,
            ExpressionNode::Unary(unary) => expr_is_pure_leaf(syntax, unary.operand),
            ExpressionNode::Binary(binary) => {
                expr_is_pure_leaf(syntax, binary.left) && expr_is_pure_leaf(syntax, binary.right)
            }
            ExpressionNode::Cast(cast) => expr_is_pure_leaf(syntax, cast.value),
            ExpressionNode::Member(member) => expr_is_pure_leaf(syntax, member.receiver),
            _ => false,
        }
    }

    if machine.nested_machines.count() != 0 {
        return false;
    }
    let state_handles = syntax.items.state_handles(machine.states);
    if state_handles.is_empty() {
        return false;
    }
    for &state_handle in state_handles {
        let state = syntax.items.state(state_handle);
        for &stmt_handle in syntax.items.statements(state.statements) {
            match syntax.statements.statement(stmt_handle) {
                StatementNode::LocalData(local) => {
                    if !expr_is_pure_leaf(syntax, local.initial_value) {
                        return false;
                    }
                }
                StatementNode::Expression(expr) => {
                    if !expr_is_pure_leaf(syntax, *expr) {
                        return false;
                    }
                }
                StatementNode::Transition(transition) => {
                    if transition.patterns.count() != 0 || transition.continuation.is_valid() {
                        return false;
                    }
                    match syntax.statements.transition_target(transition.target) {
                        syntax_trees::statement::TransitionTargetNode::Value(expr) => {
                            if !expr_is_pure_leaf(syntax, *expr) {
                                return false;
                            }
                        }
                        syntax_trees::statement::TransitionTargetNode::Terminal => {}
                        syntax_trees::statement::TransitionTargetNode::Named(_) => return false,
                    }
                }
                _ => return false,
            }
        }
    }
    true
}

type WritableSources = Vec<(usize, SourceId, PathBuf, Arc<str>)>;

fn writable_source_contains(sources: &WritableSources, source_id: usize) -> bool {
    sources
        .binary_search_by_key(&source_id, |&(id, _, _, _)| id)
        .is_ok()
}

fn writable_source_get(
    sources: &WritableSources,
    source_id: usize,
) -> Option<(SourceId, &PathBuf)> {
    let pos = sources
        .binary_search_by_key(&source_id, |&(id, _, _, _)| id)
        .ok()?;
    let &(_, id, ref path, _) = &sources[pos];
    Some((id, path))
}

fn remap_span_with_edits(span: Span, edits: &[(usize, usize, usize)]) -> Result<Span, String> {
    let mut delta_start: isize = 0;
    let mut delta_end: isize = 0;
    for &(edit_start, edit_end, new_len) in edits {
        let diff = new_len as isize - (edit_end - edit_start) as isize;
        if edit_end <= span.start {
            delta_start += diff;
            delta_end += diff;
        } else if edit_start >= span.end {
            break;
        } else {
            return Err("staged rewrite edit overlapped a retained declaration anchor".into());
        }
    }
    let start = usize::try_from(span.start as isize + delta_start)
        .map_err(|_| "remapped span start underflowed".to_owned())?;
    let end = usize::try_from(span.end as isize + delta_end)
        .map_err(|_| "remapped span end underflowed".to_owned())?;
    Ok(Span::new(start, end))
}

#[cfg(not(feature = "legacy-typed-trees"))]
fn analyze_checked_product(
    _checked: &CompletedProductSource,
    _files: &crate::source_inputs::SourceMap,
    _query: SourceRewriteQuery,
    _writable_root: &Path,
    _subject: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> Result<SourceRewriteAnalysis, Vec<Diagnostic>> {
    Err(vec![Diagnostic::error(
        "source-free side-table publication does not retain legacy TypedTrees publication state",
    )])
}

#[cfg(feature = "legacy-typed-trees")]
fn analyze_checked_product(
    checked: &CompletedProductSource,
    files: &crate::source_inputs::SourceMap,
    query: SourceRewriteQuery,
    writable_root: &Path,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> Result<SourceRewriteAnalysis, Vec<Diagnostic>> {
    let accepted = checked.terminal_publication().accepted()?;
    let typed = accepted.source();

    let canonical_root =
        std::fs::canonicalize(writable_root).unwrap_or_else(|_| writable_root.to_path_buf());
    let mut writable_sources: WritableSources = Vec::new();
    let mut writable_sources_ordered = true;
    for file in files.selected_files() {
        if file.origin != SourceOrigin::User
            || file.resolution_stratum != SourceResolutionStratum::Base
        {
            continue;
        }
        if let Some(pkg) = subject
            && file.package_identity != Some(pkg)
        {
            continue;
        }
        let canonical_file =
            std::fs::canonicalize(&file.path).unwrap_or_else(|_| file.path.clone());
        let inside_root = if canonical_root.is_file() {
            canonical_file == canonical_root
                || canonical_root
                    .parent()
                    .is_some_and(|dir| canonical_file.starts_with(dir))
        } else {
            canonical_file.starts_with(&canonical_root)
        };
        if inside_root {
            let source_id = file.source_id.0;
            if let Some(&(last_id, _, _, _)) = writable_sources.last()
                && last_id >= source_id
            {
                writable_sources_ordered = false;
            }
            writable_sources.push((
                source_id,
                file.source_id,
                file.path.clone(),
                Arc::clone(&file.source),
            ));
        }
    }
    if !writable_sources_ordered {
        writable_sources.sort_by_key(|&(id, _, _, _)| id);
        let mut write_index = 0usize;
        for read_index in 0..writable_sources.len() {
            if read_index + 1 < writable_sources.len()
                && writable_sources[read_index].0 == writable_sources[read_index + 1].0
            {
                continue;
            }
            if write_index != read_index {
                writable_sources.swap(write_index, read_index);
            }
            write_index += 1;
        }
        writable_sources.truncate(write_index);
    }

    let mut findings = Vec::new();
    let any_machine_rule =
        query.redundant_terminates || query.redundant_effect_clauses || query.redundant_invokes;
    if any_machine_rule || query.redundant_call_markers {
        let mut prepared_forms: Vec<PreparedForm<'_>> = Vec::new();
        prepared_forms.push(prepare_form(accepted.closure().elaboration()));
        for form in accepted.all_generic_callable_forms() {
            prepared_forms.push(prepare_form(form.elaboration()));
        }

        let stripped_effects = if any_machine_rule {
            analyze_machine_clauses(
                typed,
                &prepared_forms,
                &writable_sources,
                query,
                &mut findings,
            )
        } else {
            StrippedEffects::default()
        };
        if query.redundant_call_markers {
            analyze_call_markers(
                typed,
                &prepared_forms,
                &writable_sources,
                &stripped_effects,
                &mut findings,
            );
        }
    }

    let snapshots = writable_sources
        .into_iter()
        .map(|(_, source_id, path, source)| SourceRewriteSnapshot {
            source_id,
            path,
            source,
        })
        .collect();

    Ok(SourceRewriteAnalysis {
        findings,
        snapshots,
    })
}

// ---------------------------------------------------------------------------
// Shared checked-call extraction over an `Elaboration`
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct CheckedCall {
    site: CallSite,
    callee: Callee,
    required_contract: Option<semantic_vocabulary::ContractId>,
    contract: Option<semantic_vocabulary::CallableContractId>,
}

struct PreparedForm<'a> {
    elaboration: &'a Elaboration,
    machines: Vec<(&'a TerminalMachine, Vec<CheckedCall>)>,
    callable_values: Option<terminal_semantics::callable_values::CallableValueProgram<'a>>,
}

fn prepare_form(elaboration: &Elaboration) -> PreparedForm<'_> {
    let module = &elaboration.module;
    let mut has_selected = false;
    let mut machines: Vec<(&TerminalMachine, Vec<CheckedCall>)> =
        Vec::with_capacity(module.machines.len());
    for machine in &module.machines {
        let (calls, machine_has_selected) = machine_calls(elaboration, machine);
        has_selected |= machine_has_selected;
        machines.push((machine, calls));
    }
    if machines.len() > 1 && !machines.is_sorted_by_key(|(m, _)| m.id) {
        machines.sort_unstable_by_key(|(m, _)| m.id);
    }
    let callable_values = if has_selected {
        terminal_callable_values(module).ok()
    } else {
        None
    };
    PreparedForm {
        elaboration,
        machines,
        callable_values,
    }
}

fn machine_calls(elaboration: &Elaboration, machine: &TerminalMachine) -> (Vec<CheckedCall>, bool) {
    let Some(tables) = elaboration.tables.machines.get(machine.id) else {
        return (Vec::new(), false);
    };

    let has_selected = tables
        .invocations
        .iter()
        .any(|(_, row)| matches!(row.callee, Callee::Selected { .. }));

    // Index indirect `CallMachine` contract IDs directly from operations only
    // when this machine actually has selected (indirect) calls.
    let mut selected_contracts: Vec<(
        semantic_vocabulary::OperationId,
        semantic_vocabulary::CallableContractId,
    )> = Vec::new();
    if has_selected {
        for block in &machine.blocks {
            for op in &block.operations {
                if let OperationKind::CallMachine { contract, .. } = op.kind {
                    selected_contracts.push((op.id, contract));
                }
            }
        }
        if selected_contracts.len() > 1 && !selected_contracts.is_sorted_by_key(|(id, _)| *id) {
            selected_contracts.sort_unstable_by_key(|(id, _)| *id);
        }
    }

    let mut out = Vec::with_capacity(tables.invocations.len());
    for (_, row) in tables.invocations.iter() {
        let (site, contract) = match row.site {
            InvocationSite::Operation(op_id) => {
                let contract = if matches!(row.callee, Callee::Selected { .. }) {
                    selected_contracts
                        .binary_search_by_key(&op_id, |(id, _)| *id)
                        .ok()
                        .map(|idx| selected_contracts[idx].1)
                } else {
                    None
                };
                (CallSite::Operation(op_id), contract)
            }
            InvocationSite::InvokeNoNormal(edge_id)
            | InvocationSite::ExternalCompletion(edge_id)
            | InvocationSite::Cleanup { edge: edge_id, .. } => (CallSite::Edge(edge_id), None),
        };
        out.push(CheckedCall {
            site,
            callee: row.callee,
            required_contract: row.required_contract,
            contract,
        });
    }

    if out.len() > 1 && !out.is_sorted_by_key(|c| c.site) {
        out.sort_unstable_by_key(|c| c.site);
    }

    // Folded tail calls lowered to jumps retain their callee in `call_formations`.
    let base_len = out.len();
    let mut pushed_tail = false;
    for formation in &machine.call_formations {
        if let Some(tail_callee) = formation.tail_callee
            && out[..base_len]
                .binary_search_by_key(&formation.site, |c| c.site)
                .is_err()
            && !out[base_len..].iter().any(|c| c.site == formation.site)
        {
            out.push(CheckedCall {
                site: formation.site,
                callee: Callee::Declared(TargetMachineCallable::Machine(tail_callee)),
                required_contract: None,
                contract: None,
            });
            pushed_tail = true;
        }
    }

    if pushed_tail && out.len() > 1 && !out.is_sorted_by_key(|c| c.site) {
        out.sort_unstable_by_key(|c| c.site);
    }
    (out, has_selected)
}

fn boundary_envelope(
    module: &TerminalModule,
    id: BoundaryMachineId,
) -> Option<&terminal_psi::TerminalCallableEnvelope> {
    module.execution.callables.boundary_envelope(id)
}

fn has_inline_assembly(machine: &TerminalMachine) -> bool {
    if machine.assembly_target_requirement != terminal_psi::RegisterTargetApplicability::Any {
        return true;
    }
    for block in &machine.blocks {
        if matches!(block.terminator, Terminator::PrivilegeExit { .. }) {
            return true;
        }
        for op in &block.operations {
            if matches!(
                op.kind,
                OperationKind::ActivateTaskRegister { .. }
                    | OperationKind::ReadTaskRegister { .. }
                    | OperationKind::ReloadSegmentDescriptors { .. }
                    | OperationKind::ReadSegmentSelector { .. }
                    | OperationKind::GlobalDescriptorTable { .. }
                    | OperationKind::FxState { .. }
                    | OperationKind::RegisterAccess { .. }
            ) {
                return true;
            }
        }
    }
    false
}

fn terminator_successor(terminator: &Terminator, edge_idx: usize) -> Option<BlockId> {
    match terminator {
        Terminator::Jump { target, .. } => (edge_idx == 0).then_some(*target),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => match edge_idx {
            0 => Some(when_true.target),
            1 => Some(when_false.target),
            _ => None,
        },
        Terminator::StructuralCase { cases, .. } => cases.get(edge_idx).map(|c| c.target),
        _ => None,
    }
}

fn machine_has_cfg_cycle(machine: &TerminalMachine) -> bool {
    let n = machine.blocks.len();
    if n == 0 {
        return false;
    }
    let blocks_sorted = machine.blocks.windows(2).all(|w| w[0].id < w[1].id);
    let idx_of = |id: BlockId| {
        if blocks_sorted {
            machine.blocks.binary_search_by_key(&id, |b| b.id).ok()
        } else {
            machine.blocks.iter().position(|b| b.id == id)
        }
    };
    let Some(entry_idx) = idx_of(machine.entry) else {
        return true;
    };
    // 0 = unvisited, 1 = on stack, 2 = finished.
    let mut state = vec![0u8; n];
    let mut stack: Vec<(usize, usize)> = Vec::with_capacity(n.min(32));

    state[entry_idx] = 1;
    stack.push((entry_idx, 0));
    while let Some((node, next_edge)) = stack.last_mut() {
        let cur = *node;
        let edge_idx = *next_edge;
        if let Some(target_id) = terminator_successor(&machine.blocks[cur].terminator, edge_idx) {
            *next_edge = edge_idx + 1;
            if let Some(succ) = idx_of(target_id) {
                match state[succ] {
                    1 => return true,
                    0 => {
                        state[succ] = 1;
                        stack.push((succ, 0));
                    }
                    _ => {}
                }
            }
        } else {
            state[cur] = 2;
            stack.pop();
        }
    }
    false
}

/// Detect whether each machine index participates in a cycle in the direct
/// inter-machine call graph of `module`.
fn compute_call_graph_cycles(machines: &[(&TerminalMachine, Vec<CheckedCall>)]) -> Vec<bool> {
    let n = machines.len();
    let index = |id: MachineId| machines.binary_search_by_key(&id, |(m, _)| m.id).ok();

    let mut offsets = Vec::with_capacity(n + 1);
    offsets.push(0usize);
    let mut edges = Vec::new();
    for (_, calls) in machines {
        for call in calls {
            if let Callee::Declared(TargetMachineCallable::Machine(target)) = call.callee
                && let Some(j) = index(target)
            {
                edges.push(j);
            }
        }
        offsets.push(edges.len());
    }

    // Tarjan SCC over flat CSR: any node in an SCC of size >= 2 or with a self-loop is cyclic.
    let mut in_cycle = vec![false; n];
    let mut next_index = 0usize;
    let mut indices = vec![usize::MAX; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack = Vec::with_capacity(n.min(64));

    #[allow(clippy::too_many_arguments)]
    fn strongconnect(
        v: usize,
        offsets: &[usize],
        edges: &[usize],
        next_index: &mut usize,
        indices: &mut [usize],
        lowlink: &mut [usize],
        on_stack: &mut [bool],
        stack: &mut Vec<usize>,
        in_cycle: &mut [bool],
    ) {
        let v_idx = *next_index;
        indices[v] = v_idx;
        lowlink[v] = v_idx;
        *next_index = v_idx + 1;
        stack.push(v);
        on_stack[v] = true;

        for &w in &edges[offsets[v]..offsets[v + 1]] {
            if w == v {
                in_cycle[v] = true;
            }
            if indices[w] == usize::MAX {
                strongconnect(
                    w, offsets, edges, next_index, indices, lowlink, on_stack, stack, in_cycle,
                );
                lowlink[v] = lowlink[v].min(lowlink[w]);
            } else if on_stack[w] {
                lowlink[v] = lowlink[v].min(indices[w]);
            }
        }

        if lowlink[v] == v_idx {
            let first = stack.pop().expect("SCC root must remain on Tarjan stack");
            on_stack[first] = false;
            if first != v {
                in_cycle[first] = true;
                while let Some(w) = stack.pop() {
                    on_stack[w] = false;
                    in_cycle[w] = true;
                    if w == v {
                        break;
                    }
                }
            }
        }
    }

    for v in 0..n {
        if indices[v] == usize::MAX {
            strongconnect(
                v,
                &offsets,
                &edges,
                &mut next_index,
                &mut indices,
                &mut lowlink,
                &mut on_stack,
                &mut tarjan_stack,
                &mut in_cycle,
            );
        }
    }
    in_cycle
}

// ---------------------------------------------------------------------------
// Rule 1: `redundant-call-markers`
// ---------------------------------------------------------------------------

const EFFECT_KEY_INLINE_LIMIT: usize = 16;

fn pack_effect_key(key: (u32, u32)) -> u64 {
    (u64::from(key.0) << 32) | u64::from(key.1)
}

fn mix_effect_key(packed: u64) -> usize {
    let mut mixed = packed.wrapping_add(0x9e37_79b9_7f4a_7c15);
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (mixed ^ (mixed >> 31)) as usize
}

enum EffectKeySet {
    Inline {
        entries: [u64; EFFECT_KEY_INLINE_LIMIT],
        len: usize,
    },
    Table {
        slots: Vec<Option<u64>>,
        len: usize,
    },
}

impl Default for EffectKeySet {
    fn default() -> Self {
        Self::Inline {
            entries: [0; EFFECT_KEY_INLINE_LIMIT],
            len: 0,
        }
    }
}

impl EffectKeySet {
    fn insert_into_slots(slots: &mut [Option<u64>], packed: u64) -> bool {
        let mask = slots.len() - 1;
        let mut slot_index = mix_effect_key(packed) & mask;
        loop {
            match slots[slot_index] {
                Some(existing) if existing == packed => return false,
                Some(_) => slot_index = (slot_index + 1) & mask,
                None => {
                    slots[slot_index] = Some(packed);
                    return true;
                }
            }
        }
    }

    fn insert(&mut self, key: (u32, u32)) {
        let packed = pack_effect_key(key);
        match self {
            Self::Inline { entries, len } => {
                if entries[..*len].contains(&packed) {
                    return;
                }
                if *len < EFFECT_KEY_INLINE_LIMIT {
                    entries[*len] = packed;
                    *len += 1;
                    return;
                }
                let mut slots = vec![None; 64];
                for &existing in &entries[..*len] {
                    let _ = Self::insert_into_slots(&mut slots, existing);
                }
                let _ = Self::insert_into_slots(&mut slots, packed);
                let next_len = *len + 1;
                *self = Self::Table {
                    slots,
                    len: next_len,
                };
            }
            Self::Table { slots, len } => {
                if (*len + 1) * 4 >= slots.len() * 3 {
                    let mut grown = vec![None; slots.len() * 2];
                    for existing in slots.iter().flatten().copied() {
                        let _ = Self::insert_into_slots(&mut grown, existing);
                    }
                    *slots = grown;
                }
                if Self::insert_into_slots(slots, packed) {
                    *len += 1;
                }
            }
        }
    }

    fn contains(&self, key: (u32, u32)) -> bool {
        let packed = pack_effect_key(key);
        match self {
            Self::Inline { entries, len } => entries[..*len].contains(&packed),
            Self::Table { slots, .. } => {
                let mask = slots.len() - 1;
                let mut slot_index = mix_effect_key(packed) & mask;
                loop {
                    match slots[slot_index] {
                        Some(existing) if existing == packed => return true,
                        Some(_) => slot_index = (slot_index + 1) & mask,
                        None => return false,
                    }
                }
            }
        }
    }
}

#[derive(Default)]
struct StrippedEffects {
    suspends: EffectKeySet,
    blocks: EffectKeySet,
}

impl StrippedEffects {
    fn insert_suspend(&mut self, key: (u32, u32)) {
        self.suspends.insert(key);
    }

    fn insert_block(&mut self, key: (u32, u32)) {
        self.blocks.insert(key);
    }

    fn has_suspend(&self, key: (u32, u32)) -> bool {
        self.suspends.contains(key)
    }

    fn has_block(&self, key: (u32, u32)) -> bool {
        self.blocks.contains(key)
    }
}

#[derive(Default)]
struct CallSiteAccum {
    has_suspend: bool,
    has_block: bool,
    needs_suspend: bool,
    needs_block: bool,
    in_generic_template: bool,
    checked_in_generic_form: bool,
}

fn decide_call_marker_strip(acc: &CallSiteAccum) -> Option<(bool, bool)> {
    if acc.in_generic_template && !acc.checked_in_generic_form {
        // Never strip markers inside a generic body using only concrete
        // specializations without its universal generic check form.
        return None;
    }
    let strip_suspend = acc.has_suspend && !acc.needs_suspend;
    let strip_block = acc.has_block && !acc.needs_block;
    (strip_suspend || strip_block).then_some((strip_suspend, strip_block))
}

#[cfg(feature = "legacy-typed-trees")]
fn analyze_call_markers(
    typed: &FrozenTypedTrees,
    forms: &[PreparedForm<'_>],
    writable_sources: &WritableSources,
    stripped_effects: &StrippedEffects,
    findings: &mut Vec<SourceRewriteFinding>,
) {
    let mut sites: Vec<((usize, usize, usize), CallSiteAccum)> = Vec::new();

    for form in forms {
        let elaboration = form.elaboration;
        let module = &elaboration.module;
        let is_generic_form = !elaboration.generic_binders.is_empty();
        let machines = &form.machines;
        let callable_values = form.callable_values.as_ref();
        let index = |id: MachineId| machines.binary_search_by_key(&id, |(m, _)| m.id).ok();

        for (machine, calls) in machines {
            let Some(sources) = elaboration.sources.get(machine.id) else {
                continue;
            };
            let owner_symbol = elaboration.machines.get(machine.id).copied();
            let owner_is_generic = owner_symbol.is_some_and(|sym| {
                typed
                    .machine_by_symbol(sym)
                    .is_some_and(|m| m.has_specialization_parameters())
            });

            for formation in &machine.call_formations {
                if formation.acknowledgement.origin != CallOrigin::Authored {
                    continue;
                }
                if !formation.acknowledgement.has_waiting_acknowledgement() {
                    continue;
                }
                let source_span = match formation.site {
                    CallSite::Operation(op_id) => sources
                        .operations
                        .get(op_id)
                        .and_then(|o| o.authored_span()),
                    CallSite::Edge(edge_id) => {
                        sources.edges.get(edge_id).and_then(|o| o.authored_span())
                    }
                }
                .or_else(|| {
                    sources
                        .call_targets
                        .iter()
                        .find_map(|&(site, span)| (site == formation.site).then_some(span))
                });
                let Some(SourceSpan { source_id, span }) = source_span else {
                    continue;
                };
                if !writable_source_contains(writable_sources, source_id.0) {
                    continue;
                }

                let flags = calls
                    .binary_search_by_key(&formation.site, |c| c.site)
                    .ok()
                    .map_or([true, true], |pos| {
                        call_operational_envelope(
                            elaboration,
                            module,
                            machines,
                            &index,
                            callable_values,
                            stripped_effects,
                            machine.id,
                            &calls[pos],
                        )
                    });

                let key = (source_id.0, span.start, span.end);
                let acc = CallSiteAccum {
                    has_suspend: formation.acknowledgement.suspend_modality.is_possible(),
                    has_block: formation.acknowledgement.block_modality.is_possible(),
                    needs_suspend: flags[0],
                    needs_block: flags[1],
                    in_generic_template: owner_is_generic,
                    checked_in_generic_form: is_generic_form,
                };
                if let Some((last_key, last_acc)) = sites.last_mut()
                    && *last_key == key
                {
                    last_acc.has_suspend |= acc.has_suspend;
                    last_acc.has_block |= acc.has_block;
                    last_acc.needs_suspend |= acc.needs_suspend;
                    last_acc.needs_block |= acc.needs_block;
                    last_acc.in_generic_template |= acc.in_generic_template;
                    last_acc.checked_in_generic_form |= acc.checked_in_generic_form;
                } else {
                    sites.push((key, acc));
                }
            }
        }
    }

    if sites.len() > 1 {
        if !sites.is_sorted_by_key(|&(k, _)| k) {
            sites.sort_unstable_by_key(|&(k, _)| k);
        }
        let mut write = 0usize;
        for read in 1..sites.len() {
            if sites[write].0 == sites[read].0 {
                let (head, tail) = sites.split_at_mut(read);
                let dst = &mut head[write].1;
                let src = &tail[0].1;
                dst.has_suspend |= src.has_suspend;
                dst.has_block |= src.has_block;
                dst.needs_suspend |= src.needs_suspend;
                dst.needs_block |= src.needs_block;
                dst.in_generic_template |= src.in_generic_template;
                dst.checked_in_generic_form |= src.checked_in_generic_form;
            } else {
                write += 1;
                if write != read {
                    sites.swap(write, read);
                }
            }
        }
        sites.truncate(write + 1);
    }

    for ((source_id_raw, start, end), acc) in sites {
        let Some((strip_suspend, strip_block)) = decide_call_marker_strip(&acc) else {
            continue;
        };
        let Some((source_id, path)) = writable_source_get(writable_sources, source_id_raw) else {
            continue;
        };
        let description = match (strip_suspend, strip_block) {
            (true, true) => "remove redundant `suspends`/`blocks` call acknowledgements".to_owned(),
            (true, false) => "remove redundant `suspends` call acknowledgement".to_owned(),
            (false, true) => "remove redundant `blocks` call acknowledgement".to_owned(),
            (false, false) => unreachable!(),
        };
        findings.push(SourceRewriteFinding {
            source_id,
            path: path.clone(),
            kind: SourceRewriteFindingKind::CallMarker {
                call_span: Span { start, end },
                strip_suspend,
                strip_block,
            },
            description,
        });
    }
}

/// Resolve `[may_suspend, may_block]` for one checked call. Fails closed
/// (`[true, true]`) if any target contract is unknown or unresolved.
#[allow(clippy::too_many_arguments)]
fn call_operational_envelope(
    elaboration: &Elaboration,
    module: &TerminalModule,
    machines: &[(&TerminalMachine, Vec<CheckedCall>)],
    index: &impl Fn(MachineId) -> Option<usize>,
    callable_values: Option<&terminal_semantics::callable_values::CallableValueProgram>,
    stripped_effects: &StrippedEffects,
    caller: MachineId,
    call: &CheckedCall,
) -> [bool; 2] {
    if let (Callee::Declared(TargetMachineCallable::Machine(_)), Some(required)) =
        (call.callee, call.required_contract)
    {
        return module
            .execution
            .callables
            .declaration_envelope(required)
            .map_or([true, true], |env| [env.suspends, env.blocks]);
    }
    let machine_flags = |id: MachineId| -> Option<[bool; 2]> {
        let pos = index(id)?;
        let m = machines[pos].0;
        let sym_key = elaboration.machines.get(id).copied().map(symbol_key);
        let may_suspend =
            m.published_may_suspend && !sym_key.is_some_and(|k| stripped_effects.has_suspend(k));
        let may_block =
            m.published_may_block && !sym_key.is_some_and(|k| stripped_effects.has_block(k));
        Some([may_suspend, may_block])
    };
    match call.callee {
        Callee::Declared(TargetMachineCallable::Machine(id)) => {
            machine_flags(id).unwrap_or([true, true])
        }
        Callee::Declared(TargetMachineCallable::Boundary(id)) => {
            boundary_envelope(module, id).map_or([true, true], |env| [env.suspends, env.blocks])
        }
        Callee::Selected { callable } => {
            let (Some(values), Some(contract)) = (callable_values, call.contract) else {
                return [true, true];
            };
            let Ok(possibilities) = resolve_callable_value(
                values,
                CallableValueQuery::Scalar {
                    machine: caller,
                    value: callable,
                    contract,
                },
            ) else {
                return [true, true];
            };
            if possibilities.descriptors.is_empty()
                && possibilities.inputs.is_empty()
                && possibilities.unresolved_ceilings.is_empty()
            {
                return [true, true];
            }
            let mut flags = [false, false];
            for desc_id in &possibilities.descriptors {
                let Some(desc) = module.execution.callables.descriptor(*desc_id) else {
                    return [true, true];
                };
                let Some([s, b]) = machine_flags(desc.machine) else {
                    return [true, true];
                };
                flags[0] |= s;
                flags[1] |= b;
            }
            for input in &possibilities.inputs {
                let Some(row) = module.execution.callables.contract(input.contract) else {
                    return [true, true];
                };
                flags[0] |= row.envelope.suspends;
                flags[1] |= row.envelope.blocks;
            }
            for ceiling in &possibilities.unresolved_ceilings {
                let Some(row) = module.execution.callables.contract(*ceiling) else {
                    return [true, true];
                };
                flags[0] |= row.envelope.suspends;
                flags[1] |= row.envelope.blocks;
            }
            flags
        }
    }
}

// ---------------------------------------------------------------------------
// Rules 2, 3, 4: `redundant-terminates`, `redundant-effect-clauses`,
// `redundant-invokes`
// ---------------------------------------------------------------------------

#[derive(Default)]
struct MachineRewriteAccum {
    symbol: Option<SymbolHandle>,
    seen_forms: usize,
    checked_in_generic_form: bool,
    may_diverge: bool,
    may_suspend: bool,
    may_block: bool,
    all_crashes: bool,
    crash_causes: Vec<CrashCause>,
    all_invokes: bool,
    invokes_any_service: bool,
    invokes_any_parameter: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum PropEdgeKind {
    Full,
    SelectedDescriptor,
    CrashOnly,
}

fn sorted_machine_ids(ids: &[MachineId]) -> Cow<'_, [MachineId]> {
    if ids.len() <= 1 || ids.is_sorted() {
        Cow::Borrowed(ids)
    } else {
        let mut owned = ids.to_vec();
        owned.sort_unstable();
        Cow::Owned(owned)
    }
}

fn insert_crash_cause(causes: &mut Vec<CrashCause>, cause: CrashCause) -> bool {
    if let Some(&last) = causes.last() {
        match last.cmp(&cause) {
            std::cmp::Ordering::Less => {
                causes.push(cause);
                true
            }
            std::cmp::Ordering::Equal => false,
            std::cmp::Ordering::Greater => match causes[..causes.len() - 1].binary_search(&cause) {
                Ok(_) => false,
                Err(pos) => {
                    causes.insert(pos, cause);
                    true
                }
            },
        }
    } else {
        causes.push(cause);
        true
    }
}

fn merge_crash_causes_between(lists: &mut [Vec<CrashCause>], dst: usize, src: usize) -> bool {
    if dst == src {
        return false;
    }
    let (dst_slice, src_slice) = if dst < src {
        let (left, right) = lists.split_at_mut(src);
        (&mut left[dst], &right[0])
    } else {
        let (left, right) = lists.split_at_mut(dst);
        (&mut right[0], &left[src])
    };
    let mut changed = false;
    for &cause in src_slice {
        if insert_crash_cause(dst_slice, cause) {
            changed = true;
        }
    }
    changed
}

fn symbol_key(sym: SymbolHandle) -> (u32, u32) {
    (sym.arena_index(), sym.generation())
}

#[allow(clippy::too_many_arguments)]
fn apply_static_envelope(
    env: &terminal_psi::TerminalCallableEnvelope,
    i: usize,
    may_diverge: &mut [bool],
    may_suspend: &mut [bool],
    may_block: &mut [bool],
    invokes_any_service: &mut [bool],
    invokes_any_parameter: &mut [bool],
) {
    if !matches!(
        env.termination,
        TerminalCallableTermination::Terminates { .. }
    ) {
        may_diverge[i] = true;
    }
    if env.suspends {
        may_suspend[i] = true;
    }
    if env.blocks {
        may_block[i] = true;
    }
    for entry in &env.invocations {
        match entry {
            TerminalCallableInvocation::Service(_) => {
                invokes_any_service[i] = true;
            }
            TerminalCallableInvocation::Parameter { .. }
            | TerminalCallableInvocation::ProjectedParameter { .. } => {
                invokes_any_parameter[i] = true;
            }
        }
    }
}

fn mark_unknown_all(
    i: usize,
    may_diverge: &mut [bool],
    may_suspend: &mut [bool],
    may_block: &mut [bool],
    all_crashes: &mut [bool],
    all_invokes: &mut [bool],
) {
    may_diverge[i] = true;
    may_suspend[i] = true;
    may_block[i] = true;
    all_crashes[i] = true;
    all_invokes[i] = true;
}

#[cfg(feature = "legacy-typed-trees")]
fn analyze_machine_clauses(
    typed: &FrozenTypedTrees,
    forms: &[PreparedForm<'_>],
    writable_sources: &WritableSources,
    query: SourceRewriteQuery,
    findings: &mut Vec<SourceRewriteFinding>,
) -> StrippedEffects {
    let mut accum: Vec<((u32, u32), MachineRewriteAccum)> = Vec::new();
    let mut stripped_effects = StrippedEffects::default();

    for form in forms {
        let elaboration = form.elaboration;
        let module = &elaboration.module;
        let is_generic_form = !elaboration.generic_binders.is_empty();
        let machines = &form.machines;
        let callable_values = form.callable_values.as_ref();
        let n = machines.len();
        let index = |id: MachineId| machines.binary_search_by_key(&id, |(m, _)| m.id).ok();

        let private_helpers = sorted_machine_ids(&elaboration.private_helpers);
        let requirements = sorted_machine_ids(&elaboration.requirements);

        // Determine which lowered machines in this form are rewritable private
        // checked bodies within the writable root package.
        let mut is_rewritable = vec![false; n];
        let mut machine_symbols: Vec<Option<SymbolHandle>> = vec![None; n];
        let mut any_rewritable = false;
        for (i, (machine, _)) in machines.iter().enumerate() {
            let Some(&sym) = elaboration.machines.get(machine.id) else {
                continue;
            };
            machine_symbols[i] = Some(sym);
            if private_helpers.binary_search(&machine.id).is_err()
                || requirements.binary_search(&machine.id).is_ok()
            {
                continue;
            }
            let Some(decl) = typed.machine_by_symbol(sym) else {
                continue;
            };
            if decl.is_public
                || decl.supply_mode != MachineSupplyMode::CheckedBody
                || !decl.body_is_present
                || !decl.satisfies.is_empty()
                || has_inline_assembly(machine)
            {
                continue;
            }
            let Some(decl_span) = typed.symbols.symbol_source_span(sym) else {
                continue;
            };
            if writable_source_contains(writable_sources, decl_span.source_id.0) {
                is_rewritable[i] = true;
                any_rewritable = true;
            }
        }

        if !any_rewritable {
            continue;
        }

        // 1. Termination least fixed point.
        let call_cycles = compute_call_graph_cycles(machines);
        let mut may_diverge: Vec<bool> = machines
            .iter()
            .enumerate()
            .map(|(i, (m, _))| {
                if !is_rewritable[i] {
                    m.contract.termination != Termination::Terminates
                } else {
                    machine_has_cfg_cycle(m)
                        || call_cycles[i]
                        || !m.contract.termination_premises.is_empty()
                }
            })
            .collect();

        // 2. Operational suspension/blocking least fixed point.
        let mut may_suspend: Vec<bool> = machines
            .iter()
            .enumerate()
            .map(|(i, (m, _))| !is_rewritable[i] && m.published_may_suspend)
            .collect();
        let mut may_block: Vec<bool> = machines
            .iter()
            .enumerate()
            .map(|(i, (m, _))| !is_rewritable[i] && m.published_may_block)
            .collect();

        // 3. Crash-cause least fixed point.
        let mut all_crashes = vec![false; n];
        let mut crash_causes: Vec<Vec<CrashCause>> = machines
            .iter()
            .enumerate()
            .map(|(i, (m, _))| {
                if !is_rewritable[i] {
                    let mut local: Vec<CrashCause> =
                        m.contract.crash_routes.iter().map(|b| b.cause).collect();
                    if local.len() > 1 {
                        if !local.is_sorted() {
                            local.sort_unstable();
                        }
                        local.dedup();
                    }
                    local
                } else {
                    let mut local: Vec<CrashCause> = Vec::new();
                    for block in &m.blocks {
                        if let Terminator::Crash { cause, .. } = block.terminator {
                            insert_crash_cause(&mut local, cause);
                        }
                    }
                    if let Some(tables) = elaboration.tables.machines.get(m.id) {
                        for (_, obl) in tables.obligations.iter() {
                            if let ObligationKind::CrashCoverage { site, cause } = obl.kind {
                                let is_rewritable_call_site = match site {
                                    CrashSite::Operation(op_id) => machines[i]
                                        .1
                                        .binary_search_by_key(&CallSite::Operation(op_id), |c| c.site)
                                        .ok()
                                        .is_some_and(|pos| {
                                            matches!(
                                                machines[i].1[pos].callee,
                                                Callee::Declared(TargetMachineCallable::Machine(
                                                    callee_id
                                                )) if index(callee_id)
                                                    .is_some_and(|ci| is_rewritable[ci])
                                            )
                                        }),
                                    CrashSite::Block(block_id) => m.block(&block_id).is_some_and(|b| {
                                        matches!(
                                            b.terminator,
                                            Terminator::InvokeNoNormal { callee, .. }
                                                if index(callee).is_some_and(|ci| is_rewritable[ci])
                                        )
                                    }),
                                };
                                if !is_rewritable_call_site {
                                    insert_crash_cause(&mut local, cause);
                                }
                            }
                        }
                    }
                    local
                }
            })
            .collect();

        // 4. Synchronous invocations (`invokes`) least fixed point.
        let mut all_invokes = vec![false; n];
        let mut invokes_any_service: Vec<bool> = machines
            .iter()
            .enumerate()
            .map(|(i, (m, _))| {
                !is_rewritable[i] && !m.contract.published_synchronous_entries.is_empty()
            })
            .collect();
        let mut invokes_any_parameter = vec![false; n];

        // Resolve all static call contributions and indirect call targets once
        // before fixed-point propagation, building reverse dependency edges
        // `(callee, caller, kind)` in flat CSR form.
        let mut raw_rev_edges: Vec<(usize, usize, PropEdgeKind)> = Vec::new();
        for i in 0..n {
            if !is_rewritable[i] {
                continue;
            }
            let (machine, calls) = &machines[i];
            for call in calls {
                // --- Required contract override on declared call ---
                if let (
                    Callee::Declared(TargetMachineCallable::Machine(callee_id)),
                    Some(required),
                ) = (call.callee, call.required_contract)
                {
                    match module.execution.callables.declaration_envelope(required) {
                        Some(env) => apply_static_envelope(
                            env,
                            i,
                            &mut may_diverge,
                            &mut may_suspend,
                            &mut may_block,
                            &mut invokes_any_service,
                            &mut invokes_any_parameter,
                        ),
                        None => mark_unknown_all(
                            i,
                            &mut may_diverge,
                            &mut may_suspend,
                            &mut may_block,
                            &mut all_crashes,
                            &mut all_invokes,
                        ),
                    }
                    // Also propagate crashes conservatively from the target machine if available.
                    if let Some(ci) = index(callee_id)
                        && ci != i
                    {
                        raw_rev_edges.push((ci, i, PropEdgeKind::CrashOnly));
                    }
                    continue;
                }

                match call.callee {
                    Callee::Declared(TargetMachineCallable::Machine(callee_id)) => {
                        let Some(ci) = index(callee_id) else {
                            mark_unknown_all(
                                i,
                                &mut may_diverge,
                                &mut may_suspend,
                                &mut may_block,
                                &mut all_crashes,
                                &mut all_invokes,
                            );
                            continue;
                        };
                        if ci != i {
                            raw_rev_edges.push((ci, i, PropEdgeKind::Full));
                        }
                    }
                    Callee::Declared(TargetMachineCallable::Boundary(id)) => {
                        match boundary_envelope(module, id) {
                            Some(env) => apply_static_envelope(
                                env,
                                i,
                                &mut may_diverge,
                                &mut may_suspend,
                                &mut may_block,
                                &mut invokes_any_service,
                                &mut invokes_any_parameter,
                            ),
                            None => mark_unknown_all(
                                i,
                                &mut may_diverge,
                                &mut may_suspend,
                                &mut may_block,
                                &mut all_crashes,
                                &mut all_invokes,
                            ),
                        }
                    }
                    Callee::Selected { callable } => {
                        let resolved =
                            callable_values
                                .zip(call.contract)
                                .and_then(|(values, contract)| {
                                    resolve_callable_value(
                                        values,
                                        CallableValueQuery::Scalar {
                                            machine: machine.id,
                                            value: callable,
                                            contract,
                                        },
                                    )
                                    .ok()
                                });
                        let Some(possibilities) = resolved else {
                            mark_unknown_all(
                                i,
                                &mut may_diverge,
                                &mut may_suspend,
                                &mut may_block,
                                &mut all_crashes,
                                &mut all_invokes,
                            );
                            continue;
                        };
                        if !possibilities.inputs.is_empty() {
                            invokes_any_parameter[i] = true;
                        }
                        for desc_id in &possibilities.descriptors {
                            let Some(desc) = module.execution.callables.descriptor(*desc_id) else {
                                mark_unknown_all(
                                    i,
                                    &mut may_diverge,
                                    &mut may_suspend,
                                    &mut may_block,
                                    &mut all_crashes,
                                    &mut all_invokes,
                                );
                                continue;
                            };
                            if let Some(ci) = index(desc.machine)
                                && ci != i
                            {
                                raw_rev_edges.push((ci, i, PropEdgeKind::SelectedDescriptor));
                            }
                        }
                        for contract_id in possibilities
                            .inputs
                            .iter()
                            .map(|inp| inp.contract)
                            .chain(possibilities.unresolved_ceilings.iter().copied())
                        {
                            match module.execution.callables.contract(contract_id) {
                                Some(row) => apply_static_envelope(
                                    &row.envelope,
                                    i,
                                    &mut may_diverge,
                                    &mut may_suspend,
                                    &mut may_block,
                                    &mut invokes_any_service,
                                    &mut invokes_any_parameter,
                                ),
                                None => mark_unknown_all(
                                    i,
                                    &mut may_diverge,
                                    &mut may_suspend,
                                    &mut may_block,
                                    &mut all_crashes,
                                    &mut all_invokes,
                                ),
                            }
                        }
                    }
                }
            }
        }

        // Propagate monotone least fixed points along reverse call-graph edges
        // via a worklist until quiescence.
        if !raw_rev_edges.is_empty() {
            if raw_rev_edges.len() > 1 {
                raw_rev_edges.sort_unstable();
                raw_rev_edges.dedup();
            }
            let mut rev_offsets = vec![0usize; n + 1];
            for &(callee, _, _) in &raw_rev_edges {
                rev_offsets[callee + 1] += 1;
            }
            for i in 0..n {
                rev_offsets[i + 1] += rev_offsets[i];
            }
            let rev_edges: Vec<(usize, PropEdgeKind)> = raw_rev_edges
                .into_iter()
                .map(|(_, caller, kind)| (caller, kind))
                .collect();

            let mut in_worklist = vec![false; n];
            let mut worklist = Vec::new();
            for ci in 0..n {
                if rev_offsets[ci] < rev_offsets[ci + 1]
                    && (may_diverge[ci]
                        || may_suspend[ci]
                        || may_block[ci]
                        || all_crashes[ci]
                        || !crash_causes[ci].is_empty()
                        || all_invokes[ci]
                        || invokes_any_service[ci])
                {
                    in_worklist[ci] = true;
                    worklist.push(ci);
                }
            }

            while let Some(ci) = worklist.pop() {
                in_worklist[ci] = false;
                for &(caller, kind) in &rev_edges[rev_offsets[ci]..rev_offsets[ci + 1]] {
                    let mut changed = false;
                    if all_crashes[ci] && !all_crashes[caller] {
                        all_crashes[caller] = true;
                        changed = true;
                    }
                    if !crash_causes[ci].is_empty()
                        && merge_crash_causes_between(&mut crash_causes, caller, ci)
                    {
                        changed = true;
                    }
                    if kind != PropEdgeKind::CrashOnly {
                        if may_diverge[ci] && !may_diverge[caller] {
                            may_diverge[caller] = true;
                            changed = true;
                        }
                        if may_suspend[ci] && !may_suspend[caller] {
                            may_suspend[caller] = true;
                            changed = true;
                        }
                        if may_block[ci] && !may_block[caller] {
                            may_block[caller] = true;
                            changed = true;
                        }
                        if invokes_any_service[ci] && !invokes_any_service[caller] {
                            invokes_any_service[caller] = true;
                            changed = true;
                        }
                        if kind == PropEdgeKind::Full && all_invokes[ci] && !all_invokes[caller] {
                            all_invokes[caller] = true;
                            changed = true;
                        }
                    }
                    if changed
                        && !in_worklist[caller]
                        && rev_offsets[caller] < rev_offsets[caller + 1]
                    {
                        in_worklist[caller] = true;
                        worklist.push(caller);
                    }
                }
            }
        }

        for i in 0..n {
            if !is_rewritable[i] {
                continue;
            }
            let Some(sym) = machine_symbols[i] else {
                continue;
            };
            let key = symbol_key(sym);
            let local_causes = std::mem::take(&mut crash_causes[i]);
            accum.push((
                key,
                MachineRewriteAccum {
                    symbol: Some(sym),
                    seen_forms: 1,
                    checked_in_generic_form: is_generic_form,
                    may_diverge: may_diverge[i],
                    may_suspend: may_suspend[i],
                    may_block: may_block[i],
                    all_crashes: all_crashes[i],
                    crash_causes: local_causes,
                    all_invokes: all_invokes[i],
                    invokes_any_service: invokes_any_service[i],
                    invokes_any_parameter: invokes_any_parameter[i],
                },
            ));
        }
    }

    if accum.len() > 1 {
        if !accum.is_sorted_by_key(|&(k, _)| k) {
            accum.sort_unstable_by_key(|&(k, _)| k);
        }
        let mut write = 0usize;
        for read in 1..accum.len() {
            if accum[write].0 == accum[read].0 {
                let (head, tail) = accum.split_at_mut(read);
                let dst = &mut head[write].1;
                let src = &tail[0].1;
                dst.seen_forms += src.seen_forms;
                dst.checked_in_generic_form |= src.checked_in_generic_form;
                dst.may_diverge |= src.may_diverge;
                dst.may_suspend |= src.may_suspend;
                dst.may_block |= src.may_block;
                dst.all_crashes |= src.all_crashes;
                for &cause in &src.crash_causes {
                    insert_crash_cause(&mut dst.crash_causes, cause);
                }
                dst.all_invokes |= src.all_invokes;
                dst.invokes_any_service |= src.invokes_any_service;
                dst.invokes_any_parameter |= src.invokes_any_parameter;
            } else {
                write += 1;
                if write != read {
                    accum.swap(write, read);
                }
            }
        }
        accum.truncate(write + 1);
    }

    // Emit concrete findings for every eligible private checked machine.
    for (_, acc) in accum {
        let Some(sym) = acc.symbol else {
            continue;
        };
        if acc.seen_forms == 0 {
            continue;
        }
        let Some(decl) = typed.machine_by_symbol(sym) else {
            continue;
        };
        if decl.has_specialization_parameters() && !acc.checked_in_generic_form {
            continue;
        }
        let Some(decl_span) = typed.symbols.symbol_source_span(sym) else {
            continue;
        };
        let Some((_, path)) = writable_source_get(writable_sources, decl_span.source_id.0) else {
            continue;
        };

        // Rule 2: `redundant-terminates`
        if query.redundant_terminates
            && !acc.may_diverge
            && decl.termination_plan.implementation_witness.is_none()
            && !matches!(
                decl.termination_plan.interface,
                TerminationInterface::Published(TerminationGuarantee::Terminates { .. })
            )
        {
            findings.push(SourceRewriteFinding {
                source_id: decl_span.source_id,
                path: path.clone(),
                kind: SourceRewriteFindingKind::MachineTerminatesOptOut {
                    machine_span: decl_span.span,
                },
                description: format!(
                    "remove unnecessary `terminates?` on private machine `{}`",
                    decl.name.as_str()
                ),
            });
        }

        // Rule 3: `redundant-effect-clauses`
        if query.redundant_effect_clauses {
            if decl.suspends
                && decl.suspend_modality == OperationalModality::May
                && !acc.may_suspend
            {
                let mut emitted = false;
                for kw_span in &decl.suspends_keyword_source_spans {
                    if let Some((_, kw_path)) =
                        writable_source_get(writable_sources, kw_span.source_id.0)
                    {
                        emitted = true;
                        findings.push(SourceRewriteFinding {
                            source_id: kw_span.source_id,
                            path: kw_path.clone(),
                            kind: SourceRewriteFindingKind::MachineSuspendsOptOut {
                                keyword_span: kw_span.span,
                            },
                            description: format!(
                                "remove unnecessary `suspends?` on private machine `{}`",
                                decl.name.as_str()
                            ),
                        });
                    }
                }
                if emitted {
                    stripped_effects.insert_suspend(symbol_key(sym));
                }
            }
            if decl.blocks && decl.block_modality == OperationalModality::May && !acc.may_block {
                let mut emitted = false;
                for kw_span in &decl.blocks_keyword_source_spans {
                    if let Some((_, kw_path)) =
                        writable_source_get(writable_sources, kw_span.source_id.0)
                    {
                        emitted = true;
                        findings.push(SourceRewriteFinding {
                            source_id: kw_span.source_id,
                            path: kw_path.clone(),
                            kind: SourceRewriteFindingKind::MachineBlocksOptOut {
                                keyword_span: kw_span.span,
                            },
                            description: format!(
                                "remove unnecessary `blocks?` on private machine `{}`",
                                decl.name.as_str()
                            ),
                        });
                    }
                }
                if emitted {
                    stripped_effects.insert_block(symbol_key(sym));
                }
            }
            if !acc.all_crashes {
                for contract in typed.signature_contracts.span_or_empty(decl.contracts) {
                    if let SignatureContractKind::Crashes {
                        cause,
                        modality: OperationalModality::May,
                    } = contract.kind
                        && acc.crash_causes.binary_search(&cause).is_err()
                        && let Some(kw_span) = contract.keyword_source_span
                        && let Some((_, kw_path)) =
                            writable_source_get(writable_sources, kw_span.source_id.0)
                    {
                        findings.push(SourceRewriteFinding {
                            source_id: kw_span.source_id,
                            path: kw_path.clone(),
                            kind: SourceRewriteFindingKind::MachineCrashesOptOut {
                                keyword_span: kw_span.span,
                            },
                            description: format!(
                                "remove unnecessary `crashes? {cause:?}` on private machine `{}`",
                                decl.name.as_str()
                            ),
                        });
                    }
                }
            }
        }

        // Rule 4: `redundant-invokes`
        if query.redundant_invokes && !acc.all_invokes && !decl.invokes.is_empty() {
            for inv in typed.signature_invokes.span_or_empty(decl.invokes) {
                let needed = match inv.target {
                    AuthoredInvocationTarget::Parameter { .. } => acc.invokes_any_parameter,
                    AuthoredInvocationTarget::Service(_)
                    | AuthoredInvocationTarget::AppliedService(_) => {
                        // Conservative when any synchronous service invocation exists;
                        // provably redundant when the machine invokes no services at all.
                        acc.invokes_any_service
                    }
                    AuthoredInvocationTarget::Unresolved | AuthoredInvocationTarget::Undeclared => {
                        true
                    }
                };
                if !needed
                    && let Some((_, inv_path)) =
                        writable_source_get(writable_sources, inv.source_span.source_id.0)
                {
                    findings.push(SourceRewriteFinding {
                        source_id: inv.source_span.source_id,
                        path: inv_path.clone(),
                        kind: SourceRewriteFindingKind::MachineInvokesClause {
                            clause_span: inv.source_span.span,
                        },
                        description: format!(
                            "remove unnecessary `invokes {}` on private machine `{}`",
                            inv.as_str(),
                            decl.name.as_str()
                        ),
                    });
                }
            }
        }
    }
    stripped_effects
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn remap_span_shifts_prior_edits_and_refuses_overlap() {
        let edits = [(2, 5, 1), (10, 12, 6)];
        assert_eq!(
            remap_span_with_edits(Span::new(6, 9), &edits),
            Ok(Span::new(4, 7))
        );
        assert_eq!(
            remap_span_with_edits(Span::new(15, 20), &edits),
            Ok(Span::new(17, 22))
        );
        assert!(remap_span_with_edits(Span::new(4, 8), &edits).is_err());
    }

    #[test]
    fn call_marker_strip_fails_closed_for_unchecked_generic_templates() {
        let unchecked_generic = CallSiteAccum {
            has_suspend: true,
            has_block: true,
            needs_suspend: false,
            needs_block: false,
            in_generic_template: true,
            checked_in_generic_form: false,
        };
        assert_eq!(decide_call_marker_strip(&unchecked_generic), None);

        let checked_generic = CallSiteAccum {
            checked_in_generic_form: true,
            needs_block: true,
            ..unchecked_generic
        };
        assert_eq!(
            decide_call_marker_strip(&checked_generic),
            Some((true, false))
        );
    }

    #[test]
    fn stripped_effects_and_between_merges_deduplicate_without_self_clobber() {
        let mut stripped = StrippedEffects::default();
        stripped.insert_suspend((4, 1));
        stripped.insert_suspend((2, 3));
        stripped.insert_suspend((4, 1));
        for key_index in 0u32..24u32 {
            stripped.insert_suspend((100 + key_index, key_index % 5));
        }
        assert!(stripped.has_suspend((2, 3)));
        assert!(stripped.has_suspend((4, 1)));
        assert!(stripped.has_suspend((123, 3)));
        assert!(!stripped.has_suspend((124, 0)));
        assert!(!stripped.has_block((4, 1)));

        let mut causes = vec![
            vec![CrashCause::Trap],
            vec![CrashCause::Trap, CrashCause::Abort],
        ];
        assert!(!merge_crash_causes_between(&mut causes, 0, 0));
        assert!(merge_crash_causes_between(&mut causes, 0, 1));
        assert!(!merge_crash_causes_between(&mut causes, 0, 1));
        assert_eq!(causes[0], vec![CrashCause::Trap, CrashCause::Abort]);
    }

    #[test]
    fn side_table_rewrite_analysis_detects_redundant_effect_clause_without_typed_trees() {
        let source_text = "\
machine pure_helper(value: u64) -> u64 blocks? {
    value +% 1
}

machine main() -> u64 blocks? {
    blocks? pure_helper(41)
}
";
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add_checked_instance(
                PathBuf::from("rewrite_side_table/main.omg"),
                source_text,
                PathBuf::from("rewrite_side_table"),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let parsed =
            crate::ParsedStageSources::parse(Arc::new(sources), vec![source_id], Vec::new())
                .expect("parse rewrite side-table fixture");

        let analysis = analyze_source_rewrites_from_side_tables(
            &parsed,
            SourceRewriteQuery {
                redundant_effect_clauses: true,
                ..Default::default()
            },
            Path::new("rewrite_side_table"),
            &mut CompileTimings::default(),
        )
        .expect("analyze rewrites via side tables");

        assert!(
            analysis.findings.iter().any(|finding| {
                matches!(
                    finding.kind,
                    SourceRewriteFindingKind::MachineBlocksOptOut { .. }
                ) && finding.description.contains("pure_helper")
            }),
            "must detect redundant blocks? on pure_helper: {:?}",
            analysis.findings
        );
    }

    #[test]
    fn side_table_rewrite_analysis_handles_redundant_terminates_and_preserves_non_leaf_machines() {
        let source_text = "\
machine leaf_opt_out(value: u64) -> u64 terminates? {
    value +% 1u64
}

machine caller_opt_out(value: u64) -> u64 terminates? {
    leaf_opt_out(value)
}

machine main() -> u64 terminates? {
    caller_opt_out(41u64)
}
";
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add_checked_instance(
                PathBuf::from("rewrite_term/main.omg"),
                source_text,
                PathBuf::from("rewrite_term"),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let parsed =
            crate::ParsedStageSources::parse(Arc::new(sources), vec![source_id], Vec::new())
                .expect("parse terminates rewrite fixture");

        let analysis = analyze_source_rewrites_from_side_tables(
            &parsed,
            SourceRewriteQuery {
                redundant_terminates: true,
                ..Default::default()
            },
            Path::new("rewrite_term"),
            &mut CompileTimings::default(),
        )
        .expect("analyze redundant terminates via side tables");

        assert!(
            analysis.findings.iter().any(|finding| {
                matches!(
                    finding.kind,
                    SourceRewriteFindingKind::MachineTerminatesOptOut { .. }
                ) && finding.description.contains("leaf_opt_out")
            }),
            "pure leaf terminates? must be flagged: {:?}",
            analysis.findings
        );
        // Fail-closed negative twin: machines with calls must NOT be flagged.
        assert!(
            !analysis
                .findings
                .iter()
                .any(|finding| finding.description.contains("caller_opt_out")),
            "calling machine must fail closed and not be flagged: {:?}",
            analysis.findings
        );
    }
}
