// Runs checked semantic analysis and in-memory staged rechecks for `omega source rewrite` over writable Base-stratum user files.

use crate::compile_product::ProductPolicyInputs;
use crate::{CompileTimings, StageSource};
use diagnostics::Diagnostic;
use language_core::{CallOperationalAcknowledgementOrigin, OperationalModality};
use semantic_vocabulary::CrashCause;
use source_admission::{RetainedDeclaration, SourceFile, SourceOrigin, SourceResolutionStratum};
use source_declarations::declaration_selection::{
    ExecutedEnumExclusion, ExecutedNativeBinding, ExecutedNativeExport, ExecutedProductSelection,
    ProductDeclarationRequest, ProductEntryBinding, RootBindingSelection,
};
use source_text::{SourceId, SourceSpan, Span};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use terminal_psi::{OperationKind, TerminalMachine, TerminalModule, Terminator, direct_call_parts};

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
    analyze_source_rewrites_from_side_tables(&source.parsed, query, writable_root, timings)
}

/// Staged edited source bytes plus sorted non-overlapping byte-range edits
/// `(old_start, old_end, replacement_len)` used to remap retained declaration
/// anchors during in-memory staged recheck.
#[derive(Debug, Clone)]
pub struct StagedSourceOverride {
    pub source_id: SourceId,
    pub updated_source: Arc<str>,
    pub edit_deltas: Vec<(usize, usize, usize)>, // Must be sorted and non-overlapping `(old_start, old_end, replacement_len)`.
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

    let mut remapped_formations = source.product.native_bindings.formations.to_vec();
    for formation in &mut remapped_formations {
        formation.request = remap_request(&formation.request).map_err(make_err)?;
        formation.author = remap_source_span(formation.author).map_err(make_err)?;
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
    staged.product.native_bindings.formations = &remapped_formations;
    staged.product.policy = ProductPolicyInputs {
        activation_owner: staged.product.policy.activation_owner,
        activation_scope: staged.product.policy.activation_scope,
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
struct CheckedMachineEffects {
    may_not_terminate: Vec<bool>,
    may_suspend: Vec<bool>,
    may_block: Vec<bool>,
    crashes_all: Vec<bool>,
    crash_causes: Vec<Vec<CrashCause>>,
}

fn machine_cfg_has_cycle(machine: &TerminalMachine) -> bool {
    let block_count = machine.blocks.len();
    if block_count == 0 {
        return false;
    }
    let mut visit_state = vec![0u8; block_count];
    let mut stack: Vec<(usize, usize, Vec<usize>)> = Vec::new();
    for start_index in 0..block_count {
        if visit_state[start_index] != 0 {
            continue;
        }
        visit_state[start_index] = 1;
        let initial_targets: Vec<usize> = machine.blocks[start_index]
            .terminator
            .successor_targets()
            .into_iter()
            .filter_map(|target_id| {
                machine
                    .blocks
                    .iter()
                    .position(|block| block.id == target_id)
            })
            .collect();
        stack.push((start_index, 0, initial_targets));
        while let Some((block_index, edge_cursor, targets)) = stack.last_mut() {
            if *edge_cursor < targets.len() {
                let next_block = targets[*edge_cursor];
                *edge_cursor += 1;
                if visit_state[next_block] == 1 {
                    return true;
                }
                if visit_state[next_block] == 0 {
                    visit_state[next_block] = 1;
                    let next_targets: Vec<usize> = machine.blocks[next_block]
                        .terminator
                        .successor_targets()
                        .into_iter()
                        .filter_map(|target_id| {
                            machine
                                .blocks
                                .iter()
                                .position(|block| block.id == target_id)
                        })
                        .collect();
                    stack.push((next_block, 0, next_targets));
                }
            } else {
                visit_state[*block_index] = 2;
                stack.pop();
            }
        }
    }
    false
}

fn analyze_checked_machine_effects(module: &TerminalModule) -> CheckedMachineEffects {
    let machine_count = module.machines.len();
    let mut direct_callees: Vec<Vec<usize>> = vec![Vec::new(); machine_count];
    let mut may_not_terminate = vec![false; machine_count];
    let mut may_suspend = vec![false; machine_count];
    let mut may_block = vec![false; machine_count];
    let mut crashes_all = vec![false; machine_count];
    let mut crash_causes: Vec<Vec<CrashCause>> = vec![Vec::new(); machine_count];

    for (slot, machine) in module.machines.iter().enumerate() {
        let mut has_opaque_call = false;
        for block in &machine.blocks {
            for operation in &block.operations {
                if let Some(call_parts) = direct_call_parts(&operation.kind) {
                    if let Some(callee_slot) = module.machine_position(call_parts.callee) {
                        if !direct_callees[slot].contains(&callee_slot) {
                            direct_callees[slot].push(callee_slot);
                        }
                    } else {
                        has_opaque_call = true;
                    }
                } else {
                    if operation.suspension_crossing.is_some() {
                        may_suspend[slot] = true;
                    }
                    match &operation.kind {
                        OperationKind::CallMachine { .. } | OperationKind::BoundaryCall { .. } => {
                            has_opaque_call = true;
                        }
                        OperationKind::TrappingInteger { .. }
                            if !crash_causes[slot].contains(&CrashCause::Trap) =>
                        {
                            crash_causes[slot].push(CrashCause::Trap);
                        }
                        _ => {}
                    }
                }
            }
            match &block.terminator {
                Terminator::InvokeNoNormal { callee, .. } => {
                    if let Some(callee_slot) = module.machine_position(*callee) {
                        if !direct_callees[slot].contains(&callee_slot) {
                            direct_callees[slot].push(callee_slot);
                        }
                    } else {
                        has_opaque_call = true;
                    }
                }
                Terminator::ExternalCompletion { .. } | Terminator::PrivilegeExit { .. } => {
                    has_opaque_call = true;
                }
                Terminator::Crash { cause, .. } if !crash_causes[slot].contains(cause) => {
                    crash_causes[slot].push(*cause);
                }
                _ => {}
            }
        }
        if has_opaque_call {
            may_not_terminate[slot] = true;
            may_suspend[slot] = true;
            may_block[slot] = true;
            crashes_all[slot] = true;
        }
        if machine.ranked_scc.is_none() && machine_cfg_has_cycle(machine) {
            may_not_terminate[slot] = true;
        }
    }

    // Mark any machine belonging to an unranked call-graph cycle as potentially non-terminating.
    let mut visited = vec![false; machine_count];
    let mut worklist = Vec::new();
    for start_slot in 0..machine_count {
        if may_not_terminate[start_slot] || module.machines[start_slot].ranked_scc.is_some() {
            continue;
        }
        visited.fill(false);
        worklist.clear();
        for &callee_slot in &direct_callees[start_slot] {
            if callee_slot == start_slot {
                may_not_terminate[start_slot] = true;
                break;
            }
            if !visited[callee_slot] {
                visited[callee_slot] = true;
                worklist.push(callee_slot);
            }
        }
        while !may_not_terminate[start_slot]
            && let Some(current_slot) = worklist.pop()
        {
            for &next_slot in &direct_callees[current_slot] {
                if next_slot == start_slot {
                    may_not_terminate[start_slot] = true;
                    break;
                }
                if !visited[next_slot] {
                    visited[next_slot] = true;
                    worklist.push(next_slot);
                }
            }
        }
    }

    // Propagate non-termination and operational effects backwards along direct call edges.
    let mut changed = true;
    while changed {
        changed = false;
        for caller_slot in 0..machine_count {
            for &callee_slot in &direct_callees[caller_slot] {
                if may_not_terminate[callee_slot] && !may_not_terminate[caller_slot] {
                    may_not_terminate[caller_slot] = true;
                    changed = true;
                }
                if may_suspend[callee_slot] && !may_suspend[caller_slot] {
                    may_suspend[caller_slot] = true;
                    changed = true;
                }
                if may_block[callee_slot] && !may_block[caller_slot] {
                    may_block[caller_slot] = true;
                    changed = true;
                }
                if crashes_all[callee_slot] && !crashes_all[caller_slot] {
                    crashes_all[caller_slot] = true;
                    changed = true;
                }
                if !crashes_all[caller_slot] {
                    let callee_causes = crash_causes[callee_slot].clone();
                    for cause in callee_causes {
                        if !crash_causes[caller_slot].contains(&cause) {
                            crash_causes[caller_slot].push(cause);
                            changed = true;
                        }
                    }
                }
            }
        }
    }

    CheckedMachineEffects {
        may_not_terminate,
        may_suspend,
        may_block,
        crashes_all,
        crash_causes,
    }
}

pub fn analyze_source_rewrites_from_side_tables(
    parsed: &crate::ParsedStageSources,
    query: SourceRewriteQuery,
    writable_root: &Path,
    timings: &mut CompileTimings,
) -> Result<SourceRewriteAnalysis, Vec<Diagnostic>> {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::item::{CapabilityContractKind, Item};
    use syntax_trees::types::TypeReferenceNode;
    use syntax_trees::visit::visit_machine_expressions;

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
    let user_entry_name = syntax.roots.items.iter().find_map(|&handle| {
        let Item::Machine(machine) = syntax.root_item(handle) else {
            return None;
        };
        let file = parsed.files.get(machine.name.source_span().source_id)?;
        if file.origin != SourceOrigin::User
            || file.resolution_stratum != SourceResolutionStratum::Base
        {
            return None;
        }
        let name = machine.name.as_str(&syntax);
        (name == "main").then(|| name.to_owned())
    });
    if let Some(entry_name) = user_entry_name {
        request.entry_machine_name = Some(entry_name);
    }

    let checked = crate::driver::side_table_pipeline::check_syntax_via_side_tables(request)?;
    let module = &checked.checked.program().elaboration().module;
    let names = &checked.checked.program().elaboration().names;
    let effects = analyze_checked_machine_effects(module);

    let matches_target_name = |candidate: &str, target_name: &str| -> bool {
        let without_id = candidate
            .split_once('@')
            .map_or(candidate, |(head, _)| head);
        let short_name = without_id
            .rsplit_once("::")
            .map_or(without_id, |(_, tail)| tail);
        short_name == target_name
    };

    let find_unique_machine_slot = |target_name: &str| -> Option<usize> {
        let mut matched_slot = None;
        for (slot, term_machine) in module.machines.iter().enumerate() {
            let name_matches = names
                .get(term_machine.id)
                .is_some_and(|row| matches_target_name(row.machine.as_str(), target_name))
                || term_machine
                    .contract
                    .declaration
                    .as_ref()
                    .and_then(|declaration| module.identities.text(declaration.callable))
                    .is_some_and(|callable| matches_target_name(callable, target_name));
            if name_matches {
                if matched_slot.is_some() {
                    return None;
                }
                matched_slot = Some(slot);
            }
        }
        matched_slot
    };

    let writable_root =
        std::fs::canonicalize(writable_root).unwrap_or_else(|_| writable_root.to_path_buf());
    let mut findings = Vec::new();
    let mut snapshots = Vec::new();
    let mut seen_snapshot_ids = Vec::new();

    if query.redundant_effect_clauses
        || query.redundant_terminates
        || query.redundant_call_markers
        || query.redundant_invokes
    {
        for &handle in &syntax.roots.items {
            let Item::Machine(machine) = syntax.root_item(handle) else {
                continue;
            };
            if machine.boundary || machine.bodyless {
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

            if query.redundant_call_markers {
                visit_machine_expressions(&syntax, machine, None, &|_| None, &mut |expr_handle| {
                    let ExpressionNode::Call(call) = syntax.expressions.expression(expr_handle)
                    else {
                        return;
                    };
                    let acknowledgement = call.operational_acknowledgement;
                    if acknowledgement.origin != CallOperationalAcknowledgementOrigin::Source
                        || !acknowledgement.has_waiting_acknowledgement()
                        || call.receiver.is_valid()
                    {
                        return;
                    }
                    let callee_name = call.target.as_str(&syntax);
                    let Some(callee_slot) = find_unique_machine_slot(callee_name) else {
                        return;
                    };
                    let strip_suspend = acknowledgement.suspend_modality.is_possible()
                        && !effects.may_suspend[callee_slot];
                    let strip_block = acknowledgement.block_modality.is_possible()
                        && !effects.may_block[callee_slot];
                    if strip_suspend || strip_block {
                        let call_source_span = call.target.source_span();
                        findings.push(SourceRewriteFinding {
                            source_id: call_source_span.source_id,
                            path: file.path.clone(),
                            kind: SourceRewriteFindingKind::CallMarker {
                                call_span: call_source_span.span,
                                strip_suspend,
                                strip_block,
                            },
                            description: format!(
                                "remove redundant call acknowledgement on `{callee_name}`"
                            ),
                        });
                    }
                });
            }

            if can_rewrite_machine_clauses(&syntax, machine) {
                let checked_slot = find_unique_machine_slot(machine_name);
                let is_call_free_leaf = syntax_machine_is_call_free_leaf(&syntax, machine);

                if query.redundant_terminates
                    && !machine.terminates_guarantee
                    && machine.type_parameters.count() == 0
                {
                    let provably_terminates = match checked_slot {
                        Some(slot) => !effects.may_not_terminate[slot],
                        None => {
                            syntax.items.state_handles(machine.states).len() <= 1
                                && is_call_free_leaf
                        }
                    };
                    if provably_terminates {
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
                }

                if query.redundant_effect_clauses {
                    let machine_may_suspend = match checked_slot {
                        Some(slot) => effects.may_suspend[slot],
                        None => !is_call_free_leaf,
                    };
                    let machine_may_block = match checked_slot {
                        Some(slot) => effects.may_block[slot],
                        None => !is_call_free_leaf,
                    };
                    if machine.suspends
                        && machine.suspend_modality == OperationalModality::May
                        && !machine_may_suspend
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
                    if machine.blocks
                        && machine.block_modality == OperationalModality::May
                        && !machine_may_block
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
                    for contract in syntax.items.capability_contracts(machine.contracts) {
                        if let CapabilityContractKind::Crashes {
                            cause,
                            modality: OperationalModality::May,
                        } = contract.kind
                        {
                            let cause_reachable = match checked_slot {
                                Some(slot) => {
                                    effects.crashes_all[slot]
                                        || effects.crash_causes[slot].contains(&cause)
                                }
                                None => !is_call_free_leaf,
                            };
                            if !cause_reachable && let Some(kw_span) = contract.keyword_source_span
                            {
                                findings.push(SourceRewriteFinding {
                                    source_id: kw_span.source_id,
                                    path: file.path.clone(),
                                    kind: SourceRewriteFindingKind::MachineCrashesOptOut {
                                        keyword_span: kw_span.span,
                                    },
                                    description: format!(
                                        "private machine `{machine_name}` declares `crashes? {cause:?}` but never crashes with `{cause:?}`"
                                    ),
                                });
                            }
                        }
                    }
                }

                if query.redundant_invokes && !machine.invokes.is_empty() {
                    for &invoke_handle in syntax
                        .type_references
                        .type_reference_handles(machine.invokes)
                    {
                        let TypeReferenceNode::Named(handler_ident) =
                            syntax.type_references.type_reference(invoke_handle)
                        else {
                            continue;
                        };
                        let handler_name = handler_ident.as_str(&syntax);
                        let mut handler_referenced = false;
                        visit_machine_expressions(
                            &syntax,
                            machine,
                            None,
                            &|_| None,
                            &mut |expr_handle| {
                                if handler_referenced {
                                    return;
                                }
                                match syntax.expressions.expression(expr_handle) {
                                    ExpressionNode::Name { members, .. }
                                        if syntax
                                            .expressions
                                            .identifier_path_members(*members)
                                            .iter()
                                            .any(|ident| ident.as_str(&syntax) == handler_name) =>
                                    {
                                        handler_referenced = true;
                                    }
                                    ExpressionNode::Call(call)
                                        if call.target.as_str(&syntax) == handler_name =>
                                    {
                                        handler_referenced = true;
                                    }
                                    _ => {}
                                }
                            },
                        );
                        if !handler_referenced {
                            let handler_span = handler_ident.source_span();
                            findings.push(SourceRewriteFinding {
                                source_id: handler_span.source_id,
                                path: file.path.clone(),
                                kind: SourceRewriteFindingKind::MachineInvokesClause {
                                    clause_span: handler_span.span,
                                },
                                description: format!(
                                    "private machine `{machine_name}` declares `invokes {handler_name}` but never invokes `{handler_name}`"
                                ),
                            });
                        }
                    }
                }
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

// A call marker belongs to its expression. Only the machine-clause rules
// require a private Omega body with no conformance contract.
fn can_rewrite_machine_clauses(
    syntax: &syntax_trees::SyntaxTrees,
    machine: &syntax_trees::item::Machine,
) -> bool {
    use syntax_trees::statement::StatementNode;

    if machine.is_public
        || machine.boundary
        || machine.bodyless
        || !machine.satisfies.is_empty()
        || !machine.default_body_trait.as_str(syntax).is_empty()
    {
        return false;
    }
    let Some(&entry) = syntax.items.state_handles(machine.states).first() else {
        return false;
    };
    // The assembly parser stores the entire graph as one entry statement.
    let statements = syntax
        .items
        .statements(syntax.items.state(entry).statements);
    !matches!(
        statements
            .first()
            .map(|&handle| syntax.statements.statement(handle)),
        Some(StatementNode::AuthoredAssembly(_) | StatementNode::Assembly(_))
    )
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

// `edits` is sorted and non-overlapping: prior edits shift both endpoints,
// later edits terminate the scan, and any overlap fails closed so retained
// declaration anchors cannot drift silently.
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

#[cfg(test)]
mod tests {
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

    /// Resolve `[may_suspend, may_block]` for one checked call. Fails closed
    /// (`[true, true]`) if any target contract is unknown or unresolved.
    fn insert_crash_cause(causes: &mut Vec<CrashCause>, cause: CrashCause) -> bool {
        if let Some(&last) = causes.last() {
            match last.cmp(&cause) {
                std::cmp::Ordering::Less => {
                    causes.push(cause);
                    true
                }
                std::cmp::Ordering::Equal => false,
                std::cmp::Ordering::Greater => {
                    match causes[..causes.len() - 1].binary_search(&cause) {
                        Ok(_) => false,
                        Err(pos) => {
                            causes.insert(pos, cause);
                            true
                        }
                    }
                }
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

    fn analyze_fixture(source: &str, query: SourceRewriteQuery) -> SourceRewriteAnalysis {
        let root = Path::new("rewrite_side_table");
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add_checked_instance(
                root.join("main.omg"),
                source,
                root.to_owned(),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let parsed =
            crate::ParsedStageSources::parse(Arc::new(sources), vec![source_id], Vec::new())
                .expect("parse rewrite fixture");
        analyze_source_rewrites_from_side_tables(
            &parsed,
            query,
            root,
            &mut CompileTimings::default(),
        )
        .expect("analyze rewrites via side tables")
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
        let analysis = analyze_fixture(
            source_text,
            SourceRewriteQuery {
                redundant_effect_clauses: true,
                ..Default::default()
            },
        );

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
    fn machine_clauses_preserve_conformance_and_public_contracts() {
        let source = "\
trait Checks {
    machine check() blocks?;
}
machine implementation() satisfies Checks::check blocks? { }
public machine exported() blocks? { }
machine helper() blocks? { }
machine main() { }
";
        let analysis = analyze_fixture(
            source,
            SourceRewriteQuery {
                redundant_effect_clauses: true,
                ..Default::default()
            },
        );

        assert_eq!(analysis.findings.len(), 1, "{:?}", analysis.findings);
        let SourceRewriteFindingKind::MachineBlocksOptOut { keyword_span } =
            analysis.findings[0].kind
        else {
            panic!("only the private helper has a removable clause");
        };
        assert_eq!(keyword_span.start, source.rfind("blocks?").unwrap());
    }

    #[test]
    fn side_table_rewrite_analysis_handles_redundant_terminates_and_preserves_cyclic_machines() {
        let source_text = "\
machine leaf_opt_out(value: u64) -> u64 terminates? {
    value +% 1u64
}

machine caller_opt_out(value: u64) -> u64 terminates? {
    leaf_opt_out(value)
}

machine spin_opt_out(value: u64) -> u64 terminates? {
    transition value == 0u64 {
        true -> 0u64,
        _ -> spin_opt_out(value)
    }
}

machine main() -> u64 terminates? {
    let first: u64 = caller_opt_out(41u64);
    let _second: u64 = spin_opt_out(0u64);
    first
}
";
        let analysis = analyze_fixture(
            source_text,
            SourceRewriteQuery {
                redundant_terminates: true,
                ..Default::default()
            },
        );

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
        assert!(
            analysis.findings.iter().any(|finding| {
                matches!(
                    finding.kind,
                    SourceRewriteFindingKind::MachineTerminatesOptOut { .. }
                ) && finding.description.contains("caller_opt_out")
            }),
            "acyclic calling machine terminates? must be flagged: {:?}",
            analysis.findings
        );
        // Fail-closed negative twin: cyclic machines must NOT be flagged.
        assert!(
            !analysis
                .findings
                .iter()
                .any(|finding| finding.description.contains("spin_opt_out")),
            "cyclic machine must fail closed and not be flagged: {:?}",
            analysis.findings
        );
    }
}
