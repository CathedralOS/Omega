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
use std::path::Path;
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
    pub path: Box<Path>,
    pub kind: SourceRewriteFindingKind,
    pub description: Box<str>,
}

/// Captured original text for a writable source file observed during analysis.
#[derive(Debug, Clone)]
pub struct SourceRewriteSnapshot {
    pub source_id: SourceId,
    pub path: Box<Path>,
    pub source: source_files::SlabStr,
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
    use semantic_vocabulary::InvocationSite;
    use syntax_trees::item::Item;

    let compiled = crate::compile_product::compile_product_via_side_tables(&source, None, timings)?;
    let checked = compiled.summary.closure().elaboration();
    let module = compiled.summary.module();
    let mut parsed = Arc::unwrap_or_clone(source.parsed);
    let mut source_items = parsed.syntax.take_selected_items(&parsed.files)?;
    parsed
        .syntax
        .materialize_deferred(&parsed.files, &mut source_items, timings)?;
    let syntax = Arc::unwrap_or_clone(parsed.syntax.trees);

    // A spelling can name different machines in different files. Keep the
    // checked declaration site and the invoked machine at each call site.
    let mut declarations = MachineSites::default();
    let mut calls = MachineSites::default();
    for (slot, machine) in module.machines.iter().enumerate() {
        if let Some(span) = checked.names.get(machine.id).and_then(|row| row.declared) {
            declarations.record(span, slot);
        }
        if !query.redundant_call_markers {
            continue;
        }
        let Some(sources) = checked.sources.get(machine.id) else {
            continue;
        };
        for call in machine.module_invocations() {
            if call.inputs.required_contract.is_some() {
                continue;
            }
            let origin = match call.site {
                InvocationSite::Operation(operation) => sources.operations.get(operation),
                InvocationSite::ExternalCompletion(edge) | InvocationSite::InvokeNoNormal(edge) => {
                    sources.edges.get(edge)
                }
                InvocationSite::Cleanup { .. } => None,
            };
            if let Some(span) = origin.and_then(|row| row.authored_span())
                && let Some(callee) = module.machine_position(call.inputs.callee)
            {
                calls.record(span, callee);
            }
        }
    }
    declarations.finish();
    calls.finish();

    let writable_root =
        std::fs::canonicalize(writable_root).unwrap_or_else(|_| writable_root.to_path_buf());
    let mut findings = Vec::new();
    let mut snapshots = Vec::new();
    let mut writable_sources = vec![false; parsed.files.len()];
    let clauses_selected =
        query.redundant_effect_clauses || query.redundant_terminates || query.redundant_invokes;
    let mut editable_headers = Vec::with_capacity(if clauses_selected {
        syntax.roots.items.len()
    } else {
        0
    });
    // The least fixed point may narrow only an editable opt-out. All
    // other contracts remain requirements for callers, including those
    // in other files or declared after their uses.
    let mut effects: Vec<_> = module
        .machines
        .iter()
        .map(MachineEffects::published_waits)
        .collect();

    if clauses_selected || query.redundant_call_markers {
        for &handle in &syntax.roots.items {
            let Item::Machine(machine) = syntax.root_item(handle) else {
                continue;
            };
            if machine.boundary || machine.bodyless {
                continue;
            }
            let source_span = machine.name.source_span();
            let Some(file) = parsed.files.get(source_span.source_id) else {
                continue;
            };
            if file.origin != SourceOrigin::User
                || file.resolution_stratum != SourceResolutionStratum::Base
            {
                continue;
            }
            if !writable_sources[source_span.source_id.0] {
                let file_canonical =
                    std::fs::canonicalize(&file.path).unwrap_or_else(|_| file.path.to_path_buf());
                if !file_canonical.starts_with(&writable_root)
                    && !file.path.starts_with(&writable_root)
                {
                    continue;
                }
                writable_sources[source_span.source_id.0] = true;
                snapshots.push(SourceRewriteSnapshot {
                    source_id: file.source_id,
                    path: file.path.clone(),
                    source: file.source.clone(),
                });
            }

            if clauses_selected && can_rewrite_machine_clauses(&syntax, machine) {
                let checked_slot = declarations.slot(source_span);
                if query.redundant_effect_clauses
                    && let Some(slot) = checked_slot
                {
                    effects[slot].exclude_editable_waits(machine);
                }
                editable_headers.push((machine, file, checked_slot));
            }
        }
    }

    propagate_machine_effects(module, &mut effects);
    for (machine, file, checked_slot) in editable_headers {
        collect_clause_findings(
            &syntax,
            machine,
            file,
            query,
            checked_slot.map(|slot| effects[slot]),
            &mut findings,
        );
    }

    // Both clause and call decisions read the same solved requirements.
    if query.redundant_call_markers {
        for &handle in &syntax.roots.items {
            let Item::Machine(machine) = syntax.root_item(handle) else {
                continue;
            };
            let source_id = machine.name.source_span().source_id;
            if machine.boundary
                || machine.bodyless
                || writable_sources.get(source_id.0) != Some(&true)
            {
                continue;
            }
            let Some(file) = parsed.files.get(source_id) else {
                continue;
            };
            collect_call_markers(&syntax, machine, file, &effects, &calls, &mut findings);
        }
    }

    Ok(SourceRewriteAnalysis {
        findings,
        snapshots,
    })
}

// Multiple specializations can share an authored span. A rewrite needs
// one unambiguous checked machine for that span.
#[derive(Default)]
struct MachineSites(Vec<((usize, usize, usize), usize)>);

impl MachineSites {
    fn key(span: SourceSpan) -> (usize, usize, usize) {
        (span.source_id.0, span.span.start, span.span.end)
    }

    fn record(&mut self, span: SourceSpan, slot: usize) {
        self.0.push((Self::key(span), slot));
    }

    fn finish(&mut self) {
        self.0.sort_unstable();
        self.0.dedup();
    }

    fn slot(&self, span: SourceSpan) -> Option<usize> {
        let key = Self::key(span);
        let start = self.0.partition_point(|(candidate, _)| *candidate < key);
        let &(candidate, slot) = self.0.get(start)?;
        (candidate == key && !self.0.get(start + 1).is_some_and(|row| row.0 == key)).then_some(slot)
    }
}

/// Staged edited source bytes plus sorted non-overlapping byte-range edits
/// `(old_start, old_end, replacement_len)` used to remap retained declaration
/// anchors during in-memory staged recheck.
#[derive(Debug, Clone)]
pub struct StagedSourceOverride {
    pub source_id: SourceId,
    pub updated_source: source_files::SlabStr,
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

    let text_overrides: Vec<(SourceId, source_files::SlabStr)> = overrides
        .iter()
        .map(|override_entry| {
            (
                override_entry.source_id,
                override_entry.updated_source.clone(),
            )
        })
        .collect();
    let updated_files = source
        .parsed
        .files
        .with_replaced_sources(&text_overrides)
        .map_err(make_err)?;

    let mut deltas_by_source: Vec<(usize, &[(usize, usize, usize)])> = overrides
        .iter()
        .map(|override_entry| {
            (
                override_entry.source_id.0,
                override_entry.edit_deltas.as_slice(),
            )
        })
        .collect();
    if deltas_by_source.len() > 1 {
        if !deltas_by_source.is_sorted_by_key(|&(id, _)| id) {
            deltas_by_source.sort_by_key(|&(id, _)| id);
        }
        if deltas_by_source
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0)
        {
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
        .filter_map(|override_entry| {
            updated_files
                .selected_files()
                .find(|file| file.source_id == override_entry.source_id)
                .map(|file| (file, override_entry.edit_deltas.as_slice()))
        })
        .collect();

    let remap_span = |span: Span, edits: &[(usize, usize, usize)]| -> Result<Span, String> {
        remap_span_with_edits(span, edits)
    };

    let remap_source_span = |ss: SourceSpan| -> Result<SourceSpan, String> {
        let Ok(source_index) =
            deltas_by_source.binary_search_by_key(&ss.source_id.0, |&(id, _)| id)
        else {
            return Ok(ss);
        };
        Ok(SourceSpan::new(
            ss.source_id,
            remap_span(ss.span, deltas_by_source[source_index].1)?,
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
                new_file.source = updated_file.source.clone();
                return RetainedDeclaration::from_retained_parts(new_file, new_span, decl.kind())
                    .map_err(|reason| reason.to_owned());
            }
        }
        Ok(decl.clone())
    };

    let remap_request =
        |req: &Arc<ProductDeclarationRequest>| -> Result<Arc<ProductDeclarationRequest>, String> {
            let mut cloned = (**req).clone();
            let mut first_error: Option<String> = None;
            cloned.remap_source_spans(|ss| match remap_source_span(ss) {
                Ok(mapped) => mapped,
                Err(remap_error) => {
                    if first_error.is_none() {
                        first_error = Some(remap_error);
                    }
                    ss
                }
            });
            if let Some(remap_error) = first_error {
                return Err(remap_error);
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
    staged.parsed = Arc::new(reparsed);
    staged.product.root_binding_requests = &remapped_entries;
    staged.product.native_bindings.formations = &remapped_formations;
    staged.product.policy = ProductPolicyInputs {
        include_core_runtime: staged.product.policy.include_core_runtime,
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

/// One row per checked machine. A missing body or opaque call must retain
/// every opt-out, including termination and each distinct crash cause.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct MachineEffects(u8);

impl MachineEffects {
    const DIVERGE: Self = Self(1 << 0);
    const SUSPEND: Self = Self(1 << 1);
    const BLOCK: Self = Self(1 << 2);
    const TRAP: Self = Self(1 << 3);
    const ABORT: Self = Self(1 << 4);
    const INVOKE: Self = Self(1 << 5);
    const UNKNOWN: Self = Self(u8::MAX);

    fn published_waits(machine: &TerminalMachine) -> Self {
        let mut required = Self::default();
        if machine.published_may_suspend {
            required.merge(Self::SUSPEND);
        }
        if machine.published_may_block {
            required.merge(Self::BLOCK);
        }
        required
    }

    fn exclude_editable_waits(&mut self, machine: &syntax_trees::item::Machine) {
        if !machine.type_parameters.is_empty() {
            return;
        }
        if machine.suspends
            && machine.suspend_modality == OperationalModality::May
            && !machine.suspends_keyword_source_spans.is_empty()
        {
            self.0 &= !Self::SUSPEND.0;
        }
        if machine.blocks
            && machine.block_modality == OperationalModality::May
            && !machine.blocks_keyword_source_spans.is_empty()
        {
            self.0 &= !Self::BLOCK.0;
        }
    }

    fn crash(cause: CrashCause) -> Self {
        match cause {
            CrashCause::Trap => Self::TRAP,
            CrashCause::Abort => Self::ABORT,
        }
    }

    fn contains(self, effect: Self) -> bool {
        self.0 & effect.0 == effect.0
    }

    fn merge(&mut self, other: Self) -> bool {
        let before = *self;
        self.0 |= other.0;
        *self != before
    }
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

fn propagate_machine_effects(module: &TerminalModule, effects: &mut [MachineEffects]) {
    let machine_count = module.machines.len();
    // Store each caller's targets in one contiguous range. The most recent
    // caller of each target also identifies duplicate edges within a body.
    let mut callees = Vec::new();
    let mut offsets = Vec::with_capacity(machine_count + 1);
    let mut last_caller = vec![usize::MAX; machine_count];
    offsets.push(0);
    for (slot, machine) in module.machines.iter().enumerate() {
        let mut unresolved = machine.blocks.is_empty();
        let mut may_invoke = false;
        let mut record_call = |callee| {
            let Some(target) = module.machine_position(callee) else {
                unresolved = true;
                return;
            };
            if last_caller[target] != slot {
                last_caller[target] = slot;
                callees.push(target);
                // The caller must honor the callee's published contract. Its
                // own ceiling is the very clause being tested for redundancy.
                may_invoke |= module
                    .execution
                    .callables
                    .machine_envelope(callee)
                    .is_none_or(|envelope| !envelope.invocations.is_empty());
            }
        };
        let local = &mut effects[slot];
        for block in &machine.blocks {
            for operation in &block.operations {
                if let Some(call) = direct_call_parts(&operation.kind) {
                    record_call(call.callee);
                    continue;
                }
                if operation.suspension_crossing.is_some() {
                    local.merge(MachineEffects::SUSPEND);
                }
                match &operation.kind {
                    OperationKind::CallMachine { .. } | OperationKind::BoundaryCall { .. } => {
                        *local = MachineEffects::UNKNOWN;
                    }
                    OperationKind::TrappingInteger { .. } => {
                        local.merge(MachineEffects::TRAP);
                    }
                    OperationKind::CpuSupports { .. }
                    | OperationKind::ActivateTaskRegister { .. }
                    | OperationKind::PackedIntegerUnary { .. }
                    | OperationKind::PackedIntegerBinary { .. }
                    | OperationKind::PackedIntegerTernary { .. }
                    | OperationKind::PackedFloatUnary { .. }
                    | OperationKind::PackedFloatBinary { .. }
                    | OperationKind::PackedFloatTernary { .. }
                    | OperationKind::ReadTaskRegister { .. }
                    | OperationKind::ReloadSegmentDescriptors { .. }
                    | OperationKind::ReadSegmentSelector { .. }
                    | OperationKind::ReadScalarApplication { .. }
                    | OperationKind::EstablishNativeCodeLayout { .. }
                    | OperationKind::MachineAddress { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
                    | OperationKind::FixedArrayLength { .. }
                    | OperationKind::GlobalDescriptorTable { .. }
                    | OperationKind::FxState { .. }
                    | OperationKind::EstablishAccessReference { .. }
                    | OperationKind::EstablishReference { .. }
                    | OperationKind::ReleaseReference { .. }
                    | OperationKind::EstablishScalarArray { .. }
                    | OperationKind::EstablishActivationClaim { .. }
                    | OperationKind::ReleaseActivationClaim { .. }
                    | OperationKind::SplitActivationClaim { .. }
                    | OperationKind::MergeActivationClaim { .. }
                    | OperationKind::EstablishStructuralArray { .. }
                    | OperationKind::EstablishZeroedStructural { .. }
                    | OperationKind::EstablishStructuralLocal { .. }
                    | OperationKind::EstablishPrimitiveLocal { .. }
                    | OperationKind::PrimitiveScalarRead { .. }
                    | OperationKind::StructuralByteSequenceFieldLength { .. }
                    | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                    | OperationKind::WriteOnlyPrimitiveStore { .. }
                    | OperationKind::ByteSequenceStore { .. }
                    | OperationKind::StructuralByteSequenceFieldStore { .. }
                    | OperationKind::StructuralByteViewFieldStore { .. }
                    | OperationKind::StructuralByteSequenceFieldRead { .. }
                    | OperationKind::StructuralScalarFieldStore { .. }
                    | OperationKind::MoveStructuralField { .. }
                    | OperationKind::StoreStructuralField { .. }
                    | OperationKind::EstablishScalarCase { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::StructuralCaseMembership { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::DecomposeStructuralValue { .. }
                    | OperationKind::TransformContent { .. }
                    | OperationKind::StructuralLeafCopy { .. }
                    | OperationKind::StructuralCaseLeafCopy { .. }
                    | OperationKind::EstablishByteSequenceConcatenation { .. }
                    | OperationKind::EstablishByteSequenceLiteral { .. }
                    | OperationKind::ByteSequenceLength { .. }
                    | OperationKind::ByteSequenceRead { .. }
                    | OperationKind::ByteSequenceWrite { .. }
                    | OperationKind::ByteSequenceSubslice { .. }
                    | OperationKind::ByteSequencePredicate { .. }
                    | OperationKind::ByteSequenceEqual { .. }
                    | OperationKind::EstablishElementView { .. }
                    | OperationKind::EstablishMutableElementView { .. }
                    | OperationKind::ElementViewLength { .. }
                    | OperationKind::ElementViewRead { .. }
                    | OperationKind::ElementViewSubslice { .. }
                    | OperationKind::ElementViewFixedArray { .. }
                    | OperationKind::ElementViewWrite { .. }
                    | OperationKind::EstablishTrivialAffineLocal { .. }
                    | OperationKind::EstablishRecord { .. }
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::PortWrite { .. }
                    | OperationKind::RegisterAccess { .. }
                    | OperationKind::IntegerConstant { .. }
                    | OperationKind::BooleanConstant { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::ScalarRepresentationView { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | OperationKind::ScalarStructuralField { .. }
                    | OperationKind::BooleanNot { .. }
                    | OperationKind::BooleanEqual { .. }
                    | OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
                    | OperationKind::IntegerBitwiseNot { .. }
                    | OperationKind::IntegerBitOp { .. }
                    | OperationKind::IntegerWiden { .. }
                    | OperationKind::IntegerExactCast { .. }
                    | OperationKind::IntegerBitwiseAnd { .. }
                    | OperationKind::IntegerBitwiseOr { .. }
                    | OperationKind::IntegerBitwiseXor { .. }
                    | OperationKind::WrappingIntegerShiftLeft { .. }
                    | OperationKind::WrappingIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerShiftLeft { .. }
                    | OperationKind::ExactIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerAdd { .. }
                    | OperationKind::ExactIntegerSubtract { .. }
                    | OperationKind::ExactIntegerMultiply { .. }
                    | OperationKind::ExactIntegerDivide { .. }
                    | OperationKind::ExactIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerDivide { .. }
                    | OperationKind::WrappingIntegerRemainder { .. }
                    | OperationKind::SaturatingIntegerDivide { .. }
                    | OperationKind::SaturatingIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerAdd { .. }
                    | OperationKind::SaturatingIntegerAdd { .. }
                    | OperationKind::WrappingIntegerSubtract { .. }
                    | OperationKind::SaturatingIntegerSubtract { .. }
                    | OperationKind::WrappingIntegerMultiply { .. }
                    | OperationKind::SaturatingIntegerMultiply { .. }
                    | OperationKind::AtomicAccess { .. }
                    | OperationKind::ScalarSelect { .. }
                    | OperationKind::ScalarClassify { .. }
                    | OperationKind::ScalarDeclassify { .. }
                    | OperationKind::ReclassifyStorage { .. }
                    | OperationKind::AtomicFence { .. } => {}
                }
            }
            match &block.terminator {
                Terminator::InvokeNoNormal { callee, .. } => record_call(*callee),
                Terminator::ExternalCompletion { .. } | Terminator::PrivilegeExit { .. } => {
                    *local = MachineEffects::UNKNOWN;
                }
                Terminator::Crash { cause, .. } => {
                    local.merge(MachineEffects::crash(*cause));
                }
                Terminator::EliminateEmpty { .. }
                | Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. } => {}
            }
        }
        if may_invoke {
            local.merge(MachineEffects::INVOKE);
        }
        if unresolved {
            *local = MachineEffects::UNKNOWN;
        } else if machine.ranked_scc.is_none() && machine_cfg_has_cycle(machine) {
            local.merge(MachineEffects::DIVERGE);
        }
        offsets.push(callees.len());
    }

    let direct_callees = |caller: usize| &callees[offsets[caller]..offsets[caller + 1]];
    // Reuse the deduplication rows as visit stamps. Each origin only needs
    // to know whether a path comes back to it without a ranking proof.
    let mut visited_from = last_caller;
    visited_from.fill(usize::MAX);
    let mut worklist = Vec::new();
    for (origin, machine) in module.machines.iter().enumerate() {
        if effects[origin].contains(MachineEffects::DIVERGE) || machine.ranked_scc.is_some() {
            continue;
        }
        worklist.clear();
        worklist.push(origin);
        'search: while let Some(caller) = worklist.pop() {
            for &callee in direct_callees(caller) {
                if callee == origin {
                    effects[origin].merge(MachineEffects::DIVERGE);
                    break 'search;
                }
                if visited_from[callee] != origin {
                    visited_from[callee] = origin;
                    worklist.push(callee);
                }
            }
        }
    }

    // A caller inherits all effects of its direct callees, including those
    // learned transitively during the preceding pass.
    loop {
        let mut changed = false;
        for caller in 0..machine_count {
            for &callee in direct_callees(caller) {
                let inherited = effects[callee];
                changed |= effects[caller].merge(inherited);
            }
        }
        if !changed {
            return;
        }
    }
}

// Keep authored markers separate from the requirements of the staged call.
struct CallSiteAccum {
    has_suspend: bool,
    has_block: bool,
    needs_suspend: bool,
    needs_block: bool,
    in_generic_template: bool,
    checked_in_generic_form: bool,
}

fn decide_call_marker_strip(site: &CallSiteAccum) -> Option<(bool, bool)> {
    if site.in_generic_template && !site.checked_in_generic_form {
        // Never strip markers inside a generic body using only concrete
        // specializations without its universal generic check form.
        return None;
    }
    let strip_suspend = site.has_suspend && !site.needs_suspend;
    let strip_block = site.has_block && !site.needs_block;
    (strip_suspend || strip_block).then_some((strip_suspend, strip_block))
}

fn collect_call_markers(
    syntax: &syntax_trees::SyntaxTrees,
    machine: &syntax_trees::item::Machine,
    file: &SourceFile,
    effects: &[MachineEffects],
    calls: &MachineSites,
    findings: &mut Vec<SourceRewriteFinding>,
) {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::visit::visit_machine_expressions;

    visit_machine_expressions(syntax, machine, None, &|_| None, &mut |expression| {
        let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
            return;
        };
        let acknowledgement = call.operational_acknowledgement;
        if acknowledgement.origin != CallOperationalAcknowledgementOrigin::Source
            || !acknowledgement.has_waiting_acknowledgement()
            || call.receiver.is_valid()
        {
            return;
        }
        let callee_name = call.target.as_str(syntax);
        let Some(callee_slot) = calls.slot(syntax.expressions.source_span(expression)) else {
            return;
        };
        let required = effects[callee_slot];
        let decision = decide_call_marker_strip(&CallSiteAccum {
            has_suspend: acknowledgement.suspend_modality.is_possible(),
            has_block: acknowledgement.block_modality.is_possible(),
            needs_suspend: required.contains(MachineEffects::SUSPEND),
            needs_block: required.contains(MachineEffects::BLOCK),
            in_generic_template: !machine.type_parameters.is_empty(),
            // This pass sees specializations, not generic check forms.
            checked_in_generic_form: false,
        });
        let call_source_span = call.target.source_span();
        if let Some((strip_suspend, strip_block)) = decision
            && call_source_span.source_id == file.source_id
        {
            findings.push(SourceRewriteFinding {
                source_id: call_source_span.source_id,
                path: file.path.clone(),
                kind: SourceRewriteFindingKind::CallMarker {
                    call_span: call_source_span.span,
                    strip_suspend,
                    strip_block,
                },
                description: format!("remove redundant call acknowledgement on `{callee_name}`")
                    .into(),
            });
        }
    });
}

fn collect_clause_findings(
    syntax: &syntax_trees::SyntaxTrees,
    machine: &syntax_trees::item::Machine,
    file: &SourceFile,
    query: SourceRewriteQuery,
    checked: Option<MachineEffects>,
    findings: &mut Vec<SourceRewriteFinding>,
) {
    use syntax_trees::item::CapabilityContractKind;
    use syntax_trees::types::TypeReferenceNode;

    let machine_name = machine.name.as_str(syntax);
    let source_span = machine.name.source_span();
    let is_call_free_leaf = checked.is_none() && syntax_machine_is_call_free_leaf(syntax, machine);

    if query.redundant_terminates
        && !machine.terminates_guarantee
        && machine.type_parameters.count() == 0
    {
        let provably_terminates = match checked {
            Some(effects) => !effects.contains(MachineEffects::DIVERGE),
            None => syntax.items.state_handles(machine.states).len() <= 1 && is_call_free_leaf,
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
                )
                .into(),
            });
        }
    }

    if query.redundant_effect_clauses {
        let possible =
            |effect| checked.map_or(!is_call_free_leaf, |effects| effects.contains(effect));
        if machine.suspends
            && machine.suspend_modality == OperationalModality::May
            && !possible(MachineEffects::SUSPEND)
            && let Some(keyword_span) = machine.suspends_keyword_source_spans.first()
        {
            findings.push(SourceRewriteFinding {
                source_id: keyword_span.source_id,
                path: file.path.clone(),
                kind: SourceRewriteFindingKind::MachineSuspendsOptOut {
                    keyword_span: keyword_span.span,
                },
                description: format!(
                    "private machine `{machine_name}` declares `suspends?` but never suspends"
                )
                .into(),
            });
        }
        if machine.blocks
            && machine.block_modality == OperationalModality::May
            && !possible(MachineEffects::BLOCK)
            && let Some(keyword_span) = machine.blocks_keyword_source_spans.first()
        {
            findings.push(SourceRewriteFinding {
                source_id: keyword_span.source_id,
                path: file.path.clone(),
                kind: SourceRewriteFindingKind::MachineBlocksOptOut {
                    keyword_span: keyword_span.span,
                },
                description: format!(
                    "private machine `{machine_name}` declares `blocks?` but never blocks"
                )
                .into(),
            });
        }
        for contract in syntax.items.capability_contracts(machine.contracts) {
            if let CapabilityContractKind::Crashes {
                cause,
                modality: OperationalModality::May,
            } = contract.kind
                && !possible(MachineEffects::crash(cause))
                && let Some(keyword_span) = contract.keyword_source_span
            {
                findings.push(SourceRewriteFinding {
                    source_id: keyword_span.source_id,
                    path: file.path.clone(),
                    kind: SourceRewriteFindingKind::MachineCrashesOptOut {
                        keyword_span: keyword_span.span,
                    },
                    description: format!(
                        "private machine `{machine_name}` declares `crashes? {cause:?}` but never crashes with `{cause:?}`"
                    )
                    .into(),
                });
            }
        }
    }

    // A specialization cannot prove that every callback binding is inert.
    if query.redundant_invokes
        && !machine.invokes.is_empty()
        && machine.type_parameters.is_empty()
        && checked.is_some_and(|effects| !effects.contains(MachineEffects::INVOKE))
    {
        for &invoke_handle in syntax
            .type_references
            .type_reference_handles(machine.invokes)
        {
            let TypeReferenceNode::Named(handler_ident) =
                syntax.type_references.type_reference(invoke_handle)
            else {
                continue;
            };
            let handler_name = handler_ident.as_str(syntax);
            let handler_span = handler_ident.source_span();
            findings.push(SourceRewriteFinding {
                source_id: handler_span.source_id,
                path: file.path.clone(),
                kind: SourceRewriteFindingKind::MachineInvokesClause {
                    clause_span: handler_span.span,
                },
                description: format!(
                    "private machine `{machine_name}` declares `invokes {handler_name}` but never invokes `{handler_name}`"
                )
                .into(),
            });
        }
    }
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
                binary.policy.operator_suffix() != "!"
                    && expr_is_pure_leaf(syntax, binary.left)
                    && expr_is_pure_leaf(syntax, binary.right)
            }
            ExpressionNode::Cast(cast_handle) => {
                expr_is_pure_leaf(syntax, syntax.expressions.cast(*cast_handle).value)
            }
            ExpressionNode::Member(member_handle) => {
                expr_is_pure_leaf(syntax, syntax.expressions.member(*member_handle).receiver)
            }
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
                StatementNode::LocalData(local_handle) => {
                    let local = syntax.statements.local_data(*local_handle);
                    if !expr_is_pure_leaf(syntax, local.initial_value) {
                        return false;
                    }
                }
                StatementNode::Expression(expr) => {
                    if !expr_is_pure_leaf(syntax, *expr) {
                        return false;
                    }
                }
                StatementNode::Transition(transition_handle) => {
                    let transition = syntax.statements.transition(*transition_handle);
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
    fn stripped_effects_deduplicate_keys() {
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
    }

    #[test]
    fn inherited_crash_causes_are_distinct_and_idempotent() {
        let mut effects = MachineEffects::crash(CrashCause::Trap);
        assert!(!effects.merge(effects));
        assert!(!effects.contains(MachineEffects::crash(CrashCause::Abort)));
        assert!(effects.merge(MachineEffects::crash(CrashCause::Abort)));
        assert!(!effects.merge(MachineEffects::crash(CrashCause::Abort)));
        assert!(effects.contains(MachineEffects::crash(CrashCause::Trap)));
        assert!(effects.contains(MachineEffects::crash(CrashCause::Abort)));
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
        analyze_source_rewrites(
            StageSource {
                parsed: Arc::new(parsed),
                product: crate::driver::tests::standalone_product_inputs(),
            },
            query,
            root,
            &mut CompileTimings::default(),
        )
        .expect("analyze rewrites via side tables")
    }

    #[test]
    fn redundant_invokes_respects_forwarded_entries_even_with_empty_callee_bodies() {
        let source = "\
boundary trait Notice { machine send() reaches Notice; }
public machine signal() reaches none invokes Notice {}
machine forward() reaches none invokes Notice { signal(); }
machine idle() reaches none invokes Notice {}
machine main() reaches none invokes Notice { forward(); idle(); }
";
        let analysis = analyze_fixture(
            source,
            SourceRewriteQuery {
                redundant_invokes: true,
                ..Default::default()
            },
        );
        let [finding] = analysis.findings.as_slice() else {
            panic!("only idle has a redundant clause: {:?}", analysis.findings);
        };
        assert!(matches!(
            finding.kind,
            SourceRewriteFindingKind::MachineInvokesClause { .. }
        ));
        assert!(finding.description.contains("`idle`"));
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
    fn direct_calls_inherit_only_reachable_crash_causes() {
        let source = "\
machine outer(value: u64) -> u64 crashes? Trap crashes? Abort {
    relay(value)
}
machine relay(value: u64) -> u64 crashes? Trap {
    checked_value(value)
}
machine checked_value(value: u64) -> u64 crashes? Trap {
    transition value == 0u64 {
        true -> { crash Trap; },
        false -> value
    }
}
machine main() crashes? Trap crashes? Abort { let _result: u64 = outer(1u64); }
";
        assert_removable_crashes(source, "crashes? Abort");
    }

    #[test]
    fn abort_does_not_require_a_trap_clause() {
        let source = "\
machine require_positive(value: u64) -> u64 crashes? Trap crashes? Abort {
    transition value == 0u64 {
        true -> { crash Abort; },
        false -> value
    }
}
machine main() crashes? Trap crashes? Abort { let _result: u64 = require_positive(1u64); }
";
        assert_removable_crashes(source, "crashes? Trap");
    }

    #[test]
    fn trapping_arithmetic_requires_only_trap() {
        let source = "\
machine increment(value: u64) -> u64 crashes? Trap crashes? Abort { value +! 1u64 }
machine main() crashes? Trap crashes? Abort { let _result: u64 = increment(1u64); }
";
        assert_removable_crashes(source, "crashes? Abort");
    }

    fn assert_removable_crashes(source: &str, redundant_clause: &str) {
        let analysis = analyze_fixture(
            source,
            SourceRewriteQuery {
                redundant_effect_clauses: true,
                ..Default::default()
            },
        );
        let mut removable = analysis
            .findings
            .iter()
            .map(|finding| {
                let SourceRewriteFindingKind::MachineCrashesOptOut { keyword_span } = finding.kind
                else {
                    panic!("unexpected finding: {finding:?}");
                };
                keyword_span.start
            })
            .collect::<Vec<_>>();
        removable.sort_unstable();
        let expected = source
            .match_indices(redundant_clause)
            .map(|(start, _)| start);
        assert_eq!(removable.len(), 2);
        assert!(
            removable.into_iter().eq(expected),
            "{:?}",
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
