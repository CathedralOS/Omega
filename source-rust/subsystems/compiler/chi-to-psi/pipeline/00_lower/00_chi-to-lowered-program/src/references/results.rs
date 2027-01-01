// Support for `references`: publishes returned-reference source mappings,
// narrower retained call loans, edge-reborrow successor loans, and each loan's
// immediate parent lender from the shared descriptor analysis.

use super::identity;
use crate::lower::machine_order::map_ordered;
use crate::{Unserved, refuse};
use semantic_vocabulary::MachineId;
use terminal_check_tables::{Checked, Construct, Refusal};
use terminal_psi::TerminalModule;
use terminal_semantics::descriptor_results::{
    DescriptorAnalysis, DescriptorGraphError, DescriptorSlotKind, ModuleSummaries,
};
use terminal_semantics::{DescriptorRows, ModuleAnalyses};
use worker_budget::prelude::*;

/// A descriptor handle owns the flows and snapshots it has inspected.
/// Keep call summaries and worker scratch warm. A completed machine no
/// longer needs private flows, position snapshots or result-call indexes.
fn map_with_analysis<'a, Input: Send, Output: Send, Scratch>(
    parallel: bool,
    inputs: Vec<Input>,
    analysis: impl Fn() -> DescriptorAnalysis<'a> + Sync,
    scratch: impl Fn() -> Scratch + Sync,
    solve: impl Fn(&mut DescriptorAnalysis<'a>, &mut Scratch, Input) -> Output + Sync,
) -> Vec<Output> {
    let init = || (analysis(), scratch());
    let run = |(handle, local): &mut (DescriptorAnalysis<'a>, Scratch), input| {
        let result = solve(handle, local, input);
        handle.release_storage_snapshots();
        result
    };
    if parallel {
        inputs.into_par_iter().map_init(init, run).collect()
    } else {
        let mut state = init();
        inputs
            .into_iter()
            .map(|input| run(&mut state, input))
            .collect()
    }
}

/// Shared rows already use the bundle's matching family. Only owned rows
/// need a separate table for the nominal and scoped call bindings.
fn shared_analysis<'a>(
    analyses: &'a ModuleAnalyses<'_>,
    graph: &'a DescriptorRows<'_>,
    summaries: Option<&'a ModuleSummaries<'a>>,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
) -> DescriptorAnalysis<'a> {
    let mut analysis = analyses.analysis(DescriptorSlotKind::BorrowedStorage, graph);
    if let Some(summaries) = summaries {
        analysis.share_summaries(summaries, nominal_calls);
    }
    analysis
}

pub(crate) fn graph_unavailable(module: &TerminalModule, error: DescriptorGraphError) -> Refusal {
    use terminal_semantics::plain_affine::{self, Site, UnavailableReason};

    if let Some(operation) = error.operation(module)
        && let Some(machine) = module.machine(error.machine())
        && let Some(moved) = plain_affine::transferred_input_at(module, machine, Some(operation))
            .or_else(|| {
                let at = machine.operations().find(|row| row.id == operation)?;
                let owned = |arg: &terminal_psi::StructuralArgument| {
                    arg.access == terminal_psi::StructuralAccess::Owned
                };
                let arguments = at.kind.structural_arguments();
                if !arguments.iter().any(owned) {
                    return None;
                }
                plain_affine::plan_in(module, machine.id)
                    .ok()?
                    .unavailable
                    .into_iter()
                    .find(|missing| {
                        missing.site == Site::Operation(operation)
                            && missing.reason == UnavailableReason::Use
                            && arguments
                                .iter()
                                .any(|arg| owned(arg) && arg.place == missing.place)
                    })
            })
        && let Site::Operation(operation) = moved.site
    {
        return Refusal {
            reason: terminal_check_tables::RefusalReason::Violation,
            site: terminal_check_tables::RefusalSite::Machine(
                machine.id,
                Construct::Operation(operation),
            ),
            source_span: None,
            detail: Box::from(moved.message()),
            obligation: None,
        };
    }
    if matches!(error, DescriptorGraphError::MissingOrAmbiguousMachine(_)) {
        return crate::publication::identity(
            error.machine(),
            format!(
                "executable borrowed-storage closure cannot be reconstructed: {}",
                error.in_module(module)
            ),
        );
    }
    let mut refusal = refuse(
        error.machine(),
        error
            .operation(module)
            .map(Construct::Operation)
            .unwrap_or(Construct::Machine),
        Unserved::Call("executable borrowed-storage closure cannot be reconstructed"),
    );
    refusal.detail = format!("{}: {}", refusal.detail, error.in_module(module)).into_boxed_str();
    refusal
}

// Keep the dispatch width bounded even when one immutable closure serves
// the entire pass. Dynamic calls need the original roots for each wave.
pub(super) fn analysis_batches<'a>(
    analyses: &ModuleAnalyses<'_>,
    waves: &'a mut [Vec<usize>],
    share: bool,
) -> std::slice::ChunksMut<'a, Vec<usize>> {
    let width = if share
        && analyses.module().machines.len() <= crate::KEEP_WARM_STORAGE_MACHINES
        && waves.len() > 1
        && !analyses.has_dynamic_calls()
    {
        waves.len()
    } else {
        1
    };
    waves.chunks_mut(width)
}

pub(super) fn analysis_waves(
    module: &TerminalModule,
    analyses: &ModuleAnalyses<'_>,
    slots: Vec<usize>,
    parallel: bool,
) -> Vec<Vec<usize>> {
    if slots.len() > crate::MACHINE_WAVE
        || (parallel && slots.len() > 1 && analyses.tiles().get(0).is_some())
    {
        analyses
            .tiles()
            .bottom_up_slot_waves_from_tiles(module, &slots, crate::ANALYSIS_WAVE)
    } else if slots.is_empty() {
        Vec::new()
    } else {
        vec![slots]
    }
}

pub(crate) fn publish(
    elaboration: &mut crate::Elaboration,
    selections: &[crate::Selected],
    finished_slots: &[bool],
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    seeded_semantics: &[(usize, terminal_semantics::BorrowedStorageMachineSemantics)],
    parallel: bool,
) -> Checked<Option<terminal_semantics::ReusableModuleAnalyses>> {
    let published = (|| {
        let carried = publish_results(
            elaboration,
            selections,
            finished_slots,
            carried,
            seeded_semantics,
            parallel,
        )?;
        let module = &elaboration.module;
        // Result publication can change contracts. From here to storage planning only
        // checker tables and source rows change, so keep one immutable module index.
        let mut analyses = match carried {
            Some((reusable, mutated_slots)) => {
                ModuleAnalyses::from_reusable_result_headers(module, reusable, &mutated_slots)
            }
            None => ModuleAnalyses::new_for_storage(module, parallel),
        }
        .map_err(|error| graph_unavailable(module, error))?
        .with_nominal_calls(&elaboration.nominal_calls);
        if !seeded_semantics.is_empty() {
            analyses.seed_borrowed_storage_semantics(seeded_semantics);
        }
        analyses.seed_pure_scalar_tile_summaries();
        let scoped = terminal_check_tables::contracts::scoped_requirement_addresses(
            &module.machines,
            &elaboration.static_schemas,
        );
        let (callers, dynamic_roots) = retained_callers(&analyses, finished_slots, parallel);
        // Restrict wave scheduling to machines that may retain call loans,
        // form block-edge successor loans, hold loan obligations, or miss
        // tables/sources (so missing-table checks preserve exact diagnostics).
        // Bottom-up call-graph order summarizes callees before callers so
        // `evict_storage_wave` keeps `ModuleSummaries` warm across waves.
        let active_slots: Vec<usize> = (0..module.machines.len())
            .filter(|&slot| {
                if finished_slots.get(slot).copied().unwrap_or(false) {
                    return false;
                }
                if callers[slot] {
                    return true;
                }
                let machine = &module.machines[slot];
                if elaboration.tables.machines.get(machine.id).is_none()
                    || elaboration.sources.get(machine.id).is_none()
                {
                    return true;
                }
                if analyses
                    .tiles()
                    .get(slot)
                    .expect("storage tile")
                    .has_reference_parameters
                {
                    return true;
                }
                elaboration
                    .tables
                    .machines
                    .get(machine.id)
                    .is_some_and(|machine_tables| {
                        machine_tables.obligations.values().any(|row| {
                            matches!(
                                row.kind,
                                terminal_check_tables::obligations::ObligationKind::Loan { .. }
                            )
                        })
                    })
            })
            .collect();
        let mut waves = analysis_waves(module, &analyses, active_slots, parallel);
        let mut evictor = terminal_semantics::module_analyses::WaveSlotEvictor::from_waves(
            module,
            analyses.tiles(),
            &waves,
        );
        let can_share_wave_graph = elaboration.nominal_calls.is_empty()
            && scoped.values().all(|positions| positions.is_empty())
            && dynamic_roots.is_empty();
        let refusal_key = |refusal: &Refusal| {
            refusal
                .site
                .in_machine()
                .map_or(u64::MAX, |(machine_id, _)| machine_id.get())
        };
        let keep_earlier = |slot: &mut Option<Refusal>, candidate: Refusal| {
            let keep = slot
                .as_ref()
                .is_some_and(|existing| refusal_key(&candidate) >= refusal_key(existing));
            if !keep {
                *slot = Some(candidate);
            }
        };
        // Loans and their lenders are machine-local. Only the published
        // contracts and descriptor summaries cross a wave boundary. Preserve
        // the priority of retained-loan errors over successors and then parents.
        let mut retained_error: Option<Refusal> = None;
        let mut successor_error: Option<Refusal> = None;
        let mut parent_error: Option<Refusal> = None;
        for batch in analysis_batches(&analyses, &mut waves, can_share_wave_graph) {
            let shared_graph = if can_share_wave_graph {
                let roots = batch.iter().flatten().map(|&slot| module.machines[slot].id);
                match analyses.descriptor_closure_for_wave(
                    DescriptorSlotKind::BorrowedStorage,
                    roots,
                    &[],
                ) {
                    Ok(graph) => Some(graph),
                    Err(error) => {
                        keep_earlier(&mut retained_error, graph_unavailable(module, error));
                        continue;
                    }
                }
            } else {
                None
            };
            for wave_slots in &mut *batch {
                if !wave_slots.is_sorted() {
                    wave_slots.sort_unstable();
                }
                let (mut upgraded_views, precomputed_retained_calls) =
                    match publish_retained_call_loans(
                        &analyses,
                        shared_graph.as_ref(),
                        &mut elaboration.tables,
                        &mut elaboration.sources,
                        wave_slots,
                        &callers,
                        &dynamic_roots,
                        parallel,
                    ) {
                        Ok(result) => result,
                        Err(error) => {
                            keep_earlier(&mut retained_error, error);
                            continue;
                        }
                    };
                if retained_error.is_some() {
                    continue;
                }
                let mut successor_loans = match publish_successor_loans(
                    module,
                    analyses.type_index(),
                    &mut elaboration.tables,
                    &mut elaboration.sources,
                    wave_slots,
                    finished_slots,
                    parallel,
                ) {
                    Ok(loans) => loans,
                    Err(error) => {
                        keep_earlier(&mut successor_error, error);
                        continue;
                    }
                };
                if successor_error.is_some() {
                    continue;
                }
                // Some library callers supply sparse or reordered catalogs. Keep the
                // original order within each machine when grouping those rows.
                if !successor_loans.is_sorted_by_key(|loan| loan.machine) {
                    successor_loans.sort_by_key(|loan| loan.machine);
                }
                if !upgraded_views.is_sorted_by_key(|view| view.machine) {
                    upgraded_views.sort_by_key(|view| view.machine);
                }
                if let Err(error) = publish_parents(
                    &analyses,
                    shared_graph.as_ref(),
                    &elaboration.nominal_calls,
                    &mut elaboration.tables,
                    &elaboration.sources,
                    &elaboration.names,
                    &successor_loans,
                    &upgraded_views,
                    precomputed_retained_calls,
                    &scoped,
                    wave_slots,
                    finished_slots,
                    parallel,
                ) {
                    keep_earlier(&mut parent_error, error);
                }
            }
            drop(shared_graph);
            evictor.finish_batch(&mut analyses, batch);
        }
        if let Some(error) = retained_error.or(successor_error).or(parent_error) {
            return Err(error);
        }
        Ok(Some(analyses.into_reusable()))
    })();
    published.map_err(|mut refusal| {
        if let Some(moved) = moved_use_behind(elaboration, &refusal) {
            return moved;
        }
        if refusal.source_span.is_none()
            && let terminal_check_tables::RefusalSite::Machine(
                machine,
                Construct::Operation(operation),
            ) = refusal.site
        {
            refusal.source_span = elaboration
                .sources
                .get(machine)
                .and_then(|source| source.operations.get(operation))
                .and_then(|origin| origin.span());
        }
        refusal
    })
}

/// The use after move behind an unsupported `refusal`, located at its source.
///
/// A reference read from a moved-from carrier, or a payload read in a case
/// arm the subject does not select, has no descriptor origin: the value it
/// would come from was transferred, so the descriptor analysis has nothing
/// to account for and refuses the construct as not supported. The affine
/// check finds that same use as a definite error, and the program must be
/// refused for it rather than for a gap in the analysis. The use at the
/// refused operation wins; otherwise the machine's first one.
pub(crate) fn moved_use_behind(
    elaboration: &crate::Elaboration,
    refusal: &Refusal,
) -> Option<Refusal> {
    use terminal_check_tables::{RefusalReason, RefusalSite};
    use terminal_semantics::plain_affine::{self, Site, UnavailableReason};

    if refusal.reason != RefusalReason::Unsupported {
        return None;
    }
    let RefusalSite::Machine(machine, refused_at) = refusal.site else {
        return None;
    };
    let plan = plain_affine::plan_in(&elaboration.module, machine).ok()?;
    let mut moved = plan
        .unavailable
        .iter()
        .filter(|missing| missing.reason == UnavailableReason::Use);
    let named = moved.clone().find(|missing| {
        matches!(missing.site, Site::Operation(operation) if refused_at == Construct::Operation(operation))
    });
    let missing = named.or_else(|| moved.next())?;
    let source = elaboration.sources.get(machine);
    let (at, origin) = match missing.site {
        Site::Operation(operation) => (
            Construct::Operation(operation),
            source.and_then(|source| source.operations.get(operation)),
        ),
        Site::Edge(edge) => (
            Construct::Edge(edge),
            source.and_then(|source| source.edges.get(edge)),
        ),
    };
    Some(Refusal {
        reason: RefusalReason::Unestablished,
        site: RefusalSite::Machine(machine, at),
        source_span: origin.and_then(|origin| origin.span()),
        detail: Box::from(missing.message()),
        obligation: None,
    })
}

struct UpgradedViewLoan {
    machine: MachineId,
    obligation: semantic_vocabulary::ObligationId, // Minted `Loan` row for the upgraded view.
    point: terminal_check_tables::ProgramPoint,    // Call formation point where the loan is born.
    descriptor: terminal_semantics::descriptor_lifetimes::DescriptorLocation, // Parent view descriptor.
}

/// A returned reference keeps only the storage its published origin names
/// borrowed: `pick(@mutable grid, i)` returning `@mutable grid.cells[i].x` retains
/// `grid.cells`, not `grid`. The call's own argument loan covers the whole
/// argument for the call and ends when it returns; a second `Loan` row,
/// formed at the same point, captures the narrower region and carries the
/// result's lifetime (lifetimes.md, "Returned views"). Mint that row here,
/// once results are published, so the checker can reconstruct the same
/// region from `reference_call_lifetimes` and claim it.
type PrecomputedRetainedCalls = Vec<(
    semantic_vocabulary::OperationId,
    Vec<terminal_semantics::RetainedCallLoan>,
)>;

fn call_may_retain(analyses: &ModuleAnalyses<'_>, operation: &terminal_psi::Operation) -> bool {
    let module = analyses.module();
    let is_call =
        operation.declared_invocation().is_some() || operation.kind.callable_invocation().is_some();
    if !is_call
        || !operation
            .kind
            .structural_arguments()
            .iter()
            .any(|argument| reference_access(argument.access).is_some())
    {
        return false;
    }
    if operation.result.as_structural().is_some_and(|result| {
        analyses
            .type_index()
            .has_borrowed_storage(result.structural_type)
    }) {
        return true;
    }
    operation.declared_invocation().is_some_and(|call| {
        matches!(
            call.callee,
            terminal_psi::TargetMachineCallable::Machine(callee)
                if module.machine_position(callee).is_some_and(|slot| analyses.callee_may_store()[slot])
                    && !analyses.callee_has_no_stored_effects(callee)
        )
            })
}

/// Record caller eligibility once. An indirect call can also
/// select any body returning or storing borrowed values, so include those
/// roots in the descriptor closure for each applicable wave.
fn retained_callers(
    analyses: &ModuleAnalyses<'_>,
    finished_slots: &[bool],
    parallel: bool,
) -> (Vec<bool>, Vec<MachineId>) {
    let module = analyses.module();
    let may_store = analyses.callee_may_store();
    let caller_flags = map_ordered(parallel, 0..module.machines.len(), |slot| {
        if finished_slots.get(slot).copied().unwrap_or(false) {
            return false;
        }
        let summary = analyses.tiles().get(slot).expect("storage tile");
        summary.retains_result
            || analyses.tiles().borrowing_callees(slot).any(|callee| {
                may_store[callee as usize]
                    && !analyses.callee_has_no_stored_effects(module.machines[callee as usize].id)
            })
    });
    let mut worklist: Vec<usize> = caller_flags
        .iter()
        .enumerate()
        .filter_map(|(slot, &is_caller)| is_caller.then_some(slot))
        .collect();
    if worklist.is_empty() {
        return (caller_flags, Vec::new());
    }
    let mut visited = caller_flags.clone();
    let mut has_dynamic_call = false;
    while let Some(slot) = worklist.pop() {
        if analyses
            .tiles()
            .get(slot)
            .expect("storage tile")
            .has_dynamic_call()
        {
            has_dynamic_call = true;
            break;
        }
        for &target in analyses.tiles().callees(slot) {
            let callee_slot = target as usize;
            if !visited[callee_slot] && !module.machines[callee_slot].blocks.is_empty() {
                visited[callee_slot] = true;
                worklist.push(callee_slot);
            }
        }
    }
    if !has_dynamic_call && analyses.has_no_dynamic_calls() {
        return (caller_flags, Vec::new());
    }
    let types = analyses.type_index();
    let select_body = |slot: usize| {
        if !has_dynamic_call && !visited[slot] {
            return None;
        }
        let machine = &module.machines[slot];
        (!machine.blocks.is_empty()
            && (caller_flags[slot]
                || machine
                    .result
                    .structural()
                    .is_some_and(|result| types.has_borrowed_storage(result.structural_type))
                || may_store[slot]))
            .then_some(machine.id)
    };
    let roots = (0..module.machines.len()).filter_map(select_body).collect();
    (caller_flags, roots)
}

fn publish_retained_call_loans(
    analyses: &ModuleAnalyses<'_>,
    shared_graph: Option<&DescriptorRows<'_>>,
    tables: &mut terminal_check_tables::CheckTables,
    sources: &mut terminal_check_tables::CheckingRows<
        MachineId,
        terminal_check_tables::program::MachineSources,
    >,
    slots: &[usize],
    caller_flags: &[bool],
    dynamic_roots: &[MachineId],
    parallel: bool,
) -> Checked<(Vec<UpgradedViewLoan>, Vec<PrecomputedRetainedCalls>)> {
    use terminal_check_tables::ProgramPoint;
    use terminal_check_tables::obligations::{Lender, ObligationKind, ObligationRow};
    let module = analyses.module();
    let mut precomputed_calls: Vec<PrecomputedRetainedCalls> =
        (0..slots.len()).map(|_| Vec::new()).collect();
    let caller_slots: Vec<_> = slots
        .iter()
        .copied()
        .filter(|&slot| caller_flags[slot])
        .collect();
    if caller_slots.is_empty() {
        return Ok((Vec::new(), precomputed_calls));
    }
    struct RetainedLoanInsert {
        parent_view: Option<terminal_semantics::descriptor_lifetimes::DescriptorLocation>,
        captured_arg: terminal_psi::StructuralArgument,
        access: language_core::ReferenceAccess,
        lender: Lender,
        origin: terminal_check_tables::program::SourceOrigin,
        point: ProgramPoint,
    }
    let tables_ref = &tables.machines;
    let sources_ref = &*sources;
    let solve_caller = |analyses: &ModuleAnalyses<'_>,
                        analysis: &mut DescriptorAnalysis<'_>,
                        (callee_active_effects, active_ops): &mut (
        Vec<u8>,
        Vec<(usize, u32, ProgramPoint)>,
    ),
                        slot: usize|
     -> Checked<(
        MachineId,
        Vec<RetainedLoanInsert>,
        PrecomputedRetainedCalls,
    )> {
        let types = analyses.type_index();
        let mut loan_index: Option<MachineLoanIndex> = None;
        let mut inserts = Vec::new();
        let mut computed_calls: PrecomputedRetainedCalls = Vec::new();
        let machine = &module.machines[slot];
        active_ops.clear();
        for (block_slot, block) in machine.blocks.iter().enumerate() {
            let mut before = ProgramPoint::BlockEntry(block.id);
            for (position, operation) in block.operations.iter().enumerate() {
                let point = before;
                before = ProgramPoint::AfterOperation(operation.id);
                if !call_may_retain(analyses, operation) {
                    continue;
                }
                let has_borrowed_result = operation
                    .result
                    .as_structural()
                    .is_some_and(|result| types.has_borrowed_storage(result.structural_type));
                if !has_borrowed_result
                    && let Some(call) = operation.declared_invocation()
                    && let terminal_psi::TargetMachineCallable::Machine(callee) = call.callee
                {
                    let slot = callee.get() as usize;
                    let state = if let Some(&recorded_state) = callee_active_effects.get(slot)
                        && recorded_state != 0
                    {
                        recorded_state
                    } else {
                        let no_active = analysis.stored_effects(callee).into_iter().all(|effects| {
                            effects.iter().all(|effect| {
                                use terminal_semantics::descriptor_results::DescriptorStoredOrigin as Origin;
                                !effect.origins.is_empty()
                                    && effect.origins.iter().all(|origin| match origin {
                                        Origin::IncomingSlot { position, path } => {
                                            *position == effect.parameter
                                                && path.len() == effect.steps.len()
                                                && path.iter().zip(&effect.steps).all(|(segment, step)| {
                                                    matches!(
                                                        step,
                                                        terminal_semantics::descriptor_results::DescriptorContentsStep::Address(actual)
                                                            if actual == segment
                                                    )
                                                })
                                        }
                                        Origin::IncomingContents { position, steps, projection } => {
                                            *position == effect.parameter
                                                && *steps == effect.steps
                                                && *projection
                                                    == terminal_semantics::borrowed_storage::Projection::new(&[])
                                        }
                                        Origin::Parameter { .. }
                                        | Origin::Literal { .. }
                                        | Origin::Empty
                                        | Origin::Invocation { .. }
                                        | Origin::AccessFormation { .. }
                                        | Origin::NativeAddress { .. }
                                        | Origin::Carried { .. }
                                        | Origin::Provider(_)
                                        | Origin::ProducedContents(_)
                                        | Origin::OwnerBacking(_) => false,
                                    })
                            })
                        });
                        let computed_state = if no_active { 1 } else { 2 };
                        if let Some(entry) = callee_active_effects.get_mut(slot) {
                            *entry = computed_state;
                        }
                        computed_state
                    };
                    if state == 1 {
                        continue;
                    }
                }
                let pos_u32 = u32::try_from(position)
                    .map_err(|_| identity(machine.id, "retained call loan position overflows"))?;
                active_ops.push((block_slot, pos_u32, point));
            }
        }
        if active_ops.is_empty() {
            return Ok((machine.id, inserts, computed_calls));
        }
        let flow = analysis
            .compact_flow_arc(machine.id)
            .map_err(|error| graph_unavailable(module, error))?;
        let predecessors = terminal_semantics::descriptor_lifetimes::FlowPredecessors::new(&flow);
        let cutoff = terminal_semantics::reference_ends::dead_tail_cutoff_indexed(
            module,
            types,
            machine,
            &flow,
            &predecessors,
        );
        let tables = tables_ref
            .get(machine.id)
            .ok_or_else(|| identity(machine.id, "retained call loan lost its machine tables"))?;
        let sources = sources_ref.get(machine.id).ok_or_else(|| {
            identity(machine.id, "retained call loan lost its source coordinates")
        })?;
        for (block_slot, pos_u32, point) in active_ops.drain(..) {
            let block = &machine.blocks[block_slot];
            let operation = &block.operations[pos_u32 as usize];
            let retained = terminal_semantics::reference_call_lifetimes_indexed(
                module,
                machine,
                operation,
                analysis,
                terminal_semantics::CallLifetimeIndex {
                    predecessors: &predecessors,
                    cutoff: Some(&cutoff),
                    at: (block.id, pos_u32),
                    include_surviving: true,
                },
            )
            .map_err(|error| graph_unavailable(module, error))?;
            let arguments = operation.kind.structural_arguments();
            for retained_item in &retained {
                let argument = arguments.get(retained_item.position).ok_or_else(|| {
                    identity(machine.id, "retained call loan has no actual argument")
                })?;
                if retained_item.path == argument.path && !retained_item.upgraded_mutability {
                    continue;
                }
                let access = reference_access(argument.access).ok_or_else(|| {
                    identity(machine.id, "retained call loan has no borrowed input")
                })?;
                let built_index = match loan_index.as_ref() {
                    Some(existing) => existing,
                    None => loan_index.insert(
                        MachineLoanIndex::build(tables)
                            .map_err(|reason| identity(machine.id, reason))?,
                    ),
                };
                // The argument's own row supplies the lender and source
                // coordinates; the narrower row is formed by the same call.
                let argument_loan = retained_loan_row_indexed(
                    types,
                    machine,
                    built_index,
                    point,
                    argument,
                    access,
                    &[],
                )
                .map_err(|reason| identity(machine.id, reason))?
                .ok_or_else(|| {
                    identity(
                        machine.id,
                        "retained call loan has no argument occurrence row",
                    )
                })?;
                let Some(ObligationKind::Loan { lender, .. }) =
                    tables.obligations.get(argument_loan).map(|row| row.kind)
                else {
                    return Err(identity(
                        machine.id,
                        "retained call loan lost its argument row",
                    ));
                };
                let origin = sources.obligations.get(argument_loan).ok_or_else(|| {
                    identity(machine.id, "retained call loan has no source origin")
                })?;
                inserts.push(RetainedLoanInsert {
                    parent_view: retained_item
                        .upgraded_view_descriptor_indexed(types, machine, argument),
                    captured_arg: terminal_psi::StructuralArgument {
                        place: argument.place,
                        path: (retained_item.path.clone()).into(),
                        access: argument.access,
                    },
                    access: if retained_item.upgraded_mutability {
                        language_core::ReferenceAccess::Mutable
                    } else {
                        access
                    },
                    lender,
                    origin,
                    point,
                });
            }
            computed_calls.push((operation.id, retained));
        }
        Ok((machine.id, inserts, computed_calls))
    };
    let owned_graph = if shared_graph.is_none() {
        let roots = caller_slots.iter().map(|&slot| module.machines[slot].id);
        Some(
            analyses
                .descriptor_closure_for_wave(
                    DescriptorSlotKind::BorrowedStorage,
                    roots,
                    dynamic_roots,
                )
                .map_err(|error| graph_unavailable(module, error))?,
        )
    } else {
        None
    };
    let graph = shared_graph
        .or(owned_graph.as_ref())
        .expect("wave graph prepared");
    let per_caller = map_with_analysis(
        parallel,
        caller_slots,
        || analyses.analysis(DescriptorSlotKind::BorrowedStorage, graph),
        || (vec![0; module.machines.len() + 1], Vec::new()),
        |analysis, scratch, slot| solve_caller(analyses, analysis, scratch, slot),
    );
    drop(owned_graph);
    let mut upgraded_views = Vec::new();
    let types = analyses.type_index();
    let mut solved_callers = per_caller.into_iter().collect::<Checked<Vec<_>>>()?;
    if solved_callers.len() > 1 && !solved_callers.is_sorted_by_key(|(id, _, _)| *id) {
        solved_callers.sort_unstable_by_key(|(id, _, _)| *id);
    }
    for (machine_id, inserts, mut computed) in solved_callers {
        let slot = module
            .machine_position(machine_id)
            .ok_or_else(|| identity(machine_id, "retained call loan lost its machine"))?;
        if !computed.is_sorted_by_key(|(operation, _)| *operation) {
            computed.sort_unstable_by_key(|(operation, _)| *operation);
        }
        if let Ok(wave_pos) = slots.binary_search(&slot) {
            precomputed_calls[wave_pos] = computed;
        }
        if inserts.is_empty() {
            continue;
        }
        let machine = &module.machines[slot];
        let machine_tables = tables
            .machines
            .get_mut(machine_id)
            .ok_or_else(|| identity(machine_id, "retained call loan lost its machine tables"))?;
        let machine_sources = sources.get_mut(machine_id).ok_or_else(|| {
            identity(machine_id, "retained call loan lost its source coordinates")
        })?;
        for insert in inserts {
            let captured = capture_argument(machine, types, machine_tables, &insert.captured_arg)?;
            let obligation = machine_tables.obligations.push(ObligationRow {
                kind: ObligationKind::Loan {
                    captured,
                    access: insert.access,
                    lender: insert.lender,
                },
                created_at: insert.point,
            });
            if let Some(descriptor) = insert.parent_view {
                upgraded_views.push(UpgradedViewLoan {
                    machine: machine_id,
                    obligation,
                    point: insert.point,
                    descriptor,
                });
            }
            if machine_sources.obligations.push(insert.origin) != obligation {
                return Err(identity(
                    machine_id,
                    "retained call loan and source coordinates differ",
                ));
            }
        }
        machine_tables.places.compact();
    }
    Ok((upgraded_views, precomputed_calls))
}

// Both publishers append in module order. Indexed parallel collection preserves it.
fn machine_loans<Row>(
    rows: &[Row],
    machine: MachineId,
    owner: impl Fn(&Row) -> MachineId,
) -> &[Row] {
    let start = rows.partition_point(|row| owner(row) < machine);
    let tail = &rows[start..];
    &tail[..tail.partition_point(|row| owner(row) == machine)]
}
/// A real reborrow on a block edge keeps its exact formation occurrence.
/// Passing an unchanged permission continues it; borrowing owned storage or
/// reducing access creates a child loan whose lifetime follows the new name.
struct SuccessorLoan {
    machine: MachineId,
    obligation: semantic_vocabulary::ObligationId,
    birth: terminal_semantics::descriptor_lifetimes::DescriptorPosition, // End of predecessor block (edge origin).
    target: terminal_semantics::descriptor_lifetimes::DescriptorPosition, // Entry `(target_block, 0)` receiving the loan.
    parameter: semantic_vocabulary::PlaceId, // Block parameter holding the reborrowed descriptor.
}

fn publish_successor_loans(
    module: &TerminalModule,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    check_tables: &mut terminal_check_tables::CheckTables,
    all_sources: &mut terminal_check_tables::CheckingRows<
        MachineId,
        terminal_check_tables::program::MachineSources,
    >,
    slots: &[usize],
    finished_slots: &[bool],
    parallel: bool,
) -> Checked<Vec<SuccessorLoan>> {
    use terminal_check_tables::ProgramPoint;
    use terminal_check_tables::obligations::{Lender, ObligationKind, ObligationRow};
    use terminal_psi::StructuralAccess;
    struct PendingSuccessorLoan {
        argument: terminal_psi::StructuralArgument,
        access: language_core::ReferenceAccess,
        lender: Lender,
        edge: semantic_vocabulary::EdgeId,
        birth: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        target: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        parameter: semantic_vocabulary::PlaceId,
    }
    let tables_ref = &check_tables.machines;
    let sources_ref = &*all_sources;
    let scan_machine = |(slot, machine): (usize, &terminal_psi::TerminalMachine)| -> Checked<(MachineId, Vec<PendingSuccessorLoan>)> {
        if finished_slots.get(slot).copied().unwrap_or(false) {
            return Ok((machine.id, Vec::new()));
        }
        if tables_ref.get(machine.id).is_none() {
            return Err(identity(
                machine.id,
                "successor loan publication lost its machine tables",
            ));
        }
        if sources_ref.get(machine.id).is_none() {
            return Err(identity(
                machine.id,
                "successor loan publication lost its source coordinates",
            ));
        }
        let mut pending = Vec::new();
        for block in &machine.blocks {
            let successors = block.terminator.successor_edges();
            let arguments = block.terminator.successor_block_arguments();
            if successors.len() != arguments.len() {
                return Err(identity(
                    machine.id,
                    "successor loan publication has no complete edge roster",
                ));
            }
            for ((edge, target), arguments) in successors.into_iter().zip(arguments) {
                let head = machine.block(&target).ok_or_else(|| {
                    identity(
                        machine.id,
                        "successor loan publication lost its target header",
                    )
                })?;
                if arguments.len() != head.structural_parameters.len() {
                    return Err(identity(
                        machine.id,
                        "successor loan arguments differ from their target header",
                    ));
                }
                for (argument, parameter) in arguments.iter().zip(&head.structural_parameters) {
                    let Some(access) = reference_access(parameter.access) else {
                        continue;
                    };
                    let authority = terminal_semantics::structural_projection_authority(
                        machine,
                        &module.types.structural_types,
                        argument,
                    )
                    .ok_or_else(|| {
                        identity(machine.id, "successor loan has no actual source authority")
                    })?;
                    let root = machine
                        .structural_place_type(argument.place)
                        .ok_or_else(|| {
                            identity(
                                machine.id,
                                "successor loan has no original storage declaration",
                            )
                        })?;
                    if authority == parameter.access
                        && terminal_semantics::projection_stays_in_inline_storage(
                            type_index,
                            root,
                            &argument.path,
                        )
                    {
                        continue;
                    }
                    let lender = if authority == StructuralAccess::Owned {
                        Lender::Owner
                    } else {
                        Lender::Incoming
                    };
                    let end = u32::try_from(block.operations.len()).map_err(|_| {
                        identity(machine.id, "successor loan formation position exceeds u32")
                    })?;
                    pending.push(PendingSuccessorLoan {
                        argument: argument.clone(),
                        access,
                        lender,
                        edge,
                        birth: (block.id, end),
                        target: (target, 0),
                        parameter: parameter.place,
                    });
                }
            }
        }
        Ok((machine.id, pending))
    };
    let scanned = map_ordered(parallel, slots, |&slot| {
        scan_machine((slot, &module.machines[slot]))
    });
    let mut published = Vec::new();
    for item in scanned {
        let (machine_id, pending) = item?;
        if pending.is_empty() {
            continue;
        }
        let machine = module
            .machine(machine_id)
            .ok_or_else(|| identity(machine_id, "successor loan publication lost its machine"))?;
        let tables = check_tables.machines.get_mut(machine_id).ok_or_else(|| {
            identity(
                machine_id,
                "successor loan publication lost its machine tables",
            )
        })?;
        let sources = all_sources.get_mut(machine_id).ok_or_else(|| {
            identity(
                machine_id,
                "successor loan publication lost its source coordinates",
            )
        })?;
        for item in pending {
            let captured = capture_argument(machine, type_index, tables, &item.argument)?;
            let obligation = tables.obligations.push(ObligationRow {
                kind: ObligationKind::Loan {
                    captured,
                    access: item.access,
                    lender: item.lender,
                },
                created_at: ProgramPoint::Edge(item.edge),
            });
            let origin = sources.edges.get(item.edge).ok_or_else(|| {
                identity(machine_id, "successor loan has no selected source edge")
            })?;
            let emitted = sources.obligations.push(origin);
            if emitted != obligation {
                return Err(identity(
                    machine_id,
                    "successor loan and source coordinates differ",
                ));
            }
            published.push(SuccessorLoan {
                machine: machine_id,
                obligation,
                birth: item.birth,
                target: item.target,
                parameter: item.parameter,
            });
        }
        tables.places.compact();
    }
    Ok(published)
}

/// Reuse the write log's place interner, preserving evaluated index values.
/// Resolving a field uses the shared structural path walker, never its text.
fn capture_argument(
    machine: &terminal_psi::TerminalMachine,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    tables: &mut terminal_check_tables::MachineTables,
    argument: &terminal_psi::StructuralArgument,
) -> Checked<terminal_check_tables::ExactPlaceId> {
    use terminal_check_tables::bindings::{Segment, intern_projection};
    use terminal_psi::StructuralPathSegment;
    let mut captured = tables
        .roots
        .get(argument.place)
        .copied()
        .ok_or_else(|| identity(machine.id, "successor loan has no exact storage root"))?;
    let root_type = machine
        .structural_place_type(argument.place)
        .ok_or_else(|| identity(machine.id, "successor loan has no source storage type"))?;
    for (position, step) in argument.path.iter().enumerate() {
        let segment = match step {
            StructuralPathSegment::Field(_) => Segment::Field(
                terminal_semantics::runtime_structural_field(
                    type_index,
                    root_type,
                    &argument.path[..=position],
                )
                .ok_or_else(|| {
                    identity(machine.id, "successor loan field has no exact declaration")
                })?
                .id,
            ),
            StructuralPathSegment::Case(case) => Segment::Case(*case),
            StructuralPathSegment::FixedIndex(index) => Segment::FixedIndex(*index),
            StructuralPathSegment::RuntimeIndex { index, .. } => {
                Segment::RuntimeIndex { selector: *index }
            }
            StructuralPathSegment::Referent => Segment::Referent,
            _ => {
                return Err(refuse(
                    machine.id,
                    Construct::Machine,
                    Unserved::Call("successor loan does not name one captured storage place"),
                ));
            }
        };
        captured = intern_projection(machine.id, &mut tables.places, captured, segment)?;
    }
    Ok(captured)
}

fn publish_results(
    elaboration: &mut crate::Elaboration,
    selections: &[crate::Selected],
    finished_slots: &[bool],
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    seeded_semantics: &[(usize, terminal_semantics::BorrowedStorageMachineSemantics)],
    parallel: bool,
) -> Checked<Option<(terminal_semantics::ReusableModuleAnalyses, Vec<usize>)>> {
    let crate::Elaboration {
        module,
        nominal_calls,
        static_schemas: schemas,
        tables,
        sources,
        ..
    } = elaboration;
    let mut analyses = match carried {
        Some(bundle) => ModuleAnalyses::from_reusable_immutable(module, bundle),
        None => ModuleAnalyses::new_for_storage(module, parallel),
    }
    .map_err(|error| graph_unavailable(module, error))?
    .with_nominal_calls(nominal_calls);
    analyses.seed_pure_scalar_tile_summaries();
    let selected: Vec<_> = module
        .machines
        .iter()
        .enumerate()
        .filter_map(|(slot, machine)| {
            // A bodiless requirement's header is its declared relation
            // (`publish_requirements`); there are no returns to reconstruct.
            if machine.blocks.is_empty() || finished_slots.get(slot).copied().unwrap_or(false) {
                return None;
            }
            analyses
                .tiles()
                .get(slot)
                .expect("storage tile")
                .result_ref_work()
                .then_some(machine.id)
        })
        .collect();
    if selected.is_empty() {
        return Ok(Some((analyses.into_reusable(), Vec::new())));
    }
    let unavailable =
        |machine: MachineId, reason| refuse(machine, Construct::Machine, Unserved::Call(reason));
    // A selected body can return a narrower permission than its public
    // requirement promises. Calls retain the full declared lifetime union;
    // the body's actual origins remain independently reconstructed below.
    let selected_calls: Vec<_> = if selections.is_empty() {
        Vec::new()
    } else {
        let mut calls: Vec<_> = selections.iter().collect();
        if calls.len() > 1 && !calls.is_sorted_by_key(|selection| selection.implementation) {
            calls.sort_unstable_by_key(|selection| selection.implementation);
        }
        for machine in &selected {
            let start = calls.partition_point(|selection| selection.implementation < *machine);
            let end = calls.partition_point(|selection| selection.implementation <= *machine);
            for selection in &calls[start..end] {
                let required = selection.required_contract.ok_or_else(|| {
                    identity(
                        selection.caller,
                        "selected reference result requires its public requirement contract",
                    )
                })?;
                terminal_semantics::selected_reference_result(
                    module,
                    selection.caller,
                    *machine,
                    required,
                )
                .map_err(|reason| unavailable(selection.caller, reason))?;
            }
        }
        calls
    };

    if !seeded_semantics.is_empty() {
        analyses.seed_borrowed_storage_semantics(seeded_semantics);
    }
    let scoped =
        terminal_check_tables::contracts::scoped_requirement_addresses(&module.machines, schemas);
    let solve = |analysis: &mut DescriptorAnalysis<'_>, id| {
        let machine = module
            .machine(id)
            .ok_or_else(|| identity(id, "reference result lost its actual machine"))?;
        let result = machine
            .result
            .structural()
            .ok_or_else(|| identity(id, "reference result lost its structural declaration"))?;
        let Some(contents) = analysis.result_contents(module, id) else {
            if analysis.preparation_error(id).is_none()
                && matches!(
                    analysis.local_return_backing(id),
                    terminal_semantics::descriptor_results::LocalReturnBacking::Unobserved
                )
                && !terminal_psi::structural_type_contains_concrete_reference_by(
                    |id| module.structural_type(id),
                    result.structural_type,
                )
            {
                return Ok(None);
            }
            return Err(analysis
                .preparation_error(id)
                .map(|error| graph_unavailable(module, error))
                .unwrap_or_else(|| {
                    use terminal_semantics::descriptor_results::LocalReturnBacking;
                    match analysis.local_return_backing(id) {
                        LocalReturnBacking::EveryReturn => {
                            let origin = sources
                                .get(id)
                                .and_then(|machine_sources| {
                                    tables
                                        .machines
                                        .get(id)
                                        .and_then(|machine_tables| {
                                            machine_tables.obligations.iter().find_map(
                                                |(obligation_id, row)| {
                                                    matches!(
                                                        row.kind,
                                                        terminal_check_tables::obligations::ObligationKind::Loan { .. }
                                                    )
                                                    .then(|| {
                                                        machine_sources
                                                            .obligations
                                                            .get(obligation_id)
                                                    })
                                                    .flatten()
                                                    .and_then(|origin| origin.span())
                                                    .map(crate::SourceOrigin::of)
                                                },
                                            )
                                        })
                                        .or_else(|| {
                                            machine.operations().find_map(|operation| {
                                                matches!(
                                                    operation.kind,
                                                    terminal_psi::OperationKind::EstablishReference { .. }
                                                        | terminal_psi::OperationKind::EstablishAccessReference { .. }
                                                        | terminal_psi::OperationKind::EstablishElementView { .. }
                                                        | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                                                )
                                                .then(|| {
                                                    machine_sources
                                                        .operations
                                                        .get(operation.id)
                                                })
                                                .flatten()
                                                .and_then(|origin| origin.span())
                                                .map(crate::SourceOrigin::of)
                                            })
                                        })
                                })
                                .unwrap_or(crate::SourceOrigin::Unpositioned(
                                    crate::Unpositioned::MachineEntry,
                                ));
                            crate::reject(
                                id,
                                origin,
                                "returned loan would outlive its local backing storage; local storage cannot establish that promise: borrowed storage does not outlive the call",
                            )
                        }
                        LocalReturnBacking::Alternative => unavailable(
                            id,
                            "a returned loan may outlive its local backing storage; local storage cannot establish that promise",
                        ),
                        LocalReturnBacking::Unobserved
                            if machine.structural_parameters.is_empty()
                                && machine.operations().any(|operation| {
                                    matches!(
                                        operation.kind,
                                        terminal_psi::OperationKind::EstablishReference { .. }
                                            | terminal_psi::OperationKind::EstablishAccessReference { .. }
                                            | terminal_psi::OperationKind::EstablishElementView { .. }
                                            | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                                    )
                                }) =>
                        {
                            let origin = sources
                                .get(id)
                                .and_then(|machine_sources| {
                                    machine.operations().find_map(|operation| {
                                        matches!(
                                            operation.kind,
                                            terminal_psi::OperationKind::EstablishReference { .. }
                                                | terminal_psi::OperationKind::EstablishAccessReference { .. }
                                                | terminal_psi::OperationKind::EstablishElementView { .. }
                                                | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                                        )
                                        .then(|| {
                                            machine_sources
                                                .operations
                                                .get(operation.id)
                                        })
                                        .flatten()
                                        .and_then(|origin| origin.span())
                                        .map(crate::SourceOrigin::of)
                                    })
                                })
                                .unwrap_or(crate::SourceOrigin::Unpositioned(
                                    crate::Unpositioned::MachineEntry,
                                ));
                            crate::reject(
                                id,
                                origin,
                                "returned loan would outlive its local backing storage; local storage cannot establish that promise: borrowed storage does not outlive the call",
                            )
                        }
                        LocalReturnBacking::Unobserved => unavailable(
                            id,
                            "reference result has no complete actual return-source correspondence",
                        ),
                    }
                }));
        };
        let mappings = terminal_semantics::reference_result_contents(
            &module.types.structural_types,
            &machine.structural_parameters,
            result,
            &contents,
        )
        .map_err(|reason| unavailable(id, reason))?;
        if !selected_calls.is_empty() {
            let start = selected_calls.partition_point(|selection| selection.implementation < id);
            let end = selected_calls.partition_point(|selection| selection.implementation <= id);
            for selection in &selected_calls[start..end] {
                let required = selection.required_contract.ok_or_else(|| {
                    identity(
                        selection.caller,
                        "selected reference result lost its public requirement contract",
                    )
                })?;
                terminal_semantics::selected_reference_result(
                    module,
                    selection.caller,
                    id,
                    required,
                )
                .and_then(|public| {
                    public.validate_actual_sources(&machine.structural_parameters, &mappings)
                })
                .map_err(|reason| unavailable(selection.caller, reason))?;
            }
        }
        Ok(Some((id, mappings)))
    };
    let selected_slots: Vec<usize> = selected
        .iter()
        .filter_map(|&id| module.machine_position(id))
        .collect();
    let mut waves = analysis_waves(module, &analyses, selected_slots, parallel);
    let mut evictor = terminal_semantics::module_analyses::WaveSlotEvictor::from_waves(
        module,
        analyses.tiles(),
        &waves,
    );
    let mut results = Vec::new();
    let share = nominal_calls.is_empty() && scoped.values().all(|positions| positions.is_empty());
    for batch in analysis_batches(&analyses, &mut waves, share) {
        let graph = analyses
            .borrowed_storage_closure(
                batch.iter().flatten().map(|&slot| module.machines[slot].id),
                nominal_calls,
                &scoped,
            )
            .map_err(|error| graph_unavailable(module, error))?;
        for wave_slots in &mut *batch {
            let wave_ids: Vec<MachineId> = wave_slots
                .iter()
                .map(|&slot| module.machines[slot].id)
                .collect();
            let wave_out = map_with_analysis(
                parallel,
                wave_ids,
                || analyses.analysis(DescriptorSlotKind::BorrowedStorage, &graph),
                || (),
                |analysis, (), id| solve(analysis, id),
            );
            results.extend(wave_slots.iter().copied().zip(wave_out));
        }
        drop(graph);
        evictor.finish_batch(&mut analyses, batch);
    }
    // Publication and refusal priority follow machine order across waves.
    results.sort_unstable_by_key(|(slot, _)| *slot);
    let published = results
        .into_iter()
        .map(|(_, outcome)| outcome)
        .filter_map(Result::transpose)
        .collect::<Checked<Vec<_>>>()?;
    let reusable = analyses.into_reusable();
    // Commit only after every actual reference result is complete.
    let mut mutated_slots = Vec::with_capacity(published.len());
    for (id, mappings) in published {
        let slot = module
            .machine_position(id)
            .ok_or_else(|| identity(id, "reference result producer disappeared"))?;
        let machine = module
            .machines
            .get_mut(slot)
            .ok_or_else(|| identity(id, "reference result producer disappeared"))?;
        let terminal_psi::TerminalMachineResult::Structural(result) = &mut machine.contract.result
        else {
            return Err(identity(id, "reference result changed before publication"));
        };
        if result.reference_sources != mappings {
            result.reference_sources = (mappings).into();
            mutated_slots.push(slot);
        }
    }
    Ok(Some((reusable, mutated_slots)))
}

struct IndexedLoan {
    id: semantic_vocabulary::ObligationId,
    access: language_core::ReferenceAccess,
    lender: terminal_check_tables::obligations::Lender,
    root: semantic_vocabulary::PlaceId,
    path: Vec<terminal_check_tables::bindings::Segment>,
}

/// Loans of one machine grouped by creation point so parent publication finds
/// a point's loans in O(log N) instead of rescanning the full obligation table.
struct MachineLoanIndex {
    rows: Vec<(terminal_check_tables::ProgramPoint, IndexedLoan)>, // Sorted by `ProgramPoint` for range lookup.
}

impl MachineLoanIndex {
    fn build(tables: &terminal_check_tables::MachineTables) -> Result<Self, &'static str> {
        use terminal_check_tables::obligations::ObligationKind;
        let mut rows = Vec::new();
        for (id, row) in tables.obligations.iter() {
            let ObligationKind::Loan {
                captured,
                access,
                lender,
            } = row.kind
            else {
                continue;
            };
            let (root, path) = captured_path(tables, captured)?;
            rows.push((
                row.created_at,
                IndexedLoan {
                    id,
                    access,
                    lender,
                    root,
                    path,
                },
            ));
        }
        if rows.len() > 1 && !rows.is_sorted_by_key(|(point, _)| *point) {
            rows.sort_by_key(|(point, _)| *point);
        }
        Ok(Self { rows })
    }

    fn at(
        &self,
        point: terminal_check_tables::ProgramPoint,
    ) -> &[(terminal_check_tables::ProgramPoint, IndexedLoan)] {
        let start = self.rows.partition_point(|(at, _)| *at < point);
        let end = self.rows.partition_point(|(at, _)| *at <= point);
        &self.rows[start..end]
    }
}

/// Complete the existing lender column after all descriptor transports are
/// available. These rows describe actual source occurrences; 06 reconstructs
/// them before deciding any loan and grants no authority from this publication.
fn publish_parents(
    analyses: &ModuleAnalyses<'_>,
    shared_graph: Option<&DescriptorRows<'_>>,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    check_tables: &mut terminal_check_tables::CheckTables,
    sources_ref: &terminal_check_tables::CheckingRows<
        MachineId,
        terminal_check_tables::program::MachineSources,
    >,
    names_ref: &terminal_check_tables::CheckingRows<MachineId, crate::MachineNames>,
    successor_loans: &[SuccessorLoan],
    upgraded_views: &[UpgradedViewLoan],
    mut precomputed_retained_calls: Vec<PrecomputedRetainedCalls>,
    scoped: &arena::IdTable<MachineId, &[usize]>,
    slots: &[usize],
    finished_slots: &[bool],
    parallel: bool,
) -> Checked<()> {
    use terminal_check_tables::ProgramPoint;
    use terminal_check_tables::obligations::{Lender, ObligationKind};
    use terminal_semantics::descriptor_lifetimes::{
        DescriptorLocation, FlowPredecessors, descriptor_location_lifetime_indexed,
    };
    use terminal_semantics::descriptor_results::DescriptorContentsQuery;
    let module = analyses.module();
    let types = analyses.type_index();
    let prepare = |slot: usize| -> Checked<Option<_>> {
        if finished_slots.get(slot).copied().unwrap_or(false) {
            return Ok(None);
        }
        let machine = &module.machines[slot];
        let tables = check_tables.machines.get(machine.id).ok_or_else(|| {
            identity(
                machine.id,
                "reference parent publication lost its machine tables",
            )
        })?;
        let loan_index =
            MachineLoanIndex::build(tables).map_err(|reason| identity(machine.id, reason))?;
        if loan_index.rows.is_empty() {
            return Ok(None);
        }
        let mut children = tables.obligations.map(|_, _| None);
        for (created_at, loan) in &loan_index.rows {
            let id = loan.id;
            let root = loan.root;
            let segments = loan.path.as_slice();
            let root_type = machine
                .structural_place_type(root)
                .ok_or_else(|| identity(machine.id, "loan parent has no source storage type"))?;
            let element = types
                .view_element_descriptor_prefix(root_type, segments)
                .map_err(|reason| identity(machine.id, reason))?;
            if let Some(crossing) = element.or_else(|| {
                segments
                    .iter()
                    .rposition(|step| *step == terminal_check_tables::bindings::Segment::Referent)
            }) {
                // A reference loaded from `values[index]` has a parent
                // that ranges over every element the selector may
                // choose; the query keeps that range instead of one
                // static descriptor address.
                let parent = contents_query_from_segments(
                    types,
                    &module.types.structural_types,
                    root,
                    root_type,
                    &segments[..crossing],
                )
                .ok_or_else(|| {
                    identity(
                        machine.id,
                        "reference parent has no exact static descriptor path",
                    )
                })?;
                *children
                    .get_mut(id)
                    .ok_or_else(|| identity(machine.id, "parent child row disappeared"))? =
                    Some((*created_at, parent));
            } else if loan.lender == Lender::Incoming {
                // An invocation input's parent belongs to its caller. A
                // block input or new edge reborrow can instead descend
                // from a loan formed inside this machine.
                let declaration = usize::try_from(root.get())
                    .ok()
                    .and_then(|position| position.checked_sub(1))
                    .and_then(|position| machine.structural_places.get(position))
                    .filter(|place| place.id == root)
                    .ok_or_else(|| {
                        identity(machine.id, "loan parent has no actual storage declaration")
                    })?;
                if !matches!(
                    declaration.kind,
                    semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. }
                ) && !matches!(created_at, ProgramPoint::Edge(_))
                {
                    continue;
                }
                // The header carries the parent permission. The child
                // still borrows its complete captured path, including any
                // runtime index; that suffix does not name the parent's
                // descriptor. The independent loan checker reconstructs
                // this same header origin in `source_lender`.
                let parent =
                    DescriptorContentsQuery::from_location(&DescriptorLocation::whole(root));
                *children
                    .get_mut(id)
                    .ok_or_else(|| identity(machine.id, "parent child row disappeared"))? =
                    Some((*created_at, parent));
            }
        }
        // Reborrowing an existing descriptor needs its immediate parent even
        // when the machine only observes the new view locally.
        let mut view_reborrows = arena::IdSet::<semantic_vocabulary::OperationId>::default();
        let mut publish_call_payloads = |arguments, formals, before| {
            publish_payload_children(
                module,
                types,
                machine,
                &loan_index,
                arguments,
                formals,
                before,
                &mut children,
            )
        };
        for block in &machine.blocks {
            let mut before = ProgramPoint::BlockEntry(block.id);
            for operation in &block.operations {
                if let terminal_psi::OperationKind::EstablishElementView { source, .. }
                | terminal_psi::OperationKind::EstablishMutableElementView { source, .. }
                | terminal_psi::OperationKind::UpgradeMutability { source } = &operation.kind
                    && let Some(root) = machine.structural_place_type(source.place)
                    && let Some(tip) =
                        terminal_semantics::runtime_structural_path_tip(types, root, &source.path)
                    && if matches!(
                        operation.kind,
                        terminal_psi::OperationKind::UpgradeMutability { .. }
                    ) {
                        tip.shape.is_view_descriptor()
                    } else {
                        terminal_semantics::descriptor_results::is_borrowed_view_source(
                            machine, types, source,
                        )
                    }
                {
                    view_reborrows.insert(operation.id);
                }
                if let Some(call) = operation.declared_invocation() {
                    publish_call_payloads(
                        call.structural_arguments,
                        module
                            .invocation_structural_parameters(call.callee, call.required_contract),
                        before,
                    )?;
                } else if let Some(call) = operation.kind.callable_invocation() {
                    publish_call_payloads(
                        call.structural_arguments,
                        module
                            .execution
                            .callables
                            .contract(call.contract)
                            .map(|contract| contract.structural_parameters.as_slice()),
                        before,
                    )?;
                }
                before = ProgramPoint::AfterOperation(operation.id);
            }
            if let Some((_, call)) = block.terminator.declared_invocation() {
                publish_call_payloads(
                    call.structural_arguments,
                    module.invocation_structural_parameters(call.callee, call.required_contract),
                    before,
                )?;
            }
        }
        for successor in machine_loans(successor_loans, machine.id, |loan| loan.machine) {
            let parameter = machine
                .block(&successor.target.0)
                .and_then(|block| {
                    block
                        .structural_parameters
                        .iter()
                        .find(|parameter| parameter.place == successor.parameter)
                })
                .ok_or_else(|| identity(machine.id, "successor payload parent lost its header"))?;
            if terminal_semantics::borrowed_view_payload_parameter(parameter, types) {
                let row = tables
                    .obligations
                    .get(successor.obligation)
                    .ok_or_else(|| identity(machine.id, "successor parent lost its loan"))?;
                let ObligationKind::Loan { captured, .. } = row.kind else {
                    unreachable!()
                };
                let (root, path) = captured_path(tables, captured)
                    .map_err(|reason| identity(machine.id, reason))?;
                let root_type = machine.structural_place_type(root).ok_or_else(|| {
                    identity(machine.id, "successor payload parent has no source type")
                })?;
                let descriptor = contents_query_from_segments(
                    types,
                    &module.types.structural_types,
                    root,
                    root_type,
                    &path,
                )
                .ok_or_else(|| {
                    identity(
                        machine.id,
                        "successor payload parent has no exact descriptor",
                    )
                })?;
                *children.get_mut(successor.obligation).ok_or_else(|| {
                    identity(machine.id, "successor parent child row disappeared")
                })? = Some((row.created_at, descriptor));
            }
        }
        for view in machine_loans(upgraded_views, machine.id, |view| view.machine) {
            *children
                .get_mut(view.obligation)
                .ok_or_else(|| identity(machine.id, "upgraded call result lost its child row"))? =
                Some((
                    view.point,
                    DescriptorContentsQuery::from_location(&view.descriptor),
                ));
        }
        if view_reborrows.is_empty() && children.iter().all(|(_, child)| child.is_none()) {
            return Ok(None);
        }
        Ok(Some((
            slot,
            (machine, loan_index, children, view_reborrows),
        )))
    };
    let solve_machine = |analyses: &ModuleAnalyses<'_>,
                         analysis: &mut DescriptorAnalysis<'_>,
                         precomputed: &mut PrecomputedRetainedCalls,
                         query: (
        &terminal_psi::TerminalMachine,
        MachineLoanIndex,
        arena::IdTable<
            semantic_vocabulary::ObligationId,
            Option<(ProgramPoint, DescriptorContentsQuery)>,
        >,
        arena::IdSet<semantic_vocabulary::OperationId>,
    )| {
        let types = analyses.type_index();
        let (machine, loan_index, mut children, view_reborrows) = query;
        let flow = analysis
            .compact_flow_arc(machine.id)
            .map_err(|error| graph_unavailable(module, error))?;
        let predecessors = FlowPredecessors::new(&flow);
        let cutoff = terminal_semantics::reference_ends::dead_tail_cutoff_indexed(
            module,
            types,
            machine,
            &flow,
            &predecessors,
        );
        let mut op_positions = OperationPositionTable::for_machine(machine);
        let mut parents = Vec::new();
        for block in &machine.blocks {
            let mut before = ProgramPoint::BlockEntry(block.id);
            for (position, operation) in block.operations.iter().enumerate() {
                let pos_u32 = u32::try_from(position).map_err(|_| {
                    identity(machine.id, "reference formation position exceeds its graph")
                })?;
                if let Some(after_pos) = pos_u32.checked_add(1) {
                    op_positions.record(operation.id, (block.id, after_pos));
                }
                use terminal_psi::OperationKind as Op;
                let formation = match &operation.kind {
                    Op::EstablishReference { source, .. }
                    | Op::EstablishAccessReference { source, .. }
                    | Op::EstablishElementView { source, .. }
                    | Op::EstablishMutableElementView { source, .. }
                    | Op::UpgradeMutability { source } => {
                        let value_type =
                            machine.structural_place_type(source.place).ok_or_else(|| {
                                identity(
                                    machine.id,
                                    "reference formation has no source storage type",
                                )
                            })?;
                        let mut path = terminal_semantics::resolved_structural_path(
                            types,
                            value_type,
                            &source.path,
                        )
                        .map_err(|reason| identity(machine.id, reason))?;
                        let access = if matches!(operation.kind, Op::UpgradeMutability { .. }) {
                            if !view_reborrows.contains(operation.id) {
                                path.push(terminal_check_tables::bindings::Segment::Referent);
                            }
                            language_core::ReferenceAccess::Mutable
                        } else {
                            reference_access(source.access).ok_or_else(|| {
                                identity(machine.id, "reference formation has no borrowed access")
                            })?
                        };
                        Some((source.place, path, access))
                    }
                    Op::BorrowAt { element_count, .. } => {
                        let result = operation.result.as_structural().ok_or_else(|| {
                            identity(machine.id, "native reference has no result descriptor")
                        })?;
                        let value_type = module
                            .structural_type(result.structural_type)
                            .ok_or_else(|| {
                                identity(
                                    machine.id,
                                    "native reference result has no structural type",
                                )
                            })?;
                        let access = match (element_count, &value_type.shape) {
                            (None, terminal_psi::StructuralTypeShape::Reference { access, .. }) => {
                                Some(*access)
                            }
                            (Some(_), shape) => shape.native_slice_access(),
                            _ => None,
                        }
                        .ok_or_else(|| {
                            identity(machine.id, "native borrow has an invalid descriptor shape")
                        })?;
                        Some((
                            result.place,
                            Vec::new(),
                            reference_access(access).ok_or_else(|| {
                                identity(machine.id, "native reference has no borrowed access")
                            })?,
                        ))
                    }
                    _ => None,
                };
                if let Some((root, source_path, expected_access)) = formation {
                    let result = operation.result.as_structural().ok_or_else(|| {
                        identity(
                            machine.id,
                            "reference formation has no actual descriptor result",
                        )
                    })?;
                    let mut matched = None;
                    for (_, loan) in loan_index.at(before) {
                        if loan.access == expected_access
                            && loan.root == root
                            && loan.path == source_path
                            && matched.replace(loan.id).is_some()
                        {
                            return Err(identity(
                                machine.id,
                                "reference formation has no unique exact Loan row",
                            ));
                        }
                    }
                    let Some(loan_id) = matched else {
                        return Err(identity(
                            machine.id,
                            "reference formation has no unique exact Loan row",
                        ));
                    };
                    if view_reborrows.contains(operation.id) {
                        let root_type = machine.structural_place_type(root).ok_or_else(|| {
                            identity(machine.id, "view formation has no source storage type")
                        })?;
                        let source_query = contents_query_from_segments(
                            types,
                            &module.types.structural_types,
                            root,
                            root_type,
                            &source_path,
                        )
                        .ok_or_else(|| {
                            identity(machine.id, "view formation has no exact parent descriptor")
                        })?;
                        *children.get_mut(loan_id).ok_or_else(|| {
                            identity(machine.id, "view formation lost its parent child row")
                        })? = Some((before, source_query));
                    }
                    let at = (block.id, pos_u32);
                    let lifetime = descriptor_location_lifetime_indexed(
                        &flow,
                        &predecessors,
                        Some(&cutoff),
                        at,
                        &DescriptorLocation::whole(result.place),
                    );
                    if lifetime.live.contains(&at) && !lifetime.reborrows_previous() {
                        let mut refused = refuse(
                            machine.id,
                            Construct::Operation(operation.id),
                            Unserved::Call(
                                "reference formation overlaps another activation of itself",
                            ),
                        );
                        refused.source_span = sources_ref
                            .get(machine.id)
                            .and_then(|source| source.operations.get(operation.id))
                            .and_then(|origin| origin.span());
                        return Err(refused);
                    }
                    parents.push((loan_id, Some(at), lifetime));
                }
                let retained = if !call_may_retain(analyses, operation) {
                    Vec::new()
                } else if let Ok(index) =
                    precomputed.binary_search_by_key(&operation.id, |(id, _)| *id)
                {
                    std::mem::take(&mut precomputed[index].1)
                } else {
                    terminal_semantics::reference_call_lifetimes_indexed(
                        module,
                        machine,
                        operation,
                        analysis,
                        terminal_semantics::CallLifetimeIndex {
                            predecessors: &predecessors,
                            cutoff: Some(&cutoff),
                            at: (block.id, pos_u32),
                            include_surviving: true,
                        },
                    )
                    .map_err(|error| graph_unavailable(module, error))?
                };
                if !retained.is_empty() {
                    let arguments = operation.kind.structural_arguments();
                    // Each argument's own row first, in argument order, then
                    // each narrower retained region's row
                    // (`publish_retained_call_loans`).
                    let mut claimed = Vec::new();
                    let mut own = Vec::with_capacity(arguments.len());
                    for source in arguments {
                        let Some(access) = reference_access(source.access) else {
                            own.push(None);
                            continue;
                        };
                        let id = retained_loan_row_indexed(
                            types,
                            machine,
                            &loan_index,
                            before,
                            source,
                            access,
                            &claimed,
                        )
                        .map_err(|reason| identity(machine.id, reason))?
                        .ok_or_else(|| {
                            identity(machine.id, "retained call loan has no exact occurrence row")
                        })?;
                        claimed.push(id);
                        own.push(Some(id));
                    }
                    for retained in retained {
                        let argument = arguments.get(retained.position).ok_or_else(|| {
                            identity(machine.id, "retained call loan lost its argument")
                        })?;
                        let id = if retained.path == argument.path && !retained.upgraded_mutability
                        {
                            own.get(retained.position).copied().flatten()
                        } else {
                            let access = reference_access(argument.access).ok_or_else(|| {
                                identity(machine.id, "retained call loan has no borrowed input")
                            })?;
                            let region = terminal_psi::StructuralArgument {
                                place: argument.place,
                                path: (retained.path).into(),
                                access: argument.access,
                            };
                            let id = retained_loan_row_indexed(
                                types,
                                machine,
                                &loan_index,
                                before,
                                &region,
                                if retained.upgraded_mutability {
                                    language_core::ReferenceAccess::Mutable
                                } else {
                                    access
                                },
                                &claimed,
                            )
                            .map_err(|reason| identity(machine.id, reason))?;
                            claimed.extend(id);
                            id
                        }
                        .ok_or_else(|| {
                            identity(
                                machine.id,
                                "returned reference lifetime has no borrowed call occurrence",
                            )
                        })?;
                        parents.push((id, None, retained.lifetime));
                    }
                }
                before = ProgramPoint::AfterOperation(operation.id);
            }
        }
        op_positions.finish();
        for successor in machine_loans(successor_loans, machine.id, |loan| loan.machine) {
            let lifetime =
                terminal_semantics::descriptor_lifetimes::descriptor_successor_lifetime_indexed(
                    &flow,
                    &predecessors,
                    Some(&cutoff),
                    successor.birth,
                    successor.target,
                    &DescriptorLocation::whole(successor.parameter),
                )
                .ok_or_else(|| {
                    refuse(
                        machine.id,
                        Construct::Machine,
                        Unserved::Call("successor loan has no complete transported lifetime"),
                    )
                })?;
            parents.push((successor.obligation, None, lifetime));
        }
        let mut parent_positions: Vec<(
            terminal_semantics::descriptor_lifetimes::DescriptorPosition,
            usize,
        )> = Vec::new();
        for (parent_index, (_, _, life)) in parents.iter().enumerate() {
            if life.authorized.values().all(|set| set.is_empty()) {
                continue;
            }
            for &position in life.authorized.keys().chain(life.surviving.keys()) {
                parent_positions.push((position, parent_index));
            }
        }
        if parent_positions.len() > 1 {
            if !parent_positions.is_sorted() {
                parent_positions.sort_unstable();
            }
            parent_positions.dedup();
        }
        let mut local_updates = Vec::new();
        for (child, parent) in children.iter() {
            let Some((point, descriptor)) = parent else {
                continue;
            };
            let at =
                formation_position_indexed(machine, &op_positions, *point).ok_or_else(|| {
                    identity(
                        machine.id,
                        "reference reborrow has no exact formation point",
                    )
                })?;
            let child_recurring = parents.iter().find_map(|(id, birth, life)| {
                (*id == child && life.has_recurring_siblings())
                    .then_some((*birth, life))
                    .and_then(|(birth, life)| birth.map(|position| (position, life)))
            });
            let start = parent_positions.partition_point(|(position, _)| *position < at);
            let end = parent_positions.partition_point(|(position, _)| *position <= at);
            use terminal_semantics::{BorrowedLoanSource, BorrowedLoanSources};
            let lender = terminal_semantics::borrowed_contents_loan_sources(
                module,
                machine,
                analysis,
                at,
                descriptor,
                parent_positions[start..end]
                    .iter()
                    .map(|&(_, parent_index)| &parents[parent_index])
                    .filter(|(id, other_birth, other_life)| {
                        if *id == child {
                            return false;
                        }
                        if let Some((child_birth, child_life)) = child_recurring
                            && let Some(other_position) = *other_birth
                            && child_life.is_recurring_sibling(other_position)
                            && other_life.is_recurring_sibling(child_birth)
                        {
                            return false;
                        }
                        true
                    })
                    .map(|(id, _, life)| (*id, life)),
            )
            .and_then(|sources| match sources {
                BorrowedLoanSources::Selected(_) => Ok(Lender::Selected),
                other => Ok(match other.single()? {
                    BorrowedLoanSource::Owner => Lender::Owner,
                    BorrowedLoanSource::Incoming => Lender::Incoming,
                    BorrowedLoanSource::Loan(parent) => Lender::Loan(parent),
                    BorrowedLoanSource::Provider => Lender::Provider,
                }),
            })
            .map_err(|reason| {
                let mut refusal = refuse(
                    machine.id,
                    Construct::Obligation(child),
                    Unserved::Call(reason),
                );
                refusal.source_span = sources_ref
                    .get(machine.id)
                    .and_then(|source| source.obligations.get(child))
                    .and_then(|origin| origin.span());
                if refusal.source_span.is_none()
                    && let Some(name) = names_ref.get(machine.id)
                {
                    refusal.detail = format!(
                        "{} in machine `{}` at block {} position {}",
                        refusal.detail,
                        name.machine,
                        at.0.get(),
                        at.1,
                    )
                    .into_boxed_str();
                }
                refusal
            })?;
            local_updates.push((machine.id, child, lender));
        }
        Ok(local_updates)
    };
    // Loan indexes own captured paths and the child table has one slot per
    // obligation. Build and consume them within a wave. Keep only the final
    // lender edits until all the original obligations have been inspected.
    let queries = map_ordered(parallel, slots, |&slot| prepare(slot))
        .into_iter()
        .filter_map(Result::transpose)
        .collect::<Checked<Vec<_>>>()?;
    if queries.is_empty() {
        return Ok(());
    }
    let owned_graph = if shared_graph.is_none() {
        let roots = queries.iter().map(|(_, (machine, _, _, _))| machine.id);
        Some(
            analyses
                .borrowed_storage_closure(roots, nominal_calls, scoped)
                .map_err(|error| graph_unavailable(module, error))?,
        )
    } else {
        None
    };
    let graph = shared_graph
        .or(owned_graph.as_ref())
        .expect("parent wave graph prepared");
    let summaries = match graph {
        DescriptorRows::Shared { .. } => None,
        DescriptorRows::Owned(_) => Some(ModuleSummaries::borrowed_storage(module, nominal_calls)),
    };
    let reuse_precomputed_calls = matches!(graph, DescriptorRows::Shared { .. });
    let jobs: Vec<_> = queries
        .into_iter()
        .map(|(slot, query)| {
            let calls = if reuse_precomputed_calls && let Ok(wave_pos) = slots.binary_search(&slot)
            {
                std::mem::take(&mut precomputed_retained_calls[wave_pos])
            } else {
                Vec::new()
            };
            (query, calls)
        })
        .collect();
    let per_machine = map_with_analysis(
        parallel,
        jobs,
        || shared_analysis(analyses, graph, summaries.as_ref(), nominal_calls),
        || (),
        |analysis, (), (query, mut calls)| solve_machine(analyses, analysis, &mut calls, query),
    );
    drop(owned_graph);
    let updates = per_machine.into_iter().collect::<Checked<Vec<_>>>()?;
    for (machine, child, lender) in updates.into_iter().flatten() {
        let row = check_tables
            .machines
            .get_mut(machine)
            .and_then(|tables| tables.obligations.get_mut(child))
            .ok_or_else(|| {
                identity(
                    machine,
                    "reference parent publication lost its exact Loan row",
                )
            })?;
        let ObligationKind::Loan { lender: slot, .. } = &mut row.kind else {
            return Err(identity(
                machine,
                "reference parent publication changed obligation kind",
            ));
        };
        *slot = lender;
    }
    Ok(())
}

fn contents_query_from_segments(
    types: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    raw_types: &[terminal_psi::StructuralTypeDeclaration],
    root: semantic_vocabulary::PlaceId,
    root_type: semantic_vocabulary::StructuralTypeId,
    segments: &[terminal_check_tables::bindings::Segment],
) -> Option<terminal_semantics::descriptor_results::DescriptorContentsQuery> {
    use terminal_check_tables::bindings::Segment;
    use terminal_semantics::descriptor_lifetimes::DescriptorLocation;
    use terminal_semantics::descriptor_results::{DescriptorContentsQuery, DescriptorContentsStep};
    if let Some(location) = DescriptorLocation::captured(root, segments) {
        return Some(DescriptorContentsQuery::from_location(&location));
    }
    let mut query = DescriptorContentsQuery {
        root,
        steps: Vec::with_capacity(segments.len()),
    };
    let mut tip = root_type;
    let mut static_prefix = Vec::new();
    for segment in segments {
        match segment {
            Segment::RuntimeIndex { .. } | Segment::AnyElement => {
                tip = types.descriptor_location_type(tip, &static_prefix)?;
                query
                    .steps
                    .extend(static_prefix.drain(..).map(DescriptorContentsStep::Address));
                let element = match types.find(tip)?.shape {
                    terminal_psi::StructuralTypeShape::FixedArray { element, .. }
                    | terminal_psi::StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                query.steps.push(DescriptorContentsStep::Element {
                    element,
                    selector: None,
                });
                tip = element;
            }
            Segment::Field(_) | Segment::Case(_) | Segment::FixedIndex(_) | Segment::Referent => {
                static_prefix.push(*segment);
            }
            _ => return None,
        }
    }
    let tail_valid = static_prefix.is_empty()
        || types
            .descriptor_location_type(tip, &static_prefix)
            .is_some();
    query.steps.extend(
        static_prefix
            .into_iter()
            .map(DescriptorContentsStep::Address),
    );
    if !tail_valid {
        // Byte-view field leaves have no standalone structural declaration;
        // defer to the full query validator only for that rare tail form.
        query.validate(raw_types, root_type)?;
    }
    Some(query)
}

/// The unclaimed `Loan` row formed at `before` that captures exactly
/// `source` with `access`, looked up through the pre-indexed loan table.
fn retained_loan_row_indexed(
    types: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &terminal_psi::TerminalMachine,
    loan_index: &MachineLoanIndex,
    before: terminal_check_tables::ProgramPoint,
    source: &terminal_psi::StructuralArgument,
    access: language_core::ReferenceAccess,
    claimed: &[semantic_vocabulary::ObligationId],
) -> Result<Option<semantic_vocabulary::ObligationId>, &'static str> {
    let value_type = machine
        .structural_place_type(source.place)
        .ok_or("retained call loan has no source type")?;
    let source_path =
        terminal_semantics::resolved_structural_path(types, value_type, &source.path)?;
    for (_, loan) in loan_index.at(before) {
        if loan.access == access
            && !claimed.contains(&loan.id)
            && loan.root == source.place
            && loan.path == source_path
        {
            return Ok(Some(loan.id));
        }
    }
    Ok(None)
}

/// A view formal borrows payload permission. A reference formal instead
/// borrows the descriptor's storage and keeps its ordinary storage parent.
fn publish_payload_children(
    module: &TerminalModule,
    types: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &terminal_psi::TerminalMachine,
    loan_index: &MachineLoanIndex,
    arguments: &[terminal_psi::StructuralArgument],
    formals: Option<&[terminal_psi::StructuralParameterDeclaration]>,
    before: terminal_check_tables::ProgramPoint,
    children: &mut arena::IdTable<
        semantic_vocabulary::ObligationId,
        Option<(
            terminal_check_tables::ProgramPoint,
            terminal_semantics::descriptor_results::DescriptorContentsQuery,
        )>,
    >,
) -> Checked<()> {
    use terminal_semantics::descriptor_results::descriptor_contents_query;
    let formals = formals
        .ok_or_else(|| identity(machine.id, "payload loan has no exact callable contract"))?;
    if formals.len() != arguments.len() {
        return Err(identity(
            machine.id,
            "payload loan arguments differ from callable formals",
        ));
    }
    let mut claimed = Vec::new();
    for (argument, formal) in arguments.iter().zip(formals) {
        let Some(access) = reference_access(argument.access) else {
            continue;
        };
        if !terminal_semantics::borrowed_view_payload_parameter(formal, types) {
            continue;
        }
        let value_type = machine
            .structural_place_type(argument.place)
            .ok_or_else(|| identity(machine.id, "payload loan has no source type"))?;
        let query = descriptor_contents_query(
            &module.types.structural_types,
            argument.place,
            value_type,
            &argument.path,
            None,
        )
        .ok_or_else(|| identity(machine.id, "payload loan has no exact source descriptor"))?;
        let id = retained_loan_row_indexed(
            types, machine, loan_index, before, argument, access, &claimed,
        )
        .map_err(|reason| identity(machine.id, reason))?
        .ok_or_else(|| identity(machine.id, "payload call loan has no exact occurrence row"))?;
        claimed.push(id);
        *children
            .get_mut(id)
            .ok_or_else(|| identity(machine.id, "payload child row disappeared"))? =
            Some((before, query));
    }
    Ok(())
}

fn reference_access(
    access: terminal_psi::StructuralAccess,
) -> Option<language_core::ReferenceAccess> {
    Some(match access {
        terminal_psi::StructuralAccess::SharedBorrow => language_core::ReferenceAccess::Shared,
        terminal_psi::StructuralAccess::MutableBorrow => language_core::ReferenceAccess::Mutable,
        terminal_psi::StructuralAccess::WriteOnlyBorrow => {
            language_core::ReferenceAccess::WriteOnly
        }
        terminal_psi::StructuralAccess::Owned => return None,
    })
}

fn captured_path(
    tables: &terminal_check_tables::MachineTables,
    mut place: terminal_check_tables::ExactPlaceId,
) -> Result<
    (
        semantic_vocabulary::PlaceId,
        Vec<terminal_check_tables::bindings::Segment>,
    ),
    &'static str,
> {
    use terminal_check_tables::bindings::PlaceOrigin;
    let mut path = Vec::new();
    for _ in 0..tables.places.len() {
        let row = tables
            .places
            .get(place)
            .ok_or("reference capture has no live place row")?;
        match row.origin {
            PlaceOrigin::Root(root) => {
                path.reverse();
                return Ok((root, path));
            }
            PlaceOrigin::Projection { parent, segment } => {
                path.push(segment);
                place = parent;
            }
        }
    }
    Err("reference capture does not reach its exact storage root")
}

struct OperationPositionTable {
    // Indexed by `operation_id - 1` when `max_operation_id <= max(2 * count, 64)`.
    dense_positions: Vec<Option<terminal_semantics::descriptor_lifetimes::DescriptorPosition>>,
    // Fallback for sparse IDs; sorted in `finish()` for binary search.
    sparse_positions: Vec<(
        semantic_vocabulary::OperationId,
        terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    )>,
}

impl OperationPositionTable {
    fn for_machine(machine: &terminal_psi::TerminalMachine) -> Self {
        let mut operation_count = 0usize;
        let mut max_operation_id = 0u64;
        for block in &machine.blocks {
            operation_count = operation_count.saturating_add(block.operations.len());
            for operation in &block.operations {
                max_operation_id = max_operation_id.max(operation.id.get());
            }
        }
        Self::with_bounds(operation_count, max_operation_id)
    }

    fn with_bounds(operation_count: usize, max_operation_id: u64) -> Self {
        let dense_cap = (operation_count as u64).saturating_mul(2).max(64);
        let dense_len = if max_operation_id <= dense_cap {
            usize::try_from(max_operation_id).unwrap_or(0)
        } else {
            0
        };
        Self {
            dense_positions: vec![None; dense_len],
            sparse_positions: Vec::new(),
        }
    }

    fn record(
        &mut self,
        operation: semantic_vocabulary::OperationId,
        position: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) {
        if let Some(operation_index) = operation
            .get()
            .checked_sub(1)
            .and_then(|raw| usize::try_from(raw).ok())
            && let Some(slot) = self.dense_positions.get_mut(operation_index)
        {
            *slot = Some(position);
            return;
        }
        self.sparse_positions.push((operation, position));
    }

    fn finish(&mut self) {
        if self.sparse_positions.len() > 1 && !self.sparse_positions.is_sorted_by_key(|(id, _)| *id)
        {
            self.sparse_positions.sort_unstable_by_key(|(id, _)| *id);
        }
    }

    fn get(
        &self,
        operation: semantic_vocabulary::OperationId,
    ) -> Option<terminal_semantics::descriptor_lifetimes::DescriptorPosition> {
        if let Some(operation_index) = operation
            .get()
            .checked_sub(1)
            .and_then(|raw| usize::try_from(raw).ok())
            && let Some(&Some(position)) = self.dense_positions.get(operation_index)
        {
            return Some(position);
        }
        self.sparse_positions
            .binary_search_by_key(&operation, |(id, _)| *id)
            .ok()
            .map(|sparse_index| self.sparse_positions[sparse_index].1)
    }
}

fn formation_position_indexed(
    machine: &terminal_psi::TerminalMachine,
    op_positions: &OperationPositionTable,
    point: terminal_check_tables::ProgramPoint,
) -> Option<terminal_semantics::descriptor_lifetimes::DescriptorPosition> {
    match point {
        // Cleanup invokes a Unit consumer; it is not a source descriptor
        // formation. Its ordered state belongs to invocation replay.
        terminal_check_tables::ProgramPoint::BeforeCleanup { .. }
        | terminal_check_tables::ProgramPoint::AfterCleanup { .. } => None,
        terminal_check_tables::ProgramPoint::BlockEntry(block) => Some((block, 0)),
        terminal_check_tables::ProgramPoint::AfterOperation(operation) => {
            op_positions.get(operation)
        }
        terminal_check_tables::ProgramPoint::Edge(edge) => {
            machine.blocks.iter().find_map(|block| {
                block
                    .terminator
                    .successor_edges()
                    .iter()
                    .any(|(candidate, _)| *candidate == edge)
                    .then(|| {
                        u32::try_from(block.operations.len())
                            .ok()
                            .map(|position| (block.id, position))
                    })
                    .flatten()
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::NumericId;
    use terminal_check_tables::RefusalReason;
    use terminal_check_tables::obligations::{Lender, ObligationKind, ObligationRow};
    #[test]
    fn loan_ranges_preserve_occurrences_and_skip_absent_owners() {
        let first = MachineId::new(1).unwrap();
        let last = MachineId::new(3).unwrap();
        let rows = [(first, 4), (first, 2), (last, 3)];
        let loans = |owner| machine_loans(&rows, owner, |row| row.0);
        assert_eq!(loans(first), &rows[..2]);
        assert!(loans(MachineId::new(2).unwrap()).is_empty());
        assert_eq!(loans(last), &rows[2..]);
        assert!(loans(MachineId::new(4).unwrap()).is_empty());
    }

    #[test]
    fn loan_index_rejects_dangling_captured_place_as_foreign_identity() {
        let mut tables = terminal_check_tables::MachineTables::default();
        tables
            .places
            .push(terminal_check_tables::bindings::PlaceRow {
                origin: terminal_check_tables::bindings::PlaceOrigin::Root(
                    semantic_vocabulary::PlaceId::new(1).unwrap(),
                ),
                children: terminal_check_tables::bindings::Children::Empty,
            });
        let dangling = terminal_check_tables::ExactPlaceId::new(2).unwrap();
        tables.obligations.push(ObligationRow {
            kind: ObligationKind::Loan {
                captured: dangling,
                access: language_core::ReferenceAccess::Shared,
                lender: Lender::Owner,
            },
            created_at: terminal_check_tables::ProgramPoint::BlockEntry(
                semantic_vocabulary::BlockId::new(1).unwrap(),
            ),
        });
        let error = match MachineLoanIndex::build(&tables)
            .map_err(|reason| identity(MachineId::new(1).unwrap(), reason))
        {
            Ok(_) => panic!("dangling captured place must be refused"),
            Err(error) => error,
        };
        assert_eq!(error.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            error.detail.as_ref(),
            "reference capture has no live place row"
        );
    }

    #[test]
    fn publish_successor_loans_rejects_missing_machine_tables_as_foreign_identity() {
        let machine_id = MachineId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(machine_id);
        module
            .machines
            .push(super::super::empty_machine(machine_id));
        let mut tables = terminal_check_tables::CheckTables::default();
        let mut sources = terminal_check_tables::CheckingRows::default();
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let all_slots: Vec<usize> = (0..module.machines.len()).collect();
        let error = match publish_successor_loans(
            &module,
            &type_index,
            &mut tables,
            &mut sources,
            &all_slots,
            &[],
            false,
        ) {
            Ok(_) => panic!("missing machine tables must be refused"),
            Err(error) => error,
        };
        assert_eq!(error.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            error.detail.as_ref(),
            "successor loan publication lost its machine tables"
        );
    }

    #[test]
    fn loan_index_preserves_lender_and_point_ranges() {
        let mut tables = terminal_check_tables::MachineTables::default();
        let root1 = semantic_vocabulary::PlaceId::new(1).unwrap();
        let p1 = tables
            .places
            .push(terminal_check_tables::bindings::PlaceRow {
                origin: terminal_check_tables::bindings::PlaceOrigin::Root(root1),
                children: terminal_check_tables::bindings::Children::Empty,
            });
        let b1 = semantic_vocabulary::BlockId::new(1).unwrap();
        let op1 = semantic_vocabulary::OperationId::new(1).unwrap();
        let pt_entry = terminal_check_tables::ProgramPoint::BlockEntry(b1);
        let pt_after = terminal_check_tables::ProgramPoint::AfterOperation(op1);

        let ob_after = tables.obligations.push(ObligationRow {
            kind: ObligationKind::Loan {
                captured: p1,
                access: language_core::ReferenceAccess::Mutable,
                lender: Lender::Incoming,
            },
            created_at: pt_after,
        });
        let ob_entry = tables.obligations.push(ObligationRow {
            kind: ObligationKind::Loan {
                captured: p1,
                access: language_core::ReferenceAccess::Shared,
                lender: Lender::Owner,
            },
            created_at: pt_entry,
        });

        let index = MachineLoanIndex::build(&tables).expect("valid loan index");
        assert_eq!(index.rows.len(), 2);
        let at_entry = index.at(pt_entry);
        assert_eq!(at_entry.len(), 1);
        assert_eq!(at_entry[0].1.id, ob_entry);
        assert_eq!(at_entry[0].1.lender, Lender::Owner);
        assert_eq!(at_entry[0].1.root, root1);

        let at_after = index.at(pt_after);
        assert_eq!(at_after.len(), 1);
        assert_eq!(at_after[0].1.id, ob_after);
        assert_eq!(at_after[0].1.lender, Lender::Incoming);
    }

    #[test]
    fn operation_position_table_handles_dense_and_sparse_ids() {
        let machine = super::super::empty_machine(MachineId::new(1).unwrap());
        let b1 = semantic_vocabulary::BlockId::new(1).unwrap();
        let b2 = semantic_vocabulary::BlockId::new(2).unwrap();
        let op1 = semantic_vocabulary::OperationId::new(1).unwrap();
        let op3 = semantic_vocabulary::OperationId::new(3).unwrap();
        let op_missing = semantic_vocabulary::OperationId::new(2).unwrap();

        // Dense IDs go straight into O(1) direct array storage with no sparse entries.
        let mut dense = OperationPositionTable::with_bounds(2, 3);
        dense.record(op3, (b2, 5));
        dense.record(op1, (b1, 1));
        dense.finish();
        assert!(dense.sparse_positions.is_empty());
        assert_eq!(
            formation_position_indexed(
                &machine,
                &dense,
                terminal_check_tables::ProgramPoint::AfterOperation(op1),
            ),
            Some((b1, 1))
        );
        assert_eq!(
            formation_position_indexed(
                &machine,
                &dense,
                terminal_check_tables::ProgramPoint::AfterOperation(op3),
            ),
            Some((b2, 5))
        );
        assert_eq!(
            formation_position_indexed(
                &machine,
                &dense,
                terminal_check_tables::ProgramPoint::AfterOperation(op_missing),
            ),
            None
        );
        assert_eq!(
            formation_position_indexed(
                &machine,
                &dense,
                terminal_check_tables::ProgramPoint::BlockEntry(b2),
            ),
            Some((b2, 0))
        );

        // Arbitrarily sparse IDs bypass dense allocation and sort cleanly for binary search.
        let op_high = semantic_vocabulary::OperationId::new(100_000).unwrap();
        let op_mid = semantic_vocabulary::OperationId::new(50_000).unwrap();
        let mut sparse = OperationPositionTable::with_bounds(2, op_high.get());
        sparse.record(op_high, (b2, 9));
        sparse.record(op_mid, (b1, 4));
        sparse.finish();
        assert!(sparse.dense_positions.is_empty());
        assert_eq!(sparse.get(op_mid), Some((b1, 4)));
        assert_eq!(sparse.get(op_high), Some((b2, 9)));
        assert_eq!(sparse.get(op1), None);
    }
}
