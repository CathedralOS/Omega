/*
  Wave 2 — Acyclic E-Graph (`aegraph`) + Sethi-Ullman Register-Pressure-Aware DP
  over pure basic-block expression DAGs in `02_selected-instructions-to-selected-instructions`.

  Pipeline role:
  - Runs on virtual-register selected instructions (after target ISA selection,
    before physical register allocation) for AArch64 and x86-64.
  - Partitions each basic block into maximal pure, side-effect-free, non-trapping
    64-bit scalar expression regions separated by barriers (memory accesses,
    calls, branches, traps, flag-defining/flag-reading ops, multi-def or
    fixed/tied operand instructions, and boundary settlements).
  - With `SelectedRegionLookback`, tries folding the preceding region's final pure producer into its consumers
    across independent loads and address operations (`analysis/visibility.rs`). The
    intervening instructions never enter the graph.
  - Builds a flat-arena acyclic e-graph (`egraph.rs`), seeds Stage-03
    `ProvedValueRanges` intervals for 64-bit single-def entry parameters and
    single-def constant definitions, runs target-aware algebraic and
    strength-reduction saturation (`rewrites.rs`), and compares single- and multi-root
    schedules using sharing-aware, register-pressure-aware extraction
    (`dp_extract/dp_extract.rs`).
  - Ranks AArch64 and x86-64 SIMD placements on dependency length, issue demand and
    estimated spills before encoded bytes. Other regions keep size first.
*/

#[cfg(feature = "dag-bytes")]
#[path = "bytes/byte_capture.rs"]
mod byte_capture;
#[path = "bytes/byte_cost/byte_cost.rs"]
mod byte_cost;
#[cfg(all(test, feature = "dag-bytes"))]
#[path = "bytes/byte_matrix.rs"]
mod byte_matrix;
#[cfg(test)]
#[path = "bytes/byte_oracle.rs"]
mod byte_oracle;
#[cfg(test)]
#[path = "bytes/byte_placement.rs"]
mod byte_placement;
#[cfg(test)]
#[path = "bytes/byte_replay/byte_replay.rs"]
mod byte_replay;
#[cfg(test)]
#[path = "bytes/byte_report.rs"]
mod byte_report;
#[cfg(test)]
#[path = "bytes/byte_site_replay/byte_site_replay.rs"]
mod byte_site_replay;
#[cfg(feature = "dag-bytes")]
#[path = "bytes/byte_sites/byte_sites.rs"]
pub(crate) mod byte_sites;
#[path = "bytes/copy_validation.rs"]
mod copy_validation;
#[cfg(test)]
#[path = "bytes/cost_calibrator.rs"]
pub(crate) mod cost_calibrator;
#[cfg(any(test, feature = "dag-profile"))]
#[path = "tests/dag_oracle.rs"]
mod dag_oracle;
#[cfg(feature = "dag-profile")]
mod dag_profile;
#[cfg(test)]
#[path = "tests/dag_tests.rs"]
mod dag_tests;
#[path = "dp_extract/dp_extract.rs"]
pub(crate) mod dp_extract;
pub(crate) mod egraph;
#[cfg(test)]
#[path = "tests/encoded_cost_tests.rs"]
mod encoded_cost_tests;
#[path = "analysis/entry_ranges.rs"]
mod entry_ranges;
#[cfg(any(test, feature = "dag-profile"))]
mod schedule_oracle;
#[cfg(feature = "dag-trial")]
#[path = "trial/trial.rs"]
pub(crate) mod trial;
pub(crate) use entry_ranges::EntryRanges;
#[cfg(test)]
#[path = "tests/entry_tests.rs"]
mod entry_tests;
#[path = "analysis/known_bits.rs"]
mod known_bits;
#[cfg(test)]
#[path = "noltis/noltis.rs"]
mod noltis;
mod placement;
#[cfg(test)]
#[path = "tests/region_benchmarks.rs"]
mod region_benchmarks;
pub(crate) mod rewrites;
#[cfg(test)]
#[path = "tests/truncation_tests.rs"]
mod truncation_tests;
#[path = "analysis/visibility.rs"]
mod visibility;

#[cfg(any(test, feature = "dag-bytes"))]
use operation_evidence::value_ranges::MachineValueRanges;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    RegisterClassId, RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
    RegisterUnitId,
};
use selected_instructions::compaction::{EdgeRegister, successor_registers};
use selected_instructions::{
    SelectedConstraintKeys, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction, terminator_successors,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
use target::Architecture;

use self::dp_extract::{DpExtraction, TargetCostModel};
use self::egraph::{AeGraph, EClassId, ENode, RegFileClass};
use self::rewrites::{KnownFlagOutcome, TargetRewriteCaps};

const MAX_SATURATION_ITERS: usize = 3;

/// Optimizes pure basic-block expression DAGs in `function` using the acyclic
/// e-graph and Sethi-Ullman register-pressure-aware DP extractor.
///
/// Returns `true` if any basic block was rewritten.
pub(crate) fn optimize_function_aegraph(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    proved_value_ranges: Option<EntryRanges<'_>>,
) -> bool {
    let arch = environment.physical().model().architecture;
    if !matches!(arch, Architecture::Aarch64 | Architecture::X86_64) {
        return false;
    }
    let model = TargetCostModel::for_architecture(arch);
    optimize_function_aegraph_with_model(
        function,
        environment,
        keys,
        gpr64_class,
        proved_value_ranges,
        &model,
    )
}

/// Variant taking an explicit [`TargetCostModel`] (used by unit tests to test
/// configurable register budgets and spill penalties).
pub(crate) fn optimize_function_aegraph_with_model(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    proved_value_ranges: Option<EntryRanges<'_>>,
    model: &TargetCostModel,
) -> bool {
    let run = |function: &mut SelectedFunction| {
        optimize_graph_body(
            function,
            environment,
            keys,
            gpr64_class,
            proved_value_ranges,
            model,
        )
    };
    #[cfg(feature = "dag-trial")]
    return trial::reuse::optimize(
        function,
        environment,
        keys,
        gpr64_class,
        proved_value_ranges,
        model,
        run,
    );
    #[cfg(not(feature = "dag-trial"))]
    run(function)
}

fn optimize_graph_body(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    proved_value_ranges: Option<EntryRanges<'_>>,
    model: &TargetCostModel,
) -> bool {
    let _scope = GraphScope(GRAPH_MACHINE.replace(Some(function.machine.get())));
    graph_event(format_args!(
        "graph exact={} revisit={} extended={} lookback={}",
        model.search.exact, model.search.revisit, model.search.extended, model.search.lookback
    ));
    let arch = model.arch;
    if !matches!(arch, Architecture::Aarch64 | Architecture::X86_64) {
        return false;
    }
    let Some(emit_rows) = EmitRows::resolve(environment, keys, arch) else {
        #[cfg(feature = "dag-bytes")]
        byte_sites::bypass(arch, function, 'u');
        return false;
    };

    let vreg_cap = function
        .virtual_registers
        .iter()
        .map(|r| r.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    if vreg_cap == 0 {
        #[cfg(feature = "dag-bytes")]
        byte_sites::bypass(arch, function, 'n');
        return false;
    }

    // Dense per-vreg tables (zero HashMap/BTreeMap).
    let vec128_class = emit_rows.vec128_class;
    let mut def_count = vec![0u32; vreg_cap];
    let mut is_gpr64 = vec![false; vreg_cap];
    let mut is_vec128 = vec![false; vreg_cap];
    let mut known_consts: Vec<Option<u64>> = vec![None; vreg_cap];
    let mut entry_ranges: Vec<Option<operation_evidence::value_ranges::ValueRange>> =
        vec![None; vreg_cap];

    for vr in &function.virtual_registers {
        let idx = vr.id.0 as usize;
        is_gpr64[idx] = vr.class == gpr64_class;
        is_vec128[idx] = vec128_class.is_some_and(|vc| vr.class == vc);
        if vr.origin.is_entry_defined()
            || vr.entry_fixed_view.is_some()
            || matches!(vr.origin, VirtualRegisterOrigin::BlockParameter { .. })
        {
            def_count[idx] = def_count[idx].saturating_add(1);
        }
        if let Some(ranges) = proved_value_ranges
            && let VirtualRegisterOrigin::EntryParameter { source_value, .. } = vr.origin
        {
            // A packed range bounds each lane, independently of the scalar ABI word.
            entry_ranges[idx] = if is_vec128[idx] {
                ranges
                    .checked
                    .and_then(|checked| checked.parameter(source_value))
            } else {
                ranges.incoming(vr)
            };
        }
    }

    let mut total_uses = vec![0u32; vreg_cap];
    let mut is_edge_transfer_arg = vec![false; vreg_cap];
    let mut initial_def_inst: Vec<Option<SelectedInstructionId>> = vec![None; vreg_cap];
    let mut next_inst_id = 0u32;

    for block in &function.blocks {
        for inst in &block.instructions {
            next_inst_id = next_inst_id.max(inst.id.0.saturating_add(1));
            for op in &inst.operands {
                let idx = op.virtual_register.0 as usize;
                if idx >= vreg_cap {
                    continue;
                }
                if op.access.writes() {
                    def_count[idx] = def_count[idx].saturating_add(1);
                    initial_def_inst[idx] = Some(inst.id);
                }
                if op.access.reads() {
                    total_uses[idx] = total_uses[idx].saturating_add(1);
                }
            }
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Def
                && let Some(c) = integer_value_to_u64(value)
            {
                let idx = inst.operands[0].virtual_register.0 as usize;
                if idx < vreg_cap {
                    known_consts[idx] = Some(c);
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        next_inst_id = next_inst_id.max(term.id.0.saturating_add(1));
        for op in &term.operands {
            let idx = op.virtual_register.0 as usize;
            if idx < vreg_cap {
                if op.access.writes() {
                    def_count[idx] = def_count[idx].saturating_add(1);
                }
                if op.access.reads() {
                    total_uses[idx] = total_uses[idx].saturating_add(1);
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, r| {
                let idx = r.0 as usize;
                if idx < vreg_cap {
                    match role {
                        EdgeRegister::Parameter | EdgeRegister::CaseParameter => {
                            def_count[idx] = def_count[idx].saturating_add(1);
                        }
                        EdgeRegister::Argument | EdgeRegister::Case => {
                            total_uses[idx] = total_uses[idx].saturating_add(1);
                            is_edge_transfer_arg[idx] = true;
                        }
                        EdgeRegister::Structural => {
                            total_uses[idx] = total_uses[idx].saturating_add(1);
                        }
                    }
                }
            });
        }
    }

    // Clear constant/range facts for any multi-def virtual register.
    for idx in 0..vreg_cap {
        if def_count[idx] != 1 {
            known_consts[idx] = None;
            entry_ranges[idx] = None;
        }
    }

    if let Some(ranges) = proved_value_ranges {
        ranges.normalized(function, |source, destination, range| {
            if def_count[source.0 as usize] == 1 && def_count[destination.0 as usize] == 1 {
                entry_ranges[destination.0 as usize] = Some(range);
            }
        });
        if let Some(selected_ranges) = ranges.selected() {
            for &(vreg, range) in selected_ranges.register_ranges.iter() {
                let idx = vreg.0 as usize;
                if idx < vreg_cap && def_count[idx] == 1 {
                    entry_ranges[idx] = Some(match entry_ranges[idx] {
                        Some(existing) => egraph::refine_word_range(existing, range),
                        None => range,
                    });
                }
            }
        }
    }

    // Forward single-def SSA interval propagation across blocks and pure-region
    // barriers so loop bodies and multi-region blocks preserve proved scalar and
    // SIMD lane ranges on `External` / `ExternalVec` leaves.
    propagate_function_vreg_ranges(function, &def_count, &mut entry_ranges);

    // Sorted barrier instruction IDs from memory_accesses, boundary_settlements,
    // normalized_foreign_calls, and non-entry-live-in virtual registers whose
    // origin anchors an unrelated instruction (so rewriting a pure region never
    // orphans their origin).
    let protected_foreign_ops =
        crate::selected_rewrites::vector_promotion::cleanup::collect_protected_foreign_ops(
            function,
        );
    let mut mem_inst_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|a| a.instruction)
        .collect();
    for vr in &function.virtual_registers {
        if vr.entry_fixed_view.is_none()
            && let Some(anchor) = vr.origin.origin_instruction()
            && initial_def_inst.get(vr.id.0 as usize).copied().flatten() != Some(anchor)
        {
            mem_inst_ids.push(anchor);
        }
    }
    mem_inst_ids.extend(
        crate::selected_rewrites::vector_promotion::cleanup::collect_protected_foreign_return_transport_inst_ids(
            function,
        ),
    );
    mem_inst_ids.sort_unstable();
    mem_inst_ids.dedup();

    let has_settlements = !function.boundary_settlements.is_empty();

    #[cfg(feature = "dag-bytes")]
    let visit = byte_sites::inventory(
        arch,
        function,
        proved_value_ranges.and_then(|ranges| ranges.checked),
        |instruction| {
            is_pure_aegraph_inst(
                instruction,
                &def_count,
                &is_gpr64,
                &is_vec128,
                &is_edge_transfer_arg,
                &mem_inst_ids,
                &protected_foreign_ops,
                &emit_rows,
            )
        },
    );

    let mut next_vreg_id = vreg_cap as u32;
    let mut new_scratch_vregs: Vec<VirtualRegister> = Vec::new();
    let mut region_scratch: Option<RegionScratch> = None;
    let mut live_implicit = LiveImplicitUnits::default();
    let mut saved_ranges = Vec::new();
    let mut any_changed = false;

    for block_idx in 0..function.blocks.len() {
        #[cfg(feature = "dag-profile")]
        let mut profile = dag_profile::Block::default();
        if has_settlements
            && function
                .boundary_settlements
                .iter()
                .any(|bs| bs.block == function.blocks[block_idx].id)
        {
            #[cfg(feature = "dag-profile")]
            eprintln!(
                "DAG settlement {}",
                function.blocks[block_idx].instructions.len()
            );
            continue;
        }
        let block_len = function.blocks[block_idx].instructions.len();
        if block_len == 0 {
            continue;
        }

        // Skip blocks that contain no pure aegraph instructions before computing
        // implicit-unit liveness or allocating region scratch.
        let Some(first_pure) = function.blocks[block_idx]
            .instructions
            .iter()
            .position(|inst| {
                is_pure_aegraph_inst(
                    inst,
                    &def_count,
                    &is_gpr64,
                    &is_vec128,
                    &is_edge_transfer_arg,
                    &mem_inst_ids,
                    &protected_foreign_ops,
                    &emit_rows,
                )
            })
        else {
            #[cfg(feature = "dag-profile")]
            profile.report(
                &function.blocks[block_idx].instructions,
                &mem_inst_ids,
                &is_edge_transfer_arg,
                &def_count,
            );
            continue;
        };

        // Apply the selector's guard facts only after function-wide propagation.
        // The graph may combine regions within this block. No other block can
        // use these refinements, even if it reads the same single-def register.
        if let Some(selected) = proved_value_ranges.and_then(EntryRanges::selected) {
            for &(register, bound) in selected.block_refinements(function.blocks[block_idx].id) {
                let index = register.0 as usize;
                if def_count.get(index) != Some(&1) {
                    continue;
                }
                let previous = entry_ranges[index];
                let refined = match previous {
                    Some(existing) => Some(egraph::refine_word_range(existing, bound)),
                    None => Some(bound),
                };
                if refined != previous {
                    saved_ranges.push((index, previous));
                    entry_ranges[index] = refined;
                }
            }
        }

        let scratch = region_scratch.get_or_insert_with(|| RegionScratch::new(vreg_cap));

        // Backward scan for live implicit register units (e.g. NZCV / RFLAGS /
        // ABI-preserved units) at each instruction using hoisted bitmasks.
        live_implicit.populate(&function.blocks[block_idx]);

        // Partition block into maximal pure regions separated by barriers.
        // Allocate `new_block_insts` lazily on the first rewritten region so
        // unchanged blocks incur zero instruction clones or Vec allocations.
        let mut new_block_insts: Option<Vec<SelectedInstruction>> = None;
        let mut previous_end = 0;
        let mut i = first_pure;

        while i < block_len {
            if !is_pure_aegraph_inst(
                &function.blocks[block_idx].instructions[i],
                &def_count,
                &is_gpr64,
                &is_vec128,
                &is_edge_transfer_arg,
                &mem_inst_ids,
                &protected_foreign_ops,
                &emit_rows,
            ) {
                if let Some(out) = &mut new_block_insts {
                    out.push(function.blocks[block_idx].instructions[i].clone());
                }
                i += 1;
                continue;
            }

            let start = i;
            let mut region_has_select = matches!(
                function.blocks[block_idx].instructions[i].kind,
                SelectedInstructionKind::SelectI64 { .. }
            );
            let mut region_has_clobber = !function.blocks[block_idx].instructions[i]
                .clobbers
                .is_empty();
            i += 1;
            while i < block_len
                && is_pure_aegraph_inst(
                    &function.blocks[block_idx].instructions[i],
                    &def_count,
                    &is_gpr64,
                    &is_vec128,
                    &is_edge_transfer_arg,
                    &mem_inst_ids,
                    &protected_foreign_ops,
                    &emit_rows,
                )
            {
                let next_is_select = matches!(
                    function.blocks[block_idx].instructions[i].kind,
                    SelectedInstructionKind::SelectI64 { .. }
                );
                let next_clobbers = !function.blocks[block_idx].instructions[i]
                    .clobbers
                    .is_empty();
                // Never mix flag-reading SelectI64 with flag-clobbering instructions
                // in the same region so scheduling can never reorder across a clobber.
                if (region_has_select && next_clobbers) || (region_has_clobber && next_is_select) {
                    break;
                }
                region_has_select |= next_is_select;
                region_has_clobber |= next_clobbers;
                i += 1;
            }
            let end = i;

            #[cfg(feature = "dag-profile")]
            profile.start(start..end);
            let region_slice = &function.blocks[block_idx].instructions[start..end];
            live_implicit.collect_region_units(
                start,
                end,
                region_slice,
                &mut scratch.region_live_units,
            );
            let known_flags = if region_has_select && start > 0 {
                known_flag_outcome_from_compare(
                    &function.blocks[block_idx].instructions[start - 1],
                    &known_consts,
                    &def_count,
                )
            } else {
                None
            };

            #[cfg(feature = "dag-bytes")]
            let mut capture = byte_capture::Capture::default();
            #[cfg(feature = "dag-bytes")]
            capture.begin(
                arch,
                region_slice,
                &total_uses,
                &known_consts,
                &scratch.region_live_units,
                gpr64_class,
            );
            #[cfg(feature = "dag-trial")]
            {
                scratch.decision =
                    trial::Decision::begin(function.machine.get(), block_idx, start, region_slice);
            }
            #[cfg(feature = "dag-trial")]
            let trial_model = scratch
                .decision
                .as_ref()
                .map(|control| control.model(*model));
            #[cfg(feature = "dag-trial")]
            let model = trial_model.as_ref().unwrap_or(model);
            let mut solve =
                |input: &[SelectedInstruction],
                 instruction_id: &mut u32,
                 register_id: &mut u32,
                 registers: &mut Vec<VirtualRegister>,
                 #[cfg(any(feature = "dag-profile", feature = "dag-bytes"))] trace: bool| {
                    optimize_pure_region(
                        input,
                        known_flags,
                        vreg_cap,
                        &total_uses,
                        &known_consts,
                        &entry_ranges,
                        &is_vec128,
                        &emit_rows,
                        model,
                        gpr64_class,
                        instruction_id,
                        register_id,
                        registers,
                        scratch,
                        #[cfg(feature = "dag-profile")]
                        trace.then_some(&mut profile),
                        #[cfg(feature = "dag-bytes")]
                        trace.then_some(&mut capture),
                    )
                };
            // Charge the fallback after local optimization. A fold must save
            // a real instruction even if the local plan already simplified.
            let mut trial_instruction = next_inst_id;
            let mut trial_register = next_vreg_id;
            let register_start = new_scratch_vregs.len();
            let mut selected = solve(
                region_slice,
                &mut next_inst_id,
                &mut next_vreg_id,
                &mut new_scratch_vregs,
                #[cfg(any(feature = "dag-profile", feature = "dag-bytes"))]
                true,
            );
            if model.search.lookback && !region_has_select {
                graph_event(format_args!("lookback eligible"));
            }
            if model.search.lookback
                && !region_has_select
                && let Some(position) = visibility::foldable_tail(
                    &function.blocks[block_idx].instructions,
                    previous_end,
                    start,
                    region_slice,
                    new_block_insts.as_deref(),
                    &def_count,
                    &total_uses,
                    &is_edge_transfer_arg,
                    &live_implicit,
                    &protected_foreign_ops,
                )
            {
                let instructions = &function.blocks[block_idx].instructions;
                graph_event(format_args!("lookback candidate"));
                let mut combined = Vec::with_capacity(region_slice.len() + 1);
                combined.push(instructions[position].clone());
                combined.extend_from_slice(region_slice);
                let mut trial_registers = Vec::new();
                let (local_count, local_saving) = selected
                    .as_ref()
                    .map_or((region_slice.len(), 0), |(plan, saved)| {
                        (plan.len(), *saved)
                    });
                if let Some((folded, saving)) = solve(
                    &combined,
                    &mut trial_instruction,
                    &mut trial_register,
                    &mut trial_registers,
                    #[cfg(any(feature = "dag-profile", feature = "dag-bytes"))]
                    false,
                ) && folded.len() <= local_count
                    && saving >= local_saving
                    && trial_register <= next_vreg_id
                {
                    // Commit only the winner. The original producer is removed
                    // from the prefix, leaving every separator where it was.
                    let prefix =
                        new_block_insts.get_or_insert_with(|| instructions[..start].to_vec());
                    prefix.remove(prefix.len() - (start - position));
                    new_scratch_vregs.truncate(register_start);
                    new_scratch_vregs.extend(trial_registers);
                    next_inst_id = trial_instruction;
                    next_vreg_id = trial_register;
                    #[cfg(feature = "dag-profile")]
                    eprintln!(
                        "DAG fold {:?} {}",
                        instructions[position].kind,
                        local_count + 1 - folded.len()
                    );
                    #[cfg(feature = "dag-bytes")]
                    {
                        capture.joined = true;
                    }
                    graph_event(format_args!("lookback improved"));
                    selected = Some((folded, saving));
                }
            }
            #[cfg(feature = "dag-trial")]
            if let Some(control) = scratch.decision.as_ref() {
                let chosen = selected.as_ref().map(|(rows, _)| rows.as_slice());
                control.screen(model.arch, region_slice, chosen);
                control.outcome(chosen);
            }
            previous_end = end;
            #[cfg(feature = "dag-bytes")]
            capture.finish(
                model.arch,
                (visit, block_idx, start),
                region_slice,
                selected.as_ref().map(|(rows, _)| rows.as_slice()),
            );
            if let Some((rewritten, _)) = selected {
                #[cfg(feature = "dag-profile")]
                {
                    profile.emitted += 1;
                }
                let out = new_block_insts.get_or_insert_with(|| {
                    let mut v = Vec::with_capacity(block_len);
                    v.extend_from_slice(&function.blocks[block_idx].instructions[..start]);
                    v
                });
                out.extend(rewritten);
            } else if let Some(out) = &mut new_block_insts {
                out.extend(region_slice.iter().cloned());
            }
        }

        #[cfg(feature = "dag-profile")]
        if let Some(joined) = profile.report(
            &function.blocks[block_idx].instructions,
            &mem_inst_ids,
            &is_edge_transfer_arg,
            &def_count,
        ) {
            // Private scratch and an early return before emission. The replay
            // is solely a comparison of graph costs, never a legal schedule.
            let _ = optimize_pure_region(
                &joined,
                None,
                vreg_cap,
                &total_uses,
                &known_consts,
                &entry_ranges,
                &is_vec128,
                &emit_rows,
                model,
                gpr64_class,
                &mut 0,
                &mut 0,
                &mut Vec::new(),
                &mut RegionScratch::new(vreg_cap),
                Some(&mut profile),
                #[cfg(feature = "dag-bytes")]
                None,
            );
        }
        for (index, previous) in saved_ranges.drain(..).rev() {
            entry_ranges[index] = previous;
        }
        if let Some(insts) = new_block_insts {
            function.blocks[block_idx].instructions = insts;
            any_changed = true;
        }
    }

    if any_changed {
        let contracts = std::sync::Arc::make_mut(&mut function.contracts);
        if !new_scratch_vregs.is_empty() {
            contracts.virtual_registers.extend(new_scratch_vregs);
        }
        // Sync every instruction-origin virtual register to its surviving defining
        // instruction ID so downstream compaction (`prune_dead_metadata` /
        // `renumber_function`) never drops a live virtual register whose original
        // instruction was rewritten or replaced. Entry live-in registers
        // (`entry_fixed_view.is_some()`, such as indirect aggregate-return
        // `AbiTransport` pointers) have no defining instruction in the body; if
        // their anchor instruction was folded away, re-anchor them to the entry
        // block's first surviving instruction.
        let total_vregs = next_vreg_id as usize;
        let mut defining_inst: Vec<Option<SelectedInstructionId>> = vec![None; total_vregs];
        let mut surviving_insts = vec![false; next_inst_id as usize];
        for block in &function.blocks {
            for inst in &block.instructions {
                if let Some(slot) = surviving_insts.get_mut(inst.id.0 as usize) {
                    *slot = true;
                }
                for op in &inst.operands {
                    if op.access.writes() {
                        let idx = op.virtual_register.0 as usize;
                        if idx < total_vregs {
                            defining_inst[idx] = Some(inst.id);
                        }
                    }
                }
            }
            let term = terminator_instruction(&block.terminator);
            if let Some(slot) = surviving_insts.get_mut(term.id.0 as usize) {
                *slot = true;
            }
        }
        let entry_anchor_inst = function
            .blocks
            .iter()
            .find(|block| block.id == function.entry_block)
            .or_else(|| function.blocks.first())
            .map(|block| {
                block.instructions.first().map_or_else(
                    || terminator_instruction(&block.terminator).id,
                    |inst| inst.id,
                )
            });
        for vr in &mut contracts.virtual_registers {
            let idx = vr.id.0 as usize;
            let replacement = if let Some(def_id) = defining_inst.get(idx).copied().flatten() {
                Some(def_id)
            } else if vr.entry_fixed_view.is_some()
                && let Some(old_anchor) = vr.origin.origin_instruction()
                && !surviving_insts
                    .get(old_anchor.0 as usize)
                    .copied()
                    .unwrap_or(false)
            {
                entry_anchor_inst
            } else {
                None
            };
            if let Some(new_inst_id) = replacement {
                match &mut vr.origin {
                    VirtualRegisterOrigin::InstructionResult { instruction, .. }
                    | VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                    | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
                    | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
                    | VirtualRegisterOrigin::SpillAddress { instruction, .. }
                    | VirtualRegisterOrigin::AbiTransport { instruction, .. } => {
                        *instruction = new_inst_id;
                    }
                    VirtualRegisterOrigin::ActivationOwner
                    | VirtualRegisterOrigin::StructuralParameter { .. }
                    | VirtualRegisterOrigin::EntryParameter { .. }
                    | VirtualRegisterOrigin::BlockParameter { .. } => {}
                }
            }
        }
    }
    any_changed
}

/// Per-instruction live implicit register units (e.g. NZCV / RFLAGS / ABI
/// units) after each instruction in a block. Stores units `< 128` in a hoisted
/// flat `u128` bitmask array (zero per-instruction heap allocations) with a
/// lazily built CSR overflow table for any unit `>= 128`.
#[derive(Default)]
pub(super) struct LiveImplicitUnits {
    masks: Vec<u128>,
    overflow_offsets: Vec<usize>,
    overflow_units: Vec<RegisterUnitId>,
}

impl LiveImplicitUnits {
    fn populate(&mut self, block: &selected_instructions::SelectedBlock) {
        let instruction_count = block.instructions.len();
        self.masks.clear();
        self.masks.resize(instruction_count, 0);
        self.overflow_offsets.clear();
        self.overflow_units.clear();

        let term = terminator_instruction(&block.terminator);
        let mut live_mask = 0u128;
        let mut live_overflow: Vec<RegisterUnitId> = Vec::new();
        for &unit in &term.implicit_uses {
            if unit.0 < 128 {
                live_mask |= 1u128 << unit.0;
            } else if !live_overflow.contains(&unit) {
                live_overflow.push(unit);
            }
        }

        let mut has_overflow = !live_overflow.is_empty();
        let mut raw_overflow: Vec<(usize, RegisterUnitId)> = Vec::new();

        for instruction_index in (0..instruction_count).rev() {
            self.masks[instruction_index] = live_mask;
            if !live_overflow.is_empty() {
                for &unit in &live_overflow {
                    raw_overflow.push((instruction_index, unit));
                }
            }
            let inst = &block.instructions[instruction_index];
            if live_mask != 0 || !live_overflow.is_empty() {
                let mut kill_mask = 0u128;
                let mut has_high_kill = false;
                for &unit in inst.implicit_defs.iter().chain(inst.clobbers.iter()) {
                    if unit.0 < 128 {
                        kill_mask |= 1u128 << unit.0;
                    } else {
                        has_high_kill = true;
                    }
                }
                live_mask &= !kill_mask;
                if has_high_kill && !live_overflow.is_empty() {
                    live_overflow.retain(|unit| {
                        !inst.implicit_defs.contains(unit) && !inst.clobbers.contains(unit)
                    });
                }
            }
            for &unit in &inst.implicit_uses {
                if unit.0 < 128 {
                    live_mask |= 1u128 << unit.0;
                } else if !live_overflow.contains(&unit) {
                    live_overflow.push(unit);
                    has_overflow = true;
                }
            }
        }

        if has_overflow && !raw_overflow.is_empty() {
            let mut counts = vec![0usize; instruction_count];
            for &(instruction_index, _) in &raw_overflow {
                counts[instruction_index] += 1;
            }
            self.overflow_offsets.reserve(instruction_count + 1);
            let mut cursor = 0usize;
            for &count in &counts {
                self.overflow_offsets.push(cursor);
                cursor += count;
            }
            self.overflow_offsets.push(cursor);
            self.overflow_units.resize(cursor, RegisterUnitId(0));
            let mut write_cursors = self.overflow_offsets[..instruction_count].to_vec();
            for (instruction_index, unit) in raw_overflow {
                let dst = write_cursors[instruction_index];
                self.overflow_units[dst] = unit;
                write_cursors[instruction_index] = dst + 1;
            }
        }
    }

    fn collect_region_units(
        &self,
        start: usize,
        end: usize,
        region_slice: &[SelectedInstruction],
        out: &mut Vec<RegisterUnitId>,
    ) {
        out.clear();
        let mut union_mask = 0u128;
        for &mask in &self.masks[start..end] {
            union_mask |= mask;
        }
        let mut has_high_region_use = false;
        for inst in region_slice {
            for &unit in &inst.implicit_uses {
                if unit.0 < 128 {
                    union_mask |= 1u128 << unit.0;
                } else {
                    has_high_region_use = true;
                }
            }
        }
        while union_mask != 0 {
            let bit = union_mask.trailing_zeros() as u16;
            union_mask &= union_mask - 1;
            out.push(RegisterUnitId(bit));
        }
        if !self.overflow_offsets.is_empty() {
            let ov_start = self.overflow_offsets[start];
            let ov_end = self.overflow_offsets[end];
            for &unit in &self.overflow_units[ov_start..ov_end] {
                if !out.contains(&unit) {
                    out.push(unit);
                }
            }
        }
        if has_high_region_use {
            for inst in region_slice {
                for &unit in &inst.implicit_uses {
                    if unit.0 >= 128 && !out.contains(&unit) {
                        out.push(unit);
                    }
                }
            }
        }
    }

    #[inline]
    pub(super) fn clobbers_live_at(&self, position: usize, clobbers: &[RegisterUnitId]) -> bool {
        if clobbers.is_empty() {
            return false;
        }
        let live_mask = self.masks[position];
        let has_overflow = !self.overflow_offsets.is_empty();
        if live_mask == 0 && !has_overflow {
            return false;
        }
        let overflow_slice = if has_overflow {
            &self.overflow_units
                [self.overflow_offsets[position]..self.overflow_offsets[position + 1]]
        } else {
            &[]
        };
        clobbers.iter().any(|unit| {
            if unit.0 < 128 {
                (live_mask & (1u128 << unit.0)) != 0
            } else {
                overflow_slice.contains(unit)
            }
        })
    }
}

/// Propagates proved `ValueRange` intervals forward across single-def SSA
/// instructions in `function` so multi-region blocks and loop bodies retain
/// proved scalar and 128-bit vector lane intervals across memory/branch barriers.
fn propagate_function_vreg_ranges(
    function: &SelectedFunction,
    def_count: &[u32],
    ranges: &mut [Option<operation_evidence::value_ranges::ValueRange>],
) {
    use operation_evidence::value_ranges::ValueRange;
    use std::collections::VecDeque;

    let i16_carrier = ValueRange {
        min: i128::from(i16::MIN),
        max: i128::from(i16::MAX),
    };
    let i32_carrier = ValueRange {
        min: i128::from(i32::MIN),
        max: i128::from(i32::MAX),
    };
    let u64_carrier = ValueRange {
        min: 0,
        max: i128::from(u64::MAX),
    };

    let derive_range = |inst: &SelectedInstruction,
                        ranges: &[Option<ValueRange>]|
     -> Option<ValueRange> {
        let get = |op_idx: usize| -> Option<ValueRange> {
            let idx = inst.operands.get(op_idx)?.virtual_register.0 as usize;
            ranges.get(idx).copied().flatten()
        };
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only pure, side-effect-free single-def scalar/vector ops propagate ranges.
        match inst.kind {
            SelectedInstructionKind::MaterializeI64 { value } => integer_value_to_u64(value)
                .and_then(|c| ValueRange::new(i128::from(c), i128::from(c))),
            SelectedInstructionKind::CopyI64 | SelectedInstructionKind::PackedCopy128Reg => get(0),
            SelectedInstructionKind::ZeroExtendU8 => egraph::low_bits_range(get(0), 8),
            SelectedInstructionKind::ZeroExtendU16 => egraph::low_bits_range(get(0), 16),
            SelectedInstructionKind::ZeroExtendU32 => egraph::low_bits_range(get(0), 32),
            SelectedInstructionKind::SignExtendI8 => ValueRange::new(-128, 127),
            SelectedInstructionKind::SignExtendI16 => Some(i16_carrier),
            SelectedInstructionKind::SignExtendI32 => Some(i32_carrier),
            SelectedInstructionKind::BitwiseAndI64Mask { width } => {
                egraph::low_bits_range(get(0), width)
            }
            SelectedInstructionKind::BitwiseAndI64 => match (get(0), get(1)) {
                (Some(ra), Some(rb)) if ra.min >= 0 || rb.min >= 0 => {
                    Some(ra.bitwise_and(rb, u64_carrier))
                }
                (Some(ra), None) if ra.min >= 0 && ra.max <= u64_carrier.max => {
                    ValueRange::new(0, ra.max)
                }
                (None, Some(rb)) if rb.min >= 0 && rb.max <= u64_carrier.max => {
                    ValueRange::new(0, rb.max)
                }
                _ => None,
            },
            SelectedInstructionKind::ExtractBitsU64 { shift, width } => {
                egraph::extracted_range(get(0), shift, width)
            }
            SelectedInstructionKind::ShiftRightU64Immediate { shift }
                if (1..=63).contains(&shift) =>
            {
                if let Some(r) = get(0)
                    && r.min >= 0
                    && r.max <= u64_carrier.max
                {
                    ValueRange::new(r.min >> shift, r.max >> shift)
                } else {
                    ValueRange::new(0, i128::from(u64::MAX >> shift))
                }
            }
            SelectedInstructionKind::ShiftRightI64Immediate { shift }
                if (1..=63).contains(&shift) =>
            {
                if let Some(r) = get(0)
                    && r.min >= i128::from(i64::MIN)
                    && r.max <= i128::from(i64::MAX)
                {
                    ValueRange::new(
                        i128::from((r.min as i64) >> shift),
                        i128::from((r.max as i64) >> shift),
                    )
                } else {
                    None
                }
            }
            SelectedInstructionKind::PackedMaterializeZero => ValueRange::new(0, 0),
            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg => ValueRange::new(0, 255),
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
            | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg => get(0)
                .and_then(|r| r.intersect(i16_carrier))
                .or(Some(i16_carrier)),
            SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg => {
                match (get(0), get(1)) {
                    (Some(rl), Some(rh)) => {
                        let hull = rl.union(rh);
                        ValueRange::new(
                            hull.min.clamp(i16_carrier.min, i16_carrier.max),
                            hull.max.clamp(i16_carrier.min, i16_carrier.max),
                        )
                    }
                    _ => Some(i16_carrier),
                }
            }
            SelectedInstructionKind::PackedAddI16x8Reg => match (get(0), get(1)) {
                (Some(ra), Some(rb)) => Some(ra.add_wrapping(rb, i16_carrier)),
                _ => Some(i16_carrier),
            },
            SelectedInstructionKind::PackedSubI16x8Reg => match (get(0), get(1)) {
                (Some(ra), Some(rb)) => Some(ra.sub_wrapping(rb, i16_carrier)),
                _ => Some(i16_carrier),
            },
            SelectedInstructionKind::PackedMulI16x8Reg => match (get(0), get(1)) {
                (Some(ra), Some(rb)) => Some(ra.mul_wrapping(rb, i16_carrier)),
                _ => Some(i16_carrier),
            },
            SelectedInstructionKind::PackedSaturatingAddI16x8Reg => match (get(0), get(1)) {
                (Some(ra), Some(rb)) => Some(ra.saturating_add(rb, i16_carrier)),
                _ => Some(i16_carrier),
            },
            SelectedInstructionKind::PackedSaturatingSubI16x8Reg => match (get(0), get(1)) {
                (Some(ra), Some(rb)) => Some(ra.saturating_sub(rb, i16_carrier)),
                _ => Some(i16_carrier),
            },
            SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count }
                if (1..=16).contains(&count) =>
            {
                if let Some(ra) = get(0)
                    && ra.min >= i16_carrier.min
                    && ra.max <= i16_carrier.max
                {
                    let shift = count.min(15);
                    ValueRange::new(
                        i128::from((ra.min as i16) >> shift),
                        i128::from((ra.max as i16) >> shift),
                    )
                } else {
                    Some(i16_carrier)
                }
            }
            SelectedInstructionKind::PackedAddU32x4Reg => {
                if let (Some(ra), Some(rb)) = (get(0), get(1))
                    && let (Some(lo), Some(hi)) =
                        (ra.min.checked_add(rb.min), ra.max.checked_add(rb.max))
                    && lo >= i32_carrier.min
                    && hi <= i32_carrier.max
                {
                    ValueRange::new(lo, hi)
                } else {
                    None
                }
            }
            SelectedInstructionKind::PackedSubI32x4Reg => {
                if let (Some(ra), Some(rb)) = (get(0), get(1))
                    && let (Some(lo), Some(hi)) =
                        (ra.min.checked_sub(rb.max), ra.max.checked_sub(rb.min))
                    && lo >= i32_carrier.min
                    && hi <= i32_carrier.max
                {
                    ValueRange::new(lo, hi)
                } else {
                    None
                }
            }
            SelectedInstructionKind::PackedMulI32x4Reg => {
                if let (Some(ra), Some(rb)) = (get(0), get(1))
                    && let (Some(p1), Some(p2), Some(p3), Some(p4)) = (
                        ra.min.checked_mul(rb.min),
                        ra.min.checked_mul(rb.max),
                        ra.max.checked_mul(rb.min),
                        ra.max.checked_mul(rb.max),
                    )
                {
                    let lo = p1.min(p2).min(p3).min(p4);
                    let hi = p1.max(p2).max(p3).max(p4);
                    if lo >= i32_carrier.min && hi <= i32_carrier.max {
                        ValueRange::new(lo, hi)
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count }
                if (1..=31).contains(&count) =>
            {
                if let Some(ra) = get(0)
                    && ra.min >= i32_carrier.min
                    && ra.max <= i32_carrier.max
                {
                    ValueRange::new(
                        i128::from((ra.min as i32) >> count),
                        i128::from((ra.max as i32) >> count),
                    )
                } else {
                    None
                }
            }
            _ => None,
        }
    };

    let input_arity = |kind: &SelectedInstructionKind| -> u8 {
        #[allow(clippy::wildcard_enum_match_arm)]
        match kind {
            SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::BitwiseAndI64Mask { .. }
            | SelectedInstructionKind::ExtractBitsU64 { .. }
            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
            | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
            | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg
            | SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { .. }
            | SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { .. } => 1,
            SelectedInstructionKind::BitwiseAndI64
            | SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
            | SelectedInstructionKind::PackedAddI16x8Reg
            | SelectedInstructionKind::PackedSubI16x8Reg
            | SelectedInstructionKind::PackedMulI16x8Reg
            | SelectedInstructionKind::PackedSaturatingAddI16x8Reg
            | SelectedInstructionKind::PackedSaturatingSubI16x8Reg
            | SelectedInstructionKind::PackedAddU32x4Reg
            | SelectedInstructionKind::PackedSubI32x4Reg
            | SelectedInstructionKind::PackedMulI32x4Reg => 2,
            _ => 0,
        }
    };

    // Single linear scan over `function.blocks`: evaluate every single-def
    // range-propagating instruction once and record only input-dependent
    // propagators for O(|changed| + |watched|) CSR worklist refinement.
    const NO_WATCH_VREG: u32 = u32::MAX;
    let vreg_count = ranges.len();
    let mut propagators: Vec<(&SelectedInstruction, u32, u32, u32)> = Vec::new();
    let mut in_worklist = vec![false; vreg_count];
    let mut worklist: VecDeque<u32> = VecDeque::new();

    for block in &function.blocks {
        for inst in &block.instructions {
            let n_ops = inst.operands.len();
            if n_ops == 0 {
                continue;
            }
            let last = &inst.operands[n_ops - 1];
            if last.access != RegisterOperandAccess::Def {
                continue;
            }
            let dst_u32 = last.virtual_register.0;
            let dst_idx = dst_u32 as usize;
            if dst_idx >= vreg_count || def_count[dst_idx] != 1 {
                continue;
            }
            let arity = input_arity(&inst.kind);
            if arity > 0 {
                let src0 = inst
                    .operands
                    .first()
                    .map(|op| op.virtual_register.0)
                    .filter(|&idx| (idx as usize) < vreg_count && idx != NO_WATCH_VREG)
                    .unwrap_or(NO_WATCH_VREG);
                let src1 = if arity >= 2 {
                    inst.operands
                        .get(1)
                        .map(|op| op.virtual_register.0)
                        .filter(|&idx| {
                            (idx as usize) < vreg_count && idx != NO_WATCH_VREG && idx != src0
                        })
                        .unwrap_or(NO_WATCH_VREG)
                } else {
                    NO_WATCH_VREG
                };
                if src0 != NO_WATCH_VREG || src1 != NO_WATCH_VREG {
                    propagators.push((inst, dst_u32, src0, src1));
                }
            }
            if let Some(new_r) = derive_range(inst, ranges) {
                let updated = match ranges[dst_idx] {
                    Some(existing) => Some(egraph::refine_word_range(existing, new_r)),
                    None => Some(new_r),
                };
                if updated != ranges[dst_idx] {
                    ranges[dst_idx] = updated;
                    if !in_worklist[dst_idx] {
                        in_worklist[dst_idx] = true;
                        worklist.push_back(dst_u32);
                    }
                }
            }
        }
    }

    if worklist.is_empty() || propagators.is_empty() {
        return;
    }

    let mut watch_counts = vec![0u32; vreg_count];
    let mut total_watches = 0usize;
    for &(_, _, src0, src1) in &propagators {
        if src0 != NO_WATCH_VREG {
            watch_counts[src0 as usize] += 1;
            total_watches += 1;
        }
        if src1 != NO_WATCH_VREG {
            watch_counts[src1 as usize] += 1;
            total_watches += 1;
        }
    }
    // Reuse `watch_counts` in place as the CSR write cursor (1 allocation saved).
    let mut watch_offsets = Vec::with_capacity(vreg_count + 1);
    let mut running = 0u32;
    watch_offsets.push(0u32);
    for slot in &mut watch_counts {
        let count = *slot;
        *slot = running;
        running += count;
        watch_offsets.push(running);
    }
    let mut watch_propagators = vec![0u32; total_watches];
    for (prop_index, &(_, _, src0, src1)) in propagators.iter().enumerate() {
        let prop_u32 = prop_index as u32;
        if src0 != NO_WATCH_VREG {
            let write_pos = watch_counts[src0 as usize] as usize;
            watch_propagators[write_pos] = prop_u32;
            watch_counts[src0 as usize] = (write_pos + 1) as u32;
        }
        if src1 != NO_WATCH_VREG {
            let write_pos = watch_counts[src1 as usize] as usize;
            watch_propagators[write_pos] = prop_u32;
            watch_counts[src1 as usize] = (write_pos + 1) as u32;
        }
    }

    let mut pop_counts = vec![0u8; vreg_count];
    while let Some(vreg_u32) = worklist.pop_front() {
        let vreg_idx = vreg_u32 as usize;
        in_worklist[vreg_idx] = false;
        if pop_counts[vreg_idx] >= 4 {
            continue;
        }
        pop_counts[vreg_idx] += 1;
        let start = watch_offsets[vreg_idx] as usize;
        let end = watch_offsets[vreg_idx + 1] as usize;
        for &prop_u32 in &watch_propagators[start..end] {
            let (inst, dst_u32, _, _) = propagators[prop_u32 as usize];
            let dst_idx = dst_u32 as usize;
            if let Some(new_r) = derive_range(inst, ranges) {
                let updated = match ranges[dst_idx] {
                    Some(existing) => Some(egraph::refine_word_range(existing, new_r)),
                    None => Some(new_r),
                };
                if updated != ranges[dst_idx] {
                    ranges[dst_idx] = updated;
                    if !in_worklist[dst_idx] && pop_counts[dst_idx] < 4 {
                        in_worklist[dst_idx] = true;
                        worklist.push_back(dst_u32);
                    }
                }
            }
        }
    }
}

#[inline]
fn row_safe_for_live_units(
    row: &RegisterInstructionConstraint,
    live_units: &[RegisterUnitId],
) -> bool {
    !row.clobbers.iter().any(|u| live_units.contains(u))
}

/// Extracts a statically known flag outcome from a compare instruction
/// immediately preceding a pure region (constant operands or self-comparison
/// of a single-def virtual register).
fn known_flag_outcome_from_compare(
    inst: &SelectedInstruction,
    known_consts: &[Option<u64>],
    def_count: &[u32],
) -> Option<KnownFlagOutcome> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only scalar compare instructions define the architectural flags read by SelectI64.
    match inst.kind {
        SelectedInstructionKind::CompareI64 if inst.operands.len() == 2 => {
            let l = inst.operands[0].virtual_register;
            let r = inst.operands[1].virtual_register;
            let l_idx = l.0 as usize;
            let r_idx = r.0 as usize;
            if let (Some(cl), Some(cr)) = (
                known_consts.get(l_idx).copied().flatten(),
                known_consts.get(r_idx).copied().flatten(),
            ) {
                return Some(KnownFlagOutcome { lhs: cl, rhs: cr });
            }
            if l == r && def_count.get(l_idx).copied() == Some(1) {
                // `cmp x, x` always sets Z=1, C=1, N=0, V=0 (same as `cmp 0, 0`).
                return Some(KnownFlagOutcome { lhs: 0, rhs: 0 });
            }
            None
        }
        SelectedInstructionKind::CompareI64Zero if inst.operands.len() == 1 => {
            let idx = inst.operands[0].virtual_register.0 as usize;
            let c = known_consts.get(idx).copied().flatten()?;
            Some(KnownFlagOutcome { lhs: c, rhs: 0 })
        }
        SelectedInstructionKind::CompareI64Immediate { immediate } if inst.operands.len() == 1 => {
            let idx = inst.operands[0].virtual_register.0 as usize;
            let c = known_consts.get(idx).copied().flatten()?;
            let imm = integer_value_to_u64(immediate)?;
            Some(KnownFlagOutcome { lhs: c, rhs: imm })
        }
        _ => None,
    }
}

/// Returns `true` iff `inst` is a pure, side-effect-free, non-trapping 64-bit
/// scalar or 128-bit vector operation eligible for `AeGraph` construction.
fn is_pure_aegraph_inst(
    inst: &SelectedInstruction,
    def_count: &[u32],
    is_gpr64: &[bool],
    is_vec128: &[bool],
    is_edge_transfer_arg: &[bool],
    mem_inst_ids: &[SelectedInstructionId],
    protected_foreign_ops: &[semantic_vocabulary::OperationId],
    emit_rows: &EmitRows<'_>,
) -> bool {
    let is_select = matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. });
    if (!is_select && !inst.implicit_uses.is_empty())
        || !inst.implicit_defs.is_empty()
        || !inst.provenance.edges.is_empty()
        || (!mem_inst_ids.is_empty() && mem_inst_ids.binary_search(&inst.id).is_ok())
        || (!protected_foreign_ops.is_empty()
            && crate::selected_rewrites::vector_promotion::cleanup::has_protected_foreign_op(
                inst,
                protected_foreign_ops,
            ))
    {
        return false;
    }

    let n_ops = inst.operands.len();
    if n_ops == 0 {
        return false;
    }
    let dst_idx = inst.operands[n_ops - 1].virtual_register.0 as usize;
    // Stage 07 assigns each edge-transfer argument and its target block
    // parameter to one `SameHomeComponent` and refuses if they interfere
    // (`UnsupportedEdgeTransfer`). Treat definitions of edge-transfer arguments
    // as region barriers so `aegraph` never folds snapshot copies into them or
    // reorders them ahead of a parallel-copy read of the target parameter.
    if dst_idx >= def_count.len() || def_count[dst_idx] != 1 || is_edge_transfer_arg[dst_idx] {
        return false;
    }

    let expect_vec = is_vec128[dst_idx];
    for (idx, op) in inst.operands.iter().enumerate() {
        let v_idx = op.virtual_register.0 as usize;
        if v_idx >= def_count.len() {
            return false;
        }
        if expect_vec {
            if !is_vec128[v_idx] {
                return false;
            }
        } else if !is_gpr64[v_idx] {
            return false;
        }
        if op.fixed_view.is_some() || op.tied_to.is_some() {
            return false;
        }
        let expected_access = if idx + 1 == n_ops {
            RegisterOperandAccess::Def
        } else {
            RegisterOperandAccess::Use
        };
        if op.access != expected_access {
            return false;
        }
    }

    if expect_vec {
        #[allow(clippy::wildcard_enum_match_arm)]
        // Conservative whitelist of pure, untied 128-bit vector register forms.
        return match inst.kind {
            SelectedInstructionKind::PackedMaterializeZero => {
                n_ops == 1 && emit_rows.vec.zero.is_some()
            }
            SelectedInstructionKind::PackedCopy128Reg => {
                n_ops == 2 && emit_rows.vec.copy_128.is_some()
            }
            SelectedInstructionKind::PackedAddI16x8Reg => {
                n_ops == 3 && emit_rows.vec.add_i16x8.is_some()
            }
            SelectedInstructionKind::PackedSubI16x8Reg => {
                n_ops == 3 && emit_rows.vec.sub_i16x8.is_some()
            }
            SelectedInstructionKind::PackedMulI16x8Reg => {
                n_ops == 3 && emit_rows.vec.mul_i16x8.is_some()
            }
            SelectedInstructionKind::PackedMulAddI16x8Reg
            | SelectedInstructionKind::PackedMulSubI16x8Reg => {
                n_ops == 4 && emit_rows.vec.mul_add_i16x8.is_some()
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count } => {
                n_ops == 2 && (1..=16).contains(&count) && emit_rows.vec.sra_i16x8.is_some()
            }
            SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg => {
                n_ops == 2 && emit_rows.vec.narrow_i16x8_u8x8.is_some()
            }
            SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                count,
            } => {
                n_ops == 2 && (1..=8).contains(&count) && emit_rows.vec.narrow_i16x8_u8x8.is_some()
            }
            SelectedInstructionKind::PackedAddU32x4Reg => {
                n_ops == 3 && emit_rows.vec.add_u32x4.is_some()
            }
            SelectedInstructionKind::PackedSubI32x4Reg => {
                n_ops == 3 && emit_rows.vec.sub_i32x4.is_some()
            }
            SelectedInstructionKind::PackedMulI32x4Reg => {
                n_ops == 3 && emit_rows.vec.mul_i32x4.is_some()
            }
            SelectedInstructionKind::PackedMulAddI32x4Reg => {
                n_ops == 4 && emit_rows.vec.fma_f32x4.is_some()
            }
            SelectedInstructionKind::PackedAddF32x4Reg => {
                n_ops == 3 && emit_rows.vec.add_f32x4.is_some()
            }
            SelectedInstructionKind::PackedSubF32x4Reg => {
                n_ops == 3 && emit_rows.vec.sub_f32x4.is_some()
            }
            SelectedInstructionKind::PackedMulF32x4Reg => {
                n_ops == 3 && emit_rows.vec.mul_f32x4.is_some()
            }
            SelectedInstructionKind::PackedFmaF32x4Reg => {
                n_ops == 4 && emit_rows.vec.fma_f32x4.is_some()
            }
            SelectedInstructionKind::PackedAddF64x2Reg => {
                n_ops == 3 && emit_rows.vec.add_f64x2.is_some()
            }
            SelectedInstructionKind::PackedSubF64x2Reg => {
                n_ops == 3 && emit_rows.vec.sub_f64x2.is_some()
            }
            SelectedInstructionKind::PackedMulF64x2Reg => {
                n_ops == 3 && emit_rows.vec.mul_f64x2.is_some()
            }
            SelectedInstructionKind::PackedFmaF64x2Reg => {
                n_ops == 4 && emit_rows.vec.fma_f64x2.is_some()
            }
            SelectedInstructionKind::PackedBitXorU64x2Reg => {
                n_ops == 3 && emit_rows.vec.xor_u64x2.is_some()
            }
            SelectedInstructionKind::PackedBitXorU32x4Reg => {
                n_ops == 3 && emit_rows.vec.xor_u32x4.is_some()
            }
            SelectedInstructionKind::PackedBitAndU32x4Reg => {
                n_ops == 3 && emit_rows.vec.and_u32x4.is_some()
            }
            SelectedInstructionKind::PackedBitOrU32x4Reg => {
                n_ops == 3 && emit_rows.vec.or_u32x4.is_some()
            }
            SelectedInstructionKind::PackedBitAndI16x8Reg => {
                n_ops == 3 && emit_rows.vec.and_i16x8.is_some()
            }
            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg => {
                n_ops == 2 && emit_rows.vec.widen_u8x8_i16x8.is_some()
            }
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg => {
                n_ops == 2 && emit_rows.vec.widen_low_i16x8_i32x4.is_some()
            }
            SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg => {
                n_ops == 2 && emit_rows.vec.widen_high_i16x8_i32x4.is_some()
            }
            SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg => {
                n_ops == 3 && emit_rows.vec.pack_i32x4_pair_i16x8_sat.is_some()
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count } => {
                n_ops == 2 && (1..=31).contains(&count) && emit_rows.vec.sra_i32x4.is_some()
            }
            SelectedInstructionKind::PackedSaturatingAddI16x8Reg => {
                n_ops == 3 && emit_rows.vec.sat_add_i16x8.is_some()
            }
            SelectedInstructionKind::PackedSaturatingSubI16x8Reg => {
                n_ops == 3 && emit_rows.vec.sat_sub_i16x8.is_some()
            }
            _ => false,
        };
    }

    #[allow(clippy::wildcard_enum_match_arm)]
    // Conservative whitelist of pure, side-effect-free, non-trapping 64-bit
    // scalar ALU forms; all other selected instructions act as barriers.
    match inst.kind {
        SelectedInstructionKind::MaterializeI64 { value } => {
            n_ops == 1 && integer_value_to_u64(value).is_some()
        }
        SelectedInstructionKind::CopyI64
        | SelectedInstructionKind::BitwiseNotI64
        | SelectedInstructionKind::ZeroExtendU8
        | SelectedInstructionKind::ZeroExtendU16
        | SelectedInstructionKind::ZeroExtendU32
        | SelectedInstructionKind::SignExtendI8
        | SelectedInstructionKind::SignExtendI16
        | SelectedInstructionKind::SignExtendI32 => n_ops == 2,
        SelectedInstructionKind::ShiftLeftI64Immediate { shift }
        | SelectedInstructionKind::ShiftRightU64Immediate { shift }
        | SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
            n_ops == 2 && (1..=63).contains(&shift)
        }
        SelectedInstructionKind::ExtractBitsU64 { shift, width } => {
            n_ops == 2 && emit_rows.supports_unsigned_field(shift, width)
        }
        SelectedInstructionKind::BitwiseAndI64Mask { width } => {
            n_ops == 2 && (1..=63).contains(&width)
        }
        SelectedInstructionKind::WrappingAddI64Immediate { offset } => {
            n_ops == 2
                && emit_rows.add_imm_key.is_some()
                && register_environment::admits_scalar_add_offset(emit_rows.arch, offset)
        }
        SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
        | SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
        | SelectedInstructionKind::WrappingSubtractI64Immediate { immediate } => {
            let row = if matches!(
                inst.kind,
                SelectedInstructionKind::ExactAddI64Immediate { .. }
            ) {
                emit_rows.add_imm_key
            } else {
                emit_rows.sub_imm_key
            };
            n_ops == 2
                && row.is_some()
                && matches!(immediate, IntegerValue::Unsigned(_))
                && integer_value_to_u64(immediate).is_some_and(|value| {
                    register_environment::admits_scalar_unsigned_immediate(emit_rows.arch, value)
                })
        }
        SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::WrappingSubtractI64
        | SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::WrappingMultiplyI64
        | SelectedInstructionKind::ExactMultiplyI64 { .. }
        | SelectedInstructionKind::BitwiseAndI64
        | SelectedInstructionKind::BitwiseOrI64
        | SelectedInstructionKind::BitwiseXorI64 => n_ops == 3,
        SelectedInstructionKind::AddShiftedLeftI64 { shift } => {
            n_ops == 3 && (1..=63).contains(&shift)
        }
        SelectedInstructionKind::ShiftedAluI64 { shift, .. } => {
            n_ops == 3 && (1..=63).contains(&shift)
        }
        SelectedInstructionKind::MultiplyAddI64 => n_ops == 4,
        SelectedInstructionKind::SelectI64 { .. } => {
            n_ops == 3 && emit_rows.select_key.is_some() && inst.clobbers.is_empty()
        }
        _ => false,
    }
}

/// Runs `AeGraph` construction, saturation, Sethi-Ullman DP extraction, and
/// emission for a single maximal pure region. Returns `Some(new_insts)` iff
/// the region was improved.
const NO_REGION_POS: u32 = u32::MAX;

/// Hoisted per-function scratch buffers reused across all pure regions, resetting
/// only the `touched_vregs` indices in O(|region|) instead of O(vreg_cap) per region.
struct RegionScratch {
    #[cfg(feature = "dag-trial")]
    decision: Option<trial::Decision>,
    internal_uses: Vec<u32>,
    defined_in_region: Vec<bool>,
    vreg_to_class: Vec<u32>,
    orig_last_ext_use: Vec<u32>,
    new_last_ext_use: Vec<u32>,
    peak_rem_uses: Vec<u32>,
    peak_live: Vec<bool>,
    simd_costs: Vec<dp_extract::OpCost>,
    touched_vregs: Vec<u32>,
    live_out_vregs: Vec<(VirtualRegisterId, usize)>,
    used_ext_vregs: Vec<VirtualRegisterId>,
    root_classes: Vec<EClassId>,
    region_live_units: Vec<RegisterUnitId>,
}

impl RegionScratch {
    fn new(vreg_cap: usize) -> Self {
        Self {
            #[cfg(feature = "dag-trial")]
            decision: None,
            internal_uses: vec![0u32; vreg_cap],
            defined_in_region: vec![false; vreg_cap],
            vreg_to_class: vec![NO_REGION_POS; vreg_cap],
            orig_last_ext_use: vec![NO_REGION_POS; vreg_cap],
            new_last_ext_use: vec![NO_REGION_POS; vreg_cap],
            peak_rem_uses: vec![0u32; vreg_cap],
            peak_live: vec![false; vreg_cap],
            simd_costs: Vec::new(),
            touched_vregs: Vec::new(),
            live_out_vregs: Vec::new(),
            used_ext_vregs: Vec::new(),
            root_classes: Vec::new(),
            region_live_units: Vec::new(),
        }
    }

    #[inline]
    fn vreg_class_at(&self, index: usize) -> Option<EClassId> {
        self.vreg_to_class
            .get(index)
            .copied()
            .filter(|&id| id != NO_REGION_POS)
            .map(EClassId)
    }

    #[inline]
    fn orig_last_ext_use_at(&self, index: usize) -> Option<usize> {
        self.orig_last_ext_use
            .get(index)
            .copied()
            .filter(|&pos| pos != NO_REGION_POS)
            .map(|pos| pos as usize)
    }

    #[inline]
    fn new_last_ext_use_at(&self, index: usize) -> Option<usize> {
        self.new_last_ext_use
            .get(index)
            .copied()
            .filter(|&pos| pos != NO_REGION_POS)
            .map(|pos| pos as usize)
    }

    fn reset_touched(&mut self) {
        for raw in self.touched_vregs.drain(..) {
            let idx = raw as usize;
            self.internal_uses[idx] = 0;
            self.defined_in_region[idx] = false;
            self.vreg_to_class[idx] = NO_REGION_POS;
            self.orig_last_ext_use[idx] = NO_REGION_POS;
            self.new_last_ext_use[idx] = NO_REGION_POS;
            self.peak_rem_uses[idx] = 0;
            self.peak_live[idx] = false;
        }
        self.live_out_vregs.clear();
        self.used_ext_vregs.clear();
        self.root_classes.clear();
        self.simd_costs.clear();
    }
}

fn optimize_pure_region(
    region: &[SelectedInstruction],
    known_flags: Option<KnownFlagOutcome>,
    vreg_cap: usize,
    total_uses: &[u32],
    known_consts: &[Option<u64>],
    entry_ranges: &[Option<operation_evidence::value_ranges::ValueRange>],
    is_vec128: &[bool],
    emit_rows: &EmitRows<'_>,
    model: &TargetCostModel,
    gpr64_class: RegisterClassId,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    new_scratch_vregs: &mut Vec<VirtualRegister>,
    scratch: &mut RegionScratch,
    #[cfg(feature = "dag-profile")] profile: Option<&mut dag_profile::Block>,
    #[cfg(feature = "dag-bytes")] mut capture: Option<&mut byte_capture::Capture>,
) -> Option<(Vec<SelectedInstruction>, i64)> {
    if region.len() >= NO_REGION_POS as usize {
        return None;
    }
    scratch.reset_touched();

    // Count uses internal to this region so we know which defs are live-out.
    for inst in region {
        let dst = inst.operands[inst.operands.len() - 1].virtual_register;
        let dst_idx = dst.0 as usize;
        if dst_idx < vreg_cap {
            scratch.touched_vregs.push(dst.0);
            scratch.defined_in_region[dst_idx] = true;
        }
        for op in &inst.operands[..inst.operands.len() - 1] {
            let idx = op.virtual_register.0 as usize;
            if idx < vreg_cap {
                scratch.touched_vregs.push(op.virtual_register.0);
                scratch.internal_uses[idx] = scratch.internal_uses[idx].saturating_add(1);
            }
        }
    }

    // Identify live-out roots (defined in region, used outside region).
    for (pos, inst) in region.iter().enumerate() {
        let dst = inst.operands[inst.operands.len() - 1].virtual_register;
        let idx = dst.0 as usize;
        if total_uses[idx] > scratch.internal_uses[idx] {
            scratch.live_out_vregs.push((dst, pos));
        }
    }
    if scratch.live_out_vregs.is_empty() {
        // Only a pure region with no live clobbers or demanded results can
        // be replaced by the empty sequence. Edge and memory operations
        // have already been excluded by the region boundary.
        if region.iter().all(|row| {
            row.clobbers
                .iter()
                .all(|unit| !scratch.region_live_units.contains(unit))
        }) {
            #[cfg(feature = "dag-bytes")]
            if let Some(capture) = capture {
                capture.empty();
            }
            #[cfg(feature = "dag-trial")]
            if scratch
                .decision
                .as_ref()
                .is_some_and(|control| !control.inspect(model.arch, region, &[], true))
            {
                return None;
            }
            copy_validation::check(region, &[], total_uses, known_consts, emit_rows)?;
            return Some((Vec::new(), 0));
        }
        return None;
    }

    // Build AeGraph for this region.
    let mut eg = AeGraph::with_capacity(region.len().saturating_mul(2).max(16));
    let vreg_to_class = &mut scratch.vreg_to_class;

    let get_or_external =
        |eg: &mut AeGraph, vreg_to_class: &mut [u32], v: VirtualRegisterId| -> EClassId {
            let idx = v.0 as usize;
            if vreg_to_class[idx] != NO_REGION_POS {
                return eg.find(EClassId(vreg_to_class[idx]));
            }
            let leaf = if is_vec128[idx] {
                ENode::ExternalVec(v)
            } else {
                ENode::External(v)
            };
            let c = eg.add(leaf);
            if !is_vec128[idx]
                && let Some(val) = known_consts[idx]
            {
                eg.add_equivalent(c, ENode::Const(val));
            }
            if let Some(range) = entry_ranges[idx] {
                eg.refine_value_range(c, range);
            }
            let canon = eg.find(c);
            vreg_to_class[idx] = canon.0;
            canon
        };

    // Baseline cost of the unoptimized region (sum of latencies of instructions
    // currently in the region).
    let mut baseline_cycles: u32 = 0;
    let mut checked_arithmetic = Vec::new();
    // Price regions made entirely of untied Vec128 rows. Destructive
    // SSE operands and wider registers remain graph boundaries.
    let vector_region = model.prices_simd()
        && region.iter().all(|instruction| {
            instruction
                .operands
                .last()
                .is_some_and(|destination| is_vec128[destination.virtual_register.0 as usize])
        });

    for (orig_pos, inst) in region.iter().enumerate() {
        let dst = inst.operands[inst.operands.len() - 1].virtual_register;
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only instructions admitted by `is_pure_aegraph_inst` enter this loop.
        let class = match inst.kind {
            SelectedInstructionKind::MaterializeI64 { value } => {
                let c = integer_value_to_u64(value)?;
                baseline_cycles =
                    baseline_cycles.saturating_add(model.node_latency(ENode::Const(c)));
                eg.add(ENode::Const(c))
            }
            SelectedInstructionKind::CopyI64 => {
                baseline_cycles = baseline_cycles.saturating_add(1);
                get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register)
            }
            SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::ExactMultiplyI64 { .. } => {
                use SelectedInstructionKind as Kind;
                let left =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let right =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let node = match inst.kind {
                    Kind::WrappingAddI64 | Kind::ExactAddI64 { .. } => ENode::Add(left, right),
                    Kind::WrappingSubtractI64 | Kind::ExactSubtractI64 { .. } => {
                        ENode::Sub(left, right)
                    }
                    Kind::WrappingMultiplyI64 | Kind::ExactMultiplyI64 { .. } => {
                        ENode::Mul(left, right)
                    }
                    _ => return None,
                };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                let result = eg.add(node);
                if let Kind::ExactAddI64 {
                    obligation,
                    accepted_fact,
                }
                | Kind::ExactSubtractI64 {
                    obligation,
                    accepted_fact,
                }
                | Kind::ExactMultiplyI64 {
                    obligation,
                    accepted_fact,
                } = inst.kind
                {
                    checked_arithmetic.push((result, orig_pos, node, obligation, accepted_fact));
                }
                result
            }
            SelectedInstructionKind::WrappingAddI64Immediate { .. }
            | SelectedInstructionKind::ExactAddI64Immediate { .. }
            | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
            | SelectedInstructionKind::ExactSubtractI64Immediate { .. } => {
                let source =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let (node, register_form) = match inst.kind {
                    SelectedInstructionKind::WrappingAddI64Immediate { offset } => {
                        let literal = eg.add(ENode::Const(offset as i64 as u64));
                        (ENode::AddImm(source, offset), ENode::Add(source, literal))
                    }
                    SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
                        let value = integer_value_to_u64(immediate)?;
                        let literal = eg.add(ENode::Const(value));
                        (
                            ENode::AddImm(source, i32::try_from(value).ok()?),
                            ENode::Add(source, literal),
                        )
                    }
                    SelectedInstructionKind::WrappingSubtractI64Immediate { immediate }
                    | SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. } => {
                        let value = integer_value_to_u64(immediate)?;
                        let literal = eg.add(ENode::Const(value));
                        (
                            ENode::SubImm(source, u32::try_from(value).ok()?),
                            ENode::Sub(source, literal),
                        )
                    }
                    _ => return None,
                };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(node));
                // An earlier scalar fold must not hide the register alternative.
                let class = eg.add(node);
                eg.add_equivalent(class, register_form);
                if let SelectedInstructionKind::ExactAddI64Immediate {
                    obligation,
                    accepted_fact,
                    ..
                }
                | SelectedInstructionKind::ExactSubtractI64Immediate {
                    obligation,
                    accepted_fact,
                    ..
                } = inst.kind
                {
                    checked_arithmetic.push((
                        class,
                        orig_pos,
                        register_form,
                        obligation,
                        accepted_fact,
                    ));
                }
                eg.find(class)
            }
            SelectedInstructionKind::AddShiftedLeftI64 { shift } => {
                let base =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let index =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::AddShiftedLeft { base, index, shift };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ShiftedAluI64 {
                op,
                shift_kind,
                shift,
            } => {
                let lhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::ShiftedAlu {
                    op,
                    dir: shift_kind,
                    lhs,
                    rhs,
                    shift,
                };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::MultiplyAddI64 => {
                let lhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let addend =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::Madd { lhs, rhs, addend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ShiftLeftI64Immediate { shift } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::ShlImm(a, shift);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ShiftRightU64Immediate { shift } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::ShrUImm(a, shift);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ExtractBitsU64 { shift, width } => {
                let input =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let field = ENode::ExtractBits(input, shift, width);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(field));
                eg.add(field)
            }
            SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::ShrSImm(a, shift);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseAndI64 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::And(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseOrI64 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::Or(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseXorI64 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::Xor(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseNotI64 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Not(a);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::BitwiseAndI64Mask { width } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::AndMask(a, width);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ZeroExtendU8 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Zext(a, 8);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ZeroExtendU16 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Zext(a, 16);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::ZeroExtendU32 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Zext(a, 32);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::SignExtendI8 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Sext(a, 8);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::SignExtendI16 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Sext(a, 16);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::SignExtendI32 => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::Sext(a, 32);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::SelectI64 { condition } => {
                let t = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let f = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::Select {
                    transform: None,
                    cond: condition,
                    true_val: t,
                    false_val: f,
                };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMaterializeZero => {
                let n = ENode::VecZero;
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedCopy128Reg => {
                baseline_cycles = baseline_cycles.saturating_add(1);
                get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register)
            }
            SelectedInstructionKind::PackedAddI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecAddI16x8(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedSubI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecSubI16x8(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecMulI16x8(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulAddI16x8Reg => {
                let lhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let addend =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::VecMulAddI16x8 { lhs, rhs, addend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulSubI16x8Reg => {
                let lhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let minuend =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::VecMulSubI16x8 { lhs, rhs, minuend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecSraI16x8(a, count);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecNarrowI16x8ToU8x8Sat(a);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                count,
            } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecSraNarrowI16x8ToU8x8Sat(a, count);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedAddU32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecAddU32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedSubI32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecSubI32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulI32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecMulI32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulAddI32x4Reg => {
                let lhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let addend =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::VecMulAddI32x4 { lhs, rhs, addend };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedAddF32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecAddF32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedSubF32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecSubF32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulF32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecMulF32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedFmaF32x4Reg => {
                let lhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let acc =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::VecFmaF32x4 { lhs, rhs, acc };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedAddF64x2Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecAddF64x2(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedSubF64x2Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecSubF64x2(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedMulF64x2Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecMulF64x2(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedFmaF64x2Reg => {
                let lhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let rhs =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let acc =
                    get_or_external(&mut eg, vreg_to_class, inst.operands[2].virtual_register);
                let n = ENode::VecFmaF64x2 { lhs, rhs, acc };
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedBitXorU64x2Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecXorU64x2(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedBitXorU32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecXorU32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedBitAndU32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecAndU32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedBitOrU32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecOrU32x4(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedBitAndI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecAndI16x8(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecWidenU8x8ToI16x8(a);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecWidenLowI16x8ToI32x4(a);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecWidenHighI16x8ToI32x4(a);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg => {
                let lo = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let hi = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecPackI32x4PairToI16x8Sat(lo, hi);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count } => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let n = ENode::VecSraI32x4(a, count);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedSaturatingAddI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecSatAddI16x8(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            SelectedInstructionKind::PackedSaturatingSubI16x8Reg => {
                let a = get_or_external(&mut eg, vreg_to_class, inst.operands[0].virtual_register);
                let b = get_or_external(&mut eg, vreg_to_class, inst.operands[1].virtual_register);
                let n = ENode::VecSatSubI16x8(a, b);
                baseline_cycles = baseline_cycles.saturating_add(model.node_latency(n));
                eg.add(n)
            }
            _ => return None,
        };
        // A single-definition word can first acquire a bound inside this
        // region. Refine its result class even when a bit-for-bit copy reuses
        // an existing class. Extensions have their own class, so their bounds
        // never transfer back to an unnormalized input. Packed facts bound lanes.
        let dst_idx = dst.0 as usize;
        if vector_region && inst.kind != SelectedInstructionKind::PackedCopy128Reg {
            // Before saturation each vector producer has exactly one form.
            // Reuse its target price instead of decoding the selected row again.
            let [original] = eg.class_nodes(class) else {
                return None;
            };
            scratch.simd_costs.push(model.node_cost(eg.node(*original)));
        }
        if !is_vec128[dst_idx]
            && let Some(range) = entry_ranges[dst_idx]
        {
            eg.refine_value_range(class, range);
        }
        vreg_to_class[dst_idx] = class.0;
    }

    let caps = emit_rows.rewrite_caps(&scratch.region_live_units, known_flags);
    rewrites::saturate(&mut eg, caps, MAX_SATURATION_ITERS);
    #[cfg(feature = "dag-bytes")]
    if let Some(capture) = capture.as_deref_mut() {
        capture
            .exact_positions
            .extend(checked_arithmetic.iter().map(|entry| entry.1));
    }
    for (result, ..) in &mut checked_arithmetic {
        *result = eg.find_const(*result);
    }
    checked_arithmetic.sort_unstable_by_key(|&(result, orig_pos, ..)| (result.0, orig_pos));

    scratch
        .root_classes
        .extend(scratch.live_out_vregs.iter().map(|&(v, _)| {
            let raw = scratch.vreg_to_class[v.0 as usize];
            debug_assert_ne!(raw, NO_REGION_POS, "root defined");
            eg.find_const(EClassId(raw))
        }));
    let dp = DpExtraction::solve_legal_roots_with_exact_preference(
        &eg,
        model,
        &scratch.root_classes,
        |node| emit_rows.can_emit_node(node, &scratch.region_live_units),
        |node| byte_cost::node_bytes(&eg, emit_rows, node),
        |class, node| {
            if checked_arithmetic.is_empty() {
                return true;
            }
            let start = checked_arithmetic.partition_point(|(result, ..)| result.0 < class.0);
            let mut has_exact_entry = false;
            for &(result, _, checked, obligation, accepted_fact) in &checked_arithmetic[start..] {
                if result != class {
                    break;
                }
                has_exact_entry = true;
                if checked_arithmetic_kind(&eg, checked, node, obligation, accepted_fact).is_some()
                {
                    return true;
                }
            }
            !has_exact_entry
        },
    )?;
    let schedule = dp.schedule_roots(&eg, &scratch.root_classes);
    #[cfg(feature = "dag-profile")]
    if let Some(profile) = profile {
        if profile.record(&eg, model, &scratch.root_classes, &dp, &schedule) {
            return None;
        }
        if model.arch == Architecture::Aarch64 && schedule_oracle::enabled() {
            if checked_arithmetic.is_empty() {
                schedule_oracle::report(
                    &eg,
                    model,
                    &scratch.root_classes,
                    &dp,
                    &schedule,
                    emit_rows,
                    &scratch.region_live_units,
                );
            } else {
                eprintln!("DAG schedule skipped checked_arithmetic");
            }
        }
    }

    // Track original last use of external virtual registers so we never define a
    // live-out root early in the schedule while an external register that
    // originally died at or before that root's definition is still live.
    if schedule.len() >= NO_REGION_POS as usize {
        return None;
    }
    for (orig_pos, inst) in region.iter().enumerate() {
        for op in &inst.operands {
            if op.access == RegisterOperandAccess::Def {
                continue;
            }
            let idx = op.virtual_register.0 as usize;
            if idx < vreg_cap && !scratch.defined_in_region[idx] {
                if scratch.orig_last_ext_use[idx] == NO_REGION_POS {
                    scratch.used_ext_vregs.push(op.virtual_register);
                }
                scratch.orig_last_ext_use[idx] = orig_pos as u32;
            }
        }
    }
    #[cfg(feature = "dag-bytes")]
    if let Some(capture) = capture.as_deref_mut() {
        capture.record(
            &eg,
            &scratch.root_classes,
            &dp,
            &schedule,
            emit_rows,
            scratch,
        );
    }
    let mut class_sched_pos: Vec<u32> = vec![NO_REGION_POS; eg.class_count()];
    for (sched_idx, &c) in schedule.iter().enumerate() {
        let root = eg.find_const(c);
        class_sched_pos[root.0 as usize] = sched_idx as u32;
        let cost = dp.class_cost(&eg, root)?;
        let node = eg.node(cost.best_node);
        let (children, child_count) = node.children();
        for &child in &children[..child_count] {
            let child_root = eg.find_const(child);
            if let Some(child_cost) = dp.class_cost(&eg, child_root)
                && let ENode::External(v) | ENode::ExternalVec(v) = eg.node(child_cost.best_node)
                && (v.0 as usize) < vreg_cap
            {
                scratch.new_last_ext_use[v.0 as usize] = sched_idx as u32;
            }
        }
    }
    for &(dst_vreg, _) in &scratch.live_out_vregs {
        let rc = eg.find_const(scratch.vreg_class_at(dst_vreg.0 as usize)?);
        let cost = dp.class_cost(&eg, rc)?;
        if let ENode::External(v) | ENode::ExternalVec(v) = eg.node(cost.best_node)
            && (v.0 as usize) < vreg_cap
        {
            scratch.new_last_ext_use[v.0 as usize] = schedule.len() as u32;
        }
    }

    // Account for any CopyI64 / PackedCopy128Reg needed when a live-out root
    // simplifies to an External vreg or shares an e-class with an earlier live-out root.
    let mut primary_root_for_class: Vec<Option<(VirtualRegisterId, usize)>> =
        vec![None; eg.class_count()];
    let mut external_copies = Vec::new();
    let mut internal_outputs = Vec::new();
    for &(dst_vreg, orig_pos) in &scratch.live_out_vregs {
        let rc = eg.find_const(scratch.vreg_class_at(dst_vreg.0 as usize)?);
        let cost = dp.class_cost(&eg, rc)?;
        if let ENode::External(source) | ENode::ExternalVec(source) = eg.node(cost.best_node) {
            if is_vec128[dst_vreg.0 as usize] && emit_rows.vec.copy_128.is_none() {
                return None;
            }
            if source != dst_vreg {
                external_copies.push((source, dst_vreg, orig_pos));
            }
        } else if primary_root_for_class[rc.0 as usize].is_none()
            && class_sched_pos[rc.0 as usize] != NO_REGION_POS
            && {
                let sched_idx = class_sched_pos[rc.0 as usize] as usize;
                !scratch.used_ext_vregs.iter().any(|&v| {
                    let vi = v.0 as usize;
                    scratch
                        .orig_last_ext_use_at(vi)
                        .is_some_and(|u| u <= orig_pos)
                        && scratch
                            .new_last_ext_use_at(vi)
                            .is_some_and(|u| u > sched_idx)
                })
            }
        {
            primary_root_for_class[rc.0 as usize] = Some((dst_vreg, orig_pos));
        } else {
            if is_vec128[dst_vreg.0 as usize] && emit_rows.vec.copy_128.is_none() {
                return None;
            }
            internal_outputs.push((rc, dst_vreg, orig_pos));
        }
    }

    // A later external source can overlap an earlier output. Preserve the
    // sources before writing any such outputs. A repeated input also needs
    // one preservation copy, shared across all its destinations.
    let needs_ext_scratch = external_copies
        .iter()
        .enumerate()
        .any(|(index, &(_, _, position))| {
            external_copies[index + 1..].iter().any(|&(source, _, _)| {
                scratch
                    .orig_last_ext_use_at(source.0 as usize)
                    .is_some_and(|last| last <= position)
            })
        });
    let mut preserved = Vec::new();
    for (index, &(source, _, _)) in external_copies.iter().enumerate() {
        if (needs_ext_scratch
            || external_copies[index + 1..]
                .iter()
                .any(|&(later, _, _)| later == source))
            && !preserved.iter().any(|&(prior, _)| prior == source)
        {
            preserved.push((source, None));
        }
    }
    // Only search for a new order if the current one needs a temporary.
    // Materialize each class in its first output and fan out from there.
    // Defer cyclic writes. Oversized regions keep the plan above.
    let mut direct = if !preserved.is_empty()
        || internal_outputs
            .iter()
            .any(|&(class, _, _)| primary_root_for_class[class.0 as usize].is_none())
    {
        placement::schedule_with_policy(
            model.search,
            &eg,
            &dp,
            &schedule,
            &scratch.live_out_vregs,
            &scratch.root_classes,
            model.arch,
            |node| {
                if !emit_rows.can_emit_node(node, &scratch.region_live_units) {
                    return None;
                }
                byte_cost::node_bytes(&eg, emit_rows, node)
            },
            |class, source| {
                let last_use = scratch.orig_last_ext_use_at(source.0 as usize)?;
                // The class also carries singleton ranges and folded facts
                // proved during saturation, beyond literal producers.
                let literal = eg.const_val(class).filter(|&value| {
                    let node = ENode::Const(value);
                    // A larger encoding costs at least as much as saving
                    // the input. Use the encoder for shifted and inverted
                    // immediates too, independent of the source width.
                    let bytes = match model.arch {
                        Architecture::X86_64 => 5,
                        Architecture::Aarch64 => 4,
                        Architecture::Alpha | Architecture::Wasm32 | Architecture::Wasm64 => {
                            return false;
                        }
                    };
                    model.node_latency(node) == 1
                        && emit_rows.can_emit_node(node, &scratch.region_live_units)
                        && byte_cost::node_bytes(&eg, emit_rows, node) == Some(bytes)
                });
                Some((last_use, literal))
            },
        )
    } else {
        None
    };
    // Placement can replace a computation and discard its private
    // producers. Charge just the surviving work.
    let mut new_cycles: u32 = 0;
    let mut new_inst_count: usize = 0;
    let original_cost_count = scratch.simd_costs.len();
    for &class in direct.as_ref().map_or(&schedule, |plan| &plan.order) {
        let node = eg.node(dp.class_cost(&eg, class)?.best_node);
        if matches!(node, ENode::External(_) | ENode::ExternalVec(_)) {
            continue;
        }
        let emitted = direct
            .as_ref()
            .and_then(|plan| plan.replacement(&eg, class))
            .unwrap_or(node);
        let operation = model.node_cost(emitted);
        new_cycles = new_cycles.saturating_add(operation.latency);
        if vector_region {
            scratch.simd_costs.push(operation);
        }
        new_inst_count += 1;
    }
    let mut direct_copies = 0;
    if let Some(placement) = &direct {
        external_copies.clear();
        internal_outputs.clear();
        preserved.clear();
        primary_root_for_class.fill(None);
        // Each saved external, including one shared by internal users
        // alone, emits one copy before the writes that could clobber it.
        for &class in &placement.order {
            if placement.deferred[eg.find_const(class).0 as usize]
                && matches!(
                    eg.node(dp.class_cost(&eg, class)?.best_node),
                    ENode::External(_) | ENode::ExternalVec(_)
                )
            {
                direct_copies += 1;
            }
        }
        for (&class, &(destination, position)) in
            scratch.root_classes.iter().zip(&scratch.live_out_vregs)
        {
            let primary = &mut primary_root_for_class[class.0 as usize];
            if placement.deferred[class.0 as usize] || primary.is_some() {
                internal_outputs.push((class, destination, position));
            } else {
                *primary = Some((destination, position));
                if matches!(
                    eg.node(dp.class_cost(&eg, class)?.best_node),
                    ENode::External(_) | ENode::ExternalVec(_)
                ) {
                    direct_copies += 1;
                }
            }
        }
    }
    let extra_copies =
        external_copies.len() + internal_outputs.len() + preserved.len() + direct_copies;
    let total_new_insts = new_inst_count + extra_copies;
    let new_cycles = new_cycles.saturating_add(extra_copies as u32);

    // Pricing the emitted rows includes deferred copies, rematerialized
    // literals and temporary saves. Keep the proposal private until it wins.
    let mut proposed_instruction = *next_inst_id;
    let mut proposed_register = *next_vreg_id;
    let mut proposed_registers = Vec::new();

    // Merge provenance from the region's original instructions onto the first
    // emitted instruction for each live-out root so work/obligation provenance
    // is never lost.
    let mut merged_region_prov = SelectedInstructionProvenance::default();
    for inst in region {
        merge_provenance_into(&mut merged_region_prov, &inst.provenance);
    }

    // Emit instructions in Sethi-Ullman schedule order!
    // The same selected home serves early users and the first output
    // copy. Once materialized, later users read that destination.
    let mut class_vreg = direct.as_mut().map_or_else(
        || vec![None; eg.class_count()],
        |placement| std::mem::take(&mut placement.inputs),
    );
    let mut emitted: Vec<SelectedInstruction> = Vec::with_capacity(total_new_insts);
    let mut attached_merged_prov = false;

    for &c in direct
        .as_ref()
        .map_or(&schedule, |placement| &placement.order)
    {
        let root = eg.find_const(c);
        let cost = dp.class_cost(&eg, root)?;
        // Emit the same alternatives whose dependencies and write
        // hazards determined the order.
        let node = direct
            .as_ref()
            .and_then(|placement| placement.replacement(&eg, root))
            .unwrap_or_else(|| eg.node(cost.best_node));
        if let ENode::External(source) | ENode::ExternalVec(source) = node {
            let v = class_vreg[root.0 as usize].unwrap_or(source);
            class_vreg[root.0 as usize] = Some(v);
            if direct
                .as_ref()
                .is_some_and(|placement| placement.deferred[root.0 as usize])
            {
                let id = alloc_inst_id(&mut proposed_instruction);
                let vector = is_vec128[v.0 as usize];
                let register_class = if vector {
                    emit_rows.vec128_class?
                } else {
                    gpr64_class
                };
                let temporary = alloc_scratch_vreg(
                    &mut proposed_register,
                    register_class,
                    vector,
                    id,
                    &mut proposed_registers,
                );
                let provenance = SelectedInstructionProvenance::default();
                emitted.push(if vector {
                    emit_rows.build_vec_copy(v, temporary, id, provenance)?
                } else {
                    emit_rows.build_copy(v, temporary, id, provenance)
                });
                class_vreg[root.0 as usize] = Some(temporary);
            } else if let Some((destination, position)) = primary_root_for_class[root.0 as usize] {
                let original = &region[position];
                let mut provenance = original.provenance.clone();
                if !attached_merged_prov {
                    merge_provenance_into(&mut provenance, &merged_region_prov);
                    attached_merged_prov = true;
                }
                emitted.push(if is_vec128[destination.0 as usize] {
                    emit_rows.build_vec_copy(v, destination, original.id, provenance)?
                } else {
                    emit_rows.build_copy(v, destination, original.id, provenance)
                });
                class_vreg[root.0 as usize] = Some(destination);
            }
            continue;
        }

        let (dst_vreg, inst_id, mut prov) =
            if let Some((root_vreg, orig_pos)) = primary_root_for_class[root.0 as usize] {
                let orig = &region[orig_pos];
                (root_vreg, orig.id, orig.provenance.clone())
            } else {
                let id = alloc_inst_id(&mut proposed_instruction);
                let v = match node.reg_class() {
                    RegFileClass::Gpr => alloc_scratch_vreg(
                        &mut proposed_register,
                        gpr64_class,
                        false,
                        id,
                        &mut proposed_registers,
                    ),
                    RegFileClass::Vec128 => alloc_scratch_vreg(
                        &mut proposed_register,
                        emit_rows.vec128_class?,
                        true,
                        id,
                        &mut proposed_registers,
                    ),
                };
                (v, id, SelectedInstructionProvenance::default())
            };

        if !attached_merged_prov {
            merge_provenance_into(&mut prov, &merged_region_prov);
            attached_merged_prov = true;
        }

        let mut inst = emit_rows.build_instruction(node, dst_vreg, inst_id, prov, |child| {
            class_vreg[eg.find_const(child).0 as usize]
        })?;
        if !checked_arithmetic.is_empty() {
            let start = checked_arithmetic.partition_point(|(result, ..)| result.0 < root.0);
            let primary_pos = primary_root_for_class[root.0 as usize].map(|(_, pos)| pos);
            // Reserve each deferred output's proof for its own emission.
            // A scratch computation must never spend that occurrence twice.
            let mut preferred = None;
            for &(result, position, checked, obligation, accepted_fact) in
                &checked_arithmetic[start..]
            {
                if result != root {
                    break;
                }
                let destination = region[position].operands.last()?.virtual_register.0 as usize;
                if primary_pos != Some(position)
                    && (preferred.is_some()
                        || total_uses[destination] > scratch.internal_uses[destination])
                {
                    continue;
                }
                if let Some(kind) =
                    checked_arithmetic_kind(&eg, checked, node, obligation, accepted_fact)
                {
                    preferred = Some((position, kind));
                    if primary_pos == Some(position) {
                        break;
                    }
                }
            }
            if let Some((_position, kind)) = preferred {
                inst.kind = kind;
                #[cfg(feature = "dag-bytes")]
                if let Some(capture) = capture.as_deref_mut() {
                    capture.transport(_position);
                }
            }
        }
        class_vreg[root.0 as usize] = Some(dst_vreg);
        emitted.push(inst);
    }

    // Emit CopyI64 for any live-out root that simplified to an external vreg
    // or shares its canonical e-class with another live-out root.
    // Emit copies reading external vregs first (using a scratch if an external
    // vreg is copied to multiple live-out roots or an earlier live-out copy
    // would overlap a later external source) so no live-out root overlaps an
    // external register that died earlier in the original region.
    let mut deferred_ext_copies: Vec<(VirtualRegisterId, VirtualRegisterId, usize)> = Vec::new();
    for (src_vreg, dst_vreg, orig_pos) in external_copies {
        let slot = preserved.iter_mut().find(|(source, _)| *source == src_vreg);
        let mut actual_src = slot.as_ref().and_then(|entry| entry.1);
        if let Some((_, register)) = slot
            && actual_src.is_none()
        {
            let id = alloc_inst_id(&mut proposed_instruction);
            let scratch = if is_vec128[dst_vreg.0 as usize] {
                alloc_scratch_vreg(
                    &mut proposed_register,
                    emit_rows.vec128_class?,
                    true,
                    id,
                    &mut proposed_registers,
                )
            } else {
                alloc_scratch_vreg(
                    &mut proposed_register,
                    gpr64_class,
                    false,
                    id,
                    &mut proposed_registers,
                )
            };
            let scratch_copy = if is_vec128[dst_vreg.0 as usize] {
                emit_rows.build_vec_copy(
                    src_vreg,
                    scratch,
                    id,
                    SelectedInstructionProvenance::default(),
                )?
            } else {
                emit_rows.build_copy(
                    src_vreg,
                    scratch,
                    id,
                    SelectedInstructionProvenance::default(),
                )
            };
            emitted.push(scratch_copy);
            *register = Some(scratch);
            actual_src = Some(scratch);
        }
        if let Some(scratch) = actual_src
            && needs_ext_scratch
        {
            deferred_ext_copies.push((scratch, dst_vreg, orig_pos));
            continue;
        }
        let resolved_src = actual_src.unwrap_or(src_vreg);
        let orig = &region[orig_pos];
        let mut prov = orig.provenance.clone();
        if !attached_merged_prov {
            merge_provenance_into(&mut prov, &merged_region_prov);
            attached_merged_prov = true;
        }
        let copy_inst = if is_vec128[dst_vreg.0 as usize] {
            emit_rows.build_vec_copy(resolved_src, dst_vreg, orig.id, prov)?
        } else {
            emit_rows.build_copy(resolved_src, dst_vreg, orig.id, prov)
        };
        emitted.push(copy_inst);
    }
    for (class, destination, position) in internal_outputs {
        let mut emitted_exact = false;
        if !checked_arithmetic.is_empty()
            && let Some(class_cost) = dp.class_cost(&eg, class)
        {
            let selected_node = eg.node(class_cost.best_node);
            let start = checked_arithmetic.partition_point(|(result, ..)| result.0 < class.0);
            for &(result, entry_pos, checked, obligation, accepted_fact) in
                &checked_arithmetic[start..]
            {
                if result != class {
                    break;
                }
                if entry_pos != position {
                    continue;
                }
                if let Some(kind) =
                    checked_arithmetic_kind(&eg, checked, selected_node, obligation, accepted_fact)
                {
                    let orig = &region[position];
                    let mut prov = orig.provenance.clone();
                    if !attached_merged_prov {
                        merge_provenance_into(&mut prov, &merged_region_prov);
                        attached_merged_prov = true;
                    }
                    if let Some(mut exact_inst) = emit_rows.build_instruction(
                        selected_node,
                        destination,
                        orig.id,
                        prov,
                        |child| class_vreg[eg.find_const(child).0 as usize],
                    ) {
                        exact_inst.kind = kind;
                        #[cfg(feature = "dag-bytes")]
                        if let Some(capture) = capture.as_deref_mut() {
                            capture.transport(position);
                        }
                        emitted.push(exact_inst);
                        emitted_exact = true;
                        break;
                    }
                }
            }
        }
        if !emitted_exact {
            deferred_ext_copies.push((class_vreg[class.0 as usize]?, destination, position));
        }
    }
    for (src_vreg, dst_vreg, orig_pos) in deferred_ext_copies {
        let orig = &region[orig_pos];
        let mut prov = orig.provenance.clone();
        if !attached_merged_prov {
            merge_provenance_into(&mut prov, &merged_region_prov);
            attached_merged_prov = true;
        }
        let copy_inst = if is_vec128[dst_vreg.0 as usize] {
            emit_rows.build_vec_copy(src_vreg, dst_vreg, orig.id, prov)?
        } else {
            emit_rows.build_copy(src_vreg, dst_vreg, orig.id, prov)
        };
        emitted.push(copy_inst);
    }

    debug_assert_eq!(emitted.len(), total_new_insts);
    // Use real placements on both sides. The schedule before placement
    // cannot account for all copies or their additional live ranges.
    let bottleneck = if vector_region {
        scratch
            .peak_rem_uses
            .resize(vreg_cap.max(proposed_register as usize), 0);
        let (original, proposed) = scratch.simd_costs.split_at(original_cost_count);
        let mut score = |instructions: &[SelectedInstruction], costs: &[dp_extract::OpCost]| {
            dp_extract::placed_score(
                model,
                instructions,
                costs,
                &scratch.live_out_vregs,
                &mut scratch.peak_rem_uses,
            )
        };
        score(&emitted, proposed)?.cmp(&score(region, original)?)
    } else {
        std::cmp::Ordering::Equal
    };
    let mut wins_tie = || {
        if new_cycles != baseline_cycles {
            return new_cycles < baseline_cycles;
        }
        if total_new_insts != region.len() {
            return total_new_insts < region.len();
        }
        if !preserved.is_empty() || direct.is_some() {
            return false;
        }
        // The graph peak does not account for scratch lifetimes.
        let old_peak = region_peak_live_regs(
            region,
            vreg_cap,
            &scratch.defined_in_region,
            &scratch.live_out_vregs,
            &mut scratch.peak_rem_uses,
            &mut scratch.peak_live,
        );
        schedule_peak_live_regs(&eg, &dp, &schedule, &scratch.root_classes) < old_peak
    };
    let improved = match bottleneck {
        std::cmp::Ordering::Less => true,
        std::cmp::Ordering::Greater => false,
        std::cmp::Ordering::Equal => match byte_cost::sequence_bytes(model.arch, region)
            .zip(byte_cost::sequence_bytes(model.arch, &emitted))
        {
            Some((before, after)) if before != after => after < before,
            _ => wins_tie(),
        },
    };
    #[cfg(feature = "dag-trial")]
    let improved = scratch.decision.as_ref().map_or(improved, |control| {
        control.inspect(model.arch, region, &emitted, improved)
    });
    if !improved {
        return None;
    }
    copy_validation::check(region, &emitted, total_uses, known_consts, emit_rows)?;
    *next_inst_id = proposed_instruction;
    *next_vreg_id = proposed_register;
    new_scratch_vregs.extend(proposed_registers);
    Some((emitted, i64::from(baseline_cycles) - i64::from(new_cycles)))
}

/// Measures peak live registers inside the original instruction sequence of a pure region.
fn region_peak_live_regs(
    region: &[SelectedInstruction],
    vreg_cap: usize,
    defined_in_region: &[bool],
    live_out_vregs: &[(VirtualRegisterId, usize)],
    rem_uses: &mut [u32],
    live: &mut [bool],
) -> usize {
    for inst in region {
        for op in &inst.operands[..inst.operands.len() - 1] {
            let idx = op.virtual_register.0 as usize;
            if idx < vreg_cap && defined_in_region[idx] {
                rem_uses[idx] += 1;
            }
        }
    }
    for &(v, _) in live_out_vregs {
        rem_uses[v.0 as usize] += 1;
    }
    let mut cur = 0usize;
    let mut peak = 0usize;
    for inst in region {
        for op in &inst.operands[..inst.operands.len() - 1] {
            let idx = op.virtual_register.0 as usize;
            if idx < vreg_cap && live[idx] && rem_uses[idx] > 0 {
                rem_uses[idx] -= 1;
                if rem_uses[idx] == 0 {
                    live[idx] = false;
                    cur -= 1;
                }
            }
        }
        let dst = inst.operands[inst.operands.len() - 1].virtual_register.0 as usize;
        if rem_uses[dst] > 0 && !live[dst] {
            live[dst] = true;
            cur += 1;
            peak = peak.max(cur);
        }
    }
    peak
}

/// Measures peak live registers for non-External nodes in the extracted schedule.
fn schedule_peak_live_regs(
    eg: &AeGraph,
    dp: &DpExtraction,
    schedule: &[EClassId],
    roots: &[EClassId],
) -> usize {
    let n = eg.class_count();
    let mut is_computed = vec![false; n];
    for &c in schedule {
        if let Some(cost) = dp.class_cost(eg, c)
            && !matches!(
                eg.node(cost.best_node),
                ENode::External(_) | ENode::ExternalVec(_)
            )
        {
            is_computed[eg.find_const(c).0 as usize] = true;
        }
    }
    let mut rem_uses = vec![0usize; n];
    for &c in schedule {
        if let Some(cost) = dp.class_cost(eg, c) {
            let (children, arity) = eg.node(cost.best_node).children();
            let mut seen = [EClassId(0); 3];
            let mut seen_len = 0usize;
            for &ch in &children[..arity] {
                let cc = eg.find_const(ch);
                if is_computed[cc.0 as usize] && !seen[..seen_len].contains(&cc) {
                    seen[seen_len] = cc;
                    seen_len += 1;
                    rem_uses[cc.0 as usize] += 1;
                }
            }
        }
    }
    for &r in roots {
        let rc = eg.find_const(r);
        if is_computed[rc.0 as usize] {
            rem_uses[rc.0 as usize] += 1;
        }
    }
    let mut live = vec![false; n];
    let mut cur = 0usize;
    let mut peak = 0usize;
    for &c in schedule {
        let rc = eg.find_const(c);
        if !is_computed[rc.0 as usize] {
            continue;
        }
        if let Some(cost) = dp.class_cost(eg, rc) {
            let (children, arity) = eg.node(cost.best_node).children();
            let mut seen = [EClassId(0); 3];
            let mut seen_len = 0usize;
            for &ch in &children[..arity] {
                let cc = eg.find_const(ch);
                if live[cc.0 as usize] && !seen[..seen_len].contains(&cc) {
                    seen[seen_len] = cc;
                    seen_len += 1;
                    if rem_uses[cc.0 as usize] > 0 {
                        rem_uses[cc.0 as usize] -= 1;
                        if rem_uses[cc.0 as usize] == 0 {
                            live[cc.0 as usize] = false;
                            cur -= 1;
                        }
                    }
                }
            }
        }
        if rem_uses[rc.0 as usize] > 0 && !live[rc.0 as usize] {
            live[rc.0 as usize] = true;
            cur += 1;
            peak = peak.max(cur);
        }
    }
    peak
}

type KeyRow<'env> = (RegisterConstraintKey, &'env RegisterInstructionConstraint);

/// Resolved 128-bit vector constraint rows for pure SIMD e-node emission.
struct VecEmitRows<'env> {
    zero: Option<KeyRow<'env>>,
    copy_128: Option<KeyRow<'env>>,
    add_i16x8: Option<KeyRow<'env>>,
    sub_i16x8: Option<KeyRow<'env>>,
    mul_i16x8: Option<KeyRow<'env>>,
    mul_add_i16x8: Option<KeyRow<'env>>,
    sra_i16x8: Option<KeyRow<'env>>,
    narrow_i16x8_u8x8: Option<KeyRow<'env>>,
    add_u32x4: Option<KeyRow<'env>>,
    sub_i32x4: Option<KeyRow<'env>>,
    mul_i32x4: Option<KeyRow<'env>>,
    add_f32x4: Option<KeyRow<'env>>,
    sub_f32x4: Option<KeyRow<'env>>,
    mul_f32x4: Option<KeyRow<'env>>,
    fma_f32x4: Option<KeyRow<'env>>,
    add_f64x2: Option<KeyRow<'env>>,
    sub_f64x2: Option<KeyRow<'env>>,
    mul_f64x2: Option<KeyRow<'env>>,
    fma_f64x2: Option<KeyRow<'env>>,
    xor_u64x2: Option<KeyRow<'env>>,
    xor_u32x4: Option<KeyRow<'env>>,
    and_u32x4: Option<KeyRow<'env>>,
    or_u32x4: Option<KeyRow<'env>>,
    and_i16x8: Option<KeyRow<'env>>,
    widen_u8x8_i16x8: Option<KeyRow<'env>>,
    widen_low_i16x8_i32x4: Option<KeyRow<'env>>,
    widen_high_i16x8_i32x4: Option<KeyRow<'env>>,
    pack_i32x4_pair_i16x8_sat: Option<KeyRow<'env>>,
    sra_i32x4: Option<KeyRow<'env>>,
    sat_add_i16x8: Option<KeyRow<'env>>,
    sat_sub_i16x8: Option<KeyRow<'env>>,
}

/// Resolved target constraint rows used when emitting extracted `ENode`s.
struct EmitRows<'env> {
    arch: Architecture,
    vec128_class: Option<RegisterClassId>,
    mat_key: RegisterConstraintKey,
    mat_row: &'env RegisterInstructionConstraint,
    copy_key: RegisterConstraintKey,
    copy_row: &'env RegisterInstructionConstraint,
    add_key: RegisterConstraintKey,
    add_row: &'env RegisterInstructionConstraint,
    sub_key: RegisterConstraintKey,
    sub_row: &'env RegisterInstructionConstraint,
    mul_key: RegisterConstraintKey,
    mul_row: &'env RegisterInstructionConstraint,
    ext_key: RegisterConstraintKey,
    ext_row: &'env RegisterInstructionConstraint,
    mul_imm_key: Option<KeyRow<'env>>,
    add_imm_key: Option<KeyRow<'env>>,
    sub_imm_key: Option<KeyRow<'env>>,
    madd_key: Option<KeyRow<'env>>,
    select_key: Option<KeyRow<'env>>,
    vec: VecEmitRows<'env>,
}

impl<'env> EmitRows<'env> {
    fn resolve(
        env: &'env ValidatedTargetRegisterEnvironment,
        keys: &SelectedConstraintKeys,
        arch: Architecture,
    ) -> Option<Self> {
        let resolve_opt =
            |key: Option<RegisterConstraintKey>, arity: usize| -> Option<KeyRow<'env>> {
                key.and_then(|k| {
                    env.constraint(k)
                        .filter(|r| is_untied(r, arity))
                        .map(|r| (k, r))
                })
            };
        let mat_row = env.constraint(keys.materialize_i64)?;
        let copy_row = env.constraint(keys.copy_i64)?;
        let add_row = env.constraint(keys.add_i64)?;
        let sub_row = env.constraint(keys.subtract_i64)?;
        let mul_row = env.constraint(keys.multiply_i64)?;
        let ext_row = env.constraint(keys.extend_integer_word)?;
        if !is_untied(mat_row, 1)
            || !is_untied(copy_row, 2)
            || !is_untied(add_row, 3)
            || !is_untied(sub_row, 3)
            || !is_untied(mul_row, 3)
            || !is_untied(ext_row, 2)
        {
            return None;
        }
        let mul_imm_key = keys.multiply_i64_immediate.and_then(|key| {
            env.constraint(key)
                .filter(|row| is_untied(row, 2))
                .map(|row| (key, row))
        });
        let add_imm_key = env
            .constraint(keys.add_i64_immediate)
            .filter(|r| is_untied(r, 2))
            .map(|r| (keys.add_i64_immediate, r));
        let sub_imm_key = env
            .constraint(keys.subtract_i64_immediate)
            .filter(|r| is_untied(r, 2))
            .map(|r| (keys.subtract_i64_immediate, r));
        let madd_key = (arch == Architecture::Aarch64)
            .then(|| resolve_opt(keys.multiply_add_i64, 4))
            .flatten();
        let select_key = resolve_opt(keys.select_i64, 3);
        let vec = VecEmitRows {
            zero: resolve_opt(keys.packed_materialize_zero, 1),
            copy_128: resolve_opt(keys.packed_copy_128_reg, 2),
            add_i16x8: resolve_opt(keys.packed_add_i16x8_reg, 3),
            sub_i16x8: resolve_opt(keys.packed_sub_i16x8_reg, 3),
            mul_i16x8: resolve_opt(keys.packed_mul_i16x8_reg, 3),
            mul_add_i16x8: resolve_opt(keys.packed_mul_add_i16x8_reg, 4),
            sra_i16x8: resolve_opt(keys.packed_shift_right_i16x8_reg, 2),
            narrow_i16x8_u8x8: resolve_opt(keys.packed_narrow_i16x8_to_u8x8_saturating_reg, 2),
            add_u32x4: resolve_opt(keys.packed_add_u32x4_reg, 3),
            sub_i32x4: resolve_opt(keys.packed_sub_i32x4_reg, 3),
            mul_i32x4: resolve_opt(keys.packed_mul_i32x4_reg, 3),
            add_f32x4: resolve_opt(keys.packed_add_f32x4_reg, 3),
            sub_f32x4: resolve_opt(keys.packed_sub_f32x4_reg, 3),
            mul_f32x4: resolve_opt(keys.packed_mul_f32x4_reg, 3),
            fma_f32x4: resolve_opt(keys.packed_fma_f32x4_reg, 4),
            add_f64x2: resolve_opt(keys.packed_add_f64x2_reg, 3),
            sub_f64x2: resolve_opt(keys.packed_sub_f64x2_reg, 3),
            mul_f64x2: resolve_opt(keys.packed_mul_f64x2_reg, 3),
            fma_f64x2: resolve_opt(keys.packed_fma_f64x2_reg, 4),
            xor_u64x2: resolve_opt(keys.packed_bit_xor_u64x2_reg, 3),
            xor_u32x4: resolve_opt(keys.packed_bit_xor_u32x4_reg, 3),
            and_u32x4: resolve_opt(keys.packed_bit_and_u32x4_reg, 3),
            or_u32x4: resolve_opt(keys.packed_bit_or_u32x4_reg, 3),
            and_i16x8: resolve_opt(keys.packed_bit_and_i16x8_reg, 3),
            widen_u8x8_i16x8: resolve_opt(keys.packed_widen_u8x8_to_i16x8_reg, 2),
            widen_low_i16x8_i32x4: resolve_opt(keys.packed_widen_low_i16x8_to_i32x4_reg, 2),
            widen_high_i16x8_i32x4: resolve_opt(keys.packed_widen_high_i16x8_to_i32x4_reg, 2),
            pack_i32x4_pair_i16x8_sat: resolve_opt(
                keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg,
                3,
            ),
            sra_i32x4: resolve_opt(keys.packed_shift_right_i32x4_reg, 2),
            sat_add_i16x8: resolve_opt(keys.packed_saturating_add_i16x8_reg, 3),
            sat_sub_i16x8: resolve_opt(keys.packed_saturating_sub_i16x8_reg, 3),
        };
        let vec128_class = vec
            .copy_128
            .map(|(_, r)| r.operands[0].class)
            .or_else(|| vec.zero.map(|(_, r)| r.operands[0].class));
        Some(Self {
            arch,
            vec128_class,
            mat_key: keys.materialize_i64,
            mat_row,
            copy_key: keys.copy_i64,
            copy_row,
            add_key: keys.add_i64,
            add_row,
            sub_key: keys.subtract_i64,
            sub_row,
            mul_key: keys.multiply_i64,
            mul_row,
            ext_key: keys.extend_integer_word,
            ext_row,
            mul_imm_key,
            add_imm_key,
            sub_imm_key,
            madd_key,
            select_key,
            vec,
        })
    }

    fn rewrite_caps(
        &self,
        live_units: &[RegisterUnitId],
        known_flags: Option<KnownFlagOutcome>,
    ) -> TargetRewriteCaps {
        let add_safe = row_safe_for_live_units(self.add_row, live_units);
        let ext_safe = row_safe_for_live_units(self.ext_row, live_units);
        let max_add_shifted_left = if !add_safe {
            0
        } else {
            match self.arch {
                Architecture::Aarch64 => 63,
                Architecture::X86_64 => 3,
                Architecture::Alpha | Architecture::Wasm32 | Architecture::Wasm64 => 0,
            }
        };
        TargetRewriteCaps {
            max_add_shifted_left,
            has_madd: self
                .madd_key
                .is_some_and(|(_, r)| row_safe_for_live_units(r, live_units)),
            has_select_transform: self.arch == Architecture::Aarch64 && self.select_key.is_some(),
            has_shifted_alu: self.arch == Architecture::Aarch64 && add_safe,
            has_mul_imm: self
                .mul_imm_key
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_add_imm: self
                .add_imm_key
                .is_some_and(|(_, r)| row_safe_for_live_units(r, live_units)),
            architecture: self.arch,
            has_sub_imm: self
                .sub_imm_key
                .is_some_and(|(_, r)| row_safe_for_live_units(r, live_units)),
            can_introduce_shift_or_mask: ext_safe,
            has_vec_mul_add_i16x8: self.arch == Architecture::Aarch64
                && self
                    .vec
                    .mul_add_i16x8
                    .is_some_and(|(_, r)| row_safe_for_live_units(r, live_units)),
            has_vec_mul_add_i32x4: self.arch == Architecture::Aarch64
                && self
                    .vec
                    .fma_f32x4
                    .is_some_and(|(_, r)| row_safe_for_live_units(r, live_units)),
            has_vec_sra_narrow_u8x8: self.arch == Architecture::Aarch64
                && self
                    .vec
                    .narrow_i16x8_u8x8
                    .is_some_and(|(_, r)| row_safe_for_live_units(r, live_units)),
            has_vec_zero: self
                .vec
                .zero
                .is_some_and(|(_, r)| row_safe_for_live_units(r, live_units)),
            has_vec_add_i16x8: self
                .vec
                .add_i16x8
                .is_some_and(|(_, r)| row_safe_for_live_units(r, live_units)),
            has_vec_sub_i16x8: self
                .vec
                .sub_i16x8
                .is_some_and(|(_, r)| row_safe_for_live_units(r, live_units)),
            has_vec_mul_i16x8: self
                .vec
                .mul_i16x8
                .is_some_and(|(_, r)| row_safe_for_live_units(r, live_units)),
            has_vec_sra_i16x8: self
                .vec
                .sra_i16x8
                .is_some_and(|(_, r)| row_safe_for_live_units(r, live_units)),
            has_vec_pack_i32x4_to_i16x8: self
                .vec
                .pack_i32x4_pair_i16x8_sat
                .is_some_and(|(_, r)| row_safe_for_live_units(r, live_units)),
            known_flags,
        }
    }

    fn supports_unsigned_field(&self, shift: u8, width: u8) -> bool {
        self.arch == Architecture::Aarch64 && egraph::valid_extract(shift, width)
    }

    fn can_emit_node(&self, node: ENode, live_units: &[RegisterUnitId]) -> bool {
        let row = match node {
            ENode::External(_) | ENode::ExternalVec(_) => return true,
            ENode::Const(_) => self.mat_row,
            ENode::Add(_, _) => self.add_row,
            ENode::Sub(_, _) | ENode::And(_, _) | ENode::Or(_, _) | ENode::Xor(_, _) => {
                self.sub_row
            }
            ENode::Mul(_, _) => self.mul_row,
            ENode::MulImm(..) => match self.mul_imm_key {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::AddImm(_, offset) => match self.add_imm_key {
                Some((_, row))
                    if register_environment::admits_scalar_add_offset(self.arch, offset) =>
                {
                    row
                }
                _ => return false,
            },
            ENode::SubImm(_, value) => match self.sub_imm_key {
                Some((_, row))
                    if register_environment::admits_scalar_unsigned_immediate(
                        self.arch,
                        u64::from(value),
                    ) =>
                {
                    row
                }
                _ => return false,
            },
            ENode::AddShiftedLeft { shift, .. } => {
                let max_s = match self.arch {
                    Architecture::Aarch64 => 63,
                    Architecture::X86_64 => 3,
                    Architecture::Alpha | Architecture::Wasm32 | Architecture::Wasm64 => 0,
                };
                if shift == 0 || shift > max_s {
                    return false;
                }
                self.add_row
            }
            ENode::ShiftedAlu { shift, .. } => {
                if self.arch != Architecture::Aarch64 || !(1..=63).contains(&shift) {
                    return false;
                }
                self.add_row
            }
            ENode::Madd { .. } => match self.madd_key {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::ShlImm(_, s) | ENode::ShrUImm(_, s) | ENode::ShrSImm(_, s) => {
                if !(1..=63).contains(&s) {
                    return false;
                }
                self.ext_row
            }
            ENode::ExtractBits(_, shift, width) => {
                if !self.supports_unsigned_field(shift, width) {
                    return false;
                }
                self.ext_row
            }
            ENode::AndMask(_, w) => {
                let max_width = match self.arch {
                    Architecture::Aarch64 => 63,
                    Architecture::X86_64 => 31,
                    Architecture::Alpha | Architecture::Wasm32 | Architecture::Wasm64 => {
                        return false;
                    }
                };
                if !(1..=max_width).contains(&w) {
                    return false;
                }
                self.ext_row
            }
            ENode::Zext(_, width) | ENode::Sext(_, width)
                if !egraph::valid_extension_width(width) =>
            {
                return false;
            }
            ENode::Not(_) | ENode::Zext(_, _) | ENode::Sext(_, _) => self.copy_row,
            ENode::Select { .. } => match self.select_key {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecZero => match self.vec.zero {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecAddI16x8(..) => match self.vec.add_i16x8 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecSubI16x8(..) => match self.vec.sub_i16x8 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecMulI16x8(..) => match self.vec.mul_i16x8 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecMulAddI16x8 { .. } | ENode::VecMulSubI16x8 { .. } => {
                match self.vec.mul_add_i16x8 {
                    Some((_, r)) => r,
                    None => return false,
                }
            }
            ENode::VecSraI16x8(_, count) => {
                if !(1..=16).contains(&count) {
                    return false;
                }
                match self.vec.sra_i16x8 {
                    Some((_, r)) => r,
                    None => return false,
                }
            }
            ENode::VecNarrowI16x8ToU8x8Sat(_) => match self.vec.narrow_i16x8_u8x8 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecSraNarrowI16x8ToU8x8Sat(_, count) => {
                if self.arch != Architecture::Aarch64 || !(1..=8).contains(&count) {
                    return false;
                }
                match self.vec.narrow_i16x8_u8x8 {
                    Some((_, r)) => r,
                    None => return false,
                }
            }
            ENode::VecAddU32x4(..) => match self.vec.add_u32x4 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecSubI32x4(..) => match self.vec.sub_i32x4 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecMulI32x4(..) => match self.vec.mul_i32x4 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecMulAddI32x4 { .. } => {
                if self.arch != Architecture::Aarch64 {
                    return false;
                }
                match self.vec.fma_f32x4 {
                    Some((_, r)) => r,
                    None => return false,
                }
            }
            ENode::VecAddF32x4(..) => match self.vec.add_f32x4 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecSubF32x4(..) => match self.vec.sub_f32x4 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecMulF32x4(..) => match self.vec.mul_f32x4 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecFmaF32x4 { .. } => match self.vec.fma_f32x4 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecAddF64x2(..) => match self.vec.add_f64x2 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecSubF64x2(..) => match self.vec.sub_f64x2 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecMulF64x2(..) => match self.vec.mul_f64x2 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecFmaF64x2 { .. } => match self.vec.fma_f64x2 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecXorU64x2(..) => match self.vec.xor_u64x2 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecXorU32x4(..) => match self.vec.xor_u32x4 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecAndU32x4(..) => match self.vec.and_u32x4 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecOrU32x4(..) => match self.vec.or_u32x4 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecAndI16x8(..) => match self.vec.and_i16x8 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecWidenU8x8ToI16x8(_) => match self.vec.widen_u8x8_i16x8 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecWidenLowI16x8ToI32x4(_) => match self.vec.widen_low_i16x8_i32x4 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecWidenHighI16x8ToI32x4(_) => match self.vec.widen_high_i16x8_i32x4 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecPackI32x4PairToI16x8Sat(..) => match self.vec.pack_i32x4_pair_i16x8_sat {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecSraI32x4(_, count) => {
                if !(1..=31).contains(&count) {
                    return false;
                }
                match self.vec.sra_i32x4 {
                    Some((_, r)) => r,
                    None => return false,
                }
            }
            ENode::VecSatAddI16x8(..) => match self.vec.sat_add_i16x8 {
                Some((_, r)) => r,
                None => return false,
            },
            ENode::VecSatSubI16x8(..) => match self.vec.sat_sub_i16x8 {
                Some((_, r)) => r,
                None => return false,
            },
        };
        row_safe_for_live_units(row, live_units)
    }

    fn build_copy(
        &self,
        src: VirtualRegisterId,
        dst: VirtualRegisterId,
        id: SelectedInstructionId,
        provenance: SelectedInstructionProvenance,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id,
            kind: SelectedInstructionKind::CopyI64,
            constraint: self.copy_key,
            operands: make_operands(self.copy_row, &[src, dst]),
            implicit_uses: self.copy_row.implicit_uses.clone(),
            implicit_defs: self.copy_row.implicit_defs.clone(),
            clobbers: self.copy_row.clobbers.clone(),
            provenance,
        }
    }

    fn build_vec_copy(
        &self,
        src: VirtualRegisterId,
        dst: VirtualRegisterId,
        id: SelectedInstructionId,
        provenance: SelectedInstructionProvenance,
    ) -> Option<SelectedInstruction> {
        let (key, row) = self.vec.copy_128?;
        Some(SelectedInstruction {
            id,
            kind: SelectedInstructionKind::PackedCopy128Reg,
            constraint: key,
            operands: make_operands(row, &[src, dst]),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance,
        })
    }

    fn build_instruction(
        &self,
        node: ENode,
        dst: VirtualRegisterId,
        id: SelectedInstructionId,
        provenance: SelectedInstructionProvenance,
        resolve: impl Fn(EClassId) -> Option<VirtualRegisterId>,
    ) -> Option<SelectedInstruction> {
        let make = |kind: SelectedInstructionKind,
                    key: RegisterConstraintKey,
                    row: &RegisterInstructionConstraint,
                    regs: &[VirtualRegisterId]| {
            SelectedInstruction {
                id,
                kind,
                constraint: key,
                operands: make_operands(row, regs),
                implicit_uses: row.implicit_uses.clone(),
                implicit_defs: row.implicit_defs.clone(),
                clobbers: row.clobbers.clone(),
                provenance,
            }
        };

        Some(match node {
            ENode::External(_) | ENode::ExternalVec(_) => return None,
            ENode::Const(c) => make(
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(u128::from(c)),
                },
                self.mat_key,
                self.mat_row,
                &[dst],
            ),
            ENode::Add(a, b) => make(
                SelectedInstructionKind::WrappingAddI64,
                self.add_key,
                self.add_row,
                &[resolve(a)?, resolve(b)?, dst],
            ),
            ENode::Sub(a, b) => make(
                SelectedInstructionKind::WrappingSubtractI64,
                self.sub_key,
                self.sub_row,
                &[resolve(a)?, resolve(b)?, dst],
            ),
            ENode::Mul(a, b) => make(
                SelectedInstructionKind::WrappingMultiplyI64,
                self.mul_key,
                self.mul_row,
                &[resolve(a)?, resolve(b)?, dst],
            ),
            ENode::MulImm(source, immediate) => {
                let (key, row) = self.mul_imm_key?;
                make(
                    SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate },
                    key,
                    row,
                    &[resolve(source)?, dst],
                )
            }
            ENode::AddImm(a, offset) => {
                let (key, row) = self.add_imm_key?;
                make(
                    SelectedInstructionKind::WrappingAddI64Immediate { offset },
                    key,
                    row,
                    &[resolve(a)?, dst],
                )
            }
            ENode::SubImm(a, imm) => {
                let (key, row) = self.sub_imm_key?;
                make(
                    SelectedInstructionKind::WrappingSubtractI64Immediate {
                        immediate: IntegerValue::Unsigned(u128::from(imm)),
                    },
                    key,
                    row,
                    &[resolve(a)?, dst],
                )
            }
            ENode::AddShiftedLeft { base, index, shift } => make(
                SelectedInstructionKind::AddShiftedLeftI64 { shift },
                self.add_key,
                self.add_row,
                &[resolve(base)?, resolve(index)?, dst],
            ),
            ENode::ShiftedAlu {
                op,
                dir,
                lhs,
                rhs,
                shift,
            } => make(
                SelectedInstructionKind::ShiftedAluI64 {
                    op,
                    shift_kind: dir,
                    shift,
                },
                self.add_key,
                self.add_row,
                &[resolve(lhs)?, resolve(rhs)?, dst],
            ),
            ENode::Madd { lhs, rhs, addend } => {
                let (key, row) = self.madd_key?;
                make(
                    SelectedInstructionKind::MultiplyAddI64,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(addend)?, dst],
                )
            }
            ENode::ShlImm(a, shift) => make(
                SelectedInstructionKind::ShiftLeftI64Immediate { shift },
                self.ext_key,
                self.ext_row,
                &[resolve(a)?, dst],
            ),
            ENode::ShrUImm(a, shift) => make(
                SelectedInstructionKind::ShiftRightU64Immediate { shift },
                self.ext_key,
                self.ext_row,
                &[resolve(a)?, dst],
            ),
            ENode::ShrSImm(a, shift) => make(
                SelectedInstructionKind::ShiftRightI64Immediate { shift },
                self.ext_key,
                self.ext_row,
                &[resolve(a)?, dst],
            ),
            ENode::And(a, b) => make(
                SelectedInstructionKind::BitwiseAndI64,
                self.sub_key,
                self.sub_row,
                &[resolve(a)?, resolve(b)?, dst],
            ),
            ENode::Or(a, b) => make(
                SelectedInstructionKind::BitwiseOrI64,
                self.sub_key,
                self.sub_row,
                &[resolve(a)?, resolve(b)?, dst],
            ),
            ENode::Xor(a, b) => make(
                SelectedInstructionKind::BitwiseXorI64,
                self.sub_key,
                self.sub_row,
                &[resolve(a)?, resolve(b)?, dst],
            ),
            ENode::Not(a) => make(
                SelectedInstructionKind::BitwiseNotI64,
                self.copy_key,
                self.copy_row,
                &[resolve(a)?, dst],
            ),
            ENode::ExtractBits(input, shift, width) => {
                if !self.supports_unsigned_field(shift, width) {
                    return None;
                }
                make(
                    SelectedInstructionKind::ExtractBitsU64 { shift, width },
                    self.ext_key,
                    self.ext_row,
                    &[resolve(input)?, dst],
                )
            }
            ENode::AndMask(a, width) => make(
                SelectedInstructionKind::BitwiseAndI64Mask { width },
                self.ext_key,
                self.ext_row,
                &[resolve(a)?, dst],
            ),
            ENode::Zext(a, bits) => {
                let kind = match bits {
                    8 => SelectedInstructionKind::ZeroExtendU8,
                    16 => SelectedInstructionKind::ZeroExtendU16,
                    32 => SelectedInstructionKind::ZeroExtendU32,
                    _ => return None,
                };
                make(kind, self.copy_key, self.copy_row, &[resolve(a)?, dst])
            }
            ENode::Sext(a, bits) => {
                let kind = match bits {
                    8 => SelectedInstructionKind::SignExtendI8,
                    16 => SelectedInstructionKind::SignExtendI16,
                    32 => SelectedInstructionKind::SignExtendI32,
                    _ => return None,
                };
                make(kind, self.copy_key, self.copy_row, &[resolve(a)?, dst])
            }
            ENode::Select {
                transform,
                cond,
                true_val,
                false_val,
            } => {
                let (key, row) = self.select_key?;
                let kind = match transform {
                    Some(transform) => SelectedInstructionKind::SelectTransformedI64 {
                        condition: cond,
                        transform,
                    },
                    None => SelectedInstructionKind::SelectI64 { condition: cond },
                };
                make(
                    kind,
                    key,
                    row,
                    &[resolve(true_val)?, resolve(false_val)?, dst],
                )
            }
            ENode::VecZero => {
                let (key, row) = self.vec.zero?;
                make(
                    SelectedInstructionKind::PackedMaterializeZero,
                    key,
                    row,
                    &[dst],
                )
            }
            ENode::VecAddI16x8(a, b) => {
                let (key, row) = self.vec.add_i16x8?;
                make(
                    SelectedInstructionKind::PackedAddI16x8Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecSubI16x8(a, b) => {
                let (key, row) = self.vec.sub_i16x8?;
                make(
                    SelectedInstructionKind::PackedSubI16x8Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecMulI16x8(a, b) => {
                let (key, row) = self.vec.mul_i16x8?;
                make(
                    SelectedInstructionKind::PackedMulI16x8Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecMulAddI16x8 { lhs, rhs, addend } => {
                let (key, row) = self.vec.mul_add_i16x8?;
                make(
                    SelectedInstructionKind::PackedMulAddI16x8Reg,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(addend)?, dst],
                )
            }
            ENode::VecMulSubI16x8 { lhs, rhs, minuend } => {
                let (key, row) = self.vec.mul_add_i16x8?;
                make(
                    SelectedInstructionKind::PackedMulSubI16x8Reg,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(minuend)?, dst],
                )
            }
            ENode::VecSraI16x8(a, count) => {
                let (key, row) = self.vec.sra_i16x8?;
                make(
                    SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count },
                    key,
                    row,
                    &[resolve(a)?, dst],
                )
            }
            ENode::VecNarrowI16x8ToU8x8Sat(a) => {
                let (key, row) = self.vec.narrow_i16x8_u8x8?;
                make(
                    SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg,
                    key,
                    row,
                    &[resolve(a)?, dst],
                )
            }
            ENode::VecSraNarrowI16x8ToU8x8Sat(a, count) => {
                let (key, row) = self.vec.narrow_i16x8_u8x8?;
                make(
                    SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                        count,
                    },
                    key,
                    row,
                    &[resolve(a)?, dst],
                )
            }
            ENode::VecAddU32x4(a, b) => {
                let (key, row) = self.vec.add_u32x4?;
                make(
                    SelectedInstructionKind::PackedAddU32x4Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecSubI32x4(a, b) => {
                let (key, row) = self.vec.sub_i32x4?;
                make(
                    SelectedInstructionKind::PackedSubI32x4Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecMulI32x4(a, b) => {
                let (key, row) = self.vec.mul_i32x4?;
                make(
                    SelectedInstructionKind::PackedMulI32x4Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecMulAddI32x4 { lhs, rhs, addend } => {
                let (key, row) = self.vec.fma_f32x4?;
                make(
                    SelectedInstructionKind::PackedMulAddI32x4Reg,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(addend)?, dst],
                )
            }
            ENode::VecAddF32x4(a, b) => {
                let (key, row) = self.vec.add_f32x4?;
                make(
                    SelectedInstructionKind::PackedAddF32x4Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecSubF32x4(a, b) => {
                let (key, row) = self.vec.sub_f32x4?;
                make(
                    SelectedInstructionKind::PackedSubF32x4Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecMulF32x4(a, b) => {
                let (key, row) = self.vec.mul_f32x4?;
                make(
                    SelectedInstructionKind::PackedMulF32x4Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecFmaF32x4 { lhs, rhs, acc } => {
                let (key, row) = self.vec.fma_f32x4?;
                make(
                    SelectedInstructionKind::PackedFmaF32x4Reg,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(acc)?, dst],
                )
            }
            ENode::VecAddF64x2(a, b) => {
                let (key, row) = self.vec.add_f64x2?;
                make(
                    SelectedInstructionKind::PackedAddF64x2Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecSubF64x2(a, b) => {
                let (key, row) = self.vec.sub_f64x2?;
                make(
                    SelectedInstructionKind::PackedSubF64x2Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecMulF64x2(a, b) => {
                let (key, row) = self.vec.mul_f64x2?;
                make(
                    SelectedInstructionKind::PackedMulF64x2Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecFmaF64x2 { lhs, rhs, acc } => {
                let (key, row) = self.vec.fma_f64x2?;
                make(
                    SelectedInstructionKind::PackedFmaF64x2Reg,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(acc)?, dst],
                )
            }
            ENode::VecXorU64x2(a, b) => {
                let (key, row) = self.vec.xor_u64x2?;
                make(
                    SelectedInstructionKind::PackedBitXorU64x2Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecXorU32x4(a, b) => {
                let (key, row) = self.vec.xor_u32x4?;
                make(
                    SelectedInstructionKind::PackedBitXorU32x4Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecAndU32x4(a, b) => {
                let (key, row) = self.vec.and_u32x4?;
                make(
                    SelectedInstructionKind::PackedBitAndU32x4Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecOrU32x4(a, b) => {
                let (key, row) = self.vec.or_u32x4?;
                make(
                    SelectedInstructionKind::PackedBitOrU32x4Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecAndI16x8(a, b) => {
                let (key, row) = self.vec.and_i16x8?;
                make(
                    SelectedInstructionKind::PackedBitAndI16x8Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecWidenU8x8ToI16x8(a) => {
                let (key, row) = self.vec.widen_u8x8_i16x8?;
                make(
                    SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                    key,
                    row,
                    &[resolve(a)?, dst],
                )
            }
            ENode::VecWidenLowI16x8ToI32x4(a) => {
                let (key, row) = self.vec.widen_low_i16x8_i32x4?;
                make(
                    SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                    key,
                    row,
                    &[resolve(a)?, dst],
                )
            }
            ENode::VecWidenHighI16x8ToI32x4(a) => {
                let (key, row) = self.vec.widen_high_i16x8_i32x4?;
                make(
                    SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                    key,
                    row,
                    &[resolve(a)?, dst],
                )
            }
            ENode::VecPackI32x4PairToI16x8Sat(lo, hi) => {
                let (key, row) = self.vec.pack_i32x4_pair_i16x8_sat?;
                make(
                    SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
                    key,
                    row,
                    &[resolve(lo)?, resolve(hi)?, dst],
                )
            }
            ENode::VecSraI32x4(a, count) => {
                let (key, row) = self.vec.sra_i32x4?;
                make(
                    SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count },
                    key,
                    row,
                    &[resolve(a)?, dst],
                )
            }
            ENode::VecSatAddI16x8(a, b) => {
                let (key, row) = self.vec.sat_add_i16x8?;
                make(
                    SelectedInstructionKind::PackedSaturatingAddI16x8Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
            ENode::VecSatSubI16x8(a, b) => {
                let (key, row) = self.vec.sat_sub_i16x8?;
                make(
                    SelectedInstructionKind::PackedSaturatingSubI16x8Reg,
                    key,
                    row,
                    &[resolve(a)?, resolve(b)?, dst],
                )
            }
        })
    }
}

fn is_untied(row: &RegisterInstructionConstraint, arity: usize) -> bool {
    row.operands.len() == arity
        && row
            .operands
            .iter()
            .all(|op| op.tied_to.is_none() && op.fixed_view.is_none())
}

fn make_operands(
    row: &RegisterInstructionConstraint,
    regs: &[VirtualRegisterId],
) -> Vec<SelectedOperand> {
    row.operands
        .iter()
        .zip(regs.iter().copied())
        .map(|(spec, vr)| SelectedOperand {
            operand: spec.operand,
            virtual_register: vr,
            access: spec.access,
            class: spec.class,
            fixed_view: spec.fixed_view,
            tied_to: spec.tied_to,
            early_clobber: spec.early_clobber,
        })
        .collect()
}

/// A proof belongs to a particular operation and operands. Equality of the
/// result class alone cannot authorize a reassociated expression.
fn checked_arithmetic_kind(
    graph: &AeGraph,
    checked: ENode,
    emitted: ENode,
    obligation: semantic_vocabulary::ObligationId,
    accepted_fact: optimization_core::AcceptedObligationFactIdentity,
) -> Option<SelectedInstructionKind> {
    use SelectedInstructionKind as Kind;
    let checked = checked.canonicalize(|class| graph.find_const(class));
    let emitted = emitted.canonicalize(|class| graph.find_const(class));
    let matches =
        |left, right, source, literal| left == source && graph.const_val(right) == Some(literal);
    let commuted = |left, right, source, literal| {
        matches(left, right, source, literal) || matches(right, left, source, literal)
    };
    Some(match (checked, emitted) {
        (ENode::Add(..), _) if checked == emitted => Kind::ExactAddI64 {
            obligation,
            accepted_fact,
        },
        (ENode::Sub(..), _) if checked == emitted => Kind::ExactSubtractI64 {
            obligation,
            accepted_fact,
        },
        (ENode::Mul(..), _) if checked == emitted => Kind::ExactMultiplyI64 {
            obligation,
            accepted_fact,
        },
        (ENode::Add(left, right), ENode::AddImm(source, offset))
            if offset >= 0 && commuted(left, right, source, offset as u64) =>
        {
            Kind::ExactAddI64Immediate {
                immediate: IntegerValue::Unsigned(offset as u128),
                obligation,
                accepted_fact,
            }
        }
        (ENode::Sub(left, right), ENode::SubImm(source, immediate))
            if matches(left, right, source, u64::from(immediate)) =>
        {
            Kind::ExactSubtractI64Immediate {
                immediate: IntegerValue::Unsigned(u128::from(immediate)),
                obligation,
                accepted_fact,
            }
        }
        (ENode::Mul(left, right), ENode::MulImm(source, immediate))
            if commuted(left, right, source, i64::from(immediate) as u64) =>
        {
            Kind::ExactMultiplyI64Immediate {
                immediate,
                obligation,
                accepted_fact,
            }
        }
        _ => return None,
    })
}

const fn integer_value_to_u64(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(v) => {
            if v <= u64::MAX as u128 {
                Some(v as u64)
            } else {
                None
            }
        }
        IntegerValue::Signed(v) => {
            if v >= i64::MIN as i128 && v <= i64::MAX as i128 {
                Some((v as i64) as u64)
            } else {
                None
            }
        }
    }
}

fn alloc_inst_id(next_inst_id: &mut u32) -> SelectedInstructionId {
    let id = SelectedInstructionId(*next_inst_id);
    *next_inst_id = next_inst_id.saturating_add(1);
    id
}

fn alloc_scratch_vreg(
    next_vreg_id: &mut u32,
    class: RegisterClassId,
    is_vec128: bool,
    defining_inst: SelectedInstructionId,
    out: &mut Vec<VirtualRegister>,
) -> VirtualRegisterId {
    let id = VirtualRegisterId(*next_vreg_id);
    *next_vreg_id = next_vreg_id.saturating_add(1);
    let bits = if is_vec128 { 128 } else { 64 };
    let scalar_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
    out.push(VirtualRegister {
        id,
        scalar_type,
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: defining_inst,
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

fn merge_provenance_into(
    target: &mut SelectedInstructionProvenance,
    source: &SelectedInstructionProvenance,
) {
    if source.is_empty() {
        return;
    }
    target.extend_inlined_obligations(source.inlined_obligations().iter().copied());
    let src = source.as_data();
    if src.is_empty() {
        return;
    }
    let dst = &mut **target;
    for &op in &src.operations {
        if !dst.operations.contains(&op) {
            dst.operations.push(op);
        }
    }
    for &val in &src.values {
        if !dst.values.contains(&val) {
            dst.values.push(val);
        }
    }
    for &edge in &src.edges {
        if !dst.edges.contains(&edge) {
            dst.edges.push(edge);
        }
    }
    for &obl in &src.obligations {
        if !dst.obligations.contains(&obl) {
            dst.obligations.push(obl);
        }
    }
    for &work in &src.work {
        if let Some(existing) = dst
            .work
            .iter_mut()
            .find(|existing| existing.site == work.site)
        {
            existing.units = existing.units.saturating_add(work.units);
        } else {
            dst.work.push(work);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
        SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::TerminalPsiProvenance;

    fn u64_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn i64_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap())
    }

    /// Helper: build a single-block leaf function with `n_params` 64-bit entry
    /// parameters (`v0..v{n-1}`), a body of instructions, and `ReturnScalar(ret_vreg)`.
    pub(super) fn build_single_block_fn(
        target: NativeTarget,
        n_params: u32,
        extra_vregs: u32,
        insts: Vec<SelectedInstruction>,
        ret_vreg: VirtualRegisterId,
    ) -> (
        SelectedFunction,
        ValidatedTargetRegisterEnvironment,
        SelectedConstraintKeys,
        RegisterClassId,
    ) {
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr64_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let ret_id = SelectedInstructionId(insts.len() as u32);

        let mut vregs = Vec::new();
        for i in 0..n_params {
            vregs.push(VirtualRegister {
                id: VirtualRegisterId(i),
                scalar_type: i64_type(),
                class: gpr64_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: i as usize,
                    source_value: ValueId::new(u64::from(100 + i)).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }
        for i in 0..extra_vregs {
            let vid = n_params + i;
            vregs.push(VirtualRegister {
                id: VirtualRegisterId(vid),
                scalar_type: u64_type(),
                class: gpr64_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(i),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }

        let ret_inst = SelectedInstruction {
            id: ret_id,
            kind: SelectedInstructionKind::ReturnScalar,
            constraint: keys.return_i64,
            operands: make_operands(ret_row, &[ret_vreg]),
            implicit_uses: ret_row.implicit_uses.clone(),
            implicit_defs: ret_row.implicit_defs.clone(),
            clobbers: ret_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: insts,
            terminator: SelectedTerminator::Return {
                instruction: ret_inst,
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        };

        let contracts = SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: Vec::new(),
                edges: vec![EdgeId::new(1).unwrap()],
            },
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vregs,
        };
        let func = SelectedFunction {
            entry_block: SelectedBlockId(0),
            blocks: vec![block].into(),
            contracts: Arc::new(contracts),
        };
        (func, env, keys, gpr64_class)
    }

    #[test]
    fn immediate_products_preserve_the_original_checked_operands() {
        use SelectedInstructionKind as Kind;
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
        let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([39; 32]);
        for factor in [
            i64::from(i32::MIN) - 1,
            i64::from(i32::MIN),
            -129,
            -128,
            17,
            48,
            127,
            129,
            i64::from(i32::MAX),
            i64::from(i32::MAX) + 2,
            i64::from(u32::MAX),
        ] {
            for (left, right) in [(0, 1), (1, 0)] {
                for checked in [false, true] {
                    let build = |node, destination| {
                        rows.build_instruction(
                            node,
                            VirtualRegisterId(destination),
                            SelectedInstructionId(destination - 1),
                            SelectedInstructionProvenance::default(),
                            |child| Some(VirtualRegisterId(child.0)),
                        )
                        .unwrap()
                    };
                    let literal = build(ENode::Const(factor as u64), 1);
                    let mut product = build(ENode::Mul(EClassId(left), EClassId(right)), 2);
                    if checked {
                        product.kind = Kind::ExactMultiplyI64 {
                            obligation,
                            accepted_fact,
                        };
                    }
                    let (mut function, env, keys, class) = build_single_block_fn(
                        target,
                        1,
                        2,
                        vec![literal, product],
                        VirtualRegisterId(2),
                    );
                    optimize_function_aegraph(&mut function, &env, &keys, class, None);
                    selected_instructions::verify_selected_function_invariants(&function).unwrap();
                    let selected = &function.blocks[0].instructions;
                    let Ok(immediate) = i32::try_from(factor) else {
                        assert!(!selected.iter().any(|row| matches!(
                            row.kind,
                            Kind::ExactMultiplyI64Immediate { .. }
                                | Kind::WrappingMultiplyI64Immediate { .. }
                        )));
                        continue;
                    };
                    let expected = if checked {
                        Kind::ExactMultiplyI64Immediate {
                            immediate,
                            obligation,
                            accepted_fact,
                        }
                    } else {
                        Kind::WrappingMultiplyI64Immediate { immediate }
                    };
                    assert_eq!(selected.len(), 1, "factor {factor} {selected:?}");
                    assert_eq!(selected[0].kind, expected, "factor {factor}");
                    assert_eq!(
                        selected[0].operands[0].virtual_register,
                        VirtualRegisterId(0)
                    );
                    assert_eq!(
                        selected[0].operands[1].virtual_register,
                        VirtualRegisterId(2)
                    );
                }
            }
        }
    }

    #[test]
    fn aegraph_dp_prefers_add_shifted_left_over_mul_by_3_5_9_on_both_isas() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            for (multiplier, expected_shift) in [(3u64, 1u8), (5, 2), (9, 3)] {
                let env = baseline_target_register_environment(target).unwrap();
                let keys = env.selected_keys();
                let mat_row = env.constraint(keys.materialize_i64).unwrap();
                let mul_row = env.constraint(keys.multiply_i64).unwrap();

                let insts = vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(u128::from(multiplier)),
                        },
                        constraint: keys.materialize_i64,
                        operands: make_operands(mat_row, &[VirtualRegisterId(1)]),
                        implicit_uses: mat_row.implicit_uses.clone(),
                        implicit_defs: mat_row.implicit_defs.clone(),
                        clobbers: mat_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::WrappingMultiplyI64,
                        constraint: keys.multiply_i64,
                        operands: make_operands(
                            mul_row,
                            &[
                                VirtualRegisterId(0),
                                VirtualRegisterId(1),
                                VirtualRegisterId(2),
                            ],
                        ),
                        implicit_uses: mul_row.implicit_uses.clone(),
                        implicit_defs: mul_row.implicit_defs.clone(),
                        clobbers: mul_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ];
                let (mut func, env, keys, gpr64) =
                    build_single_block_fn(target, 1, 2, insts, VirtualRegisterId(2));

                let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
                assert!(
                    changed,
                    "expected x * {multiplier} to optimize on {target:?}"
                );
                assert_eq!(func.blocks[0].instructions.len(), 1);
                assert_eq!(
                    func.blocks[0].instructions[0].kind,
                    SelectedInstructionKind::AddShiftedLeftI64 {
                        shift: expected_shift
                    }
                );
                selected_instructions::verify_selected_function_invariants(&func).unwrap();
            }
        }
    }

    #[test]
    fn aegraph_dp_fuses_multiply_add_into_madd_on_aarch64_and_keeps_valid_on_x86_64() {
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let mul_row = env.constraint(keys.multiply_i64).unwrap();
            let add_row = env.constraint(keys.add_i64).unwrap();

            // v3 = v0 * v1; v4 = v2 + v3; return v4
            let insts = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::WrappingMultiplyI64,
                    constraint: keys.multiply_i64,
                    operands: make_operands(
                        mul_row,
                        &[
                            VirtualRegisterId(0),
                            VirtualRegisterId(1),
                            VirtualRegisterId(3),
                        ],
                    ),
                    implicit_uses: mul_row.implicit_uses.clone(),
                    implicit_defs: mul_row.implicit_defs.clone(),
                    clobbers: mul_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::WrappingAddI64,
                    constraint: keys.add_i64,
                    operands: make_operands(
                        add_row,
                        &[
                            VirtualRegisterId(2),
                            VirtualRegisterId(3),
                            VirtualRegisterId(4),
                        ],
                    ),
                    implicit_uses: add_row.implicit_uses.clone(),
                    implicit_defs: add_row.implicit_defs.clone(),
                    clobbers: add_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            let (mut func, env, keys, gpr64) =
                build_single_block_fn(target, 3, 2, insts, VirtualRegisterId(4));

            let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
            if target.architecture == Architecture::Aarch64 {
                assert!(
                    changed,
                    "expected a + b * c to fuse into MultiplyAddI64 on AArch64"
                );
                assert_eq!(func.blocks[0].instructions.len(), 1);
                assert_eq!(
                    func.blocks[0].instructions[0].kind,
                    SelectedInstructionKind::MultiplyAddI64
                );
            } else {
                // x86-64 has no MultiplyAddI64 encoding; must NOT emit invalid madd.
                assert!(
                    !func.blocks[0]
                        .instructions
                        .iter()
                        .any(|i| i.kind == SelectedInstructionKind::MultiplyAddI64)
                );
            }
            selected_instructions::verify_selected_function_invariants(&func).unwrap();
        }
    }

    #[test]
    fn aegraph_eliminates_redundant_algebra_and_uses_proved_value_ranges() {
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let sub_row = env.constraint(keys.subtract_i64).unwrap();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();

        // v1 = v0 ^ v0 (= 0)
        // v2 = ZeroExtendU8(v0) (elided via ProvedValueRanges: 0 <= v0 <= 255!)
        // v3 = v2 + v1 (= v0 + 0 = v0!)
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::BitwiseXorI64,
                constraint: keys.subtract_i64,
                operands: make_operands(
                    sub_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(0),
                        VirtualRegisterId(1),
                    ],
                ),
                implicit_uses: sub_row.implicit_uses.clone(),
                implicit_defs: sub_row.implicit_defs.clone(),
                clobbers: sub_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::ZeroExtendU8,
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(0), VirtualRegisterId(2)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::WrappingAddI64,
                constraint: keys.add_i64,
                operands: make_operands(
                    add_row,
                    &[
                        VirtualRegisterId(2),
                        VirtualRegisterId(1),
                        VirtualRegisterId(3),
                    ],
                ),
                implicit_uses: add_row.implicit_uses.clone(),
                implicit_defs: add_row.implicit_defs.clone(),
                clobbers: add_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        let (mut func, env, keys, gpr64) =
            build_single_block_fn(target, 1, 3, insts, VirtualRegisterId(3));

        // Prove `0 <= v0 <= 200` (fits in u8!).
        let ranges = MachineValueRanges {
            parameters: vec![(ValueId::new(100).unwrap(), ValueRange::new(0, 200).unwrap())],
            return_range: None,
        };

        let changed = optimize_function_aegraph(
            &mut func,
            &env,
            &keys,
            gpr64,
            Some(EntryRanges::external(&ranges)),
        );
        assert!(changed);
        // Entire 3-instruction chain collapses to a single CopyI64(v0 -> v3)!
        assert_eq!(func.blocks[0].instructions.len(), 1);
        assert_eq!(
            func.blocks[0].instructions[0].kind,
            SelectedInstructionKind::CopyI64
        );
        assert_eq!(
            func.blocks[0].instructions[0].operands[0].virtual_register,
            VirtualRegisterId(0)
        );
        assert_eq!(
            func.blocks[0].instructions[0].operands[1].virtual_register,
            VirtualRegisterId(3)
        );
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }

    #[test]
    fn sibling_multiply_adds_share_one_product() {
        let mut eg = AeGraph::with_capacity(16);
        let lhs = eg.add(ENode::External(VirtualRegisterId(0)));
        let rhs = eg.add(ENode::External(VirtualRegisterId(1)));
        let product = eg.add(ENode::Mul(lhs, rhs));
        let mut roots = Vec::new();
        for reg in 2..5 {
            let addend = eg.add(ENode::External(VirtualRegisterId(reg)));
            let root = eg.add(ENode::Add(product, addend));
            assert!(eg.add_equivalent(root, ENode::Madd { lhs, rhs, addend }));
            roots.push(root);
        }
        // The product cannot depend on one of its own consumers.
        assert!(!eg.add_equivalent(product, ENode::Add(roots[0], lhs)));
        let model = TargetCostModel::for_architecture(Architecture::Aarch64);
        let tree = DpExtraction::solve(&eg, &model);
        let dag = DpExtraction::solve_roots(&eg, &model, &roots);
        let selected = |plan: &DpExtraction| {
            plan.schedule_roots(&eg, &roots)
                .into_iter()
                .map(|c| eg.node(plan.class_cost(&eg, c).unwrap().best_node))
                .filter(|n| !matches!(n, ENode::External(_)))
                .collect::<Vec<_>>()
        };
        let before = selected(&tree);
        let after = selected(&dag);
        assert_eq!(before.len(), 3);
        assert!(before.iter().all(|n| matches!(n, ENode::Madd { .. })));
        assert_eq!(after.len(), 4);
        assert_eq!(after[0], ENode::Mul(lhs, rhs));
        assert!(
            after[1..]
                .iter()
                .all(|n| matches!(n, ENode::Add(p, _) if *p == product))
        );
        let cycles = |nodes: &[ENode]| nodes.iter().map(|&n| model.node_latency(n)).sum::<u32>();
        assert_eq!((cycles(&before), cycles(&after)), (9, 6));
        assert_eq!(
            after,
            selected(&DpExtraction::solve_roots(&eg, &model, &roots))
        );

        // Speculative reuse must pay for the producer in the final comparison.
        let mut expensive_product = model;
        expensive_product.table.mul.latency = 9;
        let rejected = DpExtraction::solve_roots(&eg, &expensive_product, &roots);
        assert_eq!(before, selected(&rejected));
    }

    #[test]
    fn sethi_ullman_dp_reorders_asymmetric_tree_to_reduce_peak_register_pressure() {
        // Build an asymmetric expression tree:
        //   left  = v0 + v1 (regs_needed = 2)
        //   right = ((v2 + v3) + (v4 + v5)) (regs_needed = 3)
        //   root  = left + right
        // Evaluating `left` first holds `left` live while computing `right` (peak = 4).
        // Sethi-Ullman schedules `right` (regs=3) BEFORE `left` (regs=2) -> peak = 3!
        let mut eg = AeGraph::with_capacity(16);
        let v0 = eg.add(ENode::External(VirtualRegisterId(0)));
        let v1 = eg.add(ENode::External(VirtualRegisterId(1)));
        let v2 = eg.add(ENode::External(VirtualRegisterId(2)));
        let v3 = eg.add(ENode::External(VirtualRegisterId(3)));
        let v4 = eg.add(ENode::External(VirtualRegisterId(4)));
        let v5 = eg.add(ENode::External(VirtualRegisterId(5)));

        let left = eg.add(ENode::Add(v0, v1));
        let r_a = eg.add(ENode::Add(v2, v3));
        let r_b = eg.add(ENode::Add(v4, v5));
        let right = eg.add(ENode::Add(r_a, r_b));
        let root = eg.add(ENode::Add(left, right));

        let model = TargetCostModel::for_architecture(Architecture::Aarch64);
        let dp = DpExtraction::solve(&eg, &model);

        assert_eq!(dp.class_cost(&eg, left).unwrap().regs_needed, 2);
        assert_eq!(dp.class_cost(&eg, right).unwrap().regs_needed, 3);
        assert_eq!(dp.class_cost(&eg, root).unwrap().regs_needed, 3);

        let schedule = dp.schedule_roots(&eg, &[root]);
        let pos_left = schedule.iter().position(|&c| c == left).unwrap();
        let pos_right = schedule.iter().position(|&c| c == right).unwrap();
        assert!(
            pos_right < pos_left,
            "Sethi-Ullman must schedule heavier child `right` (regs=3) before `left` (regs=2)"
        );

        let peak = dp_extract::measure_peak_live_regs(&eg, &dp, &schedule, &[root]);
        assert!(
            peak <= 3,
            "expected Sethi-Ullman schedule peak live regs <= 3, got {peak}"
        );
    }

    #[test]
    fn sethi_ullman_spill_penalty_steers_choice_under_tight_register_budget() {
        // Suppose class C has two equivalent representations:
        //   Form A: Add(v0, v1) where v0, v1 are deep trees (regs_needed = 4, cycles = 4)
        //   Form B: ShlImm(v0, 1) (regs_needed = 3, cycles = 5 via chain of shifts)
        // Under a generous register budget (24), DP picks Form A (4 cycles < 5 cycles).
        // Under a tight register budget (3) with spill_penalty = 5, Form A costs
        // 4 + (4 - 3) * 5 = 9 cycles, so DP picks Form B (5 cycles, 0 spills)!
        let mut eg = AeGraph::with_capacity(16);
        let a = eg.add(ENode::External(VirtualRegisterId(0)));
        let b = eg.add(ENode::External(VirtualRegisterId(1)));
        let c = eg.add(ENode::External(VirtualRegisterId(2)));
        let d = eg.add(ENode::External(VirtualRegisterId(3)));
        // Two 2-reg subtrees -> binary combine needs 3 regs.
        let t1 = eg.add(ENode::Add(a, b));
        let t2 = eg.add(ENode::Add(c, d));
        let high_reg_root = eg.add(ENode::Add(t1, t2)); // cycles = 3, regs = 3

        // Add a slower but lower-register equivalent (regs = 2, cycles = 4):
        let s1 = eg.add(ENode::ShlImm(t1, 1));
        let s2 = eg.add(ENode::ShlImm(s1, 1));
        let s3 = eg.add(ENode::ShlImm(s2, 1)); // cycles = 4, regs = 2
        eg.union_acyclic(high_reg_root, s3);
        eg.rebuild();

        let wide_budget = TargetCostModel {
            target_reg_budget: 24,
            spill_penalty_per_reg: 5,
            ..TargetCostModel::for_architecture(Architecture::Aarch64)
        };
        let dp_wide = DpExtraction::solve(&eg, &wide_budget);
        let chosen_wide = dp_wide.class_cost(&eg, high_reg_root).unwrap();
        assert_eq!(chosen_wide.cycle_cost, 3);
        assert_eq!(chosen_wide.regs_needed, 3);

        let tight_budget = TargetCostModel {
            target_reg_budget: 2,
            spill_penalty_per_reg: 5,
            ..TargetCostModel::for_architecture(Architecture::Aarch64)
        };
        let dp_tight = DpExtraction::solve(&eg, &tight_budget);
        let chosen_tight = dp_tight.class_cost(&eg, high_reg_root).unwrap();
        assert_eq!(chosen_tight.regs_needed, 2);
        assert_eq!(chosen_tight.total_cost, 4);
    }

    #[test]
    fn aegraph_respects_memory_and_flag_barriers_without_reordering() {
        let target = NativeTarget::linux_x64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let mul_row = env.constraint(keys.multiply_i64).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();

        // Compare sets flags -> Mul(v0, 4) runs WHILE FLAGS ARE LIVE -> MaterializeBoolean reads flags.
        // On x86-64, ShiftLeftI64Immediate clobbers RFLAGS, so aegraph MUST NOT
        // introduce ShiftLeftI64Immediate while flags are live!
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::CompareI64,
                constraint: keys.compare_i64,
                operands: make_operands(cmp_row, &[VirtualRegisterId(0), VirtualRegisterId(1)]),
                implicit_uses: cmp_row.implicit_uses.clone(),
                implicit_defs: cmp_row.implicit_defs.clone(),
                clobbers: cmp_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(4),
                },
                constraint: keys.materialize_i64,
                operands: make_operands(mat_row, &[VirtualRegisterId(2)]),
                implicit_uses: mat_row.implicit_uses.clone(),
                implicit_defs: mat_row.implicit_defs.clone(),
                clobbers: mat_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::WrappingMultiplyI64,
                constraint: keys.multiply_i64,
                operands: make_operands(
                    mul_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                    ],
                ),
                implicit_uses: mul_row.implicit_uses.clone(),
                implicit_defs: mul_row.implicit_defs.clone(),
                clobbers: mul_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::MaterializeBooleanEqual,
                constraint: keys.materialize_boolean,
                operands: make_operands(mat_bool_row, &[VirtualRegisterId(4)]),
                implicit_uses: mat_bool_row.implicit_uses.clone(),
                implicit_defs: mat_bool_row.implicit_defs.clone(),
                clobbers: mat_bool_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let (mut func, env, keys, gpr64) =
            build_single_block_fn(target, 2, 3, insts, VirtualRegisterId(4));
        let _ = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);

        // CompareI64 must remain before MaterializeBooleanEqual, and no
        // ShiftLeftI64Immediate may have been introduced across live flags.
        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        let cmp_pos = kinds
            .iter()
            .position(|k| *k == SelectedInstructionKind::CompareI64)
            .unwrap();
        let bool_pos = kinds
            .iter()
            .position(|k| *k == SelectedInstructionKind::MaterializeBooleanEqual)
            .unwrap();
        assert!(cmp_pos < bool_pos);
        assert!(
            !kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::ShiftLeftI64Immediate { .. })),
            "must not emit flag-clobbering ShiftLeftI64Immediate while RFLAGS are live"
        );
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }

    #[test]
    fn aegraph_fuses_chained_shifts_and_eliminates_double_negation() {
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();

        // v1 = ~v0; v2 = ~v1 (= v0); v3 = v2 << 2; v4 = v3 << 3 (= v0 << 5)
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::BitwiseNotI64,
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(0), VirtualRegisterId(1)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::BitwiseNotI64,
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(1), VirtualRegisterId(2)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(2), VirtualRegisterId(3)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(3), VirtualRegisterId(4)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let (mut func, env, keys, gpr64) =
            build_single_block_fn(target, 1, 4, insts, VirtualRegisterId(4));
        let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
        assert!(changed);
        assert_eq!(func.blocks[0].instructions.len(), 1);
        assert_eq!(
            func.blocks[0].instructions[0].kind,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 5 }
        );
        assert_eq!(
            func.blocks[0].instructions[0].operands[0].virtual_register,
            VirtualRegisterId(0)
        );
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }

    #[test]
    fn aegraph_only_folds_a_shift_across_an_independent_load_with_lookback() {
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let load_key = keys.load64.unwrap();
        let load_row = env.constraint(load_key).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();

        // v1 = v0 << 2; v2 = Load64(v0); v3 = v2 + v1
        // Load64 is a memory barrier splitting v1 and v3 into separate regions;
        // Load64 must stay in order and never be moved or fused.
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(0), VirtualRegisterId(1)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load_key,
                operands: make_operands(load_row, &[VirtualRegisterId(0), VirtualRegisterId(2)]),
                implicit_uses: load_row.implicit_uses.clone(),
                implicit_defs: load_row.implicit_defs.clone(),
                clobbers: load_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::WrappingAddI64,
                constraint: keys.add_i64,
                operands: make_operands(
                    add_row,
                    &[
                        VirtualRegisterId(2),
                        VirtualRegisterId(1),
                        VirtualRegisterId(3),
                    ],
                ),
                implicit_uses: add_row.implicit_uses.clone(),
                implicit_defs: add_row.implicit_defs.clone(),
                clobbers: add_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        for (load_base, lookback) in [(0, false), (1, false), (0, true), (1, true)] {
            let mut body = insts.clone();
            body[1].operands[0].virtual_register = VirtualRegisterId(load_base);
            let load = body[1].clone();
            let (mut function, environment, keys, class) =
                build_single_block_fn(target, 1, 3, body, VirtualRegisterId(3));
            let mut model = TargetCostModel::for_architecture(target.architecture);
            model.search.lookback = lookback;
            optimize_function_aegraph_with_model(
                &mut function,
                &environment,
                &keys,
                class,
                None,
                &model,
            );
            let output = &function.blocks[0].instructions;
            if load_base == 0 && lookback {
                assert_eq!(output.len(), 2);
                assert_eq!(output[0], load);
                assert_eq!(
                    output[1].kind,
                    SelectedInstructionKind::AddShiftedLeftI64 { shift: 2 }
                );
                assert_eq!(output[1].operands[0].virtual_register, VirtualRegisterId(2));
                assert_eq!(output[1].operands[1].virtual_register, VirtualRegisterId(0));
            } else {
                assert_eq!(output.len(), 3);
                assert_eq!(output[0], insts[0]);
                assert_eq!(output[1], load);
            }
            selected_instructions::verify_selected_function_invariants(&function).unwrap();
        }
    }

    #[test]
    fn calibrated_cost_tables_match_aarch64_m4_and_x86_64_zen4_specs() {
        let arm = TargetCostModel::for_architecture(Architecture::Aarch64);
        assert_eq!(arm.target_reg_budget, 24);
        assert_eq!(arm.target_vec_reg_budget, 24);
        assert_eq!(arm.table.alu.latency, 1);
        assert_eq!(arm.table.shifted_alu.latency, 1);
        assert_eq!(arm.table.mul.latency, 3);
        assert_eq!(arm.table.madd.latency, 3);
        assert_eq!(arm.table.msub.latency, 3);
        assert!(arm.table.madd.latency < arm.table.mul.latency + arm.table.alu.latency);
        assert!(arm.table.msub.latency < arm.table.mul.latency + arm.table.alu.latency);
        assert_eq!(arm.table.select.latency, 1);
        assert!(
            arm.table.vec_int_fma.latency
                < arm.table.vec_int_mul.latency + arm.table.vec_int_alu.latency
        );

        let x86 = TargetCostModel::for_architecture(Architecture::X86_64);
        assert_eq!(x86.target_reg_budget, 12);
        assert_eq!(x86.target_vec_reg_budget, 14);
        assert_eq!(x86.table.alu.latency, 1);
        assert_eq!(x86.table.lea_3op.latency, 1);
        assert_eq!(x86.table.mul.latency, 3);
        assert_eq!(x86.table.select.latency, 2);
        assert_eq!(
            x86.table.vec_int_fma.latency,
            x86.table.vec_int_mul.latency + x86.table.vec_int_alu.latency
        );
        assert_eq!(
            x86.table.vec_int_fma.recip_throughput_q4,
            x86.table.vec_int_mul.recip_throughput_q4 + x86.table.vec_int_alu.recip_throughput_q4
        );
        assert!(x86.spill_penalty_per_reg >= arm.spill_penalty_per_reg);
        assert!(x86.vec_spill_penalty_per_reg >= arm.vec_spill_penalty_per_reg);
    }

    #[test]
    fn aegraph_fuses_shifted_sub_and_bitwise_shifted_forms_on_aarch64() {
        use selected_instructions::{ShiftDirection, ShiftedAluOp};

        let cases = [
            (
                SelectedInstructionKind::WrappingSubtractI64,
                ShiftedAluOp::Subtract,
            ),
            (
                SelectedInstructionKind::BitwiseAndI64,
                ShiftedAluOp::BitwiseAnd,
            ),
            (
                SelectedInstructionKind::BitwiseOrI64,
                ShiftedAluOp::BitwiseOr,
            ),
            (
                SelectedInstructionKind::BitwiseXorI64,
                ShiftedAluOp::BitwiseXor,
            ),
        ];

        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let ext_row = env.constraint(keys.extend_integer_word).unwrap();
            let sub_row = env.constraint(keys.subtract_i64).unwrap();

            for (bin_kind, expected_op) in cases {
                // v2 = v1 << 3; v3 = v0 <op> v2
                let insts = vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
                        constraint: keys.extend_integer_word,
                        operands: make_operands(
                            ext_row,
                            &[VirtualRegisterId(1), VirtualRegisterId(2)],
                        ),
                        implicit_uses: ext_row.implicit_uses.clone(),
                        implicit_defs: ext_row.implicit_defs.clone(),
                        clobbers: ext_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: bin_kind,
                        constraint: keys.subtract_i64,
                        operands: make_operands(
                            sub_row,
                            &[
                                VirtualRegisterId(0),
                                VirtualRegisterId(2),
                                VirtualRegisterId(3),
                            ],
                        ),
                        implicit_uses: sub_row.implicit_uses.clone(),
                        implicit_defs: sub_row.implicit_defs.clone(),
                        clobbers: sub_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ];
                let (mut func, env, keys, gpr64) =
                    build_single_block_fn(target, 2, 2, insts, VirtualRegisterId(3));

                let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
                if target.architecture == Architecture::Aarch64 {
                    assert!(
                        changed,
                        "expected {bin_kind:?} with shift to fuse on AArch64"
                    );
                    assert_eq!(func.blocks[0].instructions.len(), 1);
                    assert_eq!(
                        func.blocks[0].instructions[0].kind,
                        SelectedInstructionKind::ShiftedAluI64 {
                            op: expected_op,
                            shift_kind: ShiftDirection::Left,
                            shift: 3,
                        }
                    );
                } else {
                    assert!(
                        !func.blocks[0].instructions.iter().any(|i| matches!(
                            i.kind,
                            SelectedInstructionKind::ShiftedAluI64 { .. }
                        ))
                    );
                }
                selected_instructions::verify_selected_function_invariants(&func).unwrap();
            }
        }
    }

    #[test]
    fn arithmetic_select_folds_only_encodable_arms_on_aarch64() {
        use SelectedInstructionKind as K;
        use selected_instructions::{SelectArmTransform as T, SelectI64Condition as C};
        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            for (kind, immediate, expected) in [
                (K::WrappingAddI64, 1, Some(T::Increment)),
                (K::WrappingAddI64, 2, None),
                (K::BitwiseNotI64, 0, Some(T::Invert)),
                (K::WrappingSubtractI64, 0, Some(T::Negate)),
                (K::WrappingSubtractI64, 1, None),
            ] {
                for on_true in [false, true] {
                    let mut insts = Vec::new();
                    let mut push = |kind, constraint, regs: &[u32]| {
                        let row = env.constraint(constraint).unwrap();
                        let regs = regs
                            .iter()
                            .copied()
                            .map(VirtualRegisterId)
                            .collect::<Vec<_>>();
                        insts.push(SelectedInstruction {
                            id: SelectedInstructionId(insts.len() as u32),
                            kind,
                            constraint,
                            operands: make_operands(row, &regs),
                            implicit_uses: row.implicit_uses.clone(),
                            implicit_defs: row.implicit_defs.clone(),
                            clobbers: row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        });
                    };
                    push(K::CompareI64, keys.compare_i64, &[0, 1]);
                    push(
                        K::MaterializeI64 {
                            value: IntegerValue::Unsigned(immediate),
                        },
                        keys.materialize_i64,
                        &[2],
                    );
                    if kind == K::BitwiseNotI64 {
                        push(kind, keys.copy_i64, &[1, 3]);
                    } else {
                        if kind == K::WrappingAddI64 {
                            push(kind, keys.add_i64, &[1, 2, 3]);
                        } else {
                            push(kind, keys.subtract_i64, &[2, 1, 3]);
                        }
                    }
                    push(
                        K::SelectI64 {
                            condition: C::I64LessThan,
                        },
                        keys.select_i64.unwrap(),
                        if on_true { &[3, 0, 4] } else { &[0, 3, 4] },
                    );
                    let (mut f, env, keys, class) =
                        build_single_block_fn(target, 2, 3, insts, VirtualRegisterId(4));
                    for inst in &f.blocks[0].instructions {
                        for operand in &inst.operands {
                            if operand.access == RegisterOperandAccess::Def {
                                Arc::make_mut(&mut f.contracts).virtual_registers
                                    [operand.virtual_register.0 as usize]
                                    .origin = VirtualRegisterOrigin::InstructionScratch {
                                    instruction: inst.id,
                                    operand: operand.operand,
                                };
                            }
                        }
                    }
                    optimize_function_aegraph(&mut f, &env, &keys, class, None);
                    let body = &f.blocks[0].instructions;
                    if let Some(transform) =
                        expected.filter(|_| target.architecture == Architecture::Aarch64)
                    {
                        assert_eq!(body.len(), 2, "{kind:?} {body:?}");
                        assert_eq!(
                            body[1].kind,
                            K::SelectTransformedI64 {
                                condition: if on_true {
                                    C::I64GreaterOrEqual
                                } else {
                                    C::I64LessThan
                                },
                                transform
                            }
                        );
                        assert_eq!(
                            body[1]
                                .operands
                                .iter()
                                .map(|o| o.virtual_register.0)
                                .collect::<Vec<_>>(),
                            [0, 1, 4]
                        );
                    } else {
                        assert!(
                            !body
                                .iter()
                                .any(|i| matches!(i.kind, K::SelectTransformedI64 { .. }))
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn aegraph_eliminates_identical_and_constant_condition_select_on_both_isas() {
        use selected_instructions::SelectI64Condition;

        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let select_key = keys.select_i64.unwrap();
            let select_row = env.constraint(select_key).unwrap();
            let cmp_row = env.constraint(keys.compare_i64).unwrap();
            let mat_row = env.constraint(keys.materialize_i64).unwrap();

            // Case 1: select(eq, v0, v0) -> v0
            let insts_same = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::CompareI64,
                    constraint: keys.compare_i64,
                    operands: make_operands(cmp_row, &[VirtualRegisterId(0), VirtualRegisterId(1)]),
                    implicit_uses: cmp_row.implicit_uses.clone(),
                    implicit_defs: cmp_row.implicit_defs.clone(),
                    clobbers: cmp_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::SelectI64 {
                        condition: SelectI64Condition::Equal,
                    },
                    constraint: select_key,
                    operands: make_operands(
                        select_row,
                        &[
                            VirtualRegisterId(0),
                            VirtualRegisterId(0),
                            VirtualRegisterId(2),
                        ],
                    ),
                    implicit_uses: select_row.implicit_uses.clone(),
                    implicit_defs: select_row.implicit_defs.clone(),
                    clobbers: select_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            let (mut func, env, keys, gpr64) =
                build_single_block_fn(target, 2, 1, insts_same, VirtualRegisterId(2));
            let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
            assert!(changed, "expected select(c, x, x) -> x on {target:?}");
            assert_eq!(
                func.blocks[0].instructions[1].kind,
                SelectedInstructionKind::CopyI64
            );
            assert_eq!(
                func.blocks[0].instructions[1].operands[0].virtual_register,
                VirtualRegisterId(0)
            );
            selected_instructions::verify_selected_function_invariants(&func).unwrap();

            // Case 2: cmp(7, 7) followed by select(eq, v0, v1) -> v0 and select(ne, v0, v1) -> v1
            for (cond, expected_src) in [
                (SelectI64Condition::Equal, VirtualRegisterId(0)),
                (SelectI64Condition::NotEqual, VirtualRegisterId(1)),
            ] {
                let insts_const = vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(7),
                        },
                        constraint: keys.materialize_i64,
                        operands: make_operands(mat_row, &[VirtualRegisterId(2)]),
                        implicit_uses: mat_row.implicit_uses.clone(),
                        implicit_defs: mat_row.implicit_defs.clone(),
                        clobbers: mat_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::CompareI64,
                        constraint: keys.compare_i64,
                        operands: make_operands(
                            cmp_row,
                            &[VirtualRegisterId(2), VirtualRegisterId(2)],
                        ),
                        implicit_uses: cmp_row.implicit_uses.clone(),
                        implicit_defs: cmp_row.implicit_defs.clone(),
                        clobbers: cmp_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::SelectI64 { condition: cond },
                        constraint: select_key,
                        operands: make_operands(
                            select_row,
                            &[
                                VirtualRegisterId(0),
                                VirtualRegisterId(1),
                                VirtualRegisterId(3),
                            ],
                        ),
                        implicit_uses: select_row.implicit_uses.clone(),
                        implicit_defs: select_row.implicit_defs.clone(),
                        clobbers: select_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ];
                let (mut func, env, keys, gpr64) =
                    build_single_block_fn(target, 2, 2, insts_const, VirtualRegisterId(3));
                let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
                assert!(
                    changed,
                    "expected constant-cond select({cond:?}) to fold on {target:?}"
                );
                assert_eq!(
                    func.blocks[0].instructions[2].kind,
                    SelectedInstructionKind::CopyI64
                );
                assert_eq!(
                    func.blocks[0].instructions[2].operands[0].virtual_register,
                    expected_src
                );
                selected_instructions::verify_selected_function_invariants(&func).unwrap();
            }
        }
    }

    #[test]
    fn aegraph_rejects_a_32_bit_immediate_mask_on_win64() {
        let environment =
            baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, Architecture::X86_64).unwrap();
        let input = EClassId(0);

        assert!(rows.can_emit_node(ENode::AndMask(input, 31), &[]));
        // The x86-64 AND immediate sign-extends its 32-bit field.
        assert!(!rows.can_emit_node(ENode::AndMask(input, 32), &[]));
    }

    #[test]
    fn aegraph_x86_64_lea_folds_scaled_add_and_displacement_chains() {
        let target = NativeTarget::linux_x64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let add_imm_row = env.constraint(keys.add_i64_immediate).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();

        // v2 = (v0 + 16); v3 = (v1 << 2); v4 = v2 + v3; v5 = v4 + 24
        // Reassociates and folds to 2 `lea`s:
        //   t = AddShiftedLeft(v0, v1, 2); v5 = AddImm(t, 40)
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::WrappingAddI64Immediate { offset: 16 },
                constraint: keys.add_i64_immediate,
                operands: make_operands(add_imm_row, &[VirtualRegisterId(0), VirtualRegisterId(2)]),
                implicit_uses: add_imm_row.implicit_uses.clone(),
                implicit_defs: add_imm_row.implicit_defs.clone(),
                clobbers: add_imm_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                constraint: keys.extend_integer_word,
                operands: make_operands(ext_row, &[VirtualRegisterId(1), VirtualRegisterId(3)]),
                implicit_uses: ext_row.implicit_uses.clone(),
                implicit_defs: ext_row.implicit_defs.clone(),
                clobbers: ext_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::WrappingAddI64,
                constraint: keys.add_i64,
                operands: make_operands(
                    add_row,
                    &[
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                        VirtualRegisterId(4),
                    ],
                ),
                implicit_uses: add_row.implicit_uses.clone(),
                implicit_defs: add_row.implicit_defs.clone(),
                clobbers: add_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::WrappingAddI64Immediate { offset: 24 },
                constraint: keys.add_i64_immediate,
                operands: make_operands(add_imm_row, &[VirtualRegisterId(4), VirtualRegisterId(5)]),
                implicit_uses: add_imm_row.implicit_uses.clone(),
                implicit_defs: add_imm_row.implicit_defs.clone(),
                clobbers: add_imm_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        let (mut func, env, keys, gpr64) =
            build_single_block_fn(target, 2, 4, insts, VirtualRegisterId(5));
        let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
        assert!(changed, "expected x86-64 scaled-add + disp chain to fold");
        assert_eq!(func.blocks[0].instructions.len(), 2);
        assert_eq!(
            func.blocks[0].instructions[0].kind,
            SelectedInstructionKind::AddShiftedLeftI64 { shift: 2 }
        );
        assert_eq!(
            func.blocks[0].instructions[1].kind,
            SelectedInstructionKind::WrappingAddI64Immediate { offset: 40 }
        );
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }

    #[test]
    fn aegraph_fuses_vector_mls_sqshrun_and_tracks_vec_register_pressure() {
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr64_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let vec_copy_key = keys.packed_copy_128_reg.unwrap();
        let vec128_class = env.constraint(vec_copy_key).unwrap().operands[0].class;
        let mul16_key = keys.packed_mul_i16x8_reg.unwrap();
        let sub16_key = keys.packed_sub_i16x8_reg.unwrap();
        let sra16_key = keys.packed_shift_right_i16x8_reg.unwrap();
        let narrow_key = keys.packed_narrow_i16x8_to_u8x8_saturating_reg.unwrap();
        let to_gpr_key = keys.packed_to_gpr64.unwrap();

        let mul16_row = env.constraint(mul16_key).unwrap();
        let sub16_row = env.constraint(sub16_key).unwrap();
        let sra16_row = env.constraint(sra16_key).unwrap();
        let narrow_row = env.constraint(narrow_key).unwrap();
        let to_gpr_row = env.constraint(to_gpr_key).unwrap();
        let load_vec_key = keys.packed_load_128.unwrap();
        let load_vec_row = env.constraint(load_vec_key).unwrap();

        // v0 = ptr (GPR64); load v1, v2, v3 (Vec128);
        // v4 = v1 * v2; v5 = v3 - v4 (fuses to PackedMulSubI16x8Reg = mls.8h!);
        // v6 = v5 >> 4; v7 = narrow(v6) (fuses to sqshrun.8b #4!);
        // v8 = PackedToGpr64(v7); return v8.
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                constraint: load_vec_key,
                operands: make_operands(
                    load_vec_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(1)],
                ),
                implicit_uses: load_vec_row.implicit_uses.clone(),
                implicit_defs: load_vec_row.implicit_defs.clone(),
                clobbers: load_vec_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
                constraint: load_vec_key,
                operands: make_operands(
                    load_vec_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(2)],
                ),
                implicit_uses: load_vec_row.implicit_uses.clone(),
                implicit_defs: load_vec_row.implicit_defs.clone(),
                clobbers: load_vec_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 32 },
                constraint: load_vec_key,
                operands: make_operands(
                    load_vec_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(3)],
                ),
                implicit_uses: load_vec_row.implicit_uses.clone(),
                implicit_defs: load_vec_row.implicit_defs.clone(),
                clobbers: load_vec_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::PackedMulI16x8Reg,
                constraint: mul16_key,
                operands: make_operands(
                    mul16_row,
                    &[
                        VirtualRegisterId(1),
                        VirtualRegisterId(2),
                        VirtualRegisterId(4),
                    ],
                ),
                implicit_uses: mul16_row.implicit_uses.clone(),
                implicit_defs: mul16_row.implicit_defs.clone(),
                clobbers: mul16_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::PackedSubI16x8Reg,
                constraint: sub16_key,
                operands: make_operands(
                    sub16_row,
                    &[
                        VirtualRegisterId(3),
                        VirtualRegisterId(4),
                        VirtualRegisterId(5),
                    ],
                ),
                implicit_uses: sub16_row.implicit_uses.clone(),
                implicit_defs: sub16_row.implicit_defs.clone(),
                clobbers: sub16_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count: 4 },
                constraint: sra16_key,
                operands: make_operands(sra16_row, &[VirtualRegisterId(5), VirtualRegisterId(6)]),
                implicit_uses: sra16_row.implicit_uses.clone(),
                implicit_defs: sra16_row.implicit_defs.clone(),
                clobbers: sra16_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(6),
                kind: SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg,
                constraint: narrow_key,
                operands: make_operands(narrow_row, &[VirtualRegisterId(6), VirtualRegisterId(7)]),
                implicit_uses: narrow_row.implicit_uses.clone(),
                implicit_defs: narrow_row.implicit_defs.clone(),
                clobbers: narrow_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(7),
                kind: SelectedInstructionKind::PackedToGpr64,
                constraint: to_gpr_key,
                operands: make_operands(to_gpr_row, &[VirtualRegisterId(7), VirtualRegisterId(8)]),
                implicit_uses: to_gpr_row.implicit_uses.clone(),
                implicit_defs: to_gpr_row.implicit_defs.clone(),
                clobbers: to_gpr_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let (mut func, env, keys, _) =
            build_single_block_fn(target, 1, 8, insts, VirtualRegisterId(8));
        // Mark v1..=v7 as Vec128 registers.
        let contracts = Arc::make_mut(&mut func.contracts);
        for vr in &mut contracts.virtual_registers {
            if (1..=7).contains(&vr.id.0) {
                vr.class = vec128_class;
                vr.scalar_type =
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
            }
        }

        let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64_class, None);
        assert!(
            changed,
            "expected SIMD mls.8h + sqshrun.8b fusion on AArch64"
        );
        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert!(
            kinds.contains(&SelectedInstructionKind::PackedMulSubI16x8Reg),
            "expected PackedMulSubI16x8Reg (mls.8h), got {kinds:?}"
        );
        assert!(
            kinds.contains(
                &SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                    count: 4
                }
            ),
            "expected sqshrun.8b #4, got {kinds:?}"
        );
        // 4 vector ops (mul, sub, sra, narrow) fused down to 2 (mls, sqshrun)!
        assert_eq!(func.blocks[0].instructions.len(), 6);
        selected_instructions::compaction::prune_dead_metadata(&mut func);
        selected_instructions::compaction::renumber_function(&mut func);
        selected_instructions::verify_selected_function_invariants(&func).unwrap();

        // Also verify vector Sethi-Ullman DP tracks vec_regs_needed independently of GPRs.
        let mut eg = AeGraph::with_capacity(16);
        let va = eg.add(ENode::ExternalVec(VirtualRegisterId(0)));
        let vb = eg.add(ENode::ExternalVec(VirtualRegisterId(1)));
        let vc = eg.add(ENode::ExternalVec(VirtualRegisterId(2)));
        let vd = eg.add(ENode::ExternalVec(VirtualRegisterId(3)));
        let ve = eg.add(ENode::ExternalVec(VirtualRegisterId(4)));
        let vf = eg.add(ENode::ExternalVec(VirtualRegisterId(5)));
        let left = eg.add(ENode::VecAddF32x4(va, vb)); // vec_regs = 2
        let r1 = eg.add(ENode::VecAddF32x4(vc, vd));
        let r2 = eg.add(ENode::VecAddF32x4(ve, vf));
        let right = eg.add(ENode::VecAddF32x4(r1, r2)); // vec_regs = 3
        let root = eg.add(ENode::VecAddF32x4(left, right));
        let model = TargetCostModel::for_architecture(Architecture::Aarch64);
        let dp = DpExtraction::solve(&eg, &model);
        let root_cost = dp.class_cost(&eg, root).unwrap();
        assert_eq!(root_cost.vec_regs_needed, 3);
        assert_eq!(root_cost.gpr_regs_needed, 0);
        let sched = dp.schedule_roots(&eg, &[root]);
        let pos_l = sched.iter().position(|&c| c == left).unwrap();
        let pos_r = sched.iter().position(|&c| c == right).unwrap();
        assert!(
            pos_r < pos_l,
            "vector Sethi-Ullman must schedule heavier right subtree first"
        );
    }

    #[test]
    fn aegraph_syncs_instruction_result_origins_for_compaction_safety() {
        // Regression test for compaction ICE: when aegraph rewrites a region
        // whose live-out virtual registers have `VirtualRegisterOrigin::InstructionResult`,
        // `prune_dead_metadata` + `renumber_function` must never drop a live vreg or panic!
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let mul_row = env.constraint(keys.multiply_i64).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();

        // v1 = Const(6); v2 = v0 * v1; v3 = v2 + 0 (v2 is dead; v3 becomes ShlImm(AddShiftedLeft(v0, v0, 1), 1))
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(6),
                },
                constraint: keys.materialize_i64,
                operands: make_operands(mat_row, &[VirtualRegisterId(1)]),
                implicit_uses: mat_row.implicit_uses.clone(),
                implicit_defs: mat_row.implicit_defs.clone(),
                clobbers: mat_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::WrappingMultiplyI64,
                constraint: keys.multiply_i64,
                operands: make_operands(
                    mul_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(1),
                        VirtualRegisterId(2),
                    ],
                ),
                implicit_uses: mul_row.implicit_uses.clone(),
                implicit_defs: mul_row.implicit_defs.clone(),
                clobbers: mul_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(12),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                constraint: keys.materialize_i64,
                operands: make_operands(mat_row, &[VirtualRegisterId(3)]),
                implicit_uses: mat_row.implicit_uses.clone(),
                implicit_defs: mat_row.implicit_defs.clone(),
                clobbers: mat_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(13),
                kind: SelectedInstructionKind::WrappingAddI64,
                constraint: keys.add_i64,
                operands: make_operands(
                    add_row,
                    &[
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                        VirtualRegisterId(4),
                    ],
                ),
                implicit_uses: add_row.implicit_uses.clone(),
                implicit_defs: add_row.implicit_defs.clone(),
                clobbers: add_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let (mut func, env, keys, gpr64) =
            build_single_block_fn(target, 1, 4, insts, VirtualRegisterId(4));
        // Assign InstructionResult origins pointing to the original instruction IDs,
        // including an intentionally stale ID on v4 to verify full origin resync.
        let contracts = Arc::make_mut(&mut func.contracts);
        for vr in &mut contracts.virtual_registers {
            if vr.id == VirtualRegisterId(4) {
                vr.origin = VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(11),
                    source_value: ValueId::new(999).unwrap(),
                };
            }
        }

        let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
        assert!(changed);
        selected_instructions::compaction::prune_dead_metadata(&mut func);
        selected_instructions::compaction::renumber_function(&mut func);
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }

    #[test]
    fn aegraph_range_proven_simd_width_narrowing_positive_and_negative_twins() {
        use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};
        use semantic_vocabulary::ValueId;

        for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let gpr64_class = env.constraint(keys.add_i64).unwrap().operands[0].class;
            let widen_lo_key = keys.packed_widen_low_i16x8_to_i32x4_reg.unwrap();
            let widen_lo_row = env.constraint(widen_lo_key).unwrap();
            let widen_hi_key = keys.packed_widen_high_i16x8_to_i32x4_reg.unwrap();
            let widen_hi_row = env.constraint(widen_hi_key).unwrap();
            let mul32_key = keys.packed_mul_i32x4_reg.unwrap();
            let mul32_row = env.constraint(mul32_key).unwrap();
            let pack_key = keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg.unwrap();
            let pack_row = env.constraint(pack_key).unwrap();
            let to_gpr_key = keys.packed_to_gpr64.unwrap();
            let to_gpr_row = env.constraint(to_gpr_key).unwrap();
            let vec128_class = widen_lo_row.operands[0].class;

            let build_case = |range_a: ValueRange, range_b: ValueRange| {
                // Entry params: v0 (a: i16x8), v1 (b: i16x8).
                // v2 = WidenLow(v0), v3 = WidenHigh(v0)
                // v4 = WidenLow(v1), v5 = WidenHigh(v1)
                // v6 = MulI32x4(v2, v4), v7 = MulI32x4(v3, v5)
                // v8 = PackI32x4PairToI16x8Sat(v6, v7)
                // v9 = PackedToGpr64(v8) (return root)
                let mk =
                    |id: u32,
                     kind: SelectedInstructionKind,
                     key: RegisterConstraintKey,
                     row: &RegisterInstructionConstraint,
                     regs: &[VirtualRegisterId]| SelectedInstruction {
                        id: SelectedInstructionId(id),
                        kind,
                        constraint: key,
                        operands: make_operands(row, regs),
                        implicit_uses: row.implicit_uses.clone(),
                        implicit_defs: row.implicit_defs.clone(),
                        clobbers: row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    };
                let insts = vec![
                    mk(
                        0,
                        SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                        widen_lo_key,
                        widen_lo_row,
                        &[VirtualRegisterId(0), VirtualRegisterId(2)],
                    ),
                    mk(
                        1,
                        SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                        widen_hi_key,
                        widen_hi_row,
                        &[VirtualRegisterId(0), VirtualRegisterId(3)],
                    ),
                    mk(
                        2,
                        SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                        widen_lo_key,
                        widen_lo_row,
                        &[VirtualRegisterId(1), VirtualRegisterId(4)],
                    ),
                    mk(
                        3,
                        SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                        widen_hi_key,
                        widen_hi_row,
                        &[VirtualRegisterId(1), VirtualRegisterId(5)],
                    ),
                    mk(
                        4,
                        SelectedInstructionKind::PackedMulI32x4Reg,
                        mul32_key,
                        mul32_row,
                        &[
                            VirtualRegisterId(2),
                            VirtualRegisterId(4),
                            VirtualRegisterId(6),
                        ],
                    ),
                    mk(
                        5,
                        SelectedInstructionKind::PackedMulI32x4Reg,
                        mul32_key,
                        mul32_row,
                        &[
                            VirtualRegisterId(3),
                            VirtualRegisterId(5),
                            VirtualRegisterId(7),
                        ],
                    ),
                    mk(
                        6,
                        SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
                        pack_key,
                        pack_row,
                        &[
                            VirtualRegisterId(6),
                            VirtualRegisterId(7),
                            VirtualRegisterId(8),
                        ],
                    ),
                    mk(
                        7,
                        SelectedInstructionKind::PackedToGpr64,
                        to_gpr_key,
                        to_gpr_row,
                        &[VirtualRegisterId(8), VirtualRegisterId(9)],
                    ),
                ];

                let (mut func, env, keys, _) =
                    build_single_block_fn(target, 2, 8, insts, VirtualRegisterId(9));
                let val_a = ValueId::new(100).unwrap();
                let val_b = ValueId::new(101).unwrap();
                let contracts = Arc::make_mut(&mut func.contracts);
                for vr in &mut contracts.virtual_registers {
                    if vr.id.0 <= 8 {
                        vr.class = vec128_class;
                        vr.scalar_type = ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 128).unwrap(),
                        );
                    }
                    if vr.id == VirtualRegisterId(0) {
                        vr.origin = VirtualRegisterOrigin::EntryParameter {
                            parameter_index: 0,
                            source_value: val_a,
                        };
                    } else if vr.id == VirtualRegisterId(1) {
                        vr.origin = VirtualRegisterOrigin::EntryParameter {
                            parameter_index: 1,
                            source_value: val_b,
                        };
                    }
                }
                let ranges = MachineValueRanges {
                    parameters: vec![(val_a, range_a), (val_b, range_b)],
                    return_range: None,
                };
                (func, env, keys, ranges)
            };

            // Positive twin: a, b in [0, 127] => a*b in [0, 16129] <= 32767 (fits in i16).
            let (mut pos_func, pos_env, pos_keys, pos_ranges) = build_case(
                ValueRange::new(0, 127).unwrap(),
                ValueRange::new(0, 127).unwrap(),
            );
            let pos_changed = optimize_function_aegraph(
                &mut pos_func,
                &pos_env,
                &pos_keys,
                gpr64_class,
                Some(EntryRanges::external(&pos_ranges)),
            );
            assert!(
                pos_changed,
                "positive twin on {target:?} must narrow i32x4 mul-pack to i16x8"
            );
            let pos_kinds: Vec<_> = pos_func.blocks[0]
                .instructions
                .iter()
                .map(|i| i.kind)
                .collect();
            assert!(
                pos_kinds.contains(&SelectedInstructionKind::PackedMulI16x8Reg),
                "expected PackedMulI16x8Reg on {target:?}, got {pos_kinds:?}"
            );
            assert!(
                !pos_kinds.contains(&SelectedInstructionKind::PackedMulI32x4Reg),
                "expected i32x4 mul eliminated on {target:?}, got {pos_kinds:?}"
            );
            assert_eq!(
                pos_func.blocks[0].instructions.len(),
                2,
                "7-op i32x4 chain + to_gpr must collapse to 2 ops (mul.8h + to_gpr)"
            );
            selected_instructions::compaction::prune_dead_metadata(&mut pos_func);
            selected_instructions::compaction::renumber_function(&mut pos_func);
            selected_instructions::verify_selected_function_invariants(&pos_func).unwrap();

            // Negative twin: a, b in [0, 255] => a*b in [0, 65025] > 32767 (can overflow i16!).
            let (mut neg_func, neg_env, neg_keys, neg_ranges) = build_case(
                ValueRange::new(0, 255).unwrap(),
                ValueRange::new(0, 255).unwrap(),
            );
            let _ = optimize_function_aegraph(
                &mut neg_func,
                &neg_env,
                &neg_keys,
                gpr64_class,
                Some(EntryRanges::external(&neg_ranges)),
            );
            let neg_kinds: Vec<_> = neg_func.blocks[0]
                .instructions
                .iter()
                .map(|i| i.kind)
                .collect();
            assert!(
                !neg_kinds.contains(&SelectedInstructionKind::PackedMulI16x8Reg),
                "negative twin on {target:?} MUST NOT narrow overflowing mul to i16x8: {neg_kinds:?}"
            );
            assert!(
                neg_kinds
                    .contains(&SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg),
                "negative twin on {target:?} must preserve saturating pack: {neg_kinds:?}"
            );
            selected_instructions::compaction::prune_dead_metadata(&mut neg_func);
            selected_instructions::compaction::renumber_function(&mut neg_func);
            selected_instructions::verify_selected_function_invariants(&neg_func).unwrap();
        }
    }

    #[test]
    fn aegraph_range_proven_simd_narrowing_propagates_u8_widen_across_memory_barrier() {
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr64_class = env.constraint(keys.add_i64).unwrap().operands[0].class;
        let load_vec_key = keys.packed_load_128.unwrap();
        let load_vec_row = env.constraint(load_vec_key).unwrap();
        let widen_u8_key = keys.packed_widen_u8x8_to_i16x8_reg.unwrap();
        let widen_u8_row = env.constraint(widen_u8_key).unwrap();
        let widen_lo_key = keys.packed_widen_low_i16x8_to_i32x4_reg.unwrap();
        let widen_lo_row = env.constraint(widen_lo_key).unwrap();
        let widen_hi_key = keys.packed_widen_high_i16x8_to_i32x4_reg.unwrap();
        let widen_hi_row = env.constraint(widen_hi_key).unwrap();
        let add32_key = keys.packed_add_u32x4_reg.unwrap();
        let add32_row = env.constraint(add32_key).unwrap();
        let pack_key = keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg.unwrap();
        let pack_row = env.constraint(pack_key).unwrap();
        let to_gpr_key = keys.packed_to_gpr64.unwrap();
        let to_gpr_row = env.constraint(to_gpr_key).unwrap();
        let vec128_class = widen_u8_row.operands[0].class;

        let mk = |id: u32,
                  kind: SelectedInstructionKind,
                  key: RegisterConstraintKey,
                  row: &RegisterInstructionConstraint,
                  regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: make_operands(row, regs),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };

        // Region 1: v1 = WidenU8x8ToI16x8(raw_a) -> proves [0, 255]
        //           v2 = WidenU8x8ToI16x8(raw_b) -> proves [0, 255]
        // Barrier:  v3 = PackedLoad128(ptr)       (splits pure region!)
        // Region 2: widen v1, v2 to i32x4 pairs, add ([0, 510] <= 32767), pack to i16x8.
        let insts = vec![
            mk(
                0,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                load_vec_key,
                load_vec_row,
                &[VirtualRegisterId(0), VirtualRegisterId(1)],
            ),
            mk(
                1,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
                load_vec_key,
                load_vec_row,
                &[VirtualRegisterId(0), VirtualRegisterId(2)],
            ),
            mk(
                2,
                SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                widen_u8_key,
                widen_u8_row,
                &[VirtualRegisterId(1), VirtualRegisterId(3)],
            ),
            mk(
                3,
                SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                widen_u8_key,
                widen_u8_row,
                &[VirtualRegisterId(2), VirtualRegisterId(4)],
            ),
            // Memory barrier between Region 1 and Region 2!
            mk(
                4,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 32 },
                load_vec_key,
                load_vec_row,
                &[VirtualRegisterId(0), VirtualRegisterId(5)],
            ),
            mk(
                5,
                SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                widen_lo_key,
                widen_lo_row,
                &[VirtualRegisterId(3), VirtualRegisterId(6)],
            ),
            mk(
                6,
                SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                widen_hi_key,
                widen_hi_row,
                &[VirtualRegisterId(3), VirtualRegisterId(7)],
            ),
            mk(
                7,
                SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                widen_lo_key,
                widen_lo_row,
                &[VirtualRegisterId(4), VirtualRegisterId(8)],
            ),
            mk(
                8,
                SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                widen_hi_key,
                widen_hi_row,
                &[VirtualRegisterId(4), VirtualRegisterId(9)],
            ),
            mk(
                9,
                SelectedInstructionKind::PackedAddU32x4Reg,
                add32_key,
                add32_row,
                &[
                    VirtualRegisterId(6),
                    VirtualRegisterId(8),
                    VirtualRegisterId(10),
                ],
            ),
            mk(
                10,
                SelectedInstructionKind::PackedAddU32x4Reg,
                add32_key,
                add32_row,
                &[
                    VirtualRegisterId(7),
                    VirtualRegisterId(9),
                    VirtualRegisterId(11),
                ],
            ),
            mk(
                11,
                SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
                pack_key,
                pack_row,
                &[
                    VirtualRegisterId(10),
                    VirtualRegisterId(11),
                    VirtualRegisterId(12),
                ],
            ),
            mk(
                12,
                SelectedInstructionKind::PackedToGpr64,
                to_gpr_key,
                to_gpr_row,
                &[VirtualRegisterId(12), VirtualRegisterId(13)],
            ),
        ];

        let (mut func, env, keys, _) =
            build_single_block_fn(target, 1, 13, insts, VirtualRegisterId(13));
        let contracts = Arc::make_mut(&mut func.contracts);
        for vr in &mut contracts.virtual_registers {
            if (1..=12).contains(&vr.id.0) {
                vr.class = vec128_class;
                vr.scalar_type =
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
            }
        }

        let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64_class, None);
        assert!(
            changed,
            "u8->i16 range [0, 255] must propagate across barrier and narrow i32x4 add to i16x8"
        );
        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert!(
            kinds.contains(&SelectedInstructionKind::PackedAddI16x8Reg),
            "expected PackedAddI16x8Reg after cross-barrier narrowing, got {kinds:?}"
        );
        assert!(
            !kinds.contains(&SelectedInstructionKind::PackedAddU32x4Reg),
            "expected i32x4 add eliminated, got {kinds:?}"
        );
        selected_instructions::compaction::prune_dead_metadata(&mut func);
        selected_instructions::compaction::renumber_function(&mut func);
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }

    #[test]
    fn aegraph_range_proven_simd_chained_mul_add_collapses_to_single_mla_i16x8_on_aarch64() {
        use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};
        use semantic_vocabulary::ValueId;

        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr64_class = env.constraint(keys.add_i64).unwrap().operands[0].class;
        let widen_lo_key = keys.packed_widen_low_i16x8_to_i32x4_reg.unwrap();
        let widen_lo_row = env.constraint(widen_lo_key).unwrap();
        let widen_hi_key = keys.packed_widen_high_i16x8_to_i32x4_reg.unwrap();
        let widen_hi_row = env.constraint(widen_hi_key).unwrap();
        let mul32_key = keys.packed_mul_i32x4_reg.unwrap();
        let mul32_row = env.constraint(mul32_key).unwrap();
        let add32_key = keys.packed_add_u32x4_reg.unwrap();
        let add32_row = env.constraint(add32_key).unwrap();
        let pack_key = keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg.unwrap();
        let pack_row = env.constraint(pack_key).unwrap();
        let to_gpr_key = keys.packed_to_gpr64.unwrap();
        let to_gpr_row = env.constraint(to_gpr_key).unwrap();
        let vec128_class = widen_lo_row.operands[0].class;

        let mk = |id: u32,
                  kind: SelectedInstructionKind,
                  key: RegisterConstraintKey,
                  row: &RegisterInstructionConstraint,
                  regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: make_operands(row, regs),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };

        // Entry params: v0 (a in [-100, 100]), v1 (b in [-100, 100]), v2 (c in [-1000, 1000]).
        // 11-op i32x4 widen-mul-add-pack chain -> must collapse to single `PackedMulAddI16x8Reg` (mla.8h)!
        let insts = vec![
            mk(
                0,
                SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                widen_lo_key,
                widen_lo_row,
                &[VirtualRegisterId(0), VirtualRegisterId(3)],
            ),
            mk(
                1,
                SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                widen_hi_key,
                widen_hi_row,
                &[VirtualRegisterId(0), VirtualRegisterId(4)],
            ),
            mk(
                2,
                SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                widen_lo_key,
                widen_lo_row,
                &[VirtualRegisterId(1), VirtualRegisterId(5)],
            ),
            mk(
                3,
                SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                widen_hi_key,
                widen_hi_row,
                &[VirtualRegisterId(1), VirtualRegisterId(6)],
            ),
            mk(
                4,
                SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                widen_lo_key,
                widen_lo_row,
                &[VirtualRegisterId(2), VirtualRegisterId(7)],
            ),
            mk(
                5,
                SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                widen_hi_key,
                widen_hi_row,
                &[VirtualRegisterId(2), VirtualRegisterId(8)],
            ),
            mk(
                6,
                SelectedInstructionKind::PackedMulI32x4Reg,
                mul32_key,
                mul32_row,
                &[
                    VirtualRegisterId(3),
                    VirtualRegisterId(5),
                    VirtualRegisterId(9),
                ],
            ),
            mk(
                7,
                SelectedInstructionKind::PackedMulI32x4Reg,
                mul32_key,
                mul32_row,
                &[
                    VirtualRegisterId(4),
                    VirtualRegisterId(6),
                    VirtualRegisterId(10),
                ],
            ),
            mk(
                8,
                SelectedInstructionKind::PackedAddU32x4Reg,
                add32_key,
                add32_row,
                &[
                    VirtualRegisterId(9),
                    VirtualRegisterId(7),
                    VirtualRegisterId(11),
                ],
            ),
            mk(
                9,
                SelectedInstructionKind::PackedAddU32x4Reg,
                add32_key,
                add32_row,
                &[
                    VirtualRegisterId(10),
                    VirtualRegisterId(8),
                    VirtualRegisterId(12),
                ],
            ),
            mk(
                10,
                SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
                pack_key,
                pack_row,
                &[
                    VirtualRegisterId(11),
                    VirtualRegisterId(12),
                    VirtualRegisterId(13),
                ],
            ),
            mk(
                11,
                SelectedInstructionKind::PackedToGpr64,
                to_gpr_key,
                to_gpr_row,
                &[VirtualRegisterId(13), VirtualRegisterId(14)],
            ),
        ];

        let (mut func, env, keys, _) =
            build_single_block_fn(target, 3, 12, insts, VirtualRegisterId(14));
        let val_a = ValueId::new(200).unwrap();
        let val_b = ValueId::new(201).unwrap();
        let val_c = ValueId::new(202).unwrap();
        let contracts = Arc::make_mut(&mut func.contracts);
        for vr in &mut contracts.virtual_registers {
            if vr.id.0 <= 13 {
                vr.class = vec128_class;
                vr.scalar_type =
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
            }
            if vr.id == VirtualRegisterId(0) {
                vr.origin = VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: val_a,
                };
            } else if vr.id == VirtualRegisterId(1) {
                vr.origin = VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 1,
                    source_value: val_b,
                };
            } else if vr.id == VirtualRegisterId(2) {
                vr.origin = VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 2,
                    source_value: val_c,
                };
            }
        }
        let ranges = MachineValueRanges {
            parameters: vec![
                (val_a, ValueRange::new(-100, 100).unwrap()),
                (val_b, ValueRange::new(-100, 100).unwrap()),
                (val_c, ValueRange::new(-1000, 1000).unwrap()),
            ],
            return_range: None,
        };

        let changed = optimize_function_aegraph(
            &mut func,
            &env,
            &keys,
            gpr64_class,
            Some(EntryRanges::external(&ranges)),
        );
        assert!(
            changed,
            "11-op i32x4 mul-add-pack chain must collapse to mla.8h"
        );
        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert_eq!(
            kinds,
            vec![
                SelectedInstructionKind::PackedMulAddI16x8Reg,
                SelectedInstructionKind::PackedToGpr64,
            ],
            "expected 11-op i32x4 chain to collapse to single PackedMulAddI16x8Reg (mla.8h)"
        );
        selected_instructions::compaction::prune_dead_metadata(&mut func);
        selected_instructions::compaction::renumber_function(&mut func);
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }

    #[test]
    fn aegraph_reanchors_entry_fixed_view_abi_transport_when_entry_anchor_is_folded() {
        // Indirect aggregate-return pointers arrive live-in at function entry with
        // `VirtualRegisterOrigin::AbiTransport { instruction: SelectedInstructionId(0), .. }`
        // and `entry_fixed_view: Some(...)` (no defining instruction in the body).
        // When `aegraph` folds away `SelectedInstructionId(0)` (here `MaterializeI64(8)`
        // absorbed into `x << 3`), it must re-anchor the live-in register to the entry
        // block's first surviving instruction so `prune_dead_metadata` never drops it.
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let mul_row = env.constraint(keys.multiply_i64).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();

        // v0: live-in AbiTransport (entry_fixed_view: Some(RegisterViewId(8))), anchored at inst 0.
        // inst 0: v1 = 8             (folded away by aegraph!)
        // inst 1: v2 = v0 * v1       (rewritten to v2 = v0 << 3)
        // inst 2: v3 = v2 + v0       (uses v0 so v0 is live!)
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(8),
                },
                constraint: keys.materialize_i64,
                operands: make_operands(mat_row, &[VirtualRegisterId(1)]),
                implicit_uses: mat_row.implicit_uses.clone(),
                implicit_defs: mat_row.implicit_defs.clone(),
                clobbers: mat_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::WrappingMultiplyI64,
                constraint: keys.multiply_i64,
                operands: make_operands(
                    mul_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(1),
                        VirtualRegisterId(2),
                    ],
                ),
                implicit_uses: mul_row.implicit_uses.clone(),
                implicit_defs: mul_row.implicit_defs.clone(),
                clobbers: mul_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::WrappingAddI64,
                constraint: keys.add_i64,
                operands: make_operands(
                    add_row,
                    &[
                        VirtualRegisterId(2),
                        VirtualRegisterId(0),
                        VirtualRegisterId(3),
                    ],
                ),
                implicit_uses: add_row.implicit_uses.clone(),
                implicit_defs: add_row.implicit_defs.clone(),
                clobbers: add_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let (mut func, env, keys, gpr64) =
            build_single_block_fn(target, 1, 3, insts, VirtualRegisterId(3));
        let contracts = Arc::make_mut(&mut func.contracts);
        contracts.virtual_registers[0].origin = VirtualRegisterOrigin::AbiTransport {
            instruction: SelectedInstructionId(0),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            byte_offset: 0,
        };
        contracts.virtual_registers[0].entry_fixed_view = Some(register_model::RegisterViewId(8));

        let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
        assert!(changed);
        // SelectedInstructionId(0) was folded away, so v0 must be re-anchored to a surviving inst.
        assert!(
            !func.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.id == SelectedInstructionId(0)),
            "expected original MaterializeI64(8) at inst 0 to be folded away"
        );
        selected_instructions::compaction::prune_dead_metadata(&mut func);
        selected_instructions::compaction::renumber_function(&mut func);
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }

    #[test]
    fn aegraph_merges_work_provenance_without_duplicate_sites() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use selected_instructions::SelectedInstructionProvenanceData;
        use semantic_vocabulary::OperationId;

        let op = OperationId::new(82).unwrap();
        let mut a = SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            operations: vec![op],
            values: vec![],
            edges: vec![],
            obligations: vec![],
            work: vec![WorkSettlement {
                site: PsiProvenance::Operation(op),
                units: 1,
            }],
        });
        let b = SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            operations: vec![op],
            values: vec![],
            edges: vec![],
            obligations: vec![],
            work: vec![WorkSettlement {
                site: PsiProvenance::Operation(op),
                units: 2,
            }],
        });
        merge_provenance_into(&mut a, &b);
        assert!(a.work_settles_only_claimed_sites());
        assert_eq!(a.as_data().work.len(), 1);
        assert_eq!(a.as_data().work[0].units, 3);
    }

    #[test]
    fn aegraph_treats_edge_transfer_argument_defs_as_barriers() {
        // In an `EdgeTransferContinuation` block, parallel copies are lowered
        // as a round of snapshot copies followed by a round of edge-transfer
        // argument copies:
        //   snap0 = CopyI64(v_new)
        //   snap1 = CopyI64(param0)   // last use of param0
        //   arg0  = CopyI64(snap0)    // edge arg -> param0 (same home!)
        //   arg1  = CopyI64(snap1)    // edge arg -> param1
        // `aegraph` must treat definitions of edge-transfer arguments (`arg0`,
        // `arg1`) as region barriers so it never collapses `snap0`/`snap1` into
        // `arg0 = CopyI64(v_new); arg1 = CopyI64(param0)`, which would make
        // `arg0` and `param0` interfere (`UnsupportedEdgeTransfer`).
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let jump_row = env.constraint(keys.jump).unwrap();
        let gpr64 = copy_row.operands[0].class;

        let mk_copy = |id: u32, src: u32, dst: u32| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::CopyI64,
            constraint: keys.copy_i64,
            operands: make_operands(copy_row, &[VirtualRegisterId(src), VirtualRegisterId(dst)]),
            implicit_uses: copy_row.implicit_uses.clone(),
            implicit_defs: copy_row.implicit_defs.clone(),
            clobbers: copy_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        };

        // v0: entry param (v_new)
        // v1: block param0 of block 0
        // v2: block param1 of block 0
        // v3: snap0 = CopyI64(v0)
        // v4: snap1 = CopyI64(v1)
        // v5: arg0  = CopyI64(v3)  -> transfers to v1
        // v6: arg1  = CopyI64(v4)  -> transfers to v2
        let insts = vec![
            mk_copy(0, 0, 3),
            mk_copy(1, 1, 4),
            mk_copy(2, 3, 5),
            mk_copy(3, 4, 6),
        ];
        let (mut func, env, keys, gpr64_actual) =
            build_single_block_fn(target, 3, 4, insts, VirtualRegisterId(6));
        assert_eq!(gpr64_actual, gpr64);

        let contracts = Arc::make_mut(&mut func.contracts);
        contracts.virtual_registers[1].origin = VirtualRegisterOrigin::BlockParameter {
            source_value: ValueId::new(10).unwrap(),
            block: SelectedBlockId(0),
            parameter_index: 0,
        };
        contracts.virtual_registers[2].origin = VirtualRegisterOrigin::BlockParameter {
            source_value: ValueId::new(11).unwrap(),
            block: SelectedBlockId(0),
            parameter_index: 1,
        };
        func.blocks[0].terminator = SelectedTerminator::Jump {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::Jump,
                constraint: keys.jump,
                operands: Vec::new(),
                implicit_uses: jump_row.implicit_uses.clone(),
                implicit_defs: jump_row.implicit_defs.clone(),
                clobbers: jump_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            successor: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::EdgeTransferContinuation,
                psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                block: SelectedBlockId(0),
                source_target: semantic_vocabulary::BlockId::new(1).unwrap(),
                bindings: vec![
                    selected_instructions::SelectedValueBinding {
                        semantic: target_vocabulary::ValueBinding {
                            parameter: ValueId::new(10).unwrap(),
                            argument: ValueId::new(20).unwrap(),
                            scalar_type: ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                            ),
                        },
                        transport: selected_instructions::SelectedValueTransport::Registers {
                            argument: VirtualRegisterId(5),
                            parameter: VirtualRegisterId(1),
                        },
                    },
                    selected_instructions::SelectedValueBinding {
                        semantic: target_vocabulary::ValueBinding {
                            parameter: ValueId::new(11).unwrap(),
                            argument: ValueId::new(10).unwrap(),
                            scalar_type: ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                            ),
                        },
                        transport: selected_instructions::SelectedValueTransport::Registers {
                            argument: VirtualRegisterId(6),
                            parameter: VirtualRegisterId(2),
                        },
                    },
                ],
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        };

        let _ = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);

        // `v5` (edge arg for `v1`) must still be defined strictly AFTER the
        // last use of `v1` so `v1` and `v5` never interfere.
        let last_use_v1 = func.blocks[0]
            .instructions
            .iter()
            .rposition(|inst| {
                inst.operands
                    .iter()
                    .any(|op| op.virtual_register == VirtualRegisterId(1) && op.access.reads())
            })
            .expect("v1 must still be read");
        let def_v5 = func.blocks[0]
            .instructions
            .iter()
            .position(|inst| {
                inst.operands
                    .iter()
                    .any(|op| op.virtual_register == VirtualRegisterId(5) && op.access.writes())
            })
            .expect("v5 must still be defined");
        assert!(
            last_use_v1 < def_v5,
            "edge-transfer argument v5 (pos {def_v5}) must not be defined before last use of target parameter v1 (pos {last_use_v1})"
        );
    }
}

thread_local! { static GRAPH_MACHINE: std::cell::Cell<Option<u64>> = const {std::cell::Cell::new(None)}; }
struct GraphScope(Option<u64>);
impl Drop for GraphScope {
    fn drop(&mut self) {
        GRAPH_MACHINE.set(self.0);
    }
}
fn graph_event(event: std::fmt::Arguments<'_>) {
    if let Some(machine) = GRAPH_MACHINE.get() {
        worker_budget::record_event(machine, event);
    }
}
