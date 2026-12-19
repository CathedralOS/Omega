// Orchestrate whole-function `aegraph` optimization: compute per-vreg def/use/barrier tables, partition blocks into maximal pure regions, run optional single-producer lookback folds, and resync virtual-register origin anchors after rewrites.

use super::admission::is_pure_aegraph_inst;
#[cfg(feature = "dag-profile")]
use super::dag_profile;
use super::dp_extract::TargetCostModel;
use super::egraph;
use super::emit_rows::{EmitRows, integer_value_to_u64};
use super::entry_ranges::EntryRanges;
use super::liveness::LiveImplicitUnits;
use super::region::{RegionScratch, optimize_pure_region};
#[cfg(feature = "dag-trial")]
use super::trial;
use super::visibility;
use super::vreg_ranges::{known_flag_outcome_from_compare, propagate_function_vreg_ranges};
#[cfg(feature = "dag-bytes")]
use super::{byte_capture, byte_sites};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterOperandAccess};
use selected_instructions::compaction::{EdgeRegister, successor_registers};
use selected_instructions::{
    SelectedConstraintKeys, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, VirtualRegister, VirtualRegisterOrigin, terminator_instruction,
    terminator_successors,
};
use target::Architecture;

pub(super) fn optimize_graph_body(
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
                        Some(existing) => {
                            if is_vec128[idx] {
                                egraph::refine_unknown_vector_lane_range(existing, range)
                            } else {
                                egraph::refine_word_range(existing, range)
                            }
                        }
                        None => range,
                    });
                }
            }
        }
    }

    // Forward single-def SSA interval propagation across blocks and pure-region
    // barriers so loop bodies and multi-region blocks preserve proved scalar and
    // SIMD lane ranges on `External` / `ExternalVec` leaves.
    propagate_function_vreg_ranges(function, &def_count, &is_vec128, &mut entry_ranges);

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
                    Some(existing) => Some(if is_vec128[index] {
                        egraph::refine_unknown_vector_lane_range(existing, bound)
                    } else {
                        egraph::refine_word_range(existing, bound)
                    }),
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

thread_local! { static GRAPH_MACHINE: std::cell::Cell<Option<u64>> = const {std::cell::Cell::new(None)}; }
struct GraphScope(Option<u64>);
impl Drop for GraphScope {
    fn drop(&mut self) {
        GRAPH_MACHINE.set(self.0);
    }
}
pub(super) fn graph_event(event: std::fmt::Arguments<'_>) {
    if let Some(machine) = GRAPH_MACHINE.get() {
        worker_budget::record_event(machine, event);
    }
}
