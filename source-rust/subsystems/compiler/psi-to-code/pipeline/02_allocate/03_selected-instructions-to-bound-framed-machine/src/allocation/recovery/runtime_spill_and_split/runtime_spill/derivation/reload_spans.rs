// Computes per-block shared-reload eligibility, unit-write crossing extensions, and span-close instruction indices.

use super::super::{RuntimeSpillSpanPolicy, surviving_home_exists};
use super::SparseBlockLists;
use super::constraints::SpillAccessConstraints;
use super::uses::VictimUses;
use crate::register_mask::RegisterMask;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterUnitId;
use selected_instructions::SelectedFunction;

pub(super) struct ReloadSpanPlan {
    pub shared_reload: Vec<bool>, // Indexed by block; true when unpinned uses can share a reload until a span close.
    pub span_closes: SparseBlockLists<usize>, // Instruction indices that terminate an open shared reload span.
    pub crossed_unit_write: bool, // True when `UnitWriteCrossing` extended at least one span across a class-unit write.
}

pub(super) fn plan_reload_spans(
    function: &SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    span_policy: RuntimeSpillSpanPolicy,
    constraints: &SpillAccessConstraints<'_>,
    scanned: &VictimUses<'_>,
) -> ReloadSpanPlan {
    let victim = scanned.victim;
    let flexible_uses = &scanned.flexible_uses;
    let use_blocks = &scanned.use_blocks;
    let structural_uses = &scanned.structural_uses;
    let use_positions = &scanned.use_positions;
    let redefinitions = &scanned.redefinitions;
    let address = constraints.address;
    let load = constraints.load;
    let store = constraints.store;
    let bits_conversion = &constraints.bits_conversion;
    let allow_shared = span_policy != RuntimeSpillSpanPolicy::PerUse;
    let any_flexible = allow_shared && flexible_uses.iter().any(|&flexible| flexible);
    if !any_flexible && redefinitions.is_empty() && structural_uses.is_empty() {
        return ReloadSpanPlan {
            shared_reload: vec![false; function.blocks.len()],
            span_closes: SparseBlockLists::empty(),
            crossed_unit_write: false,
        };
    }
    let mut implicit_use_units: Vec<RegisterUnitId> = Vec::new();
    let mut pinned_units: Vec<RegisterUnitId> = Vec::new();
    let mut base_excluded_mask = RegisterMask::EMPTY;
    let mut can_use_unit_mask = false;
    if any_flexible {
        // When every physical register unit ID fits in 0..256 (all x86-64 and
        // AArch64 targets), track excluded and class units in a single inline
        // bitmask instead of sorting and binary-searching unit `Vec`s.
        let model = environment.physical().model();
        can_use_unit_mask = model.views.iter().all(|view| {
            view.units
                .iter()
                .chain(&view.write_units)
                .all(|unit| (unit.0 as usize) < RegisterMask::CAPACITY)
        });
        let mut units_mask = RegisterMask::EMPTY;
        let mut views_mask = RegisterMask::EMPTY;
        let mut seen_units = Vec::new();
        let mut seen_views = Vec::new();
        let mut mark_unit = |unit: RegisterUnitId| {
            let idx = usize::from(unit.0);
            if idx < RegisterMask::CAPACITY {
                units_mask.set(idx);
            } else {
                if idx >= seen_units.len() {
                    seen_units.resize(idx + 1, false);
                }
                seen_units[idx] = true;
            }
        };
        let mut mark_view = |view: register_model::RegisterViewId| {
            let idx = usize::from(view.0);
            if idx < RegisterMask::CAPACITY {
                views_mask.set(idx);
            } else {
                if idx >= seen_views.len() {
                    seen_views.resize(idx + 1, false);
                }
                seen_views[idx] = true;
            }
        };
        for register in &function.virtual_registers {
            if let Some(view) = register.entry_fixed_view {
                mark_view(view);
            }
        }
        let mut block_units_mask = RegisterMask::EMPTY;
        let mut block_views_mask = RegisterMask::EMPTY;
        for block_index in 0..function.blocks.len() {
            if let Some((implicit_mask, _, _, fixed_mask, has_high_units, has_high_views)) =
                function.blocks.block_unit_masks(block_index)
                && !has_high_units
                && !has_high_views
            {
                block_units_mask |= RegisterMask::from_low(implicit_mask);
                block_views_mask |= RegisterMask::from_low(fixed_mask);
            } else if let Some((units, views)) = function
                .blocks
                .block_implicit_units_and_fixed_views(block_index)
            {
                for &unit in units {
                    mark_unit(unit);
                }
                for &view in views {
                    mark_view(view);
                }
            }
        }
        for &unit in address
            .implicit_uses
            .iter()
            .chain(&load.implicit_uses)
            .chain(&store.implicit_uses)
        {
            mark_unit(unit);
        }
        if let Some(conversion) = &bits_conversion {
            for &unit in conversion
                .to_bits
                .implicit_uses
                .iter()
                .chain(&conversion.from_bits.implicit_uses)
            {
                mark_unit(unit);
            }
        }
        units_mask |= block_units_mask;
        views_mask |= block_views_mask;
        can_use_unit_mask &= seen_units.is_empty();
        if can_use_unit_mask {
            let mut pinned_mask = RegisterMask::EMPTY;
            for bit in views_mask.iter_ones().map(usize::from) {
                if let Some(view) = model.views.get(bit) {
                    for &unit in view.units.iter().chain(&view.write_units) {
                        pinned_mask.set(usize::from(unit.0));
                    }
                }
            }
            for (idx, &seen) in seen_views.iter().enumerate() {
                if seen && let Some(view) = model.views.get(idx) {
                    for &unit in view.units.iter().chain(&view.write_units) {
                        pinned_mask.set(usize::from(unit.0));
                    }
                }
            }
            let mut reserved_mask = RegisterMask::EMPTY;
            for &unit in environment.reservations().reserved_units() {
                if (unit.0 as usize) < RegisterMask::CAPACITY {
                    reserved_mask.set(usize::from(unit.0));
                }
            }
            base_excluded_mask = units_mask | pinned_mask | reserved_mask;
        } else {
            for bit in units_mask.iter_ones() {
                implicit_use_units.push(RegisterUnitId(bit));
            }
            for (idx, &seen) in seen_units.iter().enumerate() {
                if seen && let Ok(id) = u16::try_from(idx) {
                    implicit_use_units.push(RegisterUnitId(id));
                }
            }
            let mut pinned_mask = RegisterMask::EMPTY;
            for bit in views_mask.iter_ones().map(usize::from) {
                if let Some(view) = model.views.get(bit) {
                    for &unit in view.units.iter().chain(&view.write_units) {
                        if (unit.0 as usize) < RegisterMask::CAPACITY {
                            pinned_mask.set(usize::from(unit.0));
                        } else {
                            pinned_units.push(unit);
                        }
                    }
                }
            }
            for bit in pinned_mask.iter_ones() {
                pinned_units.push(RegisterUnitId(bit));
            }
            for (idx, &seen) in seen_views.iter().enumerate() {
                if seen && let Some(view) = model.views.get(idx) {
                    for &unit in view.units.iter().chain(&view.write_units) {
                        pinned_units.push(unit);
                    }
                }
            }
            pinned_units.sort_unstable();
            pinned_units.dedup();
        }
    }
    let mut class_units_mask = RegisterMask::EMPTY;
    let mut class_units_high: Vec<RegisterUnitId> = Vec::new();
    let mut class_units_fit_mask = true;
    let mut surviving_base_view_masks: Vec<RegisterMask> = Vec::new();
    {
        let physical = environment.physical().model();
        if let Some(row) = physical.classes.iter().find(|row| row.id == victim.class) {
            for view_id in &row.views {
                if let Some(view) = physical.views.get(usize::from(view_id.0))
                    && view.id == *view_id
                    && view.allocatable
                {
                    let mut view_mask = RegisterMask::EMPTY;
                    for &unit in view.units.iter().chain(&view.write_units) {
                        if (unit.0 as usize) < RegisterMask::CAPACITY {
                            view_mask.set(usize::from(unit.0));
                        } else {
                            class_units_fit_mask = false;
                            class_units_high.push(unit);
                        }
                    }
                    class_units_mask |= view_mask;
                    if any_flexible
                        && can_use_unit_mask
                        && !view_mask.intersects(base_excluded_mask)
                    {
                        surviving_base_view_masks.push(view_mask);
                    }
                }
            }
        }
    }
    if !class_units_fit_mask && class_units_high.len() > 1 {
        class_units_high.sort_unstable();
        class_units_high.dedup();
    }
    let base_surviving_home = any_flexible
        && if can_use_unit_mask {
            !surviving_base_view_masks.is_empty()
        } else {
            surviving_home_exists(
                environment,
                victim.class,
                &implicit_use_units,
                &pinned_units,
                &[],
            )
        };
    let shared_reload: Vec<bool> = flexible_uses
        .iter()
        .map(|&flexible| flexible && base_surviving_home)
        .collect();
    let writes_class_unit = |instruction: &selected_instructions::SelectedInstruction| -> bool {
        instruction
            .clobbers
            .iter()
            .chain(&instruction.implicit_defs)
            .any(|unit| {
                let idx = usize::from(unit.0);
                if idx < RegisterMask::CAPACITY {
                    class_units_mask.contains(idx)
                } else {
                    !class_units_fit_mask && class_units_high.binary_search(unit).is_ok()
                }
            })
    };
    let mut crossed_unit_writes: SparseBlockLists<usize> = SparseBlockLists::empty();
    if span_policy == RuntimeSpillSpanPolicy::UnitWriteCrossing && base_surviving_home {
        let mut written: Vec<RegisterUnitId> = Vec::new();
        let mut trial: Vec<RegisterUnitId> = Vec::new();
        for &block_index in use_blocks {
            if !shared_reload[block_index] {
                continue;
            }
            let block = &function.blocks[block_index];
            let has_structural = structural_uses
                .iter()
                .any(|pending| pending.block == block_index);
            let unpinned = &use_positions[block_index].unpinned;
            let block_redefs = redefinitions.block_slice(block_index);
            let first_unpinned = unpinned.first().copied();
            let last_unpinned = unpinned.last().copied();
            let mut open = false;
            let mut written_mask = RegisterMask::EMPTY;
            written.clear();
            let mut unpinned_cursor = 0usize;
            let mut redef_cursor = 0usize;
            let crossed_block_start = crossed_unit_writes.begin_block();
            if let Some(start_idx) = first_unpinned {
                for (offset, instruction) in block.instructions[start_idx..].iter().enumerate() {
                    let index = start_idx + offset;
                    if !has_structural && last_unpinned.is_none_or(|last| index >= last) {
                        break;
                    }
                    if advance_contains(unpinned, &mut unpinned_cursor, index) {
                        open = true;
                    }
                    if advance_contains(block_redefs, &mut redef_cursor, index) {
                        open = false;
                        written_mask = RegisterMask::EMPTY;
                        written.clear();
                        continue;
                    }
                    if !open || !writes_class_unit(instruction) {
                        continue;
                    }
                    if can_use_unit_mask {
                        let mut trial_mask = written_mask;
                        for &unit in instruction
                            .clobbers
                            .iter()
                            .chain(&instruction.implicit_defs)
                        {
                            if (unit.0 as usize) < RegisterMask::CAPACITY {
                                trial_mask.set(usize::from(unit.0));
                            }
                        }
                        if surviving_base_view_masks
                            .iter()
                            .any(|&view_mask| !view_mask.intersects(trial_mask))
                        {
                            written_mask = trial_mask;
                            crossed_unit_writes.push_item(index);
                        } else {
                            open = false;
                            written_mask = RegisterMask::EMPTY;
                        }
                    } else {
                        trial.clear();
                        trial.extend_from_slice(&written);
                        trial.extend(instruction.clobbers.iter().copied());
                        trial.extend(instruction.implicit_defs.iter().copied());
                        trial.sort_unstable();
                        trial.dedup();
                        if surviving_home_exists(
                            environment,
                            victim.class,
                            &implicit_use_units,
                            &pinned_units,
                            &trial,
                        ) {
                            std::mem::swap(&mut written, &mut trial);
                            crossed_unit_writes.push_item(index);
                        } else {
                            open = false;
                            written.clear();
                        }
                    }
                }
            }
            crossed_unit_writes.finish_block(block_index, crossed_block_start);
        }
    }
    let crossed_unit_write = !crossed_unit_writes.is_empty();
    let mut span_closes: SparseBlockLists<usize> = SparseBlockLists::empty();
    for &block_index in use_blocks {
        let block_redefs = redefinitions.block_slice(block_index);
        if !shared_reload[block_index]
            && block_redefs.is_empty()
            && !structural_uses
                .iter()
                .any(|pending| pending.block == block_index)
        {
            continue;
        }
        let block = &function.blocks[block_index];
        let crossed = crossed_unit_writes.block_slice(block_index);
        let closes_block_start = span_closes.begin_block();
        if let Some(writers) = function.blocks.block_unit_writer_indices(block_index) {
            let had_redefs = !block_redefs.is_empty();
            span_closes.extend_from_slice(block_redefs);
            let mut crossed_cursor = 0usize;
            for &index in writers {
                if !advance_contains(crossed, &mut crossed_cursor, index)
                    && block
                        .instructions
                        .get(index)
                        .is_some_and(&writes_class_unit)
                {
                    span_closes.push_item(index);
                }
            }
            if had_redefs {
                span_closes.finish_block_sorted_dedup(block_index, closes_block_start);
            } else {
                span_closes.finish_block(block_index, closes_block_start);
            }
        } else {
            let mut redef_cursor = 0usize;
            let mut crossed_cursor = 0usize;
            for (index, instruction) in block.instructions.iter().enumerate() {
                let is_redef = advance_contains(block_redefs, &mut redef_cursor, index);
                let is_crossed = advance_contains(crossed, &mut crossed_cursor, index);
                if is_redef || (!is_crossed && writes_class_unit(instruction)) {
                    span_closes.push_item(index);
                }
            }
            span_closes.finish_block(block_index, closes_block_start);
        }
    }
    ReloadSpanPlan {
        shared_reload,
        span_closes,
        crossed_unit_write,
    }
}

#[inline]
fn advance_contains(sorted: &[usize], cursor: &mut usize, target: usize) -> bool {
    while *cursor < sorted.len() && sorted[*cursor] < target {
        *cursor += 1;
    }
    sorted.get(*cursor).copied() == Some(target)
}

#[cfg(test)]
mod cursor_tests {
    use super::advance_contains;

    #[test]
    fn monotone_cursor_matches_sorted_membership_across_gaps_and_duplicates() {
        let sorted = [2usize, 4, 4, 7, 10];
        let mut cursor = 0usize;
        let expected = [
            false, false, true, false, true, false, false, true, false, false, true, false,
        ];
        for (index, &want) in expected.iter().enumerate() {
            assert_eq!(advance_contains(&sorted, &mut cursor, index), want);
        }
        let mut empty_cursor = 0usize;
        assert!(!advance_contains(&[], &mut empty_cursor, 0));
    }

    #[test]
    fn sparse_high_virtual_register_ids_do_not_panic_or_skip_entry_fixed_views() {
        use super::super::super::{
            RuntimeSpillSpanPolicy, SpillWidth, VictimLineage, slot::BlockUsePositions,
        };
        use super::super::SparseBlockLists;
        use super::super::constraints::verify_spill_constraints;
        use super::super::uses::VictimUses;
        use super::plan_reload_spans;
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedFunction,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedTerminator, VirtualRegister, VirtualRegisterId,
            VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
        };
        use std::sync::Arc;
        use target::NativeTarget;

        let target = NativeTarget::linux_x64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        // Pin every allocatable GPR view except one, putting a sparse high ID (`300`)
        // before the last `entry_fixed_view` register so the old slice-indexing shortcut
        // would panic (`300 > len`) or skip the trailing pinned register.
        let model = env.physical().model();
        let reserved = env.reservations().reserved_units();
        let gpr_views: Vec<_> = model
            .classes
            .iter()
            .find(|c| c.id == gpr_class)
            .unwrap()
            .views
            .iter()
            .copied()
            .filter(|&vid| {
                model.views.get(usize::from(vid.0)).is_some_and(|view| {
                    view.id == vid
                        && view.allocatable
                        && view
                            .units
                            .iter()
                            .chain(&view.write_units)
                            .all(|unit| !reserved.contains(unit))
                })
            })
            .collect();
        assert!(gpr_views.len() >= 2);

        let victim = VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: i64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let mut vregs = vec![victim.clone()];
        // Put a sparse unpinned vreg with ID 300 BEFORE the last pinned entry view.
        for (idx, &view_id) in gpr_views[..gpr_views.len() - 1].iter().enumerate() {
            vregs.push(VirtualRegister {
                id: VirtualRegisterId((idx + 1) as u32),
                scalar_type: i64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new((idx + 2) as u64).unwrap(),
                    parameter_index: idx + 1,
                },
                definition_site: None,
                entry_fixed_view: Some(view_id),
            });
        }
        vregs.push(VirtualRegister {
            id: VirtualRegisterId(300),
            scalar_type: i64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(301).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        let last_view = *gpr_views.last().unwrap();
        vregs.push(VirtualRegister {
            id: VirtualRegisterId(301),
            scalar_type: i64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(302).unwrap(),
                parameter_index: 301,
            },
            definition_site: None,
            entry_fixed_view: Some(last_view),
        });

        let ret_row = env.constraint(keys.return_unit).unwrap();
        let ret_inst = SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: ret_row.key,
            operands: Vec::new(),
            implicit_uses: ret_row.implicit_uses.clone(),
            implicit_defs: ret_row.implicit_defs.clone(),
            clobbers: ret_row.clobbers.clone(),
            provenance: Default::default(),
        };
        let mut clobber_inst = crate::allocation::rewrites::instruction(
            SelectedInstructionId(0),
            SelectedInstructionKind::CopyI64,
            env.constraint(keys.copy_i64).unwrap(),
            &[VirtualRegisterId(0), VirtualRegisterId(300)],
        );
        // Include a unit >= 256 alongside clobbering the sole unpinned view's unit so the
        // UnitWriteCrossing check must stay on the populated bitmask path rather than
        // falling back to empty Vecs.
        let last_view_unit = model.views[usize::from(last_view.0)].units[0];
        clobber_inst.clobbers = vec![last_view_unit, register_model::RegisterUnitId(300)];

        let make_fn = |virtual_registers: Vec<VirtualRegister>| SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![clobber_inst.clone(), clobber_inst.clone()],
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst.clone(),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };
        let function = make_fn(vregs.clone());
        let constraints = verify_spill_constraints(&env, &victim, SpillWidth::Word, false).unwrap();
        let scanned = VictimUses {
            victim: &victim,
            lineage: VictimLineage::Scalar(ValueId::new(1).unwrap()),
            width: SpillWidth::Word,
            scalar_float_scratch_def: false,
            block_index: 0,
            has_pre_origin_use_in_def_block: false,
            definitions: Vec::new(),
            self_pass_edges: Vec::new(),
            structural_uses: Vec::new(),
            resident_bindings: Vec::new(),
            uses: 2,
            use_blocks: vec![0],
            flexible_uses: vec![true],
            use_positions: vec![BlockUsePositions {
                unpinned: vec![0, 1],
                ..Default::default()
            }],
            retained_uses: Vec::new(),
            dedicated_tie_uses: SparseBlockLists::empty(),
            redefinitions: SparseBlockLists::empty(),
            register_instruction_spans: Vec::new(),
        };

        // Every allocatable GPR view is pinned (including `last_view` after ID 300), so no
        // surviving home exists and `shared_reload[0]` must be false without panicking.
        let plan_all_pinned = plan_reload_spans(
            &function,
            &env,
            RuntimeSpillSpanPolicy::UnitWriteCrossing,
            &constraints,
            &scanned,
        );
        assert!(!plan_all_pinned.shared_reload[0]);

        // Unpin `last_view`: now `last_view` is the sole surviving home, so `shared_reload[0]`
        // becomes true, and clobbering `last_view_unit` + high unit `300` must NOT cross
        // (must close the span instead of falling back to empty `pinned_units`).
        vregs.pop();
        let one_free = make_fn(vregs);
        let plan_one_free = plan_reload_spans(
            &one_free,
            &env,
            RuntimeSpillSpanPolicy::UnitWriteCrossing,
            &constraints,
            &scanned,
        );
        assert!(plan_one_free.shared_reload[0]);
        assert!(!plan_one_free.crossed_unit_write);
    }
}
