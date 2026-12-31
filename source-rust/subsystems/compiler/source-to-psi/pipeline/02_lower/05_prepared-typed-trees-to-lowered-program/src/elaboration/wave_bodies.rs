// Parallel wave-chunked `WaveBodySlab` packing, incremental dirty-wave sync,
// and slab-aware read helpers for Stage 05 (`W2A`).
//
// Each `MACHINE_WAVE` (256-machine) slice of `TerminalModule::machines` packs
// independently into one `Arc<WaveBodySlab>` indexed by `wave_index as u32`,
// yielding deterministic `WaveBodyTable` spans regardless of worker count.
// `sync_wave_body_slots` rebuilds only the waves containing mutated machines
// while preserving untouched waves via O(1) `Arc::clone`.

use std::borrow::Cow;
use std::sync::Arc;

use terminal_psi::machines::{MachineBodySpan, WaveBodyBuilder, WaveBodySlab, WaveBodyTable};
use terminal_psi::{Block, TerminalMachine, TerminalModule};

fn build_wave_slab(
    wave_index: u32,
    machines: &[TerminalMachine],
) -> (Arc<WaveBodySlab>, Vec<MachineBodySpan>) {
    let mut builder = WaveBodyBuilder::new(wave_index);
    let mut spans = Vec::with_capacity(machines.len());
    for machine in machines {
        spans.push(builder.push_blocks(&machine.blocks));
    }
    (Arc::new(builder.finish()), spans)
}

/// Pack every machine body in `module` into wave-chunked [`WaveBodySlab`]s
/// (`MACHINE_WAVE` machines per slab) and install the resulting
/// [`WaveBodyTable`] on `module.wave_bodies`.
///
/// Leaves `TerminalMachine::blocks` intact so callers still migrating off
/// `SlabRange<Block>` can operate during the Wave 2 transition.
pub fn pack_module_wave_bodies(module: &mut TerminalModule, parallel: bool) {
    let machine_count = module.machines.len();
    if machine_count == 0 {
        module.wave_bodies = WaveBodyTable::new();
        return;
    }
    let chunk = crate::MACHINE_WAVE;
    let wave_results: Vec<(Arc<WaveBodySlab>, Vec<MachineBodySpan>)> =
        if parallel && machine_count > chunk {
            use worker_budget::prelude::*;
            module
                .machines
                .par_chunks(chunk)
                .enumerate()
                .map(|(wave_index, slice)| {
                    build_wave_slab(
                        u32::try_from(wave_index).expect("wave index fits in u32"),
                        slice,
                    )
                })
                .collect()
        } else {
            module
                .machines
                .chunks(chunk)
                .enumerate()
                .map(|(wave_index, slice)| {
                    build_wave_slab(
                        u32::try_from(wave_index).expect("wave index fits in u32"),
                        slice,
                    )
                })
                .collect()
        };
    let mut slabs = Vec::with_capacity(wave_results.len());
    let mut spans = Vec::with_capacity(machine_count);
    for (slab, wave_spans) in wave_results {
        slabs.push(slab);
        spans.extend(wave_spans);
    }
    module.wave_bodies = WaveBodyTable::from_parts(slabs, spans);
}

/// Pack every machine body in `module` into wave-chunked [`WaveBodySlab`]s and
/// clear `TerminalMachine::blocks` on every machine so only the flat slabs
/// remain resident.
pub fn pack_module_wave_bodies_and_clear_blocks(module: &mut TerminalModule, parallel: bool) {
    pack_module_wave_bodies(module, parallel);
    let chunk = crate::MACHINE_WAVE;
    if parallel && module.machines.len() > chunk {
        use worker_budget::prelude::*;
        module.machines.par_chunks_mut(chunk).for_each(|slice| {
            for machine in slice {
                machine.blocks = Default::default();
            }
        });
    } else {
        for machine in &mut module.machines {
            machine.blocks = Default::default();
        }
    }
}

/// Incrementally refresh `module.wave_bodies` for `dirty_slots` whose
/// `TerminalMachine::blocks` were mutated after initial packing.
///
/// Rebuilds only the `MACHINE_WAVE`-sized waves containing at least one slot
/// in `dirty_slots` while retaining every untouched wave's `Arc<WaveBodySlab>`
/// by O(1) reference-count clone. No-op when `module.wave_bodies` is empty or
/// `dirty_slots` is empty; falls back to a full [`pack_module_wave_bodies`] if
/// the machine count changed.
pub fn sync_wave_body_slots(module: &mut TerminalModule, dirty_slots: &[usize], parallel: bool) {
    if module.wave_bodies.is_empty() || dirty_slots.is_empty() {
        return;
    }
    let machine_count = module.machines.len();
    let chunk = crate::MACHINE_WAVE;
    let expected_waves = machine_count.div_ceil(chunk);
    if module.wave_bodies.spans().len() != machine_count
        || module.wave_bodies.slabs().len() != expected_waves
    {
        pack_module_wave_bodies(module, parallel);
        return;
    }
    let mut dirty_waves: Vec<usize> = dirty_slots
        .iter()
        .copied()
        .filter(|&slot| slot < machine_count)
        .map(|slot| slot / chunk)
        .collect();
    if dirty_waves.is_empty() {
        return;
    }
    dirty_waves.sort_unstable();
    dirty_waves.dedup();

    let rebuilt: Vec<(usize, Arc<WaveBodySlab>, Vec<MachineBodySpan>)> =
        if parallel && dirty_waves.len() > 1 {
            use worker_budget::prelude::*;
            dirty_waves
                .par_iter()
                .map(|&wave_index| {
                    let start = wave_index * chunk;
                    let end = (start + chunk).min(machine_count);
                    let (slab, wave_spans) = build_wave_slab(
                        u32::try_from(wave_index).expect("wave index fits in u32"),
                        &module.machines[start..end],
                    );
                    (wave_index, slab, wave_spans)
                })
                .collect()
        } else {
            dirty_waves
                .iter()
                .map(|&wave_index| {
                    let start = wave_index * chunk;
                    let end = (start + chunk).min(machine_count);
                    let (slab, wave_spans) = build_wave_slab(
                        u32::try_from(wave_index).expect("wave index fits in u32"),
                        &module.machines[start..end],
                    );
                    (wave_index, slab, wave_spans)
                })
                .collect()
        };

    let mut slabs: Vec<Arc<WaveBodySlab>> = module.wave_bodies.slabs().to_vec();
    let mut spans: Vec<MachineBodySpan> = module.wave_bodies.spans().to_vec();
    for (wave_index, slab, wave_spans) in rebuilt {
        slabs[wave_index] = slab;
        let start = wave_index * chunk;
        spans[start..start + wave_spans.len()].copy_from_slice(&wave_spans);
    }
    module.wave_bodies = WaveBodyTable::from_parts(slabs, spans);
}

/// Number of lowered blocks in `module.machines[slot]`, reading from
/// `module.wave_bodies` when attached and falling back to `machine.blocks`.
#[inline]
pub(crate) fn machine_block_count(module: &TerminalModule, slot: usize) -> usize {
    if !module.wave_bodies.is_empty() {
        module
            .machine_body_span(slot)
            .map_or(0, |span| span.blocks_len as usize)
    } else {
        module.machines[slot].blocks.len()
    }
}

/// Borrow `module.machines[slot].blocks` when `wave_bodies` is absent, or
/// materialize the machine's blocks from `module.wave_bodies` when attached.
#[inline]
pub(crate) fn machine_blocks_cow<'a>(module: &'a TerminalModule, slot: usize) -> Cow<'a, [Block]> {
    if !module.wave_bodies.is_empty() {
        Cow::Owned(
            module
                .wave_bodies
                .materialize_blocks(slot)
                .unwrap_or_default(),
        )
    } else {
        Cow::Borrowed(&module.machines[slot].blocks)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        BlockId, ContractId, EdgeId, MachineId, OperationId, ScalarType, ValueId,
    };
    use terminal_psi::{
        Block, MachineContract, Operation, OperationKind, OperationResult, TerminalMachine,
        Terminator, ValueDeclaration,
    };

    fn sample_machine(raw: u64, value: u64) -> TerminalMachine {
        let block_id = BlockId::new(1).expect("block id");
        let op_id = OperationId::new(1).expect("op id");
        let val_id = ValueId::new(1).expect("val id");
        let mut machine = TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: Default::default(),
            assembly_verbatim: false,
            id: MachineId::new(raw).expect("machine id"),
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block_id,
            blocks: Default::default(),
            contract: MachineContract::empty(ContractId::new(raw).expect("contract id")),
        };
        machine.blocks = vec![Block {
            id: block_id,
            parameters: Default::default(),
            structural_parameters: Default::default(),
            erased_scalar_formals: Default::default(),
            erased_proof_formals: Default::default(),
            assembly_exit: None,
            operations: vec![Operation {
                id: op_id,
                result: OperationResult::Scalar(ValueDeclaration {
                    id: val_id,
                    scalar_type: ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            64,
                        )
                        .expect("u64"),
                    ),
                    qualifications: Default::default(),
                    secrecy: semantic_vocabulary::ScalarSecrecy::Public,
                }),
                kind: OperationKind::IntegerConstant {
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(value)),
                },
                static_reach_binding: None,
                required_contract: None,
                suspension_crossing: None,
            }]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(1).expect("edge id"),
                value: val_id,
                cleanup_actions: Default::default(),
            },
        }]
        .into();
        machine
    }

    #[test]
    fn pack_module_wave_bodies_serial_and_parallel_match_bit_for_bit() {
        let mut serial = TerminalModule::declarations();
        for idx in 1..=600u64 {
            serial.machines.push(sample_machine(idx, idx * 7));
        }
        let mut parallel = serial.clone();

        pack_module_wave_bodies(&mut serial, false);
        pack_module_wave_bodies(&mut parallel, true);

        assert_eq!(serial.wave_bodies.slabs().len(), 3);
        assert_eq!(serial.wave_bodies, parallel.wave_bodies);
        for slot in 0..serial.machines.len() {
            assert_eq!(
                serial.wave_bodies.materialize_blocks(slot).as_deref(),
                Some(serial.machines[slot].blocks.as_slice()),
                "slot {slot} materialized blocks must match original"
            );
            assert_eq!(machine_block_count(&serial, slot), 1);
        }
    }

    #[test]
    fn sync_wave_body_slots_rebuilds_only_dirty_waves_and_preserves_untouched_arcs() {
        let mut module = TerminalModule::declarations();
        for idx in 1..=600u64 {
            module.machines.push(sample_machine(idx, idx));
        }
        pack_module_wave_bodies(&mut module, true);
        let wave0_before = Arc::clone(&module.wave_bodies.slabs()[0]);
        let wave1_before = Arc::clone(&module.wave_bodies.slabs()[1]);
        let wave2_before = Arc::clone(&module.wave_bodies.slabs()[2]);

        // Mutate one machine in wave 1 (slot 300).
        module.machines[300].blocks[0].operations[0].kind = OperationKind::IntegerConstant {
            value: semantic_vocabulary::IntegerValue::Unsigned(999_999),
        };
        sync_wave_body_slots(&mut module, &[300], true);

        assert!(Arc::ptr_eq(&wave0_before, &module.wave_bodies.slabs()[0]));
        assert!(!Arc::ptr_eq(&wave1_before, &module.wave_bodies.slabs()[1]));
        assert!(Arc::ptr_eq(&wave2_before, &module.wave_bodies.slabs()[2]));
        assert_eq!(
            module.wave_bodies.materialize_blocks(300).as_deref(),
            Some(module.machines[300].blocks.as_slice())
        );
    }

    #[test]
    fn stage05_readers_match_after_pack_and_clear_blocks() {
        let mut blocks_module = TerminalModule::declarations();
        for idx in 1..=12u64 {
            blocks_module.machines.push(sample_machine(idx, idx * 3));
        }
        let mut slab_module = blocks_module.clone();
        pack_module_wave_bodies_and_clear_blocks(&mut slab_module, true);
        assert!(slab_module.machines.iter().all(|m| m.blocks.is_empty()));

        for slot in 0..blocks_module.machines.len() {
            assert_eq!(
                machine_block_count(&blocks_module, slot),
                machine_block_count(&slab_module, slot)
            );
            assert!(slab_module.machine_has_body(slot));
            assert_eq!(
                machine_blocks_cow(&blocks_module, slot).as_ref(),
                machine_blocks_cow(&slab_module, slot).as_ref()
            );
        }

        let tables = terminal_check_tables::CheckTables::default();
        let mut generic_blocks = Vec::new();
        let mut generic_slab = Vec::new();
        let _ = crate::lower::publish_write_frames(
            &mut blocks_module,
            &tables,
            &[],
            &mut generic_blocks,
            None,
            crate::lower::WriteFrameDirty {
                local_only: &[],
                summary_changed: &[],
                cleanup_only_local: false,
                finished_slots: &[],
                spliced_contract_updates: &[],
            },
        )
        .expect("blocks publish_write_frames");
        let _ = crate::lower::publish_write_frames(
            &mut slab_module,
            &tables,
            &[],
            &mut generic_slab,
            None,
            crate::lower::WriteFrameDirty {
                local_only: &[],
                summary_changed: &[],
                cleanup_only_local: false,
                finished_slots: &[],
                spliced_contract_updates: &[],
            },
        )
        .expect("slab publish_write_frames");
        for (left, right) in blocks_module
            .machines
            .iter()
            .zip(slab_module.machines.iter())
        {
            assert_eq!(left.contract, right.contract);
        }
    }
}
