//! Slice loops can carry a descriptor length and a proved ranking expression
//! in addition to their unsigned compare. Only a read of the same immutable
//! descriptor may supply the bound. The element borrow can change its data,
//! but cannot replace the descriptor or alter its extent.

use super::*;
use selected_instructions::{SelectedInstructionKind as Kind, SelectedStructuralTransport};

pub(super) fn header_test<'block>(
    function: &SelectedFunction,
    header: &'block SelectedBlock,
) -> Option<(
    VirtualRegisterId,
    LoopLimit,
    &'block SelectedSuccessor,
    VirtualRegisterId,
)> {
    let (compare, setup) = header.instructions.split_last()?;
    if compare.kind != Kind::CompareI64 {
        return None;
    }
    let (index, limit @ LoopLimit::Register(end), edge) = match_header_branch(header, setup.len())?
    else {
        return None;
    };
    let load = match setup {
        [rank] if matches!(rank.kind, Kind::ExactSubtractI64 { .. }) => {
            // Descriptor cleanup can leave both the extent and the base
            // in entry registers. Reject another definition or edge write.
            if !dead_rank(function, rank, end, index) || !unique_entry_definition(function, end) {
                return None;
            }
            function
                .blocks
                .iter()
                .find(|block| block.id == function.entry_block)?
                .instructions
                .iter()
                .find(|row| row.vreg_defs().any(|reg| reg == end))?
        }
        [load] => load,
        [load, rank] if dead_rank(function, rank, end, index) => load,
        _ => return None,
    };
    let [input, result] = load.operands.as_slice() else {
        return None;
    };
    let descriptor = input.virtual_register;
    if descriptor == index
        || descriptor == end
        || index == end
        || result.virtual_register != end
        || !length_load(load, descriptor)
    {
        return None;
    }
    Some((index, limit, edge, descriptor))
}

fn unique_entry_definition(function: &SelectedFunction, register: VirtualRegisterId) -> bool {
    function
        .instructions_and_terminators()
        .flat_map(SelectedInstruction::vreg_defs)
        .filter(|defined| *defined == register)
        .count()
        == 1
        && function.blocks.iter().all(|block| {
            terminator_successors(&block.terminator)
                .into_iter()
                .all(|edge| {
                    let mut carried = false;
                    selected_instructions::compaction::successor_registers(edge, |_, operand| {
                        carried |= operand == register;
                    });
                    !carried
                })
        })
}

fn length_load(load: &SelectedInstruction, descriptor: VirtualRegisterId) -> bool {
    load.kind == (Kind::Load64 { byte_offset: 8 })
        && load.vreg_uses().eq([descriptor])
        && load.vreg_defs().count() == 1
        && !load.provenance.has_any_obligations()
        && load.provenance.work_settles_only_claimed_sites()
}

fn used_outside(
    function: &SelectedFunction,
    register: VirtualRegisterId,
    allowed: Option<SelectedInstructionId>,
) -> bool {
    function.instructions_and_terminators().any(|instruction| {
        Some(instruction.id) != allowed && instruction.vreg_uses().any(|used| used == register)
    }) || function.blocks.iter().any(|block| {
        terminator_successors(&block.terminator)
            .into_iter()
            .any(|edge| {
                let mut used = false;
                selected_instructions::compaction::successor_registers(edge, |_, operand| {
                    used |= operand == register;
                });
                used
            })
    })
}

// ExactSubtract carries its accepted fact. A checked/trapping subtraction,
// an unrelated obligation, or any consumer of the rank keeps the scalar loop.
pub(super) fn dead_rank(
    function: &SelectedFunction,
    rank: &SelectedInstruction,
    length: VirtualRegisterId,
    index: VirtualRegisterId,
) -> bool {
    let Kind::ExactSubtractI64 { obligation, .. } = rank.kind else {
        return false;
    };
    let Some(result) = rank.vreg_defs().next() else {
        return false;
    };
    rank.vreg_uses().eq([length, index])
        && rank.vreg_defs().eq([result])
        && rank.provenance.obligations_slice() == [obligation]
        && rank.provenance.inlined_obligations().is_empty()
        && rank.provenance.work_settles_only_claimed_sites()
        && !used_outside(function, result, None)
}

pub(super) fn backedge_rank(
    function: &SelectedFunction,
    load: &SelectedInstruction,
    rank: &SelectedInstruction,
    descriptor: VirtualRegisterId,
    next_index: VirtualRegisterId,
) -> Option<()> {
    let length = load.vreg_defs().next()?;
    (length_load(load, descriptor)
        && !used_outside(function, length, Some(rank.id))
        && dead_rank(function, rank, length, next_index))
    .then_some(())
}

// The scalar fallback retains the evidence for address formation and
// iteration. Only the unit-stride address and induction cases handled by
// the symbolic walk can carry obligations on the packed path.
pub(super) fn preserves_evidence(instruction: &SelectedInstruction) -> bool {
    let provenance = &instruction.provenance;
    if !provenance.work_settles_only_claimed_sites() || !provenance.inlined_obligations().is_empty()
    {
        return false;
    }
    if let Kind::ExactAddI64Immediate { obligation, .. }
    | Kind::ExactSubtractI64 { obligation, .. } = instruction.kind
    {
        return provenance.obligations_slice() == [obligation];
    }
    provenance.obligations_slice().is_empty()
        || (provenance.obligations_slice().len() == 1
            && matches!(
                instruction.kind,
                Kind::ByteViewAddress | Kind::AddShiftedLeftI64 { .. }
            ))
}

pub(super) fn local_edge(edge: &SelectedSuccessor) -> bool {
    work_claims_own_edge(edge)
        && edge.structural_bindings.iter().all(|binding| {
            matches!(
                binding.transport,
                SelectedStructuralTransport::Unused
                    | SelectedStructuralTransport::ScalarReference {
                        destination: LocalStorageSlotId::StructuralBlockParameter { .. },
                        ..
                    }
            )
        })
}

pub(super) fn data_place(
    function: &SelectedFunction,
    structural: &target_vocabulary::LegalizedStructuralContract,
    places: &MemoryPlaceIndex,
    base: BasePointerSource,
) -> Option<PlaceId> {
    match base {
        BasePointerSource::Descriptor { desc_vreg } => {
            descriptor_place(function, structural, places, desc_vreg)
        }
        BasePointerSource::Direct { ptr_vreg } => {
            let (instruction, descriptor) = places.copy_or_load0_def(function, ptr_vreg)?;
            let entry = function
                .blocks
                .iter()
                .find(|block| block.id == function.entry_block)?;
            let load = entry
                .instructions
                .iter()
                .find(|row| row.id == instruction)?;
            if load.kind != (Kind::Load64 { byte_offset: 0 }) {
                return None;
            }
            places.view_data_parameter(function, structural, descriptor)
        }
        BasePointerSource::Field { .. } => None,
    }
}

// Some ABIs pass the two words in registers. Selection assembles those
// parameters in their own entry slot. Require the actual entry address and
// the matching declaration, not the provenance of an arbitrary field load.
pub(super) fn descriptor_place(
    function: &SelectedFunction,
    structural: &target_vocabulary::LegalizedStructuralContract,
    places: &MemoryPlaceIndex,
    descriptor: VirtualRegisterId,
) -> Option<PlaceId> {
    if let Some(place) = places.view_data_parameter(function, structural, descriptor) {
        return Some(place);
    }
    let VirtualRegisterOrigin::AbiTransport {
        instruction,
        place,
        byte_offset: 0,
    } = function.virtual_register(descriptor)?.origin
    else {
        return None;
    };
    let entry = function
        .blocks
        .iter()
        .find(|block| block.id == function.entry_block)?;
    let address = entry
        .instructions
        .iter()
        .find(|row| row.id == instruction)?;
    if address.kind
        != (Kind::FrameAddress {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::StructuralParameter { place })
                .into(),
            byte_offset: 0,
        })
        || !address.vreg_defs().eq([descriptor])
    {
        return None;
    }
    MemoryPlaceIndex::view_parameter_place(structural, place)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::auto_vectorize::tests::{TestLoopKind, build_loop_fixture};
    use target::NativeTarget;

    #[test]
    fn slice_header_needs_the_exact_dead_rank_and_its_own_proof() {
        for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
            let (mut function, _, keys, catalog) =
                build_loop_fixture(target, TestLoopKind::I32Copy);
            let index = VirtualRegisterId(4);
            let length = VirtualRegisterId(3);
            let descriptor = VirtualRegisterId(1);
            let rank = VirtualRegisterId(2);
            let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
            let mut proof = SelectedInstructionProvenance::default();
            proof.push_obligation(obligation);
            let compare = function.blocks[0].instructions.pop().unwrap();
            let load = build_inst(
                SelectedInstructionId(90),
                Kind::Load64 { byte_offset: 8 },
                keys.load64.unwrap(),
                &[descriptor, length],
                &catalog,
                SelectedInstructionProvenance::default(),
            )
            .unwrap();
            let subtract = build_inst(
                SelectedInstructionId(91),
                Kind::ExactSubtractI64 {
                    obligation,
                    accepted_fact: function.payloads.exact_facts.push(
                        optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32]),
                    ),
                },
                keys.subtract_i64,
                &[length, index, rank],
                &catalog,
                proof,
            )
            .unwrap();
            function.blocks[0].instructions = vec![load, subtract, compare];
            let accepted =
                |function: &SelectedFunction| header_test(function, &function.blocks[0]).is_some();
            assert!(accepted(&function));

            // Once the length has been hoisted, only its unique definition
            // in the entry block can supply the test.
            let mut hoisted = function.clone();
            let mut entry = hoisted.blocks[1].clone();
            entry.id = SelectedBlockId(3);
            entry.instructions = vec![hoisted.blocks[0].instructions.remove(0)];
            hoisted.entry_block = entry.id;
            hoisted.blocks.push(entry);
            assert!(accepted(&hoisted));
            let duplicate = hoisted.blocks[3].instructions[0].clone();
            hoisted.blocks[1].instructions.push(duplicate);
            assert!(!accepted(&hoisted));

            let mut changed = function.clone();
            changed.blocks[0].instructions[0].kind = Kind::Load64 { byte_offset: 0 };
            assert!(!accepted(&changed));
            let mut changed = function.clone();
            changed.blocks[0].instructions[1]
                .provenance
                .clear_obligations();
            assert!(!accepted(&changed));
            let mut changed = function.clone();
            changed.blocks[0].instructions[1].operands.swap(0, 1);
            assert!(!accepted(&changed));
            let mut changed = function.clone();
            changed.blocks[1].instructions[0].operands[0].virtual_register = rank;
            assert!(!accepted(&changed));
            let SelectedTerminator::Jump { successor, .. } = &mut function.blocks[1].terminator
            else {
                unreachable!();
            };
            let Some(binding) = successor.bindings.first_mut() else {
                panic!("missing induction binding");
            };
            binding.transport = selected_instructions::SelectedValueTransport::Registers {
                parameter: index,
                argument: rank,
            };
            assert!(!accepted(&function));
        }
    }
}
