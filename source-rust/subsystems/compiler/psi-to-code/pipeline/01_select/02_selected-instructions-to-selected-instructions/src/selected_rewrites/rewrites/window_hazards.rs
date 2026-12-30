// Classifies instructions that lack a `memory_accesses` row into private, store, or
// unaccounted hazard reach using the canonical slot and memory-effect tables.

use selected_instructions::{
    FrameSlotAccess, FrameSlotAccessKind, FrameStorageSlotId, InstructionSlotRef,
    LocalStorageSlotId, MemoryEffect, SelectedInstruction,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum UnrosteredReach {
    Private,
    Store,
    Unaccounted,
}

/// Classifies an instruction without a `memory_accesses` row by delegating to
/// the exhaustive `slot_introspection` and `effect_introspection` tables.
pub(crate) fn unrostered_reach(instruction: &SelectedInstruction) -> UnrosteredReach {
    let kind = &instruction.kind;
    if let Some(InstructionSlotRef::Frame(FrameSlotAccess {
        slot:
            FrameStorageSlotId::Local(
                LocalStorageSlotId::Spill { .. } | LocalStorageSlotId::Boundary { .. },
            ),
        access: FrameSlotAccessKind::Store { .. },
        ..
    })) = kind.slot_ref()
    {
        return UnrosteredReach::Private;
    }
    if kind.is_call_or_barrier() || kind.is_control_flow_terminator() {
        return UnrosteredReach::Unaccounted;
    }
    match kind.memory_effect() {
        MemoryEffect::CallOrBarrier => UnrosteredReach::Unaccounted,
        MemoryEffect::Write => UnrosteredReach::Store,
        MemoryEffect::None | MemoryEffect::Read => UnrosteredReach::Private,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::RegisterConstraintKey;
    use selected_instructions::{
        SelectedCallTarget, SelectedImageAddressReference, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, VirtualRegisterId,
    };
    use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId, PlaceId};

    fn dummy_inst(kind: SelectedInstructionKind) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn unrostered_reach_matches_canonical_slot_and_effect_tables() {
        let op1 = OperationId::new(1).unwrap();
        let place_1 = PlaceId::new(1).unwrap();
        let place_slot = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
            operation: op1,
            place: place_1,
        });
        let spill_slot = FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
            register: VirtualRegisterId(0),
        });
        let boundary = BoundaryMachineId::new(1).unwrap();
        let machine = MachineId::new(1).unwrap();

        // Regression: PackedLoadI16x4ZeroExtend is a load (Private), not a Store.
        assert_eq!(
            unrostered_reach(&dummy_inst(
                SelectedInstructionKind::PackedLoadI16x4ZeroExtend
            )),
            UnrosteredReach::Private
        );
        // Regression: pure/read instructions previously omitted from the hand-rolled table.
        for kind in [
            SelectedInstructionKind::ImageAddress {
                reference: selected_instructions::SelectedPayloads::default().push_image(
                    SelectedImageAddressReference::ByteLiteral {
                        operation: op1,
                        place: place_1,
                    },
                ),
            },
            SelectedInstructionKind::WrappingShiftLeftI64,
            SelectedInstructionKind::LoadIndexed {
                byte_offset: 0,
                byte_size: 8,
                scale: 1,
                signed: false,
            },
            SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg,
            SelectedInstructionKind::Store64 {
                slot: spill_slot.into(),
                byte_offset: 0,
            },
            SelectedInstructionKind::Store32Frame {
                slot: spill_slot.into(),
                byte_offset: 0,
            },
        ] {
            assert_eq!(
                unrostered_reach(&dummy_inst(kind)),
                UnrosteredReach::Private,
                "{kind:?} should be Private"
            );
        }

        // Regression: frame/indexed/encoded stores previously missing from the Store arm.
        for kind in [
            SelectedInstructionKind::Store8Frame {
                slot: place_slot.into(),
                byte_offset: 0,
            },
            SelectedInstructionKind::Store16Frame {
                slot: place_slot.into(),
                byte_offset: 0,
            },
            SelectedInstructionKind::Store32Frame {
                slot: place_slot.into(),
                byte_offset: 0,
            },
            SelectedInstructionKind::PackedStore128Frame {
                slot: place_slot.into(),
                byte_offset: 0,
            },
            SelectedInstructionKind::StoreFloat64Frame {
                slot: place_slot.into(),
                byte_offset: 0,
            },
            SelectedInstructionKind::StoreIndexed {
                byte_offset: 0,
                byte_size: 4,
                scale: 4,
            },
            SelectedInstructionKind::StoreEncodedScalar,
        ] {
            assert_eq!(
                unrostered_reach(&dummy_inst(kind)),
                UnrosteredReach::Store,
                "{kind:?} should be Store"
            );
        }

        // Calls, barriers, and control-flow terminators must stay Unaccounted.
        for kind in [
            SelectedInstructionKind::NormalizedForeignCall {
                boundary,
                ordinal: 0,
            },
            SelectedInstructionKind::TailCall {
                target: SelectedCallTarget::Machine(machine),
            },
            SelectedInstructionKind::AtomicFence,
            SelectedInstructionKind::AccessorScalarAccess {
                form: selected_instructions::AccessorScalarForm {
                    write: false,
                    bytes: 4,
                },
                contract: selected_instructions::SelectedPayloads::default()
                    .accessor_contracts
                    .push([0; 32]),
                byte_offset: 0,
            },
            SelectedInstructionKind::AccessorScalarAccess {
                form: selected_instructions::AccessorScalarForm {
                    write: true,
                    bytes: 4,
                },
                contract: selected_instructions::SelectedPayloads::default()
                    .accessor_contracts
                    .push([0; 32]),
                byte_offset: 4,
            },
            SelectedInstructionKind::PortWrite {
                service: semantic_vocabulary::ServiceId::new(1).unwrap(),
                port: 0x3f8,
                value: 0x55,
            },
            SelectedInstructionKind::RegisterAccess {
                operation: selected_instructions::RegisterOperation::PortRead,
            },
            SelectedInstructionKind::BranchIfZeroI64,
            SelectedInstructionKind::BranchIfNonZeroI64,
            SelectedInstructionKind::Crash,
        ] {
            assert_eq!(
                unrostered_reach(&dummy_inst(kind)),
                UnrosteredReach::Unaccounted,
                "{kind:?} should be Unaccounted"
            );
        }
    }
}
