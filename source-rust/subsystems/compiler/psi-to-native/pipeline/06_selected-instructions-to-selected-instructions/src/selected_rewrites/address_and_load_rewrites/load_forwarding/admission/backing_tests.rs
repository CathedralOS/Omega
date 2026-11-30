use super::*;

#[test]
fn backing_write_cannot_be_disjoint_by_descriptor_identity_or_offset() {
    let function = SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: vec![],
                edges: vec![],
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vec![],
        }),
        entry_block: selected_instructions::SelectedBlockId(0),
        blocks: vec![].into(),
    };
    let forwarded = Forwarded {
        place: PlaceId::new(2).unwrap(),
        byte_offset: 0,
        byte_count: 8,
        sequence_index: None,
    };
    for place in [forwarded.place, PlaceId::new(3).unwrap()] {
        let mut access = SelectedMemoryAccess {
            instruction: SelectedInstructionId(0),
            origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(
                semantic_vocabulary::OperationId::new(1).unwrap(),
            ),
            place,
            byte_offset: 4096,
            byte_count: 8,
            role: SelectedMemoryAccessRole::WriteBacking,
        };
        assert!(interferes(&forwarded, &access, &[], &function));
        access.role = SelectedMemoryAccessRole::ReadBacking;
        assert!(!interferes(&forwarded, &access, &[], &function));
    }
}
