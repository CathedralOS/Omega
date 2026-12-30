// Unit tests verifying `append_function_effects` restores authored port-write
// order and rejects missing, duplicated, foreign, orphan, or unbound spans.

use super::*;
use machine_code::{
    FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentControlProvenance,
    FunctionFragmentInstructionSpan,
};
use selected_instructions::{
    SelectedBlockId, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance,
};
use semantic_vocabulary::{MachineId, OperationId, ServiceId};

fn instruction(id: u32, operation: u64, service: u64, port: u16, value: u8) -> SelectedInstruction {
    SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::PortWrite {
            service: ServiceId::new(service).unwrap(),
            port,
            value,
        },
        constraint: register_model::RegisterConstraintKey::instruction(0),
        operands: Default::default(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![OperationId::new(operation).unwrap()],
                ..Default::default()
            },
        ),
    }
}

fn span(instruction: &SelectedInstruction, offset: u64) -> FunctionFragmentInstructionSpan {
    let physical = target_x86_64::validated_x86_64_physical_register_model();
    let alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::PortWrite,
        variant: 0,
    };
    let encoded =
        isa_x86_64::encode_x86_64_selected_form(physical, instruction.kind, alternative, &[])
            .unwrap();
    FunctionFragmentInstructionSpan {
        instruction: instruction.id,
        alternative,
        offset,
        bytes: encoded.bytes().to_vec().into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: instruction.provenance.clone(),
        control: FunctionFragmentControlProvenance::None,
    }
}

#[test]
fn current_port_events_keep_service_authored_order_and_exact_native_owners() {
    // Model only these current columns; the actual x86 encoder supplies
    // span bytes. This does not execute privileged port instructions.
    let later = instruction(0, 2, 12, 0x2f8, 0x42);
    let earlier = instruction(1, 1, 11, 0x3f8, 0x41);
    let first = span(&later, 0);
    let offset = first.bytes.len() as u64;
    let second = span(&earlier, offset);
    let bytes = [first.bytes.as_slice(), second.bytes.as_slice()].concat();
    let machine = MachineId::new(1).unwrap();
    let fragment = FunctionFragment {
        machine,
        attachment: None,
        provenance: Default::default(),
        byte_count: bytes.len() as u64,
        bytes,
        blocks: vec![FunctionFragmentBlockSpan {
            block: SelectedBlockId(0),
            offset: 0,
            byte_count: offset + second.bytes.len() as u64,
            instructions: vec![first, second],
        }],
    };
    let publication = target_vocabulary::NativeFunctionPublication {
        machine,
        operation_count: 2,
        sites: vec![
            (
                target_vocabulary::publication::PsiProvenance::Operation(
                    OperationId::new(1).unwrap(),
                ),
                0,
            ),
            (
                target_vocabulary::publication::PsiProvenance::Operation(
                    OperationId::new(2).unwrap(),
                ),
                1,
            ),
        ],
        byte_literals: Vec::new(),
        call_targets: Vec::new(),
    };
    let instructions = [later, earlier];
    let run = |fragment: &_, publication: &_| {
        let mut rows = Vec::new();
        let origins =
            frame_planning::test_support::port_writes_for_function(machine, &instructions)
                .map_err(Error::Mismatch)?;
        append_function_effects(&origins, fragment, publication, 32, &mut rows)?;
        Ok::<_, Error>(rows)
    };
    let rows = run(&fragment, &publication).unwrap();
    assert_eq!(
        rows.iter()
            .map(|row| (
                row.effect.psi_operation.get(),
                row.effect.service.get(),
                row.effect.port,
                row.effect.value,
                row.effect.operation_ordinal
            ))
            .collect::<Vec<_>>(),
        [(1, 11, 0x3f8, 0x41, 0), (2, 12, 0x2f8, 0x42, 1)]
    );
    assert_eq!(rows[0].text_offset, 32 + offset as usize);
    assert_eq!(rows[1].text_offset, 32);
    let mut missing = fragment.clone();
    missing.blocks[0].instructions.pop();
    assert!(run(&missing, &publication).is_err());
    let mut repeated = fragment.clone();
    let duplicate = repeated.blocks[0].instructions[0].clone();
    repeated.blocks[0].instructions.push(duplicate);
    assert!(run(&repeated, &publication).is_err());
    let mut foreign = fragment.clone();
    foreign.blocks[0].instructions[0]
        .provenance
        .set_operations(vec![OperationId::new(3).unwrap()]);
    assert!(run(&foreign, &publication).is_err());
    let mut orphan = fragment.clone();
    let mut extra = orphan.blocks[0].instructions[0].clone();
    extra.instruction = SelectedInstructionId(9);
    orphan.blocks[0].instructions.push(extra);
    assert!(run(&orphan, &publication).is_err());
    let mut unbound = publication;
    unbound.sites.clear();
    assert!(run(&fragment, &unbound).is_err());
}
