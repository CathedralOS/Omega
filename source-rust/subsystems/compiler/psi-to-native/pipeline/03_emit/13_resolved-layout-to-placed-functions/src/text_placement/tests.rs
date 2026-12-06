use super::place::resolve_foreign;
use super::validate::{ForeignCall, check_foreign_call};
use super::*;

#[test]
fn foreign_call_replay_keeps_the_callback_placement() {
    let machine = MachineId::new(1).unwrap();
    let block = SelectedBlockId(0);
    let instruction = SelectedInstructionId(0);
    let site = semantic_vocabulary::InvocationSite::Operation(OperationId::new(1).unwrap());
    let bytes = [0x48, 0x8d, 0x0d, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0];
    let section_offset = 64;
    let fixup = FunctionFragmentNormalizedForeignCallFixup {
        kind: FunctionFragmentNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
        state: FunctionFragmentNormalizedForeignCallFixupState::UnresolvedImportFieldV1,
        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
        ordinal: 0,
        opcode_function_offset: 7,
        patch_function_offset: 8,
        reference_function_offset: 12,
        patch_byte_width: 4,
        addend: 0,
        callbacks: vec![machine_code::FunctionFragmentCallbackMaterialization {
            destination: machine_code::CallbackAddressDestination::Register(target_vocabulary::MachineRegister::X86Rcx),
            code_function_offset: 0,
            code_byte_count: 7,
            encoding: machine_code::FunctionFragmentCallbackMaterializationEncoding::X86_64Relative32 { patch_function_offset: 3 },
        }],
    };
    let original = resolve_foreign(
        Architecture::X86_64,
        machine,
        block,
        instruction,
        site,
        0,
        &bytes,
        section_offset,
        fixup.clone(),
        &bytes,
    )
    .unwrap();
    let check = |row: &PlacedNormalizedForeignCallResolution| {
        check_foreign_call(
            ForeignCall {
                caller: machine,
                block,
                instruction,
                invocation_site: site,
                offset: 0,
                bytes: &bytes,
                fixup: fixup.clone(),
            },
            Architecture::X86_64,
            section_offset,
            &bytes,
            row,
        )
    };
    check(&original).unwrap();
    let mut shifted = original.clone();
    shifted.callback_materializations[0].code_section_offset += 1;
    assert_eq!(
        check(&shifted),
        Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch)
    );
    let mut missing = original;
    missing.callback_materializations.clear();
    assert_eq!(
        check(&missing),
        Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch)
    );
}
