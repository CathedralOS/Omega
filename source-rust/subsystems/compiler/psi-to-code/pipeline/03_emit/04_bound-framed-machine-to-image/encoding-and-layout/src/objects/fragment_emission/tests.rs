// Unit tests for fragment emission, row-to-function fixup translation,
// validation rejection cases, and `BlockOriginLookup` strategies.

use encoding_admission::fragment_origins::check_successor_provenance;
use machine_code::FunctionFragmentSuccessorProvenance;
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionKind, SelectedSuccessor,
    SelectedTerminator,
};
fn translate_fixup(
    row: &ResolvedSelectedFormRow,
    instruction: &SelectedInstruction,
) -> Result<Option<machine_code::FunctionFragmentInternalMachineFixup>, ResolvedFragmentEmissionError>
{
    super::translate_fixup(
        row,
        &encoding_admission::fragment_origins::prepare_fixup_origin(instruction),
        row.offset,
    )
}
fn translate_foreign_fixup(
    row: &ResolvedSelectedFormRow,
    instruction: &SelectedInstruction,
    import_free: bool,
) -> Result<
    Option<machine_code::FunctionFragmentNormalizedForeignCallFixup>,
    ResolvedFragmentEmissionError,
> {
    super::translate_foreign_fixup(
        row,
        &encoding_admission::fragment_origins::prepare_fixup_origin(instruction),
        import_free,
        row.offset,
    )
}

use super::{
    FunctionFragmentInternalMachineFixupState, ResolvedFragmentEmissionError,
    ResolvedSelectedBlockLayout, ResolvedSelectedFormRow, ResolvedSelectedFunctionLayout,
    SelectedFormInternalMachineFixupState,
};
use machine_code::{
    FunctionFragmentControlProvenance, SelectedFormInternalMachineFixup,
    SelectedFormInternalMachineFixupKind,
};
use register_model::{RegisterConstraintFamily, RegisterConstraintKey};
use selected_instructions::{
    MachineAlternativeFamily, MachineAlternativeKey, SelectedBlock, SelectedBlockId,
    SelectedBlockOrigin, SelectedInstructionId, SelectedInstructionProvenance,
    SelectedSuccessorRole,
};
use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId};

fn selected_call(callee: MachineId) -> SelectedInstruction {
    SelectedInstruction {
        id: SelectedInstructionId(17),
        kind: SelectedInstructionKind::CallScalar {
            target: selected_instructions::SelectedCallTarget::Machine(callee),
        },
        constraint: RegisterConstraintKey {
            family: RegisterConstraintFamily::Call,
            variant: 0,
        },
        operands: Default::default(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    }
}

#[test]
fn replay_checks_foreign_call_import_identity_and_callback_offsets() {
    use machine_code::{
        CallbackAddressDestination, SelectedFormCallbackMaterialization,
        SelectedFormCallbackMaterializationEncoding, SelectedFormNormalizedForeignCallFixup,
        SelectedFormNormalizedForeignCallFixupKind, SelectedFormNormalizedForeignCallFixupState,
    };
    let boundary = semantic_vocabulary::BoundaryMachineId::new(3).unwrap();
    let mut instruction = selected_call(MachineId::new(29).unwrap());
    instruction.kind = SelectedInstructionKind::NormalizedForeignCall {
        boundary,
        ordinal: 4,
    };
    let origin = encoding_admission::fragment_origins::prepare_fixup_origin(&instruction);
    let row = ResolvedSelectedFormRow {
        instruction: instruction.id,
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::NormalizedForeignCall,
            variant: 0,
        },
        offset: 37,
        bytes: (vec![0x48, 0x8d, 0x0d, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0]).into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: Some(std::sync::Arc::new(SelectedFormNormalizedForeignCallFixup {
            kind: SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
            state: SelectedFormNormalizedForeignCallFixupState::UnresolvedImportFieldV1,
            boundary,
            ordinal: 4,
            opcode_row_offset: 7,
            patch_row_offset: 8,
            reference_row_offset: 12,
            patch_byte_width: 4,
            addend: 0,
            callbacks: vec![SelectedFormCallbackMaterialization {
                destination: CallbackAddressDestination::Register(calling_conventions::MachineRegister::X86Rcx),
                code_row_offset: 0,
                code_byte_count: 7,
                encoding: SelectedFormCallbackMaterializationEncoding::X86_64Relative32 { patch_row_offset: 3 },
            }],
        })),
        image_address_fixup: None,
    };
    let mut span = super::emit_instruction(&origin, &row, row.offset).unwrap();
    super::validate::check_instruction_span(&origin, &row, &span).unwrap();
    let original = span.normalized_foreign_call_fixup.clone();
    std::sync::Arc::make_mut(span.normalized_foreign_call_fixup.as_mut().unwrap()).ordinal += 1;
    assert!(
        super::validate::check_instruction_span(&origin, &row, &span).is_err(),
        "changed import"
    );
    span.normalized_foreign_call_fixup = original;
    std::sync::Arc::make_mut(span.normalized_foreign_call_fixup.as_mut().unwrap()).callbacks[0]
        .code_function_offset += 1;
    assert!(
        super::validate::check_instruction_span(&origin, &row, &span).is_err(),
        "changed callback"
    );
    span.normalized_foreign_call_fixup = None;
    assert!(
        super::validate::check_instruction_span(&origin, &row, &span).is_err(),
        "missing import"
    );
}

#[test]
fn system_call_projection_has_no_import_fixup_but_imports_still_require_one() {
    let mut instruction = selected_call(MachineId::new(29).unwrap());
    instruction.kind = SelectedInstructionKind::NormalizedForeignCall {
        boundary: semantic_vocabulary::BoundaryMachineId::new(3).unwrap(),
        ordinal: 0,
    };
    instruction.constraint = isa_x86_64::x86_64_linux_system_call_keys()[0];
    let row = ResolvedSelectedFormRow {
        instruction: instruction.id,
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::NormalizedForeignCall,
            variant: 0,
        },
        offset: 37,
        bytes: (Vec::new()).into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
    };
    assert_eq!(
        translate_foreign_fixup(&row, &instruction, true).unwrap(),
        None
    );
    instruction.constraint.family = RegisterConstraintFamily::Call;
    assert!(translate_foreign_fixup(&row, &instruction, false).is_err());
}

fn row(bytes: Vec<u8>, fixup: SelectedFormInternalMachineFixup) -> ResolvedSelectedFormRow {
    ResolvedSelectedFormRow {
        instruction: SelectedInstructionId(17),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::CallScalar,
            variant: 0,
        },
        offset: 37,
        bytes: bytes.into(),
        branch: None,
        internal_machine_fixup: Some(std::sync::Arc::new(fixup)),
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
    }
}

#[test]
fn row_relative_call_fixups_become_function_relative_without_resolution() {
    let callee = MachineId::new(29).unwrap();
    for (kind, bytes, opcode, patch, reference) in [
        (
            SelectedFormInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1,
            vec![0xe8, 0, 0, 0, 0],
            0,
            1,
            5,
        ),
        (
            SelectedFormInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1,
            0x9400_0000_u32.to_le_bytes().to_vec(),
            0,
            0,
            0,
        ),
    ] {
        let selected = selected_call(callee);
        let translated = translate_fixup(
            &row(
                bytes,
                SelectedFormInternalMachineFixup {
                    kind,
                    state: SelectedFormInternalMachineFixupState::UnresolvedZeroFieldV1,
                    callee,
                    opcode_row_offset: opcode,
                    patch_row_offset: patch,
                    reference_row_offset: reference,
                    patch_byte_width: 4,
                    addend: 0,
                },
            ),
            &selected,
        )
        .unwrap()
        .unwrap();
        assert_eq!(translated.callee, callee);
        assert_eq!(translated.opcode_function_offset, 37 + u64::from(opcode));
        assert_eq!(translated.patch_function_offset, 37 + u64::from(patch));
        assert_eq!(
            translated.reference_function_offset,
            37 + u64::from(reference)
        );
        assert_eq!(
            translated.state,
            FunctionFragmentInternalMachineFixupState::UnresolvedZeroFieldV1
        );
    }
}

#[test]
fn call_fixup_translation_rejects_detached_callee_and_missing_custody() {
    let callee = MachineId::new(29).unwrap();
    let selected = selected_call(callee);
    let detached = row(
        vec![0xe8, 0, 0, 0, 0],
        SelectedFormInternalMachineFixup {
            kind: SelectedFormInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1,
            state: SelectedFormInternalMachineFixupState::UnresolvedZeroFieldV1,
            callee: MachineId::new(30).unwrap(),
            opcode_row_offset: 0,
            patch_row_offset: 1,
            reference_row_offset: 5,
            patch_byte_width: 4,
            addend: 0,
        },
    );
    assert!(translate_fixup(&detached, &selected).is_err());
    let mut missing = detached;
    missing.internal_machine_fixup = None;
    assert!(translate_fixup(&missing, &selected).is_err());
}

fn emit_ordinary_function(
    selected: &SelectedFunction,
    layout: &ResolvedSelectedFunctionLayout,
) -> Result<machine_code::FunctionFragment, crate::FunctionTextLayoutError> {
    let current = post_allocation_machine::PhysicalFunction {
        contracts: std::sync::Arc::clone(&selected.contracts),
        entry_block: selected.entry_block,
        blocks: selected.blocks.clone(),
    };
    super::emit_function(
        &encoding_admission::fragment_origins::prepare_function_origin(&current),
        layout,
        super::FrameWriter::new(layout.machine, layout.byte_count, &[], &[])?,
    )
    .map(|(fragment, _)| fragment)
}

fn fixture(instruction_count: u32) -> (SelectedFunction, ResolvedSelectedFunctionLayout) {
    let mut selected = Vec::new();
    let mut rows = Vec::new();
    for ordinal in 0..=instruction_count {
        let terminal = ordinal == instruction_count;
        let id = SelectedInstructionId(u32::MAX - ordinal * 3);
        selected.push(SelectedInstruction {
            id,
            kind: if terminal {
                SelectedInstructionKind::ReturnUnit
            } else {
                SelectedInstructionKind::CopyI64
            },
            constraint: RegisterConstraintKey {
                family: if terminal {
                    RegisterConstraintFamily::Return
                } else {
                    RegisterConstraintFamily::Instruction
                },
                variant: 0,
            },
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![OperationId::new(u64::from(ordinal) + 1).unwrap()],
                    ..Default::default()
                },
            ),
        });
        rows.push(ResolvedSelectedFormRow {
            instruction: id,
            alternative: MachineAlternativeKey {
                family: if terminal {
                    MachineAlternativeFamily::ReturnUnit
                } else {
                    MachineAlternativeFamily::CopyI64
                },
                variant: 0,
            },
            offset: u64::from(ordinal) * 4,
            bytes: (ordinal.to_le_bytes().to_vec()).into(),
            branch: None,
            internal_machine_fixup: None,
            normalized_foreign_call_fixup: None,
            image_address_fixup: None,
        });
    }
    let machine = MachineId::new(1).unwrap();
    let block = SelectedBlockId(0);
    let terminal = selected.pop().unwrap();
    let byte_count = u64::from(instruction_count + 1) * 4;
    (
        SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine,
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: Vec::new(),
            }),
            entry_block: block,
            blocks: (vec![SelectedBlock {
                id: block,
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: selected,
                terminator: SelectedTerminator::Return {
                    instruction: terminal,
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }])
            .into(),
        },
        ResolvedSelectedFunctionLayout {
            machine,
            byte_count,
            blocks: vec![ResolvedSelectedBlockLayout {
                block,
                offset: 0,
                byte_count,
                instructions: rows,
            }],
        },
    )
}

#[test]
fn ordered_projection_preserves_bytes_identity_and_provenance() {
    for instruction_count in [0, 3, 257] {
        let (selected, layout) = fixture(instruction_count);
        let fragment = emit_ordinary_function(&selected, &layout).unwrap();
        assert_eq!(fragment.byte_count, layout.byte_count);
        assert_eq!(fragment.blocks.len(), 1);
        assert_eq!(
            fragment.blocks[0].instructions.len(),
            instruction_count as usize + 1
        );
        let expected_bytes: Vec<_> = (0..=instruction_count).flat_map(u32::to_le_bytes).collect();
        assert_eq!(fragment.bytes, expected_bytes);
        for (ordinal, span) in fragment.blocks[0].instructions.iter().enumerate() {
            let row = &layout.blocks[0].instructions[ordinal];
            assert_eq!(span.instruction, row.instruction);
            assert_eq!(span.alternative, row.alternative);
            assert_eq!(span.offset, row.offset);
            assert_eq!(span.bytes, row.bytes);
            assert_eq!(
                span.provenance.operations,
                vec![OperationId::new(ordinal as u64 + 1).unwrap()]
            );
            assert_eq!(
                span.control,
                if ordinal == instruction_count as usize {
                    FunctionFragmentControlProvenance::Return {
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    }
                } else {
                    FunctionFragmentControlProvenance::None
                }
            );
        }
    }
}

#[test]
fn ordered_projection_rejects_missing_instruction() {
    let (selected, mut layout) = fixture(3);
    let missing = SelectedInstructionId(17);
    layout.blocks[0].instructions[1].instruction = missing;
    assert!(
        matches!(emit_ordinary_function(&selected, &layout), Err(crate::FunctionTextLayoutError::Fragment(ResolvedFragmentEmissionError::MissingInstruction(id))) if id == missing)
    );
}

#[test]
fn ordered_projection_preserves_zero_byte_rows() {
    let (selected, mut layout) = fixture(3);
    layout.blocks[0].instructions[0].bytes.clear();
    for row in &mut layout.blocks[0].instructions[1..] {
        row.offset -= 4;
    }
    layout.blocks[0].byte_count -= 4;
    layout.byte_count -= 4;
    let fragment = emit_ordinary_function(&selected, &layout).unwrap();
    assert_eq!(fragment.blocks[0].instructions.len(), 4);
    assert!(fragment.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        fragment.blocks[0].instructions[0].provenance,
        selected.blocks[0].instructions[0].provenance
    );
    assert_eq!(
        fragment.bytes,
        (1_u32..=3).flat_map(u32::to_le_bytes).collect::<Vec<_>>()
    );
}

#[test]
#[ignore = "manual fragment-emission scaling measurement"]
fn ordered_projection_scaling() {
    for instruction_count in [4096, 8192, 16384] {
        let (selected, layout) = fixture(instruction_count);
        let expected = emit_ordinary_function(&selected, &layout).unwrap();
        let mut timings = Vec::new();
        for _ in 0..7 {
            let started = std::time::Instant::now();
            let actual = std::hint::black_box(emit_ordinary_function(&selected, &layout).unwrap());
            timings.push(started.elapsed());
            assert_eq!(actual, expected);
        }
        timings.sort_unstable();
        eprintln!(
            "fragment rows={} median_ns={}",
            instruction_count + 1,
            timings[3].as_nanos()
        );
    }
}

#[test]
fn continuation_retains_exact_successor_role_and_destination() {
    let source = SelectedSuccessor {
        structural_case: None,
        role: SelectedSuccessorRole::EdgeTransferContinuation,
        structural_bindings: Vec::new(),
        psi_edge: EdgeId::new(1),
        block: SelectedBlockId(2),
        source_target: BlockId::new(3).unwrap(),
        bindings: Vec::new(),
        work: Vec::new(),
    };
    let mut actual = FunctionFragmentSuccessorProvenance {
        role: source.role,
        psi_edge: source.psi_edge,
        block: source.block,
        source_target: source.source_target,
        bindings: Vec::new(),
        work: Vec::new(),
    };
    check_successor_provenance(&source, &actual).unwrap();
    actual.role = SelectedSuccessorRole::Semantic;
    assert!(check_successor_provenance(&source, &actual).is_err());
    actual.role = source.role;
    actual.block = SelectedBlockId(4);
    assert!(check_successor_provenance(&source, &actual).is_err());
}

#[test]
fn block_origin_lookup_handles_aligned_sparse_sorted_small_and_large_unsorted_blocks() {
    use super::{BlockOriginLookup, find_block_origin};
    use machine_code::fragment_origins::{FragmentBlockOrigin, FragmentFunctionOrigin};

    let make_origin = |ids: &[u32]| FragmentFunctionOrigin {
        entry_block: SelectedBlockId(ids[0]),
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: target_vocabulary::TerminalPsiProvenance::default(),
        blocks: ids
            .iter()
            .map(|&id| FragmentBlockOrigin {
                id: SelectedBlockId(id),
                instructions: Vec::new(),
            })
            .collect(),
    };

    // 1. Aligned fast path: zero lookup-table construction.
    let aligned = make_origin(&[10, 20, 30, 40]);
    let mut aligned_lookup = None;
    for (idx, &id) in [10, 20, 30, 40].iter().enumerate() {
        let found = find_block_origin(&aligned, idx, SelectedBlockId(id), &mut aligned_lookup)
            .expect("aligned hit");
        assert_eq!(found.id, SelectedBlockId(id));
    }
    assert!(aligned_lookup.is_none());

    // 2. Sparse sorted fallback builds DirectSorted (zero allocation).
    let mut sparse_lookup = None;
    let found = find_block_origin(&aligned, 0, SelectedBlockId(30), &mut sparse_lookup)
        .expect("sparse sorted hit");
    assert_eq!(found.id, SelectedBlockId(30));
    assert!(matches!(
        sparse_lookup,
        Some(BlockOriginLookup::DirectSorted(_))
    ));
    assert_eq!(
        find_block_origin(&aligned, 0, SelectedBlockId(25), &mut sparse_lookup),
        Err(ResolvedFragmentEmissionError::MissingBlock(
            SelectedBlockId(25)
        ))
    );

    // 3. Small unsorted (<= 8 blocks) builds SmallLinear (zero allocation).
    let small_unsorted = make_origin(&[40, 10, 30, 20]);
    let mut small_lookup = None;
    let found = find_block_origin(&small_unsorted, 0, SelectedBlockId(20), &mut small_lookup)
        .expect("small unsorted hit");
    assert_eq!(found.id, SelectedBlockId(20));
    assert!(matches!(
        small_lookup,
        Some(BlockOriginLookup::SmallLinear(_))
    ));

    // 4. Large unsorted (> 8 blocks) builds SortedIndex and resolves all entries + misses.
    let large_ids = [90, 20, 70, 10, 50, 80, 30, 60, 40, 100];
    let large_unsorted = make_origin(&large_ids);
    let mut large_lookup = None;
    for &id in &large_ids {
        let found = find_block_origin(&large_unsorted, 0, SelectedBlockId(id), &mut large_lookup)
            .expect("large unsorted hit");
        assert_eq!(found.id, SelectedBlockId(id));
    }
    assert!(matches!(
        large_lookup,
        Some(BlockOriginLookup::SortedIndex { .. })
    ));
    assert_eq!(
        find_block_origin(&large_unsorted, 0, SelectedBlockId(55), &mut large_lookup),
        Err(ResolvedFragmentEmissionError::MissingBlock(
            SelectedBlockId(55)
        ))
    );
}
