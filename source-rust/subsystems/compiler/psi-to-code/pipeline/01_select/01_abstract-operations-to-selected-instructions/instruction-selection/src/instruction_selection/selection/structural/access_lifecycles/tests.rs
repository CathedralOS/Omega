// Test harness (lightweight `SelectedInstruction` interpreter) and unit tests for access-lifecycle codecs, operation control loops/traps, and placement decisions.

use super::*;
use legalized_operations::LegalizedOperationPlan;
use optimization_core::OptimizationUnitIdentity;
use selected_instructions::{SelectedInstruction, SelectedInstructionProvenance};
use semantic_vocabulary::{IntegerValue, MachineId, OperationId, WorkScheduleIdentity};
use target::NativeTarget;
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

pub(crate) fn with_builder(
    target: NativeTarget,
    test: impl FnOnce(&mut Builder<'_>, &LegalizedScalarInstruction),
) {
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let constraints = environment.selected_keys();
    let catalog = environment.constraints();
    let materialize = crate::instruction_selection::selection::constraints::row(
        catalog,
        constraints.materialize_i64,
    )
    .unwrap();
    let program = LegalizedOperationPlan {
        execution: None,
        publication: Default::default(),
        borrowed_storage_layouts: Default::default(),
        proved_value_ranges: Default::default(),
        psi: TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([0; 32]),
        },
        optimization_unit: OptimizationUnitIdentity::from_canonical_bytes(
            b"placement-lifecycle test",
        ),
        work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        target,
        profile: None,
        entry: MachineId::new(1).unwrap(),
        scalar_functions: vec![],
        invariant_scalar_parameters: Default::default(),
        installation_operations: Vec::new(),
        function_abis: std::sync::Arc::from([]),
        place_facts: Default::default(),
        inlined_origins: Default::default(),
    };
    // This single-instruction fixture has no functions or call occurrences.
    assert!(program.scalar_functions.is_empty());
    let callable_invocations = terminal_semantics::callable_values::ReachableCallableInvocations {
        roots: Vec::new(),
        reached_machines: Vec::new(),
        invocations: Vec::new(),
        inputs: Vec::new(),
    };
    let geometries = crate::instruction_selection::native_geometry::NativeGeometries::new(
        std::iter::empty(),
        target,
    )
    .unwrap();
    let backings = crate::instruction_selection::selection::foreign_scalar_backings::ForeignScalarBackings::new(
        &program,
        &geometries,
        &callable_invocations,
    )
    .expect("the instruction fixture has no foreign scalar call backings");
    let call_key_index =
        crate::instruction_selection::selection::call_abi::key_index::CallKeyIndex::new(
            &environment,
        );
    let call_tables = crate::instruction_selection::selection::call_abi::function_tables::FunctionCallTables::empty();
    let installations = bound_installations::BoundInstallations::empty(program.psi);
    let mut builder = Builder {
        source_machine: semantic_vocabulary::MachineId::new(1).unwrap(),
        inlined_origins: None,
        installations: &installations,
        publication: None,
        remainder_masks: Vec::new(),
        scaled_loads: false,
        allow_vector128_copy: true,
        x86_deployment_features: target::X86FeatureSet::EMPTY,
        wide_features: target::X86FeatureSet::EMPTY,
        vnni_encoding: None,
        crypto_rounds: &[],
        x86_aes_ni: false,
        x86_sha_ni: false,
        x86_wide_compare_exchange: false,
        backings: &backings,
        environment: &environment,
        call_key_index: &call_key_index,
        call_tables: &call_tables,
        pending_provenance: SelectedInstructionProvenance::default(),
        pending_attributed_obligations: 0,
        current_invocation_provenance: None,
        current_value_provenance: None,
        current_source_block: None,
        current_operation_id: None,
        current_inlined_machine: None,
        required_values: Default::default(),
        transport: Default::default(),
        class: materialize.operands[0].class,
        constraints: &constraints,
        catalog,
        registers: vec![],
        activation_owner: None,
        pending_result_origins: vec![],
        instructions: vec![],
        implementation_blocks: vec![],
        open_block: None,
        next_block: 0,
        block_body_end: None,
        edge_work: vec![],
        definitions: Default::default(),
        float64_definitions: Default::default(),
        wide_definitions: Default::default(),
        wide_pairs: Default::default(),
        scalar_float_plan: Default::default(),
        live_float_registers: Default::default(),
        conversion_alias_plan: Default::default(),
        available_addresses: Default::default(),
        branch_compare_inverted: false,
        static_branch_result: None,
    };
    let row = LegalizedScalarInstruction {
        operation: OperationId::new(71).unwrap(),
        result: None,
        kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(0)),
        work: vec![].into(),
        effect: operation_evidence::provenance::EffectLink {
            input: 0,
            output: 1,
        },
        ownership: vec![].into(),
    };
    test(&mut builder, &row);
}

fn declaration(id: StructuralTypeId, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id,
        identity: terminal_psi::TerminalIdentityIndex(0),
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape,
    }
}

pub(crate) fn execute(
    instructions: &[SelectedInstruction],
    registers: &mut [u64],
    bytes: &mut [u8],
) -> (u64, u64) {
    execute_with_frame(instructions, registers, bytes, &[])
}

pub(crate) fn execute_with_frame(
    instructions: &[SelectedInstruction],
    registers: &mut [u64],
    bytes: &mut [u8],
    frame: &[(selected_instructions::FrameStorageSlotId, u64)],
) -> (u64, u64) {
    let mut compared = (0_u64, 0_u64);
    let mut vectors = vec![[0_u8; 16]; registers.len()];
    let mut vectors256 = vec![[0_u8; 32]; registers.len()];
    for instruction in instructions {
        let register =
            |operand: u16| instruction.operand(operand).unwrap().virtual_register.0 as usize;
        let value = |operand| registers[register(operand)];
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "test dispatches over full 595+ variant SelectedInstructionKind ISA catalog"
        )]
        let (destination, result) = match instruction.kind {
            SelectedInstructionKind::FrameAddress { slot, byte_offset } => {
                let (_, base) = frame
                    .iter()
                    .find(|(candidate, _)| *candidate == slot)
                    .expect("every allocated scratch slot needs a test frame address");
                (0, base.checked_add(u64::from(byte_offset)).unwrap())
            }
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(bits),
            } => (0, bits as u64),
            SelectedInstructionKind::Load8 { byte_offset } => (
                1,
                u64::from(bytes[(value(0) + u64::from(byte_offset)) as usize]),
            ),
            SelectedInstructionKind::Load16 { byte_offset }
            | SelectedInstructionKind::Load32 { byte_offset }
            | SelectedInstructionKind::Load64 { byte_offset } => {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "test dispatches over full 595+ variant SelectedInstructionKind ISA catalog"
                )]
                let width = match instruction.kind {
                    SelectedInstructionKind::Load16 { .. } => 2,
                    SelectedInstructionKind::Load32 { .. } => 4,
                    _ => 8,
                };
                let start = (value(0) + u64::from(byte_offset)) as usize;
                let mut word = [0; 8];
                word[..width].copy_from_slice(&bytes[start..start + width]);
                (1, u64::from_le_bytes(word))
            }
            SelectedInstructionKind::AddressOffset { byte_offset } => {
                (1, value(0).checked_add(u64::from(byte_offset)).unwrap())
            }
            SelectedInstructionKind::CopyI64 => (1, value(0)),
            SelectedInstructionKind::ZeroBytes => {
                let length = usize::try_from(value(1)).unwrap();
                if length != 0 {
                    let start = usize::try_from(value(0)).unwrap();
                    bytes[start..start + length].fill(0);
                }
                continue;
            }
            SelectedInstructionKind::BitwiseOrI64 => (2, value(0) | value(1)),
            SelectedInstructionKind::BitwiseAndI64 => (2, value(0) & value(1)),
            SelectedInstructionKind::BitwiseXorI64 => (2, value(0) ^ value(1)),
            SelectedInstructionKind::WrappingSubtractI64 => (2, value(0).wrapping_sub(value(1))),
            SelectedInstructionKind::WrappingAddI64 => (2, value(0).wrapping_add(value(1))),
            SelectedInstructionKind::ByteViewAddress => {
                (2, value(0).checked_add(value(1)).unwrap())
            }
            SelectedInstructionKind::WrappingMultiplyI64 => (2, value(0).wrapping_mul(value(1))),
            SelectedInstructionKind::CompareI64 => {
                compared = (value(0), value(1));
                continue;
            }
            SelectedInstructionKind::CompareI64Zero => {
                compared = (value(0), 0);
                continue;
            }
            SelectedInstructionKind::CompareI64Immediate { immediate } => {
                let imm = match immediate {
                    IntegerValue::Unsigned(v) => u64::try_from(v).unwrap(),
                    IntegerValue::Signed(v) => i64::try_from(v).unwrap() as u64,
                };
                compared = (value(0), imm);
                continue;
            }
            SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
                let imm = match immediate {
                    IntegerValue::Unsigned(v) => u64::try_from(v).unwrap(),
                    IntegerValue::Signed(v) => i64::try_from(v).unwrap() as u64,
                };
                (1, value(0).wrapping_add(imm))
            }
            SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. } => {
                let imm = match immediate {
                    IntegerValue::Unsigned(v) => u64::try_from(v).unwrap(),
                    IntegerValue::Signed(v) => i64::try_from(v).unwrap() as u64,
                };
                (1, value(0).wrapping_sub(imm))
            }
            SelectedInstructionKind::MaterializeBooleanEqual => {
                (0, u64::from(compared.0 == compared.1))
            }
            SelectedInstructionKind::MaterializeBooleanNotEqual => {
                (0, u64::from(compared.0 != compared.1))
            }
            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual => {
                (0, u64::from(compared.0 <= compared.1))
            }
            SelectedInstructionKind::CopyBytes => {
                let length = usize::try_from(value(2)).unwrap();
                if length != 0 {
                    let source = usize::try_from(value(0)).unwrap();
                    let destination = usize::try_from(value(1)).unwrap();
                    assert!(
                        source + length <= destination || destination + length <= source,
                        "staged image must not overlap the backing"
                    );
                    bytes.copy_within(source..source + length, destination);
                }
                continue;
            }
            SelectedInstructionKind::WrappingShiftLeftI64 => {
                (2, value(0).wrapping_shl(value(1) as u32))
            }
            SelectedInstructionKind::WrappingShiftRightU64 => {
                (2, value(0).wrapping_shr(value(1) as u32))
            }
            SelectedInstructionKind::ShiftLeftI64Immediate { shift } => {
                (1, value(0).wrapping_shl(u32::from(shift)))
            }
            SelectedInstructionKind::ShiftRightU64Immediate { shift } => {
                (1, value(0).wrapping_shr(u32::from(shift)))
            }
            SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
                (1, ((value(0) as i64).wrapping_shr(u32::from(shift))) as u64)
            }
            SelectedInstructionKind::BitwiseAndI64Mask { width } => {
                (1, value(0) & ((1u64 << u32::from(width)) - 1))
            }
            SelectedInstructionKind::ZeroExtendU8 => (1, value(0) & 0xff),
            SelectedInstructionKind::ZeroExtendU16 => (1, value(0) & 0xffff),
            SelectedInstructionKind::ZeroExtendU32 => (1, value(0) & 0xffff_ffff),
            SelectedInstructionKind::AddShiftedLeftI64 { shift } => (
                2,
                value(0).wrapping_add(value(1).wrapping_shl(u32::from(shift))),
            ),
            SelectedInstructionKind::MultiplyAddI64 => {
                (3, value(2).wrapping_add(value(0).wrapping_mul(value(1))))
            }
            SelectedInstructionKind::ShiftedAluI64 {
                op,
                shift_kind,
                shift,
            } => {
                let shifted = match shift_kind {
                    selected_instructions::ShiftDirection::Left => {
                        value(1).wrapping_shl(u32::from(shift))
                    }
                    selected_instructions::ShiftDirection::RightUnsigned => {
                        value(1).wrapping_shr(u32::from(shift))
                    }
                    selected_instructions::ShiftDirection::RightSigned => {
                        (value(1) as i64).wrapping_shr(u32::from(shift)) as u64
                    }
                };
                let out = match op {
                    selected_instructions::ShiftedAluOp::Add => value(0).wrapping_add(shifted),
                    selected_instructions::ShiftedAluOp::Subtract => value(0).wrapping_sub(shifted),
                    selected_instructions::ShiftedAluOp::BitwiseAnd => value(0) & shifted,
                    selected_instructions::ShiftedAluOp::BitwiseOr => value(0) | shifted,
                    selected_instructions::ShiftedAluOp::BitwiseXor => value(0) ^ shifted,
                };
                (2, out)
            }
            SelectedInstructionKind::Store {
                byte_offset,
                byte_size,
            } => {
                let address = (value(0) + u64::from(byte_offset)) as usize;
                bytes[address..address + usize::from(byte_size)]
                    .copy_from_slice(&value(1).to_le_bytes()[..usize::from(byte_size)]);
                continue;
            }
            SelectedInstructionKind::PackedMaterializeZero => {
                vectors[register(0)] = [0; 16];
                continue;
            }
            SelectedInstructionKind::PackedMaterializeZero256 => {
                vectors256[register(0)] = [0; 32];
                continue;
            }
            SelectedInstructionKind::PackedLoad128 { byte_offset } => {
                let address = (value(0) + u64::from(byte_offset)) as usize;
                vectors[register(1)].copy_from_slice(&bytes[address..address + 16]);
                continue;
            }
            SelectedInstructionKind::PackedStore128 { byte_offset } => {
                let address = (value(0) + u64::from(byte_offset)) as usize;
                bytes[address..address + 16].copy_from_slice(&vectors[register(1)]);
                continue;
            }
            SelectedInstructionKind::PackedLoad256 { byte_offset } => {
                let address = (value(0) + u64::from(byte_offset)) as usize;
                vectors256[register(1)].copy_from_slice(&bytes[address..address + 32]);
                continue;
            }
            SelectedInstructionKind::PackedStore256 { byte_offset } => {
                let address = (value(0) + u64::from(byte_offset)) as usize;
                bytes[address..address + 32].copy_from_slice(&vectors256[register(1)]);
                continue;
            }
            ref unexpected => panic!("unexpected resident codec instruction: {unexpected:?}"),
        };
        registers[register(destination)] = result;
    }
    compared
}

pub(crate) fn targets() -> [NativeTarget; 4] {
    [
        NativeTarget::linux_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
    ]
}

pub(crate) fn execute_operation(
    builder: &Builder<'_>,
    bytes: &mut [u8],
    frame: &[(selected_instructions::FrameStorageSlotId, u64)],
) -> Option<Vec<u64>> {
    use selected_instructions::{SelectedBlockId, SelectedTerminator};
    let continuation = builder.open_block.unwrap();
    let mut registers = vec![0; builder.registers.len()];
    let mut current = SelectedBlockId(0);
    let mut visits = 0;
    while current != continuation.id {
        visits += 1;
        assert!(visits < 100_000, "operation did not terminate");
        let block = builder
            .implementation_blocks
            .iter()
            .find(|block| block.id == current)
            .unwrap();
        let compared = execute_with_frame(&block.instructions, &mut registers, bytes, frame);
        current = match &block.terminator {
            SelectedTerminator::Jump { successor, .. } => successor.block,
            SelectedTerminator::ConditionalBranch {
                when_nonzero,
                when_zero,
                ..
            } => {
                if compared.0 != compared.1 {
                    when_nonzero.block
                } else {
                    when_zero.block
                }
            }
            SelectedTerminator::OperationTrap { .. } => return None,
            unexpected @ SelectedTerminator::EliminateEmpty { .. }
            | unexpected @ SelectedTerminator::InvokeNoNormal { .. }
            | unexpected @ SelectedTerminator::OperationInvokeNoNormal { .. }
            | unexpected @ SelectedTerminator::Crash { .. }
            | unexpected @ SelectedTerminator::PrivilegeExit { .. }
            | unexpected @ SelectedTerminator::HostedExitProcess { .. }
            | unexpected @ SelectedTerminator::ConditionalBranchZero { .. }
            | unexpected @ SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | unexpected @ SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | unexpected @ SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | unexpected @ SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | unexpected @ SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | unexpected @ SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | unexpected @ SelectedTerminator::Return { .. }
            | unexpected @ SelectedTerminator::TailCall { .. } => {
                panic!("unexpected operation control {unexpected:?}")
            }
        };
    }
    execute_with_frame(
        &builder.instructions[continuation.start..],
        &mut registers,
        bytes,
        frame,
    );
    Some(registers)
}

#[test]
fn failed_operation_assertion_traps_without_a_source_edge_or_continuation() {
    use crate::instruction_selection::selection::construction::scalar_graph::operation_control::{
        self, OpenBlock,
    };
    use selected_instructions::{SelectedBlockId, SelectedBlockOrigin, SelectedTerminator};
    use semantic_vocabulary::BlockId;
    for target in targets() {
        for input in [0, 1, 7] {
            with_builder(target, |builder, row| {
                builder.open_block = Some(OpenBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(7).unwrap()),
                    start: 0,
                });
                builder.next_block = 1;
                let place = PlaceId::new(19).unwrap();
                let pointer = fragmented_scalar::constant(builder, row, place, 0).unwrap();
                let predicate = fragmented_scalar::constant(builder, row, place, input).unwrap();
                operation_control::require_nonzero(builder, row, predicate).unwrap();
                let one = fragmented_scalar::constant(builder, row, place, 1).unwrap();
                ScalarImageCodec::Bytes {
                    byte_offset: 0,
                    width: 8,
                }
                .write(
                    builder,
                    row,
                    ImageHome {
                        storage: fragmented_scalar::StorageAccess::Place {
                            indices: &[],
                            byte_offset: 0,
                        },
                        place,
                        pointer,
                        byte_offset: 0,
                    },
                    one,
                )
                .unwrap();
                let continuation = builder.open_block.unwrap();
                let mut registers = vec![0; builder.registers.len()];
                let mut bytes = [0xa5; 8];
                let mut current = SelectedBlockId(0);
                let mut trapped = false;
                for _ in 0..4 {
                    if current == continuation.id {
                        execute(
                            &builder.instructions[continuation.start..],
                            &mut registers,
                            &mut bytes,
                        );
                        break;
                    }
                    let block = builder
                        .implementation_blocks
                        .iter()
                        .find(|block| block.id == current)
                        .unwrap();
                    let compared = execute(&block.instructions, &mut registers, &mut bytes);
                    match &block.terminator {
                        SelectedTerminator::ConditionalBranch {
                            when_nonzero,
                            when_zero,
                            ..
                        } => {
                            current = if compared.0 != compared.1 {
                                when_nonzero.block
                            } else {
                                when_zero.block
                            };
                        }
                        SelectedTerminator::OperationTrap {
                            operation,
                            instruction,
                        } => {
                            assert_eq!(*operation, row.operation);
                            assert_eq!(instruction.kind, SelectedInstructionKind::Crash);
                            assert!(
                                instruction.provenance.edges.is_empty()
                                    && instruction.provenance.work.is_empty()
                            );
                            assert!(
                                selected_instructions::terminator_successors(&block.terminator)
                                    .is_empty()
                            );
                            trapped = true;
                            break;
                        }
                        unexpected @ SelectedTerminator::EliminateEmpty { .. }
                        | unexpected @ SelectedTerminator::InvokeNoNormal { .. }
                        | unexpected @ SelectedTerminator::OperationInvokeNoNormal { .. }
                        | unexpected @ SelectedTerminator::Crash { .. }
                        | unexpected @ SelectedTerminator::PrivilegeExit { .. }
                        | unexpected @ SelectedTerminator::HostedExitProcess { .. }
                        | unexpected @ SelectedTerminator::Jump { .. }
                        | unexpected @ SelectedTerminator::ConditionalBranchZero { .. }
                        | unexpected @ SelectedTerminator::ConditionalBranchU64LessThan { .. }
                        | unexpected @ SelectedTerminator::ConditionalBranchI64LessThan { .. }
                        | unexpected @ SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                            ..
                        }
                        | unexpected @ SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                            ..
                        }
                        | unexpected @ SelectedTerminator::ConditionalBranchU64LessOrEqual {
                            ..
                        }
                        | unexpected @ SelectedTerminator::ConditionalBranchU64GreaterThan {
                            ..
                        }
                        | unexpected @ SelectedTerminator::Return { .. }
                        | unexpected @ SelectedTerminator::TailCall { .. } => {
                            panic!("unexpected assertion control {unexpected:?}")
                        }
                    }
                }
                assert_eq!(trapped, input == 0);
                assert_eq!(
                    bytes,
                    if trapped {
                        [0xa5; 8]
                    } else {
                        1_u64.to_le_bytes()
                    }
                );
            });
        }
    }
}

#[test]
fn operation_owned_nested_loops_execute_without_semantic_edges() {
    use crate::instruction_selection::selection::construction::scalar_graph::operation_control::{
        self, OpenBlock,
    };
    use selected_instructions::{
        SelectedBlockId, SelectedBlockOrigin, SelectedSuccessorRole, SelectedTerminator,
    };
    use semantic_vocabulary::BlockId;
    for target in targets() {
        for count in [0_u64, 1, 32] {
            with_builder(target, |builder, row| {
                let source = BlockId::new(7).unwrap();
                builder.open_block = Some(OpenBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(source),
                    start: 0,
                });
                builder.next_block = 1;
                let place = PlaceId::new(19).unwrap();
                let pointer = fragmented_scalar::constant(builder, row, place, 0).unwrap();
                let home = ImageHome {
                    storage: fragmented_scalar::StorageAccess::Place {
                        indices: &[],
                        byte_offset: 0,
                    },
                    place,
                    pointer,
                    byte_offset: 0,
                };
                let codec = |byte_offset| ScalarImageCodec::Bytes {
                    byte_offset,
                    width: 8,
                };
                let decrement = |builder: &mut Builder<'_>, byte_offset| {
                    let current = codec(byte_offset).read(builder, row, home)?;
                    let one = fragmented_scalar::constant(builder, row, place, 1)?;
                    let next = fragmented_scalar::binary(
                        builder,
                        row,
                        place,
                        SelectedInstructionKind::WrappingSubtractI64,
                        current,
                        one,
                    )?;
                    codec(byte_offset).write(builder, row, home, next)
                };
                let preceding = OperationId::new(70).unwrap();
                builder.pending_provenance = SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        operations: vec![preceding],
                        work: vec![operation_evidence::provenance::WorkSettlement {
                            site: operation_evidence::provenance::PsiProvenance::Operation(
                                preceding,
                            ),
                            units: 3,
                        }],
                        ..Default::default()
                    },
                );
                operation_control::while_nonzero(
                    builder,
                    row,
                    |builder| codec(0).read(builder, row, home),
                    |builder| {
                        let two = fragmented_scalar::constant(builder, row, place, 2)?;
                        codec(8).write(builder, row, home, two)?;
                        operation_control::while_nonzero(
                            builder,
                            row,
                            |builder| codec(8).read(builder, row, home),
                            |builder| {
                                let accumulated = codec(16).read(builder, row, home)?;
                                let one = fragmented_scalar::constant(builder, row, place, 1)?;
                                let next = fragmented_scalar::binary(
                                    builder,
                                    row,
                                    place,
                                    SelectedInstructionKind::WrappingAddI64,
                                    accumulated,
                                    one,
                                )?;
                                codec(16).write(builder, row, home, next)?;
                                decrement(builder, 8)
                            },
                        )?;
                        decrement(builder, 0)
                    },
                )
                .unwrap();
                let one = fragmented_scalar::constant(builder, row, place, 1).unwrap();
                codec(24).write(builder, row, home, one).unwrap();
                let continuation = builder.open_block.unwrap();
                assert_eq!(builder.implementation_blocks.len(), 6);
                let mut registers = vec![0; builder.registers.len()];
                let mut bytes = vec![0; 40];
                bytes[..8].copy_from_slice(&count.to_le_bytes());
                bytes[32..].fill(0xa7);
                let mut current = SelectedBlockId(0);
                let mut visits = 0;
                let mut charged = 0;
                while current != continuation.id {
                    visits += 1;
                    assert!(visits <= 400, "operation loop did not terminate");
                    let block = builder
                        .implementation_blocks
                        .iter()
                        .find(|block| block.id == current)
                        .unwrap();
                    let compared = execute(&block.instructions, &mut registers, &mut bytes);
                    charged += block
                        .instructions
                        .iter()
                        .flat_map(|instruction| &instruction.provenance.work)
                        .map(|settlement| settlement.units)
                        .sum::<u64>();
                    assert!(
                        selected_instructions::terminator_instruction(&block.terminator)
                            .provenance
                            .work
                            .is_empty()
                    );
                    for successor in selected_instructions::terminator_successors(&block.terminator)
                    {
                        assert_eq!(
                            successor.role,
                            SelectedSuccessorRole::OperationContinuation {
                                operation: row.operation
                            }
                        );
                        assert_eq!(successor.psi_edge, None);
                        assert!(
                            successor.work.is_empty()
                                && successor.bindings.is_empty()
                                && successor.structural_bindings.is_empty()
                        );
                    }
                    current = match &block.terminator {
                        SelectedTerminator::Jump { successor, .. } => successor.block,
                        SelectedTerminator::ConditionalBranch {
                            when_nonzero,
                            when_zero,
                            ..
                        } => {
                            if compared.0 != compared.1 {
                                when_nonzero.block
                            } else {
                                when_zero.block
                            }
                        }
                        unexpected @ SelectedTerminator::EliminateEmpty { .. }
                        | unexpected @ SelectedTerminator::InvokeNoNormal { .. }
                        | unexpected @ SelectedTerminator::OperationInvokeNoNormal { .. }
                        | unexpected @ SelectedTerminator::OperationTrap { .. }
                        | unexpected @ SelectedTerminator::Crash { .. }
                        | unexpected @ SelectedTerminator::PrivilegeExit { .. }
                        | unexpected @ SelectedTerminator::HostedExitProcess { .. }
                        | unexpected @ SelectedTerminator::ConditionalBranchZero { .. }
                        | unexpected @ SelectedTerminator::ConditionalBranchU64LessThan { .. }
                        | unexpected @ SelectedTerminator::ConditionalBranchI64LessThan { .. }
                        | unexpected @ SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                            ..
                        }
                        | unexpected @ SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                            ..
                        }
                        | unexpected @ SelectedTerminator::ConditionalBranchU64LessOrEqual {
                            ..
                        }
                        | unexpected @ SelectedTerminator::ConditionalBranchU64GreaterThan {
                            ..
                        }
                        | unexpected @ SelectedTerminator::Return { .. }
                        | unexpected @ SelectedTerminator::TailCall { .. } => {
                            panic!("unexpected operation control {unexpected:?}")
                        }
                    };
                }
                execute(
                    &builder.instructions[continuation.start..],
                    &mut registers,
                    &mut bytes,
                );
                assert_eq!(u64::from_le_bytes(bytes[0..8].try_into().unwrap()), 0);
                assert_eq!(
                    u64::from_le_bytes(bytes[16..24].try_into().unwrap()),
                    count * 2
                );
                assert_eq!(u64::from_le_bytes(bytes[24..32].try_into().unwrap()), 1);
                assert_eq!(&bytes[32..], &[0xa7; 8]);
                assert_eq!(
                    charged, 3,
                    "preceding source work executes once, not once per native iteration"
                );
            });
        }
    }
}

#[test]
fn resident_scalar_decode_uses_only_the_declared_width() {
    let cases = [
        (
            LayoutPlacementReport::At { offset: 3 },
            0x0123_4567_89ab_cdef_u64,
            8,
        ),
        (LayoutPlacementReport::At { offset: 3 }, 0xff, 1),
        (LayoutPlacementReport::At { offset: 3 }, 0x80_0000, 3),
    ];
    for target in targets() {
        for (placement, expected, width) in cases {
            with_builder(target, |builder, row| {
                let owner = PlaceId::new(9).unwrap();
                let backing = fragmented_scalar::constant(builder, row, owner, 11).unwrap();
                let decoded =
                    decode_scalar(builder, row, owner, backing, width, &[placement]).unwrap();
                let mut bytes = [0xa5; 40];
                let n = usize::try_from(width).unwrap();
                bytes[14..14 + n].copy_from_slice(&expected.to_le_bytes()[..n]);
                let original = bytes;
                let mut registers = vec![0; builder.registers.len()];
                execute(&builder.instructions, &mut registers, &mut bytes);
                assert_eq!(registers[decoded.0 as usize], expected);
                assert_eq!(bytes, original, "decoding must not mutate the resident");
                assert!(builder.transport.memory.iter().all(|access| {
                    access.place == owner
                        && access.origin
                            == selected_instructions::SelectedMemoryAccessOrigin::Operation(
                                row.operation,
                            )
                }));
            });
        }
    }
}

#[test]
fn resident_fragment_transfer_preserves_unrelated_output_bits() {
    for target in targets() {
        with_builder(target, |builder, row| {
            let owner = PlaceId::new(9).unwrap();
            let destination = PlaceId::new(10).unwrap();
            let backing = fragmented_scalar::constant(builder, row, owner, 0).unwrap();
            let placements = [
                LayoutPlacementReport::Bits {
                    container: 1,
                    container_width: 16,
                    destination_lsb: 5,
                    source_lsb: 0,
                    width: 5,
                },
                LayoutPlacementReport::Bits {
                    container: 5,
                    container_width: 8,
                    destination_lsb: 2,
                    source_lsb: 5,
                    width: 3,
                },
            ];
            let decoded = decode_scalar(builder, row, owner, backing, 1, &placements).unwrap();
            let pointer = fragmented_scalar::constant(builder, row, destination, 16).unwrap();
            let output = AuthoredBitFragments::new([AuthoredBitFragment {
                container_byte_offset: 2,
                container_width_bits: 16,
                destination_lsb: 3,
                source_lsb: 0,
                width: 8,
            }]);
            fragmented_scalar::write_register(
                builder,
                row,
                fragmented_scalar::StorageTarget::place(destination, pointer, &[]),
                2,
                &output,
                decoded,
                None,
            )
            .unwrap();
            let mut bytes = [0xa5; 32];
            bytes[1..3].copy_from_slice(&(0b10101_u16 << 5).to_le_bytes());
            bytes[5] = 0b110 << 2;
            let original = bytes;
            let mut registers = vec![0; builder.registers.len()];
            execute(&builder.instructions, &mut registers, &mut bytes);
            assert_eq!(registers[decoded.0 as usize], 0b110_10101);
            let previous = u16::from_le_bytes([original[18], original[19]]);
            let actual = u16::from_le_bytes([bytes[18], bytes[19]]);
            assert_eq!(actual, (previous & !(0xff << 3)) | (0b110_10101 << 3));
            assert_eq!(&bytes[..18], &original[..18]);
            assert_eq!(&bytes[20..], &original[20..]);
        });
    }
}

#[test]
fn resident_scalar_decode_refuses_invalid_carriers_and_mixed_placements() {
    with_builder(NativeTarget::linux_x64(), |builder, row| {
        let owner = PlaceId::new(9).unwrap();
        let backing = fragmented_scalar::constant(builder, row, owner, 0).unwrap();
        assert!(
            decode_scalar(
                builder,
                row,
                owner,
                backing,
                9,
                &[LayoutPlacementReport::At { offset: 0 }]
            )
            .is_err()
        );
        assert!(
            decode_scalar(
                builder,
                row,
                owner,
                backing,
                8,
                &[
                    LayoutPlacementReport::At { offset: 0 },
                    LayoutPlacementReport::Bits {
                        container: 8,
                        container_width: 8,
                        destination_lsb: 0,
                        source_lsb: 0,
                        width: 8
                    },
                ]
            )
            .is_err()
        );
        assert!(
            decode_scalar(
                builder,
                row,
                owner,
                backing,
                1,
                &[LayoutPlacementReport::Bits {
                    container: 0,
                    container_width: 8,
                    destination_lsb: 7,
                    source_lsb: 0,
                    width: 2
                },]
            )
            .is_err()
        );
    });
}

#[test]
fn resident_array_transfer_keeps_source_and_destination_strides_independent() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralFieldId};
    use terminal_psi::{BindingRelevance, StructuralFieldType, TerminalIdentityIndex};
    let scalar = StructuralTypeId::new(1).unwrap();
    let array = StructuralTypeId::new(2).unwrap();
    let types = vec![
        declaration(
            scalar,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            )),
        ),
        declaration(
            array,
            StructuralTypeShape::FixedArray {
                element: scalar,
                length: terminal_psi::ArrayExtent::Literal(2),
            },
        ),
    ];
    let types = crate::instruction_selection::native_geometry::NativeGeometry::new(
        &types,
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let field = StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(1).unwrap(),
        identity: TerminalIdentityIndex(1),
        relevance: BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(array),
        storage: Some(AuthoredFieldStorage::Repeated {
            byte_offset: 16,
            element_stride: 12,
        }),
    };
    let scattered = aggregate_chunks(
        &types,
        &field,
        24,
        &[
            LayoutPlacementReport::At { offset: 40 },
            LayoutPlacementReport::At { offset: 20 },
        ],
    )
    .unwrap();
    assert_eq!(
        scattered,
        vec![
            ImageChunk {
                source_offset: 20,
                destination_offset: 0,
                byte_count: 4
            },
            ImageChunk {
                source_offset: 40,
                destination_offset: 12,
                byte_count: 4
            },
        ]
    );
    let contiguous = aggregate_chunks(
        &types,
        &field,
        24,
        &[LayoutPlacementReport::At { offset: 20 }],
    )
    .unwrap();
    assert_eq!(
        contiguous,
        vec![
            ImageChunk {
                source_offset: 20,
                destination_offset: 0,
                byte_count: 4
            },
            ImageChunk {
                source_offset: 24,
                destination_offset: 12,
                byte_count: 4
            },
        ]
    );
    assert!(
        aggregate_chunks(
            &types,
            &field,
            12,
            &[LayoutPlacementReport::At { offset: 20 }]
        )
        .is_err()
    );
    assert!(aggregate_chunks(&types, &field, 24, &[]).is_err());
    assert!(
        aggregate_chunks(
            &types,
            &field,
            8,
            &[LayoutPlacementReport::At { offset: 20 }]
        )
        .is_err(),
        "the dense payload size cannot stand in for the owned field's extent"
    );
}

#[test]
fn placement_decision_geometry_handles_high_addresses_and_nonzero_residue() {
    for (base, modulus, residue) in [(u64::MAX - 7, 8, 0), (u64::MAX - 3, 8, 4), (u64::MAX, 1, 0)] {
        with_builder(NativeTarget::macos_arm64(), |builder, row| {
            let owner = PlaceId::new(9).unwrap();
            let base = fragmented_scalar::constant(builder, row, owner, base).unwrap();
            let available = fragmented_scalar::constant(builder, row, owner, u64::MAX).unwrap();
            let supply = fragmented_scalar::constant(builder, row, owner, 1).unwrap();
            let decision = decide_constants(
                builder, row, owner, base, available, 8, modulus, residue, supply,
            )
            .unwrap();
            let mut registers = vec![0; builder.registers.len()];
            execute(&builder.instructions, &mut registers, &mut []);
            assert_eq!(registers[decision.ready.0 as usize], 1);
            assert_eq!(registers[decision.outcome_tag.0 as usize], 0);
            for (modulus, residue) in [(0, 0), (3, 0), (8, 8)] {
                let decision = decide_constants(
                    builder, row, owner, base, available, 8, modulus, residue, supply,
                )
                .unwrap();
                let mut registers = vec![0; builder.registers.len()];
                execute(&builder.instructions, &mut registers, &mut []);
                assert_eq!(registers[decision.ready.0 as usize], 0);
                assert_eq!(registers[decision.outcome_tag.0 as usize], 1);
            }
        });
    }
}

fn decide_constants(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    owner: PlaceId,
    base: VirtualRegisterId,
    available: VirtualRegisterId,
    image_length: u64,
    modulus: u64,
    residue: u64,
    supply: VirtualRegisterId,
) -> Result<outcome::PlacementDecision, SelectedInstructionError> {
    let modulus = fragmented_scalar::constant(builder, row, owner, modulus)?;
    let residue = fragmented_scalar::constant(builder, row, owner, residue)?;
    outcome::decide(
        builder,
        row,
        owner,
        base,
        available,
        image_length,
        modulus,
        residue,
        supply,
    )
}
