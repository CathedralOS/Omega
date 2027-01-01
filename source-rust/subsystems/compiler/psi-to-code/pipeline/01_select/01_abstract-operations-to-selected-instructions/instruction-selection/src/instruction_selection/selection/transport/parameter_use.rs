// Checks whether a structural place is referenced by any instruction,
// terminator, cleanup call, or established-view transfer in a native function.

use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarInstructionKind,
};
use semantic_vocabulary::PlaceId;

fn call_uses_referent(call: &LegalizedScalarCall, place: PlaceId) -> bool {
    call.arguments.iter().any(|argument| {
        matches!(argument, LegalizedScalarArgument::Structural { semantic, .. } if semantic.place == place)
    })
}

pub(crate) fn referent_used(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> bool {
    if super::super::established_view_input::transferred(source, place) {
        return true;
    }
    source.blocks.iter().any(|block| {
        if block
            .terminator
            .cleanup_calls()
            .any(|(_, call)| call_uses_referent(call, place))
        {
            return true;
        }
        let terminator_uses = match &block.terminator {
            legalized_operations::LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
                call_uses_referent(call, place)
            }
            legalized_operations::LegalizedScalarTerminator::StructuralCase {
                source, cases, ..
            } => {
                source.place() == place
                    || cases.iter().any(|case| {
                        case.structural_bindings
                            .iter()
                            .any(|binding| binding.semantic.argument.place == place)
                    })
            }
            legalized_operations::LegalizedScalarTerminator::PrivilegeExit {
                restored_registers: Some(regs),
                ..
            } => regs.source == place,
            legalized_operations::LegalizedScalarTerminator::EliminateEmpty { source, .. } => {
                *source == place
            }
            legalized_operations::LegalizedScalarTerminator::ExternalCompletion {
                structural_arguments,
                ..
            } => structural_arguments
                .iter()
                .any(|argument| argument.place == place),
            legalized_operations::LegalizedScalarTerminator::Return(returned)
            | legalized_operations::LegalizedScalarTerminator::ReturnCleanup { returned, .. } => {
                match &returned.value {
                    legalized_operations::LegalizedScalarReturnValue::StructuralParameter {
                        place: returned,
                    }
                    | legalized_operations::LegalizedScalarReturnValue::SharedDescriptor {
                        place: returned,
                    } => *returned == place,
                    legalized_operations::LegalizedScalarReturnValue::Structural { source } => {
                        source.place() == place
                    }
                    legalized_operations::LegalizedScalarReturnValue::Unit
                    | legalized_operations::LegalizedScalarReturnValue::Value { .. } => false,
                }
            }
            legalized_operations::LegalizedScalarTerminator::Crash { .. }
            | legalized_operations::LegalizedScalarTerminator::PrivilegeExit { .. }
            | legalized_operations::LegalizedScalarTerminator::Jump { .. }
            | legalized_operations::LegalizedScalarTerminator::Conditional { .. } => false,
        };
        terminator_uses
            || block.instructions.iter().any(|row| {
                if let Some(call) = row.call_ref() {
                    return call_uses_referent(call, place);
                }
                if let Some(call) = row.foreign_call() {
                    return call
                        .structural_arguments
                        .iter()
                        .any(|argument| argument.place == place);
                }
                let Some(kind) = row.structural() else {
                    return false;
                };
                match kind {
                LegalizedScalarInstructionKind::RegisterAccess {
                    event: terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. }, ..
                } => *source == place,
                LegalizedScalarInstructionKind::ByteSequenceLength { source, .. }
                | LegalizedScalarInstructionKind::ByteSequenceSubslice { source, .. }
                | LegalizedScalarInstructionKind::ElementViewSubslice { source, .. }
                | LegalizedScalarInstructionKind::EstablishReference { source, .. }
                | LegalizedScalarInstructionKind::UpgradeMutability { source, .. }
                | LegalizedScalarInstructionKind::EstablishAccessReference { source, .. } => source.place == place,
                LegalizedScalarInstructionKind::AtomicAccess { location, .. }
                => location.place == place,
                LegalizedScalarInstructionKind::AccessorScalarAccess { location, transfer, .. } => {
                    location.place == place || matches!(transfer, target_vocabulary::storage::AccessorTransfer::Structural { replacement: Some((argument, _)), .. } if argument.place == place)
                }
                LegalizedScalarInstructionKind::StaticInterrupt { token, .. } => token.place == place,
                LegalizedScalarInstructionKind::InstallStaticInterrupt {
                    arguments, calls, ..
                } => {
                    arguments.iter().any(|argument| argument.place == place)
                        || calls.iter().any(|call| call_uses_referent(call, place))
                }
                LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { left, right, .. } => left.source() == place || right.source() == place,
                LegalizedScalarInstructionKind::ByteSequenceEqual { left, right } => left.source() == place || right.source() == place,
                LegalizedScalarInstructionKind::ByteSequencePredicate { operand, .. } => operand.source() == place,
                LegalizedScalarInstructionKind::ByteSequenceStore { destination, source, .. } => *destination == place || *source == place,
                LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore {
                    destination,
                    source,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteViewFieldStore {
                    destination,
                    source,
                    ..
                } => destination.place == place || *source == place,
                LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                    source: argument,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                    source: argument,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead {
                    source: argument,
                    ..
                } => argument.place == place,
                LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                    destination,
                    ..
                } => destination.place == place,
                LegalizedScalarInstructionKind::StoreStructuralField {
                    destination, value, ..
                } => destination.place() == place || *value == place,
                LegalizedScalarInstructionKind::StructuralScalarFieldStore {
                    destination, ..
                } => destination.place() == place,
                LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { destination, .. } => {
                    destination.place() == place
                }
                LegalizedScalarInstructionKind::ActivateTaskRegister { gdt, task_state, scratch, .. } =>
                    [gdt, task_state, scratch].into_iter().any(|argument| argument.place == place),
LegalizedScalarInstructionKind::ReloadSegmentDescriptors { gdt, scratch, .. } =>
                    [gdt, scratch].into_iter().any(|argument| argument.place == place),
                LegalizedScalarInstructionKind::ObserveStorageLocation { source, .. }
                | LegalizedScalarInstructionKind::GlobalDescriptorTable { source, .. }
                | LegalizedScalarInstructionKind::FxState { source, .. }
                | LegalizedScalarInstructionKind::PrimitiveScalarRead { source, .. }
                | LegalizedScalarInstructionKind::StructuralCaseMembership { source, .. }
                | LegalizedScalarInstructionKind::StructuralLeafCopy { source, .. } => {
                    *source == place
                }
                LegalizedScalarInstructionKind::PackedIntegerUnary { source, .. }
                | LegalizedScalarInstructionKind::PackedFloatUnary { source, .. } => {
                    source.place == place
                }
                LegalizedScalarInstructionKind::PackedIntegerBinary { left, right, .. }
                | LegalizedScalarInstructionKind::PackedFloatBinary { left, right, .. } => {
                    left.place == place || right.place == place
                }
                LegalizedScalarInstructionKind::PackedIntegerTernary { a: first_operand, b: second_operand, c: third_operand, .. }
                | LegalizedScalarInstructionKind::PackedFloatTernary { a: first_operand, b: second_operand, c: third_operand, .. } => {
                    first_operand.place == place || second_operand.place == place || third_operand.place == place
                }
                LegalizedScalarInstructionKind::EstablishElementView { source, .. }
                | LegalizedScalarInstructionKind::CoreResidentStore {
                    value: target_vocabulary::CoreResidentValueSource::Structural { source, .. },
                    ..
                }
                | LegalizedScalarInstructionKind::CoreResidentProject {
                    address_source:
                        target_vocabulary::CoreResidentAddressSource::PinnedField { source, .. }
                        | target_vocabulary::CoreResidentAddressSource::PlaceAddress {
                            source, ..
                        },
                    ..
                }
                | LegalizedScalarInstructionKind::ElementViewRead { source, .. }
                | LegalizedScalarInstructionKind::ElementViewWrite {
                    destination: source,
                    ..
                }
                | LegalizedScalarInstructionKind::ElementViewLength { source, .. }
                | LegalizedScalarInstructionKind::ByteSequenceRead { source, .. }
                | LegalizedScalarInstructionKind::ByteSequenceWrite {
                    destination: source,
                    ..
                } => source.place == place,
                LegalizedScalarInstructionKind::Call(call) => call_uses_referent(call, place),
                LegalizedScalarInstructionKind::NormalizedForeignCall(call) => call
                    .structural_arguments
                    .iter()
                    .any(|argument| argument.place == place),
                LegalizedScalarInstructionKind::ElementViewFixedArray { source, .. }
                | LegalizedScalarInstructionKind::ReleaseActivationClaim { source, .. }
                | LegalizedScalarInstructionKind::SplitActivationClaim { source, .. }
                | LegalizedScalarInstructionKind::DecomposeStructuralValue { subject: source } => {
                    source.place == place
                }
                LegalizedScalarInstructionKind::MergeActivationClaim { lower, upper, .. } => {
                    lower.place == place || upper.place == place
                }
                LegalizedScalarInstructionKind::ReleaseReference { source, .. }
                | LegalizedScalarInstructionKind::PrimitiveLocalStore {
                    destination: source,
                    ..
                } => *source == place,
                LegalizedScalarInstructionKind::AccessLifecycle { operands, .. } => {
                    operands.arguments().any(|argument| argument.place == place)
                }
                LegalizedScalarInstructionKind::EstablishRecord { fields, .. }
                | LegalizedScalarInstructionKind::EstablishCase { fields, .. } => {
                    fields.iter().any(|field| {
                        matches!(
                            &field.value,
                            terminal_psi::RecordFieldValue::Structural(argument)
                                if argument.place == place
                        )
                    })
                }
                LegalizedScalarInstructionKind::EstablishStructuralArray { elements, .. } => {
                    elements.iter().any(|argument| argument.place == place)
                }
                LegalizedScalarInstructionKind::BoundarySettlement(settlement) => settlement
                    .arguments
                    .iter()
                    .any(|argument| argument.place == place),
                LegalizedScalarInstructionKind::RegisterAccess { .. }
                | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                | LegalizedScalarInstructionKind::MachineAddress { .. }
                | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                | LegalizedScalarInstructionKind::PortWrite { .. }
                | LegalizedScalarInstructionKind::AtomicFence { .. }
                | LegalizedScalarInstructionKind::SelectMachine { .. }
                | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                | LegalizedScalarInstructionKind::BorrowAt { .. }
                | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                | LegalizedScalarInstructionKind::Constant(_)
                | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
                | LegalizedScalarInstructionKind::BooleanNot { .. }
                | LegalizedScalarInstructionKind::IntegerWiden { .. }
                | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                | LegalizedScalarInstructionKind::ScalarSelect { .. }
                | LegalizedScalarInstructionKind::ScalarClassify { .. }
                | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
                | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingConvert { .. }
                | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                | LegalizedScalarInstructionKind::WrappingDivide { .. }
                | LegalizedScalarInstructionKind::WrappingAdd { .. }
                | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                | LegalizedScalarInstructionKind::ExactBinary { .. }
                | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                | LegalizedScalarInstructionKind::BitwiseOr { .. }
                | LegalizedScalarInstructionKind::BitwiseXor { .. }
                | LegalizedScalarInstructionKind::BitwiseNot { .. }
                | LegalizedScalarInstructionKind::BitOp { .. }
                | LegalizedScalarInstructionKind::Compare { .. }
                | LegalizedScalarInstructionKind::CoreResidentStore {
                    value:
                        target_vocabulary::CoreResidentValueSource::Scalar { .. }
                        | target_vocabulary::CoreResidentValueSource::ZeroBytes { .. }
                        | target_vocabulary::CoreResidentValueSource::CopyBytes { .. },
                    ..
                }
                | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                | LegalizedScalarInstructionKind::CoreResidentProject {
                    address_source:
                        target_vocabulary::CoreResidentAddressSource::ScalarAddress(_)
                        | target_vocabulary::CoreResidentAddressSource::Slice { .. },
                    ..
                } => false,
                }
            })
    })
}

#[cfg(test)]
mod tests {
    use super::referent_used;
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometry};
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use legalized_operations::*;
    use operation_evidence::provenance::EffectLink;
    use semantic_vocabulary::{
        BlockId, BoundaryMachineId, EdgeId, ExternalCompletionKind, MachineId, PlaceId,
        StructuralCaseId, StructuralTypeId,
    };
    use target::NativeTarget;
    use terminal_psi::{StructuralAccess, StructuralArgument, StructuralMultiplicity};

    fn base_function(
        terminator: LegalizedScalarTerminator,
    ) -> crate::test_support::fixtures::FunctionFixture {
        let block_1 = BlockId::new(1).unwrap();
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::macos_arm64()),
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: Vec::new(),
            entry_block: block_1,
            structural: None,
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: Vec::new(),
                structural_parameters: std::sync::Arc::from([]),
                instructions: Vec::new(),
                terminator,
            }],
        }
    }

    #[test]
    fn referent_used_covers_structural_case_bindings_structural_return_external_completion_and_empty()
     {
        let p_used = PlaceId::new(1).unwrap();
        let p_other = PlaceId::new(2).unwrap();
        let p_unused = PlaceId::new(3).unwrap();
        let st = StructuralTypeId::new(1).unwrap();
        let block_1 = BlockId::new(1).unwrap();
        let effect = EffectLink {
            input: 0,
            output: 0,
        };
        let geometry = NativeGeometry::new(&[], NativeTarget::macos_arm64()).unwrap();

        // 1. StructuralCase arm structural_bindings
        let case_func = base_function(LegalizedScalarTerminator::StructuralCase {
            psi_block: block_1,
            source: LegalizedStructuralCaseSource::Parameter {
                declaration: terminal_psi::StructuralParameterDeclaration {
                    place: p_other,
                    position: 0,
                    structural_type: st,
                    access: StructuralAccess::SharedBorrow,
                    multiplicity: StructuralMultiplicity::Affine,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                },
            },
            path: Vec::new().into(),
            indices: Vec::new().into(),
            root_shape: ValueShape::integer(8, 8),
            byte_offset: 0,
            layout: calling_conventions::ConventionalSumLayout {
                shape: ValueShape::integer(8, 8),
                tag_byte_offset: 0,
                tag_shape: ValueShape::integer(1, 1),
                case_tag_values: None,
                common_fields: Vec::new(),
                payload_byte_offset: 8,
                cases: Vec::new(),
                discriminant: layout_plans::SumDiscriminantEncoding::Tagged,
            }
            .into(),
            pointer_slots: Vec::new().into(),
            region_byte_size: 8,
            cases: vec![LegalizedStructuralCaseSuccessor {
                edge: EdgeId::new(1).unwrap(),
                target: block_1,
                case: StructuralCaseId::new(1).unwrap(),
                case_tag: 0,
                payloads: std::sync::Arc::from([]),
                structural_bindings: vec![LegalizedStructuralBinding {
                    semantic: operation_operands::values::AbstractStructuralBinding {
                        parameter: p_other,
                        argument: StructuralArgument {
                            place: p_used,
                            path: Vec::new().into(),
                            access: StructuralAccess::SharedBorrow,
                        },
                    },
                    indices: Vec::new().into(),
                }]
                .into(),
                cleanup_actions: std::sync::Arc::from([]),
                cleanup_calls: std::sync::Arc::from([]),
                work: std::sync::Arc::from([]),
            }]
            .into(),
            effect,
            ownership: Vec::new().into(),
        });
        let fixture = crate::test_support::fixture_slab(case_func.clone());
        let case_native = NativeFunction::new(&fixture, &geometry);
        assert!(referent_used(&case_native, p_used));
        assert!(!referent_used(&case_native, p_unused));

        // 2. Return(Structural)
        let ret_func = base_function(LegalizedScalarTerminator::Return(LegalizedScalarReturn {
            edge: EdgeId::new(1).unwrap(),
            value: LegalizedScalarReturnValue::Structural {
                source: LegalizedStructuralCaseSource::Parameter {
                    declaration: terminal_psi::StructuralParameterDeclaration {
                        place: p_used,
                        position: 0,
                        structural_type: st,
                        access: StructuralAccess::SharedBorrow,
                        multiplicity: StructuralMultiplicity::Affine,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                    },
                },
            },
            work: Vec::new().into(),
            effect,
            ownership: Vec::new().into(),
        }));
        let fixture = crate::test_support::fixture_slab(ret_func.clone());
        let ret_native = NativeFunction::new(&fixture, &geometry);
        assert!(referent_used(&ret_native, p_used));
        assert!(!referent_used(&ret_native, p_unused));

        // 3. ExternalCompletion structural_arguments
        let ext_call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::macos_arm64()),
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let ext_func = base_function(LegalizedScalarTerminator::ExternalCompletion {
            psi_edge: EdgeId::new(1).unwrap(),
            boundary: BoundaryMachineId::new(1).unwrap(),
            kind: ExternalCompletionKind::ProcessExit,
            arguments: Vec::new().into(),
            binding: target_vocabulary::ExternalCompletionBinding::Checked {
                callee: MachineId::new(2).unwrap(),
                origin: target_vocabulary::NativeCallOrigin::Authored.into(),
                call_plan: ext_call_plan,
            },
            structural_arguments: vec![StructuralArgument {
                place: p_used,
                path: Vec::new().into(),
                access: StructuralAccess::SharedBorrow,
            }]
            .into(),
            requirement_obligations: Vec::new().into(),
            frontier_lower_bound: Vec::new().into(),
            work: Vec::new().into(),
            effect,
            ownership: Vec::new().into(),
        });
        let fixture = crate::test_support::fixture_slab(ext_func.clone());
        let ext_native = NativeFunction::new(&fixture, &geometry);
        assert!(referent_used(&ext_native, p_used));
        assert!(!referent_used(&ext_native, p_unused));

        // 4. EliminateEmpty source
        let empty_func = base_function(LegalizedScalarTerminator::EliminateEmpty {
            psi_edge: EdgeId::new(1).unwrap(),
            source: p_used,
            path: Vec::new().into(),
            work: Vec::new().into(),
            effect,
            ownership: Vec::new().into(),
        });
        let fixture = crate::test_support::fixture_slab(empty_func.clone());
        let empty_native = NativeFunction::new(&fixture, &geometry);
        assert!(referent_used(&empty_native, p_used));
        assert!(!referent_used(&empty_native, p_unused));
    }
}
