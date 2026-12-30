// Unit tests for exit-contract ABI policy, callback/syscall/return/atomic/float/memory admission in `exit_contract`.

use super::instructions::*;
use super::*;
use encoding_admission::exit_requirements::scalar_return_view;
use machine_code::{
    SelectedFormDecodedFootprint, SelectedFormEncodingRow, SelectedFormEncodingState,
    SelectedFormMachineDisposition,
};
use register_model::RegisterOperandAccess;
use selected_instructions::{
    MachineAlternativeFamily, SelectedInstruction, SelectedInstructionKind,
};

fn test_exit_abi(target: NativeTarget) -> TargetExitAbi {
    TargetExitAbi::from_environment(
        &register_environment::baseline_target_register_environment(target).unwrap(),
    )
}

fn validate_non_return(
    architecture: Architecture,
    instruction: SelectedInstructionId,
    kind: SelectedInstructionKind,
    encoding: &SelectedFormEncodingRow,
    layout: &ResolvedSelectedFormRow,
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<(), WholeFunctionExitContractError> {
    let obligation = encoding_admission::exit_requirements::prepare_non_return(
        architecture,
        instruction,
        kind,
        encoding,
        encoded,
    );
    validate_current_non_return(
        instruction,
        &obligation,
        &ExitInstructionEncoding::from_row(encoding),
        layout,
        encoded,
    )
}

fn encoded_form_and_layout(
    instruction: SelectedInstructionId,
    alternative: selected_instructions::MachineAlternativeKey,
    code: machine_code::SelectedFormEncodedByteSpan,
    footprint: machine_code::SelectedFormDecodedFootprintHandle,
    bytes: Vec<u8>,
) -> (SelectedFormEncodingRow, ResolvedSelectedFormRow) {
    (
        SelectedFormEncodingRow {
            instruction,
            alternative,
            machine_disposition: SelectedFormMachineDisposition::RetainedV1,
            address: machine_code::SelectedFormAddressHandle::default(),
            state: SelectedFormEncodingState::Encoded,
            code,
            footprint,
        },
        ResolvedSelectedFormRow {
            instruction,
            alternative,
            offset: 0,
            bytes: bytes.into(),
            branch: None,
            internal_machine_fixup: None,
            normalized_foreign_call_fixup: None,
            image_address_fixup: None,
        },
    )
}

fn validated_aarch64_form_fixture(
    encoded: &isa_aarch64::ValidatedAarch64SelectedFormEncoding,
    instruction: SelectedInstructionId,
    alternative: selected_instructions::MachineAlternativeKey,
    kind: SelectedInstructionKind,
) -> (
    machine_code::SelectedFormEncodedRowStore,
    SelectedFormEncodingRow,
    ResolvedSelectedFormRow,
) {
    let effects = &encoded.footprint().encoded;
    let mut store = machine_code::SelectedFormEncodedRowStore::new();
    let (code, interned_footprint) = store.intern(
        encoded.bytes(),
        SelectedFormDecodedFootprint {
            register_reads: encoded.footprint().register_reads.clone(),
            register_writes: encoded.footprint().register_writes.clone(),
            implicit_defs: effects.implicit_unit_defs.clone(),
            implicit_clobbers: effects.implicit_unit_clobbers.clone(),
            encoded: effects.clone(),
        },
    );
    let (encoding, layout) = encoded_form_and_layout(
        instruction,
        alternative,
        code,
        interned_footprint,
        encoded.bytes().to_vec(),
    );
    validate_non_return(
        Architecture::Aarch64,
        instruction,
        kind,
        &encoding,
        &layout,
        &store,
    )
    .unwrap();
    (store, encoding, layout)
}

fn form_fixture(
    kind: SelectedInstructionKind,
    alternative: selected_instructions::MachineAlternativeKey,
    registers: &[RegisterViewId],
) -> (
    machine_code::SelectedFormEncodedRowStore,
    SelectedFormEncodingRow,
    ResolvedSelectedFormRow,
) {
    let encoded = isa_aarch64::encode_aarch64_selected_form(
        isa_aarch64::validated_aarch64_physical_register_model(),
        kind,
        alternative,
        registers,
    )
    .unwrap();
    validated_aarch64_form_fixture(&encoded, SelectedInstructionId(1), alternative, kind)
}

fn validated_aarch64_addressed_form_fixture(
    encoded: &isa_aarch64::ValidatedAarch64SelectedFormEncoding,
    instruction: SelectedInstructionId,
    alternative: selected_instructions::MachineAlternativeKey,
    kind: SelectedInstructionKind,
    symbolic: post_allocation_machine::PhysicalAddressOperation,
) -> (
    machine_code::SelectedFormEncodedRowStore,
    SelectedFormEncodingRow,
    ResolvedSelectedFormRow,
) {
    let effects = &encoded.footprint().encoded;
    let mut store = machine_code::SelectedFormEncodedRowStore::new();
    let (code, interned_footprint) = store.intern(
        encoded.bytes(),
        SelectedFormDecodedFootprint {
            register_reads: Vec::new(),
            register_writes: Vec::new(),
            implicit_defs: effects.implicit_unit_defs.clone(),
            implicit_clobbers: effects.implicit_unit_clobbers.clone(),
            encoded: effects.clone(),
        },
    );
    let (mut encoding, layout) = encoded_form_and_layout(
        instruction,
        alternative,
        code,
        interned_footprint,
        encoded.bytes().to_vec(),
    );
    encoding.address = store.push_address(machine_code::ResolvedPhysicalAddress {
        symbolic,
        frame_alignment_bytes: 1,
        displacement: 16,
    });
    validate_non_return(
        Architecture::Aarch64,
        instruction,
        kind,
        &encoding,
        &layout,
        &store,
    )
    .unwrap();
    (store, encoding, layout)
}

type NonReturnCase<'a> = (
    SelectedInstructionId,
    SelectedInstructionKind,
    &'a SelectedFormEncodingRow,
    &'a ResolvedSelectedFormRow,
    &'a machine_code::SelectedFormEncodedRowStore,
);

fn assert_non_return_refused(message: &str, case: NonReturnCase<'_>) {
    let (instruction, kind, encoding, layout, store) = case;
    assert!(
        validate_non_return(
            Architecture::Aarch64,
            instruction,
            kind,
            encoding,
            layout,
            store
        )
        .is_err(),
        "{message}"
    );
}

use post_allocation_machine::PhysicalAddressOperation;
use selected_instructions::{
    AtomicForm, AtomicWidth, FloatResultPolicyForm, IeeeFloatArithmeticForm,
    IeeeFloatArithmeticOperation, IeeeFloatFormat, IeeeFloatIntegerCarrier,
    IeeeFloatToIntegerDomain, LocalStorageSlotId, MachineAlternativeKey, MachineSemanticKind,
    SelectedOperand, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{BoundaryMachineId, OperationId, ScalarType, ValueId};

fn contract_with_custody(
    layout_custody: WholeFunctionExitLayoutCustody,
) -> WholeFunctionExitContract {
    WholeFunctionExitContract {
        post_allocation_machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(
            machine_code::test_support::placeholder_machine(),
        ),
        register_environment: register_model::TargetRegisterEnvironmentIdentity::from_bytes(
            [4; 32],
        ),
        physical_register_model: register_model::PhysicalRegisterModelIdentity::from_bytes([5; 32]),
        pre_layout: machine_code::test_support::placeholder_encoding(),
        resolved_layout: crate::test_plans::resolved_layout(),
        layout_custody,
        target: NativeTarget::linux_x64(),
        policy: WholeFunctionExitPolicy::SystemVAMD64FramelessLeafV1,
        frame: WholeFunctionFrameDisposition::FramelessV1,
        hardening: WholeFunctionHardeningPolicy::NoAdditionalEntryExitHardeningV1,
        entry_assumption: WholeFunctionEntryAssumption::CallerReturnAddressAtStackPointerV1,
        stack_pointer: RegisterViewId(0),
        stack_alignment: 16,
        red_zone_bytes: 128,
        result_view: RegisterViewId(1),
        callee_saved_units: Vec::new(),
        functions: Arc::from([]),
    }
}

#[test]
fn a_linux_exit_abi_cannot_authorize_a_windows_exit_on_the_same_register_model() {
    let linux = NativeTarget::linux_x64();
    let windows = NativeTarget::windows_x64();
    let model = isa_x86_64::validated_x86_64_physical_register_model();
    let linux_abi = test_exit_abi(linux);
    let windows_abi = test_exit_abi(windows);
    assert_eq!(linux_abi.model(), windows_abi.model());
    let system_call = isa_x86_64::x86_64_linux_system_call_keys()[0];
    assert!(linux_abi.allows_system_call(system_call));
    assert!(!windows_abi.allows_system_call(system_call));
    assert!(matches!(
        target_contract_inputs(model, windows, &windows_abi),
        Ok((
            WholeFunctionExitPolicy::MicrosoftX64FramelessLeafV1,
            _,
            _,
            _,
            _
        ))
    ));
    assert!(matches!(
        target_contract_inputs(model, windows, &linux_abi),
        Err(WholeFunctionExitContractError::RootMismatch)
    ));
}

#[test]
fn layout_custody_and_frame_disposition_distinguish_contracts() {
    let baseline = contract_with_custody(WholeFunctionExitLayoutCustody::default());
    let mut relaxed = baseline.clone();
    relaxed.layout_custody.relax_conditional_branches = true;
    let mut other_layout = relaxed.clone();
    Arc::make_mut(&mut other_layout.resolved_layout).target = NativeTarget::windows_x64();
    let layout = crate::test_plans::frame_plan();
    let protocol = |bytes: Vec<u8>| {
        Arc::new(TargetFrameProtocolEncodingPlan {
            frame_layout: Arc::clone(&layout),
            register_environment: layout.register_environment,
            physical_register_model: layout.physical_register_model,
            target: layout.target,
            policy: machine_code::TargetFrameProtocolEncodingPolicy::CanonicalFixedFrameV1,
            functions: Vec::new(),
            bytes,
            steps: Vec::new(),
        })
    };
    let mut framed = baseline.clone();
    framed.frame = WholeFunctionFrameDisposition::CanonicalFixedFrameV1 {
        layout: Arc::clone(&layout),
        protocol: protocol(vec![0x55]),
    };
    framed.policy = WholeFunctionExitPolicy::SystemVAMD64CanonicalFixedFrameV1;
    let mut reprotocoled = framed.clone();
    reprotocoled.frame = WholeFunctionFrameDisposition::CanonicalFixedFrameV1 {
        layout: Arc::clone(&layout),
        protocol: protocol(vec![0x90]),
    };

    assert_ne!(baseline, relaxed);
    assert_ne!(relaxed, other_layout);
    assert_ne!(baseline, framed);
    assert_ne!(framed, reprotocoled);
    let mut windows = framed.clone();
    windows.policy = WholeFunctionExitPolicy::MicrosoftX64CanonicalFixedFrameV1;
    assert_ne!(windows, framed);
}

#[test]
fn an_indirect_call_reads_its_selector_not_its_private_owner() {
    let selector = RegisterViewId(3);
    let owner = RegisterViewId(7);
    let reads = [selector, owner];
    assert!(reads_selector(&[1, 2], &reads, 1, selector));
    assert!(!reads_selector(&[1, 2], &reads, 2, selector));
    assert!(!reads_selector(&[1, 1], &reads, 1, selector));
    assert!(!reads_selector(&[1, 2], &[selector], 1, selector));
}

#[test]
fn callback_writes_require_memory_destinations_and_the_target_call_stack() {
    use calling_conventions::{MachineRegister, PrivateCallbackPlacements};
    use machine_code::{
        CallbackAddressDestination, SelectedFormCallbackMaterialization,
        SelectedFormCallbackMaterializationEncoding,
    };

    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let x86 = target.architecture == Architecture::X86_64;
        let (physical, pointer_name, root, relocation) = if x86 {
            (
                isa_x86_64::validated_x86_64_physical_register_model(),
                "rsp",
                MachineRegister::X86Rdi,
                SelectedFormCallbackMaterializationEncoding::X86_64Relative32 {
                    patch_row_offset: 3,
                },
            )
        } else {
            (
                isa_aarch64::validated_aarch64_physical_register_model(),
                "sp",
                MachineRegister::Aarch64X(0),
                SelectedFormCallbackMaterializationEncoding::Aarch64PageAddress {
                    page_patch_row_offset: 0,
                    page_offset_patch_row_offset: 4,
                },
            )
        };
        let stack_pointer = physical.model().view_named(pointer_name).unwrap().id;
        let mut footprint = SelectedFormDecodedFootprint {
            register_reads: Vec::new(),
            register_writes: Vec::new(),
            implicit_defs: Vec::new(),
            implicit_clobbers: Vec::new(),
            encoded: MachineEncodedEffects {
                external_operand_reads: Vec::new(),
                external_operand_writes: Vec::new(),
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers: Vec::new(),
                memory: MachineEncodedMemoryEffect::PrivateCallbackMaterializationV1,
                stack: if x86 {
                    MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                        stack_pointer,
                        return_address_byte_count: 8,
                    }
                } else {
                    MachineEncodedStackEffect::UnchangedV1
                },
                trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::DirectRelativeCallV1,
            },
        };
        let mut destinations = vec![CallbackAddressDestination::RecordField {
            root_register: root,
            placements: PrivateCallbackPlacements::new(&[
                layout_plans::LayoutPlacementReport::At { offset: 8 },
            ]),
        }];
        if x86 {
            destinations.push(CallbackAddressDestination::OutgoingStack { byte_offset: 32 });
        }
        for destination in destinations {
            let code_byte_count = match &destination {
                CallbackAddressDestination::OutgoingStack { .. } => 12,
                CallbackAddressDestination::Register(_)
                | CallbackAddressDestination::RecordField { .. } => {
                    if x86 {
                        17
                    } else {
                        16
                    }
                }
            };
            let callback = SelectedFormCallbackMaterialization {
                destination,
                code_row_offset: 0,
                code_byte_count,
                encoding: relocation,
            };
            let matches = |footprint: &SelectedFormDecodedFootprint, callbacks: &[_]| {
                call_memory_stack_effects_match(target, stack_pointer, footprint, callbacks, None)
            };
            assert!(matches(&footprint, std::slice::from_ref(&callback)));
            assert!(!matches(&footprint, &[]));
            let mut register_only = callback.clone();
            register_only.destination = CallbackAddressDestination::Register(root);
            assert!(!matches(&footprint, &[register_only]));

            let stack = footprint.encoded.stack;
            for forged in [
                if x86 {
                    MachineEncodedStackEffect::UnchangedV1
                } else {
                    MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                        stack_pointer,
                        return_address_byte_count: 8,
                    }
                },
                MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                    stack_pointer: RegisterViewId(stack_pointer.0 + 1),
                    return_address_byte_count: 8,
                },
                MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                    stack_pointer,
                    return_address_byte_count: 4,
                },
            ] {
                footprint.encoded.stack = forged;
                assert!(!matches(&footprint, std::slice::from_ref(&callback)));
            }
            footprint.encoded.stack = stack;
            for unrelated in [
                MachineEncodedMemoryEffect::NoneV1,
                MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
                MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
                    stack_pointer,
                    byte_count: 8,
                },
            ] {
                footprint.encoded.memory = unrelated;
                assert!(!matches(&footprint, std::slice::from_ref(&callback)));
            }
            footprint.encoded.memory = MachineEncodedMemoryEffect::PrivateCallbackMaterializationV1;
        }
    }
}

#[test]
fn system_call_exit_contract_preserves_supervisor_control_without_import_stack_effects() {
    let instruction = SelectedInstructionId(7);
    let kind = SelectedInstructionKind::NormalizedForeignCall {
        boundary: BoundaryMachineId::new(3).unwrap(),
        ordinal: 0,
    };
    let alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::NormalizedForeignCall,
        variant: 0,
    };
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let (bytes, footprint, constraint, stack_pointer) = if target == NativeTarget::linux_x64() {
            let physical = isa_x86_64::validated_x86_64_physical_register_model();
            let encoded = isa_x86_64::encode_x86_64_selected_system_call_form(
                target,
                physical,
                kind,
                alternative,
                &[],
                &[],
                211,
            )
            .unwrap();
            let footprint = encoded.footprint();
            (
                encoded.bytes().to_vec(),
                SelectedFormDecodedFootprint {
                    register_reads: footprint.register_reads.clone(),
                    register_writes: footprint.register_writes.clone(),
                    implicit_defs: footprint.encoded.implicit_unit_defs.clone(),
                    implicit_clobbers: footprint.encoded.implicit_unit_clobbers.clone(),
                    encoded: footprint.encoded.clone(),
                },
                isa_x86_64::x86_64_linux_system_call_keys()[0],
                physical.model().view_named("rsp").unwrap().id,
            )
        } else {
            let physical = isa_aarch64::validated_aarch64_physical_register_model();
            let encoded = isa_aarch64::encode_aarch64_selected_system_call_form(
                target,
                physical,
                kind,
                alternative,
                &[],
                &[],
                211,
            )
            .unwrap();
            let footprint = encoded.footprint();
            (
                encoded.bytes().to_vec(),
                SelectedFormDecodedFootprint {
                    register_reads: footprint.register_reads.clone(),
                    register_writes: footprint.register_writes.clone(),
                    implicit_defs: footprint.encoded.implicit_unit_defs.clone(),
                    implicit_clobbers: footprint.encoded.implicit_unit_clobbers.clone(),
                    encoded: footprint.encoded.clone(),
                },
                isa_aarch64::aarch64_linux_system_call_keys()[0],
                physical.model().view_named("sp").unwrap().id,
            )
        };
        let mut store = machine_code::SelectedFormEncodedRowStore::new();
        let (code, interned_footprint) = store.intern(&bytes, footprint);
        let (encoding, layout) =
            encoded_form_and_layout(instruction, alternative, code, interned_footprint, bytes);
        let validate =
            |encoding: &SelectedFormEncodingRow,
             layout: &ResolvedSelectedFormRow,
             encoded: &machine_code::SelectedFormEncodedRowStore| {
                validate_normalized_foreign_call(
                    &test_exit_abi(target),
                    stack_pointer,
                    instruction,
                    constraint,
                    &ExitInstructionEncoding::from_row(encoding),
                    layout,
                    encoded,
                )
            };
        validate(&encoding, &layout, &store).unwrap();
        for mutation in 0..5 {
            let mut forged = store.clone();
            let footprint = forged.footprint_mut(encoding.footprint).unwrap();
            match mutation {
                0 => footprint.encoded.control = MachineEncodedControlEffect::DirectRelativeCallV1,
                1 => footprint.encoded.trap = MachineEncodedTrapBehavior::NeverV1,
                2 => {
                    footprint.encoded.memory =
                        MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
                            stack_pointer,
                            byte_count: 8,
                        }
                }
                3 => {
                    footprint.encoded.stack =
                        MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                            stack_pointer,
                            return_address_byte_count: 8,
                        }
                }
                _ => forged.bytes_mut(encoding.code)[0] ^= 1,
            }
            assert!(
                validate(&encoding, &layout, &forged).is_err(),
                "{target:?}, mutation {mutation}"
            );
        }
        let mut import_constraint = constraint;
        import_constraint.family = register_model::RegisterConstraintFamily::Call;
        assert!(
            validate_normalized_foreign_call(
                &test_exit_abi(target),
                stack_pointer,
                instruction,
                import_constraint,
                &ExitInstructionEncoding::from_row(&encoding),
                &layout,
                &store,
            )
            .is_err()
        );
        assert!(
            validate_normalized_foreign_call(
                &test_exit_abi(NativeTarget::windows_x64()),
                stack_pointer,
                instruction,
                constraint,
                &ExitInstructionEncoding::from_row(&encoding),
                &layout,
                &store,
            )
            .is_err()
        );
    }
}

#[test]
fn scalar_exit_rejoins_float_type_class_and_abi_home() {
    for target in [
        NativeTarget::linux_x64(),
        NativeTarget::macos_x64(),
        NativeTarget::macos_arm64(),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let physical = environment.physical();
        let integer = physical
            .model()
            .view_named(if target.architecture == Architecture::X86_64 {
                "rax"
            } else {
                "x0"
            })
            .unwrap();
        let floating = physical
            .model()
            .view_named(if target.architecture == Architecture::X86_64 {
                "xmm0"
            } else {
                "d0"
            })
            .unwrap();
        for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
            let mut registers = vec![VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: ScalarType::IeeeFloat(format),
                class: floating.class,
                definition_site: None,
                entry_fixed_view: None,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
            }];
            let mut instruction = SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::ReturnScalar,
                constraint: environment.selected_keys().return_float[0],
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(0),
                    access: RegisterOperandAccess::Use,
                    class: floating.class,
                    fixed_view: Some(floating.id),
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: Default::default(),
            };
            assert_eq!(
                scalar_return_view(physical, target, &registers, &instruction, integer.id).unwrap(),
                floating.id
            );
            instruction.operands[0].fixed_view = Some(integer.id);
            assert!(
                scalar_return_view(physical, target, &registers, &instruction, integer.id).is_err()
            );
            instruction.operands[0].fixed_view = Some(floating.id);
            registers[0].scalar_type =
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
            assert!(
                scalar_return_view(physical, target, &registers, &instruction, integer.id).is_err()
            );
        }
    }
}

#[test]
fn atomic_exit_admission_binds_memory_width_operands_and_control() {
    let physical = isa_aarch64::validated_aarch64_physical_register_model();
    for form in AtomicForm::ALL {
        let registers = if form.width == AtomicWidth::Bits128 {
            ["x1", "x2", "x3", "x4", "x5", "x6", "x7"]
        } else if form.operation == selected_instructions::AtomicOperation::CompareExchange {
            ["x9", "x10", "x11", "x12", "x4", "x5", "x6"]
        } else if form.operation.retries_until_commit(Architecture::Aarch64) {
            ["x9", "x10", "x11", "x3", "x4", "x5", "x6"]
        } else {
            ["x2", "x0", "x1", "x3", "x4", "x5", "x6"]
        }
        .map(|name| physical.model().view_named(name).unwrap().id);
        let kind = SelectedInstructionKind::AtomicAccess { form };
        let alternative = MachineAlternativeKey {
            family: MachineAlternativeFamily::AtomicAccess(form),
            variant: 0,
        };
        let instruction = SelectedInstructionId(1);
        let (store, encoding, layout) = form_fixture(
            kind,
            alternative,
            &registers[..usize::from(form.operand_count())],
        );
        for mutation in 0..8 {
            let mut changed = store.clone();
            let footprint = changed.footprint_mut(encoding.footprint).unwrap();
            match mutation {
                0 => footprint.encoded.memory = MachineEncodedMemoryEffect::NoneV1,
                1 => {
                    footprint.encoded.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
                        pointer_operand: 0,
                        byte_count: u16::from(form.width.bytes()),
                    }
                }
                2 => {
                    footprint.encoded.memory = MachineEncodedMemoryEffect::AtomicPointerV1 {
                        pointer_operand: 0,
                        form: AtomicForm {
                            width: if form.width == AtomicWidth::Bits8 {
                                AtomicWidth::Bits16
                            } else {
                                AtomicWidth::Bits8
                            },
                            ..form
                        },
                    }
                }
                3 => footprint.encoded.trap = MachineEncodedTrapBehavior::NeverV1,
                4 => footprint.encoded.external_operand_reads.clear(),
                5 => footprint
                    .encoded
                    .external_operand_writes
                    .push(form.operand_count()),
                6 => {
                    footprint.encoded.control =
                        if form.operation.retries_until_commit(Architecture::Aarch64) {
                            MachineEncodedControlEffect::FallThroughV1
                        } else {
                            MachineEncodedControlEffect::AtomicRetryUntilCommitV1
                        }
                }
                _ => footprint.encoded.control = MachineEncodedControlEffect::DirectRelativeCallV1,
            }
            assert_non_return_refused(
                &format!("{form:?}, mutation {mutation}"),
                (instruction, kind, &encoding, &layout, &changed),
            );
        }
    }
}

#[test]
fn byte_comparison_exit_contract_retains_both_spans_and_register_roles() {
    let physical = isa_aarch64::validated_aarch64_physical_register_model();
    let registers = ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
        .map(|name| physical.model().view_named(name).unwrap().id);
    let kind = SelectedInstructionKind::CompareByteSequences;
    let alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::CompareByteSequences,
        variant: 0,
    };
    let instruction = SelectedInstructionId(1);
    let (store, encoding, layout) = form_fixture(kind, alternative, &registers);
    for mutation in 0..9 {
        let mut changed = store.clone();
        let footprint = changed.footprint_mut(encoding.footprint).unwrap();
        match mutation {
            0 => footprint.encoded.memory = MachineEncodedMemoryEffect::NoneV1,
            1 => {
                footprint.encoded.memory = MachineEncodedMemoryEffect::ScanByteSequenceV1 {
                    base_pointer_operand: 0,
                    count_operand: 1,
                }
            }
            2..=5 => {
                let mut positions = [0, 1, 2, 3];
                positions[mutation - 2] = 7;
                footprint.encoded.memory = MachineEncodedMemoryEffect::CompareByteSequencesV1 {
                    left_base_operand: positions[0],
                    left_count_operand: positions[1],
                    right_base_operand: positions[2],
                    right_count_operand: positions[3],
                };
            }
            6 => footprint
                .encoded
                .external_operand_reads
                .pop()
                .map(|_| ())
                .unwrap(),
            7 => footprint.encoded.external_operand_writes.push(0),
            _ => footprint.encoded.trap = MachineEncodedTrapBehavior::NeverV1,
        }
        assert_non_return_refused(
            &format!("mutation {mutation}"),
            (instruction, kind, &encoding, &layout, &changed),
        );
    }
    let mut changed = store.clone();
    let footprint = changed.footprint_mut(encoding.footprint).unwrap();
    footprint.encoded.control = MachineEncodedControlEffect::DirectRelativeCallV1;
    assert_non_return_refused(
        "a direct relative call leaves the function",
        (instruction, kind, &encoding, &layout, &changed),
    );
}

#[test]
fn float_conversion_exit_admission_retains_only_its_selected_policy_control() {
    let physical = isa_aarch64::validated_aarch64_physical_register_model();
    let registers = ["x3", "x4"].map(|name| physical.model().view_named(name).unwrap().id);
    for domain in [
        IeeeFloatToIntegerDomain::Exact,
        IeeeFloatToIntegerDomain::Saturating,
        IeeeFloatToIntegerDomain::Trapping,
    ] {
        for target in IeeeFloatIntegerCarrier::ALL {
            for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
                let form = IeeeFloatArithmeticForm {
                    operation: IeeeFloatArithmeticOperation::TruncateToInteger { target, domain },
                    format,
                };
                let kind = SelectedInstructionKind::NearestIeeeFloatArithmetic { form };
                let alternative = MachineAlternativeKey {
                    family: MachineAlternativeFamily::NearestIeeeFloatArithmetic(form),
                    variant: 0,
                };
                let instruction = SelectedInstructionId(1);
                let (store, encoding, layout) = form_fixture(kind, alternative, &registers);
                let mut changed = store.clone();
                let footprint = changed.footprint_mut(encoding.footprint).unwrap();
                footprint.encoded.control = if domain == IeeeFloatToIntegerDomain::Trapping {
                    MachineEncodedControlEffect::FallThroughV1
                } else {
                    MachineEncodedControlEffect::FallThroughOrTrapV1
                };
                assert_non_return_refused(
                    &format!("{form:?}"),
                    (instruction, kind, &encoding, &layout, &changed),
                );
            }
        }
    }
}

#[test]
fn float_result_policy_exit_admission_binds_control_trap_and_operand_footprint() {
    let physical = isa_aarch64::validated_aarch64_physical_register_model();
    let registers =
        ["x2", "x3", "x4", "x5"].map(|name| physical.model().view_named(name).unwrap().id);
    for form in FloatResultPolicyForm::ALL {
        let kind = SelectedInstructionKind::FloatResultPolicy { form };
        let alternative = MachineAlternativeKey {
            family: MachineAlternativeFamily::FloatResultPolicy(form),
            variant: 0,
        };
        let instruction = SelectedInstructionId(1);
        let (store, encoding, layout) =
            form_fixture(kind, alternative, &registers[..form.operand_count() + 1]);
        for mutation in 0..5 {
            let mut changed = store.clone();
            let footprint = changed.footprint_mut(encoding.footprint).unwrap();
            match mutation {
                0 => {
                    footprint.encoded.control = if form.can_trap() {
                        MachineEncodedControlEffect::FallThroughV1
                    } else {
                        MachineEncodedControlEffect::FallThroughOrTrapV1
                    }
                }
                1 => {
                    footprint.encoded.trap = if form.can_trap() {
                        MachineEncodedTrapBehavior::NeverV1
                    } else {
                        MachineEncodedTrapBehavior::TrappingIntegerV1
                    }
                }
                2 => footprint.encoded.external_operand_reads.clear(),
                3 => footprint.encoded.external_operand_writes = vec![0],
                _ => {
                    footprint.encoded.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
                        pointer_operand: 0,
                        byte_count: 4,
                    }
                }
            }
            assert_non_return_refused(
                &format!("{form:?}, mutation {mutation}"),
                (instruction, kind, &encoding, &layout, &changed),
            );
        }
    }
}

#[test]
fn floating_control_exit_admission_requires_frame_memory_and_unchanged_stack() {
    let physical = isa_aarch64::validated_aarch64_physical_register_model();
    let slot = LocalStorageSlotId::Boundary {
        operation: OperationId::new(7).unwrap(),
    };
    for restore in [false, true] {
        let kind = if restore {
            SelectedInstructionKind::RestoreFloatingControl { slot: slot.into() }
        } else {
            SelectedInstructionKind::SaveFloatingControl { slot: slot.into() }
        };
        let semantic = if restore {
            MachineSemanticKind::RestoreFloatingControl
        } else {
            MachineSemanticKind::SaveFloatingControl
        };
        let alternative = MachineAlternativeKey {
            family: semantic.into(),
            variant: 0,
        };
        let encoded = isa_aarch64::encode_aarch64_selected_floating_control_form(
            physical,
            kind,
            alternative,
            &[],
            16,
        )
        .unwrap();
        let instruction = SelectedInstructionId(1);
        let (store, encoding, layout) = validated_aarch64_addressed_form_fixture(
            &encoded,
            instruction,
            alternative,
            kind,
            if restore {
                PhysicalAddressOperation::RestoreFloatingControl { slot }
            } else {
                PhysicalAddressOperation::SaveFloatingControl { slot }
            },
        );
        for mutation in 0..6 {
            let mut changed_row = encoding.clone();
            let mut changed = store.clone();
            let footprint = changed.footprint_mut(encoding.footprint).unwrap();
            match mutation {
                0 => footprint.encoded.memory = MachineEncodedMemoryEffect::NoneV1,
                1 => footprint.encoded.control = MachineEncodedControlEffect::DirectRelativeCallV1,
                2 => {
                    footprint.encoded.stack = MachineEncodedStackEffect::PopBytesV1 {
                        stack_pointer: physical.model().view_named("sp").unwrap().id,
                        byte_count: 8,
                    }
                }
                3 => footprint.encoded.trap = MachineEncodedTrapBehavior::NeverV1,
                4 => changed_row.address = machine_code::SelectedFormAddressHandle::default(),
                _ => {
                    changed.address_mut(changed_row.address).unwrap().symbolic = if restore {
                        PhysicalAddressOperation::SaveFloatingControl { slot }
                    } else {
                        PhysicalAddressOperation::RestoreFloatingControl { slot }
                    }
                }
            }
            assert_non_return_refused(
                &format!("mutation {mutation}"),
                (instruction, kind, &changed_row, &layout, &changed),
            );
        }
    }
}

#[test]
fn zero_fill_exit_contract_retains_the_span_and_register_roles() {
    let physical = isa_aarch64::validated_aarch64_physical_register_model();
    let registers = ["x0", "x1", "x2"].map(|name| physical.model().view_named(name).unwrap().id);
    let kind = SelectedInstructionKind::ZeroBytes;
    let alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::ZeroBytes,
        variant: 0,
    };
    let instruction = SelectedInstructionId(1);
    let (store, encoding, layout) = form_fixture(kind, alternative, &registers);
    for mutation in 0..7 {
        let mut changed = store.clone();
        let footprint = changed.footprint_mut(encoding.footprint).unwrap();
        match mutation {
            0 => footprint.encoded.memory = MachineEncodedMemoryEffect::NoneV1,
            1 => {
                footprint.encoded.memory =
                    MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 }
            }
            2 => {
                footprint.encoded.memory = MachineEncodedMemoryEffect::ZeroBytesV1 {
                    destination_pointer_operand: 1,
                    count_operand: 0,
                }
            }
            3 => {
                footprint.encoded.memory = MachineEncodedMemoryEffect::ZeroBytesV1 {
                    destination_pointer_operand: 0,
                    count_operand: 2,
                }
            }
            4 => footprint
                .encoded
                .external_operand_reads
                .pop()
                .map(|_| ())
                .unwrap(),
            5 => footprint.encoded.external_operand_writes.push(0),
            _ => footprint.encoded.trap = MachineEncodedTrapBehavior::NeverV1,
        }
        assert_non_return_refused(
            &format!("mutation {mutation}"),
            (instruction, kind, &encoding, &layout, &changed),
        );
    }
}

#[test]
fn reordered_and_sparse_layouts_use_function_local_ids_and_fall_back_on_conflicts() {
    let mut layout = crate::test_plans::resolved_layout();
    let functions = &mut Arc::make_mut(&mut layout).functions;
    for identity in 1..=2 {
        let instructions = [1, 0]
            .map(|index| {
                encoded_form_and_layout(
                    SelectedInstructionId(index),
                    selected_instructions::MachineAlternativeKey {
                        family: MachineAlternativeFamily::MaterializeI64,
                        variant: 0,
                    },
                    Default::default(),
                    Default::default(),
                    vec![],
                )
                .1
            })
            .to_vec();
        functions.push(machine_code::ResolvedSelectedFunctionLayout {
            machine: MachineId::new(identity).unwrap(),
            byte_count: 0,
            blocks: vec![machine_code::ResolvedSelectedBlockLayout {
                block: SelectedBlockId(0),
                offset: 0,
                byte_count: 0,
                instructions,
            }],
        });
    }
    assert!(layout_rows_proven_unique(&layout));
    let change = |layout: &mut Arc<ResolvedMachineLayout>, identity| {
        Arc::make_mut(layout).functions[1].blocks[0].instructions[0].instruction =
            SelectedInstructionId(identity);
    };
    change(&mut layout, u32::MAX);
    assert!(layout_rows_proven_unique(&layout));
    assert!(unique_layout_rows(&layout).is_ok());
    change(&mut layout, 0);
    assert!(!layout_rows_proven_unique(&layout));
    assert!(matches!(
        unique_layout_rows(&layout),
        Err(WholeFunctionExitContractError::DuplicateInstruction(
            SelectedInstructionId(0)
        ))
    ));
}

#[test]
fn frame_write_permissions_cover_implicit_and_high_units_in_order() {
    let instruction = SelectedInstructionId(27);
    let saved = UnitSet::from_slice(&[RegisterUnitId(1), RegisterUnitId(128)]);
    let allowed = UnitSet::from_slice(&[RegisterUnitId(128)]);
    let link = UnitSet::from_slice(&[RegisterUnitId(7), RegisterUnitId(129)]);
    let stack = UnitSet::from_slice(&[RegisterUnitId(127)]);
    let policy = PreservationWritePolicy::new(&saved, &link, &stack, &allowed, false);
    let mut modified = UnitSet::default();
    let mut footprint = SelectedFormDecodedFootprint {
        register_reads: Vec::new(),
        register_writes: Vec::new(),
        implicit_defs: vec![RegisterUnitId(127)],
        implicit_clobbers: vec![RegisterUnitId(128)],
        encoded: MachineEncodedEffects {
            external_operand_reads: Vec::new(),
            external_operand_writes: Vec::new(),
            implicit_state: selected_instructions::ImplicitMachineState::None,
            implicit_unit_uses: Vec::new(),
            implicit_unit_defs: Vec::new(),
            implicit_unit_clobbers: Vec::new(),
            memory: MachineEncodedMemoryEffect::PrivateCallbackMaterializationV1,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::DirectRelativeCallV1,
        },
    };
    assert!(
        policy
            .check_writes(instruction, &[], &[], Some(&footprint), &mut modified)
            .unwrap()
    );
    assert_eq!(modified.to_sorted_vec(), [RegisterUnitId(128)]);
    footprint.implicit_clobbers[0] = RegisterUnitId(1);
    assert!(matches!(
        policy.check_writes(instruction, &[], &[], Some(&footprint), &mut modified),
        Err(WholeFunctionExitContractError::CalleeSavedWrite {
            unit: RegisterUnitId(1),
            ..
        })
    ));
    for unit in [RegisterUnitId(7), RegisterUnitId(129)] {
        assert!(matches!(
            policy.check_writes(instruction, &[], &[unit], Some(&footprint), &mut modified),
            Err(WholeFunctionExitContractError::LinkRegisterWrite(_))
        ));
    }
}
