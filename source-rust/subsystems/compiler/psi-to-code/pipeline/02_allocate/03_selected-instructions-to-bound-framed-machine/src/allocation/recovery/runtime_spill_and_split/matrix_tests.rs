// Exhaustive six-target `(Target × RegisterClass × TransferKind)` runtime-spill, rematerialization, diamond-CFG, ABI-preservation, and cyclic-swap tests.

use std::sync::Arc;

use operation_operands::values::ValueBinding;
use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::{
    ValidatedTargetRegisterEnvironment, baseline_target_register_environment,
    selected_abi_preservation,
};
use register_homes::AllocatorAvailabilityPolicy;
use register_model::{RegisterClassId, RegisterConstraintKey};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
    SelectedFunction, SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionPlan, SelectedLocalStorageSlot, SelectedProgram,
    SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, SelectedValueBinding,
    SelectedValueTransport, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{
    BlockId, EdgeId, IeeeFloatFormat, IntegerSign, IntegerType, IntegerValue, MachineId,
    ScalarType, ValueId, WorkScheduleIdentity,
};
use target::{Architecture, NativeTarget};
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

use super::runtime_spill::{BlockDominance, derivation::SpillTransferKind};
use crate::allocation::analyses::{
    analyze_allocation_legality, analyze_live_ranges, analyze_liveness,
    materialize_allocator_availability,
};
use crate::allocation::{
    RegisterHomeError, RuntimeSpillSpanPolicy, SelectedProgramView, assign_register_homes,
    rematerialize_selected_runtime_value, spill_selected_runtime_value,
    spill_selected_runtime_value_with_crossing_status,
};

fn block_id(n: u64) -> BlockId {
    BlockId::new(n + 1).unwrap()
}

fn all_six_hosted_targets() -> [NativeTarget; 6] {
    [
        NativeTarget::linux_x64(),
        NativeTarget::macos_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
        NativeTarget::windows_arm64(),
    ]
}

fn budget() -> OptimizationWorkBudget {
    OptimizationWorkBudget::new(1 << 20, 1 << 20, 1 << 30, 1 << 20, 1 << 20).unwrap()
}

fn unsigned(bits: u16) -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap())
}

fn float32() -> ScalarType {
    ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)
}

fn float64() -> ScalarType {
    ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)
}

fn slot_of(slot: LocalStorageSlotId) -> FrameStorageSlotId {
    FrameStorageSlotId::Local(slot)
}

fn local_slot(id: LocalStorageSlotId, byte_size: u32, alignment: u16) -> SelectedLocalStorageSlot {
    SelectedLocalStorageSlot {
        id,
        byte_size,
        alignment,
        reason: selected_instructions::StackSlotReason::for_test_slot(id),
    }
}

fn make_vreg(
    id: u32,
    scalar_type: ScalarType,
    class: RegisterClassId,
    origin: VirtualRegisterOrigin,
    definition_site: Option<operation_evidence::provenance::ValueDefinitionSite>,
) -> VirtualRegister {
    VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type,
        class,
        origin,
        definition_site,
        entry_fixed_view: None,
    }
}

fn push_scratch_vreg(
    virtual_registers: &mut Vec<VirtualRegister>,
    class: RegisterClassId,
    scalar_type: ScalarType,
    instruction_id: SelectedInstructionId,
    operand: u16,
) -> u32 {
    let id = virtual_registers.len() as u32;
    virtual_registers.push(make_vreg(
        id,
        scalar_type,
        class,
        VirtualRegisterOrigin::InstructionScratch {
            instruction: instruction_id,
            operand,
        },
        None,
    ));
    id
}

fn push_result_vreg(
    virtual_registers: &mut Vec<VirtualRegister>,
    class: RegisterClassId,
    scalar_type: ScalarType,
    instruction_id: SelectedInstructionId,
    source_value: ValueId,
    block: BlockId,
    node: u32,
) -> u32 {
    let id = virtual_registers.len() as u32;
    virtual_registers.push(make_vreg(
        id,
        scalar_type,
        class,
        VirtualRegisterOrigin::InstructionResult {
            instruction: instruction_id,
            source_value,
        },
        Some(operation_evidence::provenance::ValueDefinitionSite::Node { block, node }),
    ));
    id
}

fn push_param_vreg(
    virtual_registers: &mut Vec<VirtualRegister>,
    class: RegisterClassId,
    scalar_type: ScalarType,
    source_value: ValueId,
    block_index: u32,
    parameter_index: u16,
) -> u32 {
    let id = virtual_registers.len() as u32;
    virtual_registers.push(make_vreg(
        id,
        scalar_type,
        class,
        VirtualRegisterOrigin::BlockParameter {
            source_value,
            block: SelectedBlockId(block_index),
            parameter_index: parameter_index.into(),
        },
        Some(
            operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                block: block_id(u64::from(block_index)),
                position: parameter_index.into(),
            },
        ),
    ));
    id
}

fn value_binding(
    argument: ValueId,
    parameter: ValueId,
    scalar_type: ScalarType,
    argument_register: u32,
    parameter_register: u32,
) -> SelectedValueBinding {
    SelectedValueBinding {
        semantic: ValueBinding {
            argument,
            parameter,
            scalar_type,
        },
        transport: SelectedValueTransport::Registers {
            argument: VirtualRegisterId(argument_register),
            parameter: VirtualRegisterId(parameter_register),
        },
    }
}

fn semantic_succ(
    edge_id: u64,
    block_index: u32,
    bindings: Vec<SelectedValueBinding>,
) -> SelectedSuccessor {
    SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(edge_id).unwrap()),
        block: SelectedBlockId(block_index),
        source_target: block_id(u64::from(block_index)),
        bindings,
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    }
}

fn availability_for(
    environment: &ValidatedTargetRegisterEnvironment,
) -> crate::allocation::ValidatedAllocatorAvailability {
    let alloc_keys = environment.allocation_constraint_keys();
    materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &alloc_keys,
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
    )
    .unwrap()
}

fn wrap_program(
    environment: &ValidatedTargetRegisterEnvironment,
    local_storage_slots: Vec<SelectedLocalStorageSlot>,
    virtual_registers: Vec<VirtualRegister>,
    blocks: Vec<SelectedBlock>,
) -> SelectedProgram {
    let entry_block = blocks[0].id;
    let function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots,
            outgoing_arguments: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers,
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
        }),
        entry_block,
        blocks: blocks.into(),
    };
    let plan = SelectedInstructionPlan {
        contracts: Default::default(),
        psi: TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([7; 32]),
        },
        work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        target: environment.target(),
        entry: MachineId::new(1).unwrap(),
        functions: vec![function].into(),
    };
    SelectedProgram {
        plan: Arc::new(plan),
        optimization_unit: OptimizationUnitIdentity::from_bytes([3; 32]),
        work_schedule: WorkScheduleIdentity::new(1).unwrap(),
    }
}

fn assign_and_verify(
    environment: &ValidatedTargetRegisterEnvironment,
    selected: &impl SelectedProgramView,
) -> Result<crate::allocation::FunctionRegisterHomes, RegisterHomeError> {
    let availability = availability_for(environment);
    let alloc_keys = environment.allocation_constraint_keys();
    let liveness = analyze_liveness(selected).unwrap();
    let ranges = analyze_live_ranges(selected, &liveness).unwrap();
    let legality = analyze_allocation_legality(
        &ranges,
        &availability,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &alloc_keys,
    )
    .unwrap();
    let homes = assign_register_homes(&legality, &ranges, environment)?;
    crate::allocation::verify_function_register_homes(
        &selected.selected_plan().functions[0],
        &ranges.plan().functions[0],
        &homes.plan().functions[0],
        environment,
    )
    .unwrap();
    Ok(homes.plan().functions[0].clone())
}

fn recover_and_verify(
    environment: &ValidatedTargetRegisterEnvironment,
    mut selected: SelectedProgram,
) -> (
    Arc<SelectedFunction>,
    crate::allocation::FunctionRegisterHomes,
) {
    let availability = availability_for(environment);
    let alloc_keys = environment.allocation_constraint_keys();
    let liveness = analyze_liveness(&selected).unwrap();
    let ranges = analyze_live_ranges(&selected, &liveness).unwrap();
    let (liveness, ranges, legality) = match analyze_allocation_legality(
        &ranges,
        &availability,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &alloc_keys,
    ) {
        Ok(legality) => (liveness, ranges, legality),
        Err(selected_instruction_analyses::AllocationLegalityError::NoCandidateViews {
            function,
            register,
            block,
            point,
        }) => {
            let pre =
                crate::allocation::assignment::runtime_spill::recovery::recover_single_function_no_candidate_views(
                    0,
                    selected.clone(),
                    selected_instruction_analyses::NoCandidateViewsSite {
                        function,
                        register,
                        block,
                        point,
                    },
                    environment,
                    &availability,
                    budget(),
                )
                .unwrap_or_else(|err| {
                    panic!(
                        "{:?}: pre-legality recovery must succeed cleanly, got {err:?}",
                        environment.target()
                    )
                });
            let mut updated_plan = (*selected.plan).clone();
            updated_plan.functions = vec![(*pre.function).clone()].into();
            selected = SelectedProgram {
                plan: Arc::new(updated_plan),
                optimization_unit: selected.optimization_unit,
                work_schedule: selected.work_schedule,
            };
            let liveness = analyze_liveness(&selected).unwrap();
            let ranges = analyze_live_ranges(&selected, &liveness).unwrap();
            let legality = analyze_allocation_legality(
                &ranges,
                &availability,
                environment.identity(),
                environment.physical(),
                environment.constraints(),
                environment.reservations(),
                &alloc_keys,
            )
            .unwrap();
            (liveness, ranges, legality)
        }
        Err(err) => panic!(
            "{:?}: unexpected legality error: {err:?}",
            environment.target()
        ),
    };
    match assign_register_homes(&legality, &ranges, environment) {
        Ok(homes) => {
            let func = Arc::new(selected.selected_plan().functions[0].clone());
            crate::allocation::verify_function_register_homes(
                &func,
                &ranges.plan().functions[0],
                &homes.plan().functions[0],
                environment,
            )
            .unwrap();
            assert_abi_home_invariants(environment, &homes.plan().functions[0]);
            (func, homes.plan().functions[0].clone())
        }
        Err(initial_err) => {
            let initial_facts =
                selected_instruction_analyses::UnsealedRecoveryFacts::from_validated(
                    &liveness, &ranges, &legality,
                );
            let recovered =
                crate::allocation::assignment::runtime_spill::recovery::recover_single_function(
                    crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecoveryInput {
                        function_index: 0,
                        initial_program: selected,
                        initial_facts,
                        initial_failure: initial_err,
                        pending_pressure: Vec::new(),
                        environment,
                        availability: &availability,
                        budget: budget(),
                    },
                )
                .unwrap_or_else(|err| {
                    panic!(
                        "{:?}: runtime spill recovery must succeed cleanly, got {err:?}",
                        environment.target()
                    )
                });
            crate::allocation::verify_function_register_homes(
                &recovered.function,
                &recovered.ranges,
                &recovered.homes,
                environment,
            )
            .unwrap();
            assert_abi_home_invariants(environment, &recovered.homes);
            (recovered.function, recovered.homes)
        }
    }
}

/// Verifies target-specific ABI register invariants on every assigned home:
/// - `macos_arm64` & `windows_arm64`: platform register `x18` is NEVER allocated.
/// - `windows_x86_64`: Microsoft x64 convention has 0-byte red zone and
///   preserves `xmm6..xmm15`, `rdi`, `rsi`, `rbx`, `rbp`, `r12..r15`.
fn assert_abi_home_invariants(
    environment: &ValidatedTargetRegisterEnvironment,
    homes: &crate::allocation::FunctionRegisterHomes,
) {
    let model = environment.physical().model();
    let target = environment.target();
    let conv = selected_abi_preservation(environment)
        .expect("hosted target has ABI preservation convention")
        .convention;
    if target == NativeTarget::macos_arm64() || target == NativeTarget::windows_arm64() {
        let x18_view = model.view_named("x18").expect("aarch64 model defines x18");
        for register_home in &homes.assignments {
            assert_ne!(
                register_home.view, x18_view.id,
                "{target:?}: platform-reserved x18 must never be assigned as a register home"
            );
        }
    }
    if target == NativeTarget::windows_x64() {
        assert_eq!(conv.red_zone_bytes, 0, "Win64 must have 0-byte red zone");
        assert_eq!(conv.stack_alignment, 16, "Win64 stack alignment must be 16");
        for name in ["xmm6", "xmm7", "xmm15", "rdi", "rsi", "rbx", "r12", "r15"] {
            let view = model.view_named(name).expect("x86_64 view exists");
            assert!(
                view.units.iter().all(|u| conv.callee_saved.contains(u)),
                "Win64 must mark {name} callee-saved"
            );
        }
        for name in ["xmm0", "xmm1", "xmm5"] {
            let view = model.view_named(name).expect("x86_64 view exists");
            assert!(
                view.units.iter().all(|u| conv.caller_saved.contains(u)),
                "Win64 must mark {name} caller-saved (volatile)"
            );
        }
    }
    if target.architecture == Architecture::Aarch64 {
        assert_eq!(conv.stack_alignment, 16, "AArch64 SP alignment must be 16");
        for i in 8..=15 {
            let d = model.view_named(&format!("d{i}")).unwrap();
            let q = model.view_named(&format!("q{i}")).unwrap();
            assert!(
                d.units.iter().all(|u| conv.callee_saved.contains(u)),
                "{target:?}: low 64-bit d{i} must be callee-saved"
            );
            assert!(
                q.units.iter().any(|u| conv.caller_saved.contains(u)),
                "{target:?}: upper 64-bit half of q{i} must be caller-saved"
            );
        }
    }
}

fn make_inst(
    environment: &ValidatedTargetRegisterEnvironment,
    id: u32,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    registers: &[u32],
) -> SelectedInstruction {
    let row = environment.constraint(key).unwrap();
    let virtual_registers: Vec<_> = registers.iter().copied().map(VirtualRegisterId).collect();
    crate::allocation::rewrites::instruction(
        SelectedInstructionId(id),
        kind,
        row,
        &virtual_registers,
    )
}

#[derive(Clone, Copy, Debug)]
enum MatrixClass {
    Gpr64,
    Float32,
    Float64,
    Vector128,
    Vector256,
}

impl MatrixClass {
    fn for_target(target: NativeTarget) -> Vec<Self> {
        match target.architecture {
            Architecture::X86_64 => vec![
                Self::Gpr64,
                Self::Float32,
                Self::Float64,
                Self::Vector128,
                Self::Vector256,
            ],
            Architecture::Aarch64 => {
                vec![Self::Gpr64, Self::Float32, Self::Float64, Self::Vector128]
            }
            Architecture::Alpha
            | Architecture::Riscv64
            | Architecture::Wasm32
            | Architecture::Wasm64 => Vec::new(),
        }
    }

    fn expected_slot_shape(self) -> (u32, u16) {
        match self {
            Self::Gpr64 | Self::Float32 | Self::Float64 => (8, 8),
            Self::Vector128 => (16, 16),
            Self::Vector256 => (32, 16),
        }
    }

    fn expected_transfer_kind(
        self,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> SpillTransferKind {
        let keys = environment.selected_keys();
        match self {
            Self::Gpr64 => {
                if keys.load64_frame.is_some() {
                    SpillTransferKind::GprWordDirectFrame
                } else {
                    SpillTransferKind::GprWordIndirectLoad
                }
            }
            Self::Float32 | Self::Float64 => {
                if keys.load_float64_frame.is_some() && keys.store_float64_frame.is_some() {
                    SpillTransferKind::FloatWordDirectFrame
                } else {
                    SpillTransferKind::FloatWordCarrierDirectFrame
                }
            }
            Self::Vector128 => {
                if keys.packed_load_128_frame.is_some() && keys.packed_store_128_frame.is_some() {
                    SpillTransferKind::PackedDirectFrame(
                        super::runtime_spill::SpillWidth::Packed128,
                    )
                } else {
                    SpillTransferKind::PackedIndirect(super::runtime_spill::SpillWidth::Packed128)
                }
            }
            Self::Vector256 => {
                SpillTransferKind::PackedDirectFrame(super::runtime_spill::SpillWidth::Packed256)
            }
        }
    }

    fn layout(
        self,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> (RegisterClassId, ScalarType, u32, u16) {
        let keys = environment.selected_keys();
        let gpr_class = environment
            .constraint(keys.frame_address.unwrap())
            .unwrap()
            .operands[0]
            .class;
        match self {
            Self::Gpr64 => (gpr_class, unsigned(64), 8, 8),
            Self::Float32 => (
                environment
                    .constraint(keys.bits_to_float32.unwrap())
                    .unwrap()
                    .operands[1]
                    .class,
                float32(),
                8,
                8,
            ),
            Self::Float64 => (
                environment
                    .constraint(keys.bits_to_float64.unwrap())
                    .unwrap()
                    .operands[1]
                    .class,
                float64(),
                8,
                8,
            ),
            Self::Vector128 => (
                environment
                    .constraint(keys.packed_materialize_zero.unwrap())
                    .unwrap()
                    .operands[0]
                    .class,
                unsigned(128),
                16,
                16,
            ),
            Self::Vector256 => (
                environment
                    .constraint(keys.packed_load_256.unwrap())
                    .unwrap()
                    .operands[1]
                    .class,
                unsigned(256),
                32,
                32,
            ),
        }
    }
}

fn push_selected_inst(
    environment: &ValidatedTargetRegisterEnvironment,
    instructions: &mut Vec<SelectedInstruction>,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    ops: &[u32],
) -> SelectedInstructionId {
    let id = instructions.len() as u32;
    instructions.push(make_inst(environment, id, kind, key, ops));
    SelectedInstructionId(id)
}

fn emit_class_load(
    environment: &ValidatedTargetRegisterEnvironment,
    instructions: &mut Vec<SelectedInstruction>,
    virtual_registers: &mut Vec<VirtualRegister>,
    next_instruction: &mut u32,
    class: MatrixClass,
    base_pointer: u32,
    byte_offset: u32,
    gpr_class: RegisterClassId,
    register_class: RegisterClassId,
    scalar_type: ScalarType,
    result_meta: Option<(ValueId, BlockId, u32)>,
) -> u32 {
    let keys = environment.selected_keys();
    let mut emit = |kind, key, ops: &[u32]| {
        let id = SelectedInstructionId(*next_instruction);
        *next_instruction += 1;
        instructions.push(make_inst(environment, id.0, kind, key, ops));
        id
    };
    let final_id = match class {
        MatrixClass::Gpr64 => {
            let v = virtual_registers.len() as u32;
            emit(
                SelectedInstructionKind::Load64 { byte_offset },
                keys.load64.unwrap(),
                &[base_pointer, v],
            )
        }
        MatrixClass::Float32 | MatrixClass::Float64 => {
            let bits_v = virtual_registers.len() as u32;
            let lid = emit(
                SelectedInstructionKind::Load64 { byte_offset },
                keys.load64.unwrap(),
                &[base_pointer, bits_v],
            );
            let bits = push_scratch_vreg(virtual_registers, gpr_class, unsigned(64), lid, 1);
            let fv = virtual_registers.len() as u32;
            let (kind, key) = if matches!(class, MatrixClass::Float32) {
                (
                    SelectedInstructionKind::BitsToFloat32,
                    keys.bits_to_float32.unwrap(),
                )
            } else {
                (
                    SelectedInstructionKind::BitsToFloat64,
                    keys.bits_to_float64.unwrap(),
                )
            };
            emit(kind, key, &[bits, fv])
        }
        MatrixClass::Vector128 => {
            let v = virtual_registers.len() as u32;
            emit(
                SelectedInstructionKind::PackedLoad128 { byte_offset },
                keys.packed_load_128.unwrap(),
                &[base_pointer, v],
            )
        }
        MatrixClass::Vector256 => {
            let v = virtual_registers.len() as u32;
            emit(
                SelectedInstructionKind::PackedLoad256 { byte_offset },
                keys.packed_load_256.unwrap(),
                &[base_pointer, v],
            )
        }
    };
    if let Some((source_value, block, node)) = result_meta {
        push_result_vreg(
            virtual_registers,
            register_class,
            scalar_type,
            final_id,
            source_value,
            block,
            node,
        )
    } else {
        push_scratch_vreg(virtual_registers, register_class, scalar_type, final_id, 1)
    }
}

fn emit_class_store(
    environment: &ValidatedTargetRegisterEnvironment,
    instructions: &mut Vec<SelectedInstruction>,
    virtual_registers: &mut Vec<VirtualRegister>,
    next_instruction: &mut u32,
    class: MatrixClass,
    base_pointer: u32,
    value: u32,
    byte_offset: u32,
    gpr_class: RegisterClassId,
) {
    let keys = environment.selected_keys();
    let mut emit = |kind, key, ops: &[u32]| {
        let id = SelectedInstructionId(*next_instruction);
        *next_instruction += 1;
        instructions.push(make_inst(environment, id.0, kind, key, ops));
        id
    };
    match class {
        MatrixClass::Gpr64 => {
            emit(
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[base_pointer, value],
            );
        }
        MatrixClass::Float32 | MatrixClass::Float64 => {
            let bits_v = virtual_registers.len() as u32;
            let (kind, key) = if matches!(class, MatrixClass::Float32) {
                (
                    SelectedInstructionKind::Float32ToBits,
                    keys.float32_to_bits.unwrap(),
                )
            } else {
                (
                    SelectedInstructionKind::Float64ToBits,
                    keys.float64_to_bits.unwrap(),
                )
            };
            let cid = emit(kind, key, &[value, bits_v]);
            let bits = push_scratch_vreg(virtual_registers, gpr_class, unsigned(64), cid, 1);
            emit(
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[base_pointer, bits],
            );
        }
        MatrixClass::Vector128 => {
            emit(
                SelectedInstructionKind::PackedStore128 { byte_offset },
                keys.packed_store_128.unwrap(),
                &[base_pointer, value],
            );
        }
        MatrixClass::Vector256 => {
            emit(
                SelectedInstructionKind::PackedStore256 { byte_offset },
                keys.packed_store_256.unwrap(),
                &[base_pointer, value],
            );
        }
    }
}

fn push_frame_address(
    environment: &ValidatedTargetRegisterEnvironment,
    instructions: &mut Vec<SelectedInstruction>,
    virtual_registers: &mut Vec<VirtualRegister>,
    next_instruction: &mut u32,
    slot: LocalStorageSlotId,
    gpr_class: RegisterClassId,
) -> u32 {
    let frame_address = environment.selected_keys().frame_address.unwrap();
    let ptr_v = virtual_registers.len() as u32;
    let id = SelectedInstructionId(*next_instruction);
    *next_instruction += 1;
    instructions.push(make_inst(
        environment,
        id.0,
        SelectedInstructionKind::FrameAddress {
            slot: slot_of(slot),
            byte_offset: 0,
        },
        frame_address,
        &[ptr_v],
    ));
    push_scratch_vreg(virtual_registers, gpr_class, unsigned(64), id, 0)
}

fn return_block(
    environment: &ValidatedTargetRegisterEnvironment,
    idx: u32,
    instruction_id: u32,
    instructions: Vec<SelectedInstruction>,
    psi_return_edge: u64,
) -> SelectedBlock {
    SelectedBlock {
        id: SelectedBlockId(idx),
        origin: SelectedBlockOrigin::Source(block_id(u64::from(idx))),
        instructions,
        terminator: SelectedTerminator::Return {
            instruction: make_inst(
                environment,
                instruction_id,
                SelectedInstructionKind::ReturnUnit,
                environment.selected_keys().return_unit,
                &[],
            ),
            psi_return_edge: EdgeId::new(psi_return_edge).unwrap(),
        },
    }
}

fn diamond_branch_args(
    program: &impl SelectedProgramView,
) -> (VirtualRegisterId, VirtualRegisterId) {
    let SelectedTerminator::ConditionalBranchZero {
        when_zero,
        when_nonzero,
        ..
    } = &program.selected_plan().functions[0].blocks[0].terminator
    else {
        panic!("expected ConditionalBranchZero");
    };
    let SelectedValueTransport::Registers { argument: arg0, .. } = when_zero.bindings[0].transport
    else {
        panic!("expected register transport");
    };
    let SelectedValueTransport::Registers { argument: arg1, .. } =
        when_nonzero.bindings[0].transport
    else {
        panic!("expected register transport");
    };
    (arg0, arg1)
}

/// Builds a 42-live-value workload for `(target, class)` plus an optional
/// padding local slot (to test large frames `> 4 KiB` / `> 32 KiB`).
fn build_forty_two_live_workload(
    environment: &ValidatedTargetRegisterEnvironment,
    class: MatrixClass,
    padding_frame_bytes: u32,
) -> (SelectedProgram, RegisterClassId, ScalarType) {
    const COUNT: u32 = 42;
    let gpr_class = environment
        .constraint(environment.selected_keys().frame_address.unwrap())
        .unwrap()
        .operands[0]
        .class;
    let array_slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let mut slots = Vec::new();
    if padding_frame_bytes > 0 {
        slots.push(local_slot(
            LocalStorageSlotId::Inlined {
                call_site: 99,
                slot_index: 0,
            },
            padding_frame_bytes,
            16,
        ));
    }
    let (reg_class, scalar_type, stride, elem_align) = class.layout(environment);
    slots.push(local_slot(array_slot, stride * COUNT, elem_align));

    let mut insts = Vec::new();
    let mut vregs = Vec::new();
    let mut next_inst = 0u32;
    let base_pointer = push_frame_address(
        environment,
        &mut insts,
        &mut vregs,
        &mut next_inst,
        array_slot,
        gpr_class,
    );
    // Materialize 42 live values of `class` (non-rematerializable via Load/Copy/Add
    // so recovery must spill them to frame slots rather than rematerializing).
    let live_vals: Vec<_> = (0..COUNT)
        .map(|i| {
            emit_class_load(
                environment,
                &mut insts,
                &mut vregs,
                &mut next_inst,
                class,
                base_pointer,
                i * stride,
                gpr_class,
                reg_class,
                scalar_type,
                None,
            )
        })
        .collect();
    // Consume all 42 live values in reverse order so all 42 overlap simultaneously.
    for (idx, &val) in live_vals.iter().enumerate().rev() {
        emit_class_store(
            environment,
            &mut insts,
            &mut vregs,
            &mut next_inst,
            class,
            base_pointer,
            val,
            (idx as u32) * stride,
            gpr_class,
        );
    }
    let block = return_block(environment, 0, next_inst, insts, 1);
    (
        wrap_program(environment, slots, vregs, vec![block]),
        reg_class,
        scalar_type,
    )
}

#[test]
fn all_six_targets_every_register_class_forty_two_live_and_large_frame_matrix() {
    for target in all_six_hosted_targets() {
        let environment = baseline_target_register_environment(target).unwrap();
        for class in MatrixClass::for_target(target) {
            // Test both compact frames and large frames (> 32 KiB, exceeding AArch64's
            // scaled 12-bit imm12 range of 32,760B for 8-byte loads/stores).
            for padding in [0u32, 36_864u32] {
                let (selected, _reg_class, _scalar_type) =
                    build_forty_two_live_workload(&environment, class, padding);

                // Verify the exhaustive spill transfer contract on the first live value.
                let dom =
                    BlockDominance::of_function(0, &selected.selected_plan().functions[0]).unwrap();
                let first_val = match class {
                    MatrixClass::Gpr64 | MatrixClass::Vector128 | MatrixClass::Vector256 => {
                        VirtualRegisterId(1)
                    }
                    MatrixClass::Float32 | MatrixClass::Float64 => VirtualRegisterId(2),
                };
                let derived = super::runtime_spill::derive_runtime_spill(
                    &selected,
                    0,
                    first_val,
                    &environment,
                    &dom,
                    super::runtime_spill::RuntimeSpillOptions::new(
                        RuntimeSpillSpanPolicy::PerUse,
                        budget(),
                    ),
                )
                .unwrap_or_else(|err| {
                    panic!("{target:?} {class:?}: derive_runtime_spill failed: {err:?}")
                });
                assert_eq!(
                    derived.transfer_kind,
                    class.expected_transfer_kind(&environment),
                    "{target:?} {class:?}: unexpected SpillTransferKind"
                );
                assert_eq!(
                    derived.transfer_kind.descriptor().byte_size,
                    class.expected_slot_shape().0,
                );
                assert_eq!(
                    derived.transfer_kind.descriptor().alignment,
                    class.expected_slot_shape().1,
                );

                // Run full runtime-spill recovery on all 42 live values and verify homes + ABI.
                let (recovered_fn, _homes) = recover_and_verify(&environment, selected);
                let spill_slots: Vec<_> = recovered_fn
                    .local_storage_slots
                    .iter()
                    .filter(|s| matches!(s.id, LocalStorageSlotId::Spill { .. }))
                    .collect();
                assert!(
                    !spill_slots.is_empty(),
                    "{target:?} {class:?} (padding={padding}): expected spill slots for 42 live values"
                );
                for slot in &spill_slots {
                    assert!(
                        slot.byte_size >= 8 && slot.alignment >= 8,
                        "{target:?} {class:?}: invalid spill slot {slot:?}"
                    );
                    if matches!(class, MatrixClass::Vector128 | MatrixClass::Vector256)
                        && slot.byte_size == class.expected_slot_shape().0
                    {
                        assert_eq!(slot.alignment, class.expected_slot_shape().1);
                    }
                }
            }
        }
    }
}

/// Builds a 4-block diamond CFG where Block 0 defines `v_val` (of `class`),
/// branches conditionally to Block 1 (`arg: v_val -> p1`) and Block 2 (`arg: v_val -> p2`),
/// and both arms jump to Block 3 (`p1 -> p3`, `p2 -> p3`) forming one
/// `SameHomeComponent` `{v_val, p1, p2, p3}`.
fn build_diamond_edge_program(
    environment: &ValidatedTargetRegisterEnvironment,
    class: MatrixClass,
    rematerializable_gpr: bool,
) -> (SelectedProgram, VirtualRegisterId) {
    let keys = environment.selected_keys();
    let gpr_class = environment
        .constraint(keys.frame_address.unwrap())
        .unwrap()
        .operands[0]
        .class;
    let slot_in = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_out = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };
    let (reg_class, scalar_type, slot_size, slot_align) = class.layout(environment);

    let mut next_inst = 0u32;
    let mut b0_insts = Vec::new();
    let mut vregs = Vec::new();
    let v_src_val = ValueId::new(1).unwrap();
    let v_p1_val = ValueId::new(2).unwrap();
    let v_p2_val = ValueId::new(3).unwrap();
    let v_p3_val = ValueId::new(4).unwrap();
    let v_cond_val = ValueId::new(5).unwrap();

    let r_ptr_in = push_frame_address(
        environment,
        &mut b0_insts,
        &mut vregs,
        &mut next_inst,
        slot_in,
        gpr_class,
    );
    let r_val = if rematerializable_gpr {
        let i_mat = SelectedInstructionId(next_inst);
        next_inst += 1;
        let r = vregs.len() as u32;
        b0_insts.push(make_inst(
            environment,
            i_mat.0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(42),
            },
            keys.materialize_i64,
            &[r],
        ));
        push_result_vreg(
            &mut vregs,
            reg_class,
            scalar_type,
            i_mat,
            v_src_val,
            block_id(0),
            0,
        )
    } else {
        emit_class_load(
            environment,
            &mut b0_insts,
            &mut vregs,
            &mut next_inst,
            class,
            r_ptr_in,
            0,
            gpr_class,
            reg_class,
            scalar_type,
            Some((v_src_val, block_id(0), 0)),
        )
    };

    let i_cond = SelectedInstructionId(next_inst);
    next_inst += 1;
    let r_cond_v = vregs.len() as u32;
    b0_insts.push(make_inst(
        environment,
        i_cond.0,
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(1),
        },
        keys.materialize_i64,
        &[r_cond_v],
    ));
    let r_cond = push_result_vreg(
        &mut vregs,
        gpr_class,
        unsigned(64),
        i_cond,
        v_cond_val,
        block_id(0),
        1,
    );

    let r_p1 = push_param_vreg(&mut vregs, reg_class, scalar_type, v_p1_val, 1, 0);
    let r_p2 = push_param_vreg(&mut vregs, reg_class, scalar_type, v_p2_val, 2, 0);
    let r_p3 = push_param_vreg(&mut vregs, reg_class, scalar_type, v_p3_val, 3, 0);

    let i_cmp = next_inst;
    next_inst += 1;
    b0_insts.push(make_inst(
        environment,
        i_cmp,
        SelectedInstructionKind::CompareI64Zero,
        keys.compare_i64_zero,
        &[r_cond],
    ));
    let i_br = next_inst;
    next_inst += 1;
    let b0 = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(block_id(0)),
        instructions: b0_insts,
        terminator: SelectedTerminator::ConditionalBranchZero {
            instruction: make_inst(
                environment,
                i_br,
                SelectedInstructionKind::ConditionalBranchZero,
                keys.conditional_branch,
                &[],
            ),
            when_zero: semantic_succ(
                1,
                1,
                vec![value_binding(v_src_val, v_p1_val, scalar_type, r_val, r_p1)],
            ),
            when_nonzero: semantic_succ(
                2,
                2,
                vec![value_binding(v_src_val, v_p2_val, scalar_type, r_val, r_p2)],
            ),
        },
    };
    let jump_block = |idx: u32, inst_id: u32, edge_id: u64, arg_v, arg_r| SelectedBlock {
        id: SelectedBlockId(idx),
        origin: SelectedBlockOrigin::Source(block_id(u64::from(idx))),
        instructions: Vec::new(),
        terminator: SelectedTerminator::Jump {
            instruction: make_inst(
                environment,
                inst_id,
                SelectedInstructionKind::Jump,
                keys.jump,
                &[],
            ),
            successor: semantic_succ(
                edge_id,
                3,
                vec![value_binding(arg_v, v_p3_val, scalar_type, arg_r, r_p3)],
            ),
        },
    };
    let i_j1 = next_inst;
    next_inst += 1;
    let b1 = jump_block(1, i_j1, 3, v_p1_val, r_p1);
    let i_j2 = next_inst;
    next_inst += 1;
    let b2 = jump_block(2, i_j2, 4, v_p2_val, r_p2);

    let mut b3_insts = Vec::new();
    let r_ptr_out = push_frame_address(
        environment,
        &mut b3_insts,
        &mut vregs,
        &mut next_inst,
        slot_out,
        gpr_class,
    );
    emit_class_store(
        environment,
        &mut b3_insts,
        &mut vregs,
        &mut next_inst,
        class,
        r_ptr_out,
        r_p3,
        0,
        gpr_class,
    );
    let b3 = return_block(environment, 3, next_inst, b3_insts, 5);
    let slots = vec![
        local_slot(slot_in, slot_size, slot_align),
        local_slot(slot_out, slot_size, slot_align),
    ];
    (
        wrap_program(environment, slots, vregs, vec![b0, b1, b2, b3]),
        VirtualRegisterId(r_val),
    )
}

#[test]
fn diamond_branch_end_of_block_spill_and_remat_share_single_reload_across_all_six_targets() {
    for target in all_six_hosted_targets() {
        let environment = baseline_target_register_environment(target).unwrap();
        for class in MatrixClass::for_target(target) {
            for policy in [
                RuntimeSpillSpanPolicy::PerUse,
                RuntimeSpillSpanPolicy::UnitWriteCrossing,
            ] {
                let (selected, victim) = build_diamond_edge_program(&environment, class, false);
                let dom =
                    BlockDominance::of_function(0, &selected.selected_plan().functions[0]).unwrap();
                let (spilled, _crossed) = spill_selected_runtime_value_with_crossing_status(
                    &selected,
                    0,
                    victim,
                    &environment,
                    budget(),
                    policy,
                    &dom,
                )
                .unwrap_or_else(|err| {
                    panic!("{target:?} {class:?} {policy:?}: diamond spill failed: {err:?}")
                });

                // Verify BOTH outgoing edges of B0 now name the SAME reloaded argument
                // register (zero duplicate interfering end-of-block reloads).
                let (arg0, arg1) = diamond_branch_args(&spilled);
                assert_eq!(
                    arg0, arg1,
                    "{target:?} {class:?} {policy:?}: both diamond arms must share one end-of-block reload"
                );
                assert_ne!(arg0, victim);

                let homes = assign_and_verify(&environment, &spilled).unwrap_or_else(|err| {
                    panic!(
                        "{target:?} {class:?} {policy:?}: diamond spill must not hit UnsupportedEdgeTransfer, got {err:?}"
                    )
                });
                assert_abi_home_invariants(&environment, &homes);
            }
        }

        // Also test rematerialization on a diamond branch (`MaterializeI64` passed on both arms).
        let (remat_prog, remat_victim) =
            build_diamond_edge_program(&environment, MatrixClass::Gpr64, true);
        let dom = BlockDominance::of_function(0, &remat_prog.selected_plan().functions[0]).unwrap();
        let remat = rematerialize_selected_runtime_value(
            &remat_prog,
            0,
            remat_victim,
            &environment,
            budget(),
            &dom,
        )
        .unwrap_or_else(|err| panic!("{target:?}: diamond remat failed: {err:?}"));
        let (arg0, arg1) = diamond_branch_args(&remat);
        assert_eq!(
            arg0, arg1,
            "{target:?}: diamond rematerialization must share one end-of-block register across both arms"
        );
        let homes = assign_and_verify(&environment, &remat).unwrap_or_else(|err| {
            panic!("{target:?}: diamond remat must assign cleanly without UnsupportedEdgeTransfer, got {err:?}")
        });
        assert_abi_home_invariants(&environment, &homes);
    }
}

#[test]
fn cyclic_back_edge_swap_with_spilled_and_resident_parameters_all_six_targets() {
    for target in all_six_hosted_targets() {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let gpr_class = environment
            .constraint(keys.materialize_i64)
            .unwrap()
            .operands[0]
            .class;
        let v_a0 = ValueId::new(1).unwrap();
        let v_b0 = ValueId::new(2).unwrap();
        let v_pa = ValueId::new(3).unwrap();
        let v_pb = ValueId::new(4).unwrap();
        let v_tmp_a = ValueId::new(5).unwrap();
        let v_tmp_b = ValueId::new(6).unwrap();
        let v_exit = ValueId::new(7).unwrap();
        let v_tmp0 = ValueId::new(8).unwrap();
        let slot_out = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let u64_ty = unsigned(64);
        let node_vreg = |id: u32, inst: u32, source_value: ValueId, blk: u64, node: u32| {
            make_vreg(
                id,
                u64_ty,
                gpr_class,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(inst),
                    source_value,
                },
                Some(operation_evidence::provenance::ValueDefinitionSite::Node {
                    block: block_id(blk),
                    node,
                }),
            )
        };
        let param_vreg = |id: u32, source_value: ValueId, blk: u32, position: u16| {
            make_vreg(
                id,
                u64_ty,
                gpr_class,
                VirtualRegisterOrigin::BlockParameter {
                    source_value,
                    block: SelectedBlockId(blk),
                    parameter_index: position.into(),
                },
                Some(
                    operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                        block: block_id(u64::from(blk)),
                        position: position.into(),
                    },
                ),
            )
        };
        // B0: init a0=10, b0=20 -> jump B1(a0 -> pa, b0 -> pb)
        // B1(pa, pb): 3-copy cycle-breaker (tmp0 = pa; tmp_b = pb; tmp_a = tmp0) so pa
        //   dies before tmp_b is defined and pb dies before tmp_a is defined;
        //   branch if tmp_a==0 -> B2(tmp_a) else B1(tmp_b -> pa, tmp_a -> pb)
        // B2(exit_v): store exit_v -> slot_out; return
        let virtual_registers = vec![
            node_vreg(0, 0, v_a0, 0, 0),
            node_vreg(1, 1, v_b0, 0, 1),
            param_vreg(2, v_pa, 1, 0),
            param_vreg(3, v_pb, 1, 1),
            node_vreg(4, 5, v_tmp_a, 1, 2),
            node_vreg(5, 4, v_tmp_b, 1, 1),
            param_vreg(6, v_exit, 2, 0),
            make_vreg(
                7,
                u64_ty,
                gpr_class,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(8),
                    operand: 0,
                },
                None,
            ),
            node_vreg(8, 3, v_tmp0, 1, 0),
        ];

        let b0 = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(block_id(0)),
            instructions: vec![
                make_inst(
                    &environment,
                    0,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(10),
                    },
                    keys.materialize_i64,
                    &[0],
                ),
                make_inst(
                    &environment,
                    1,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(20),
                    },
                    keys.materialize_i64,
                    &[1],
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: make_inst(
                    &environment,
                    2,
                    SelectedInstructionKind::Jump,
                    keys.jump,
                    &[],
                ),
                successor: semantic_succ(
                    1,
                    1,
                    vec![
                        value_binding(v_a0, v_pa, u64_ty, 0, 2),
                        value_binding(v_b0, v_pb, u64_ty, 1, 3),
                    ],
                ),
            },
        };
        let b1 = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(block_id(1)),
            instructions: vec![
                make_inst(
                    &environment,
                    3,
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    &[2, 8],
                ),
                make_inst(
                    &environment,
                    4,
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    &[3, 5],
                ),
                make_inst(
                    &environment,
                    5,
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    &[8, 4],
                ),
                make_inst(
                    &environment,
                    6,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    &[4],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranchZero {
                instruction: make_inst(
                    &environment,
                    7,
                    SelectedInstructionKind::ConditionalBranchZero,
                    keys.conditional_branch,
                    &[],
                ),
                when_zero: semantic_succ(2, 2, vec![value_binding(v_tmp_a, v_exit, u64_ty, 4, 6)]),
                when_nonzero: semantic_succ(
                    3,
                    1,
                    vec![
                        value_binding(v_tmp_b, v_pa, u64_ty, 5, 2),
                        value_binding(v_tmp_a, v_pb, u64_ty, 4, 3),
                    ],
                ),
            },
        };
        let b2 = return_block(
            &environment,
            2,
            10,
            vec![
                make_inst(
                    &environment,
                    8,
                    SelectedInstructionKind::FrameAddress {
                        slot: slot_of(slot_out),
                        byte_offset: 0,
                    },
                    keys.frame_address.unwrap(),
                    &[7],
                ),
                make_inst(
                    &environment,
                    9,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    keys.store.unwrap(),
                    &[7, 6],
                ),
            ],
            4,
        );
        let prog = wrap_program(
            &environment,
            vec![local_slot(slot_out, 8, 8)],
            virtual_registers,
            vec![b0, b1, b2],
        );

        // 1) reg -> reg cyclic swap
        let homes = assign_and_verify(&environment, &prog).unwrap();
        assert_abi_home_invariants(&environment, &homes);

        // 2) reg -> slot / slot -> reg (spill one side of the cyclic swap: tmp_a)
        let dom = BlockDominance::of_function(0, &prog.selected_plan().functions[0]).unwrap();
        let spill_one = spill_selected_runtime_value(
            &prog,
            0,
            VirtualRegisterId(4),
            &environment,
            budget(),
            &dom,
        )
        .unwrap();
        let homes_one = assign_and_verify(&environment, &spill_one).unwrap();
        assert_abi_home_invariants(&environment, &homes_one);

        // 3) slot -> slot (spill both sides of the cyclic swap: tmp_a AND tmp_b)
        let dom2 = BlockDominance::of_function(0, &spill_one.selected_plan().functions[0]).unwrap();
        let spill_both = spill_selected_runtime_value(
            &spill_one,
            0,
            VirtualRegisterId(5),
            &environment,
            budget(),
            &dom2,
        )
        .unwrap();
        let homes_both = assign_and_verify(&environment, &spill_both).unwrap();
        assert_abi_home_invariants(&environment, &homes_both);
    }
}

#[test]
fn live_across_call_spills_and_preserves_abi_across_all_six_targets() {
    for target in all_six_hosted_targets() {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let gpr_class = environment
            .constraint(keys.frame_address.unwrap())
            .unwrap()
            .operands[0]
            .class;
        let call_unit = keys.call_unit[0];

        for class in MatrixClass::for_target(target) {
            // 20 live values across a clobbering CallUnit exceed callee-saved capacity
            // on every hosted target and every register class (GPR64, Float32, Float64,
            // Vector128, and x86-64 AVX2 Vector256).
            const LIVE: u32 = 20;
            let (reg_class, scalar_type, stride, elem_align) = class.layout(&environment);
            let array_slot = LocalStorageSlotId::Inlined {
                call_site: 0,
                slot_index: 0,
            };
            let mut insts = Vec::new();
            let mut vregs = Vec::new();
            let mut next_inst = 0u32;
            let base = push_frame_address(
                &environment,
                &mut insts,
                &mut vregs,
                &mut next_inst,
                array_slot,
                gpr_class,
            );
            let live_vals: Vec<_> = (0..LIVE)
                .map(|i| {
                    emit_class_load(
                        &environment,
                        &mut insts,
                        &mut vregs,
                        &mut next_inst,
                        class,
                        base,
                        i * stride,
                        gpr_class,
                        reg_class,
                        scalar_type,
                        None,
                    )
                })
                .collect();
            // Clobbering call while all 20 values are live!
            push_selected_inst(
                &environment,
                &mut insts,
                SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(1).unwrap(),
                    ),
                },
                call_unit,
                &[],
            );
            next_inst += 1;
            // Recompute base after call and consume every live value.
            let base2 = push_frame_address(
                &environment,
                &mut insts,
                &mut vregs,
                &mut next_inst,
                array_slot,
                gpr_class,
            );
            for (idx, &val) in live_vals.iter().enumerate() {
                emit_class_store(
                    &environment,
                    &mut insts,
                    &mut vregs,
                    &mut next_inst,
                    class,
                    base2,
                    val,
                    (idx as u32) * stride,
                    gpr_class,
                );
            }
            let block = return_block(&environment, 0, next_inst, insts, 1);
            let prog = wrap_program(
                &environment,
                vec![local_slot(array_slot, stride * LIVE, elem_align)],
                vregs,
                vec![block],
            );
            let (recovered_fn, _homes) = recover_and_verify(&environment, prog);
            assert!(
                recovered_fn
                    .local_storage_slots
                    .iter()
                    .any(|s| matches!(s.id, LocalStorageSlotId::Spill { .. })),
                "{target:?} {class:?}: live-across-call workload must spill caller-clobbered values"
            );
        }
    }
}

#[test]
fn pure_float_and_packed_zero_constants_rematerialize_across_all_six_targets() {
    for target in all_six_hosted_targets() {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let frame_address = keys.frame_address.unwrap();
        let gpr_class = environment.constraint(frame_address).unwrap().operands[0].class;
        let slot_out = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };

        // Test PackedMaterializeZero rematerialization across all 6 hosted targets.
        let pzero_key = keys.packed_materialize_zero.unwrap();
        let vec_class = environment.constraint(pzero_key).unwrap().operands[0].class;
        let b0 = return_block(
            &environment,
            0,
            3,
            vec![
                make_inst(
                    &environment,
                    0,
                    SelectedInstructionKind::PackedMaterializeZero,
                    pzero_key,
                    &[0],
                ),
                make_inst(
                    &environment,
                    1,
                    SelectedInstructionKind::FrameAddress {
                        slot: slot_of(slot_out),
                        byte_offset: 0,
                    },
                    frame_address,
                    &[1],
                ),
                make_inst(
                    &environment,
                    2,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    keys.packed_store_128.unwrap(),
                    &[1, 0],
                ),
            ],
            1,
        );
        let prog = wrap_program(
            &environment,
            vec![local_slot(slot_out, 16, 16)],
            vec![
                make_vreg(
                    0,
                    unsigned(128),
                    vec_class,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 0,
                    },
                    None,
                ),
                make_vreg(
                    1,
                    unsigned(64),
                    gpr_class,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 0,
                    },
                    None,
                ),
            ],
            vec![b0],
        );
        let dom = BlockDominance::of_function(0, &prog.selected_plan().functions[0]).unwrap();
        let remat = rematerialize_selected_runtime_value(
            &prog,
            0,
            VirtualRegisterId(0),
            &environment,
            budget(),
            &dom,
        )
        .unwrap_or_else(|err| {
            panic!("{target:?}: PackedMaterializeZero must rematerialize cleanly, got {err:?}")
        });
        assert_abi_home_invariants(
            &environment,
            &assign_and_verify(&environment, &remat).unwrap(),
        );

        // Test MaterializeScalarFloatImmediate rematerialization across all 6 hosted targets.
        let fimm_key = keys.materialize_scalar_float_immediate.unwrap();
        let f64_class = environment.constraint(fimm_key).unwrap().operands[0].class;
        let b0_f = return_block(
            &environment,
            0,
            4,
            vec![
                make_inst(
                    &environment,
                    0,
                    SelectedInstructionKind::MaterializeScalarFloatImmediate {
                        format: selected_instructions::IeeeFloatFormat::Binary64,
                        bits: 0,
                    },
                    fimm_key,
                    &[0],
                ),
                make_inst(
                    &environment,
                    1,
                    SelectedInstructionKind::Float64ToBits,
                    keys.float64_to_bits.unwrap(),
                    &[0, 1],
                ),
                make_inst(
                    &environment,
                    2,
                    SelectedInstructionKind::FrameAddress {
                        slot: slot_of(slot_out),
                        byte_offset: 0,
                    },
                    frame_address,
                    &[2],
                ),
                make_inst(
                    &environment,
                    3,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    keys.store.unwrap(),
                    &[2, 1],
                ),
            ],
            1,
        );
        let prog_f = wrap_program(
            &environment,
            vec![local_slot(slot_out, 8, 8)],
            vec![
                make_vreg(
                    0,
                    float64(),
                    f64_class,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 0,
                    },
                    None,
                ),
                make_vreg(
                    1,
                    unsigned(64),
                    gpr_class,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                    None,
                ),
                make_vreg(
                    2,
                    unsigned(64),
                    gpr_class,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 0,
                    },
                    None,
                ),
            ],
            vec![b0_f],
        );
        let dom_f = BlockDominance::of_function(0, &prog_f.selected_plan().functions[0]).unwrap();
        let remat_f = rematerialize_selected_runtime_value(
            &prog_f,
            0,
            VirtualRegisterId(0),
            &environment,
            budget(),
            &dom_f,
        )
        .unwrap_or_else(|err| {
            panic!("{target:?}: MaterializeScalarFloatImmediate must rematerialize cleanly, got {err:?}")
        });
        assert_abi_home_invariants(
            &environment,
            &assign_and_verify(&environment, &remat_f).unwrap(),
        );
    }
}
