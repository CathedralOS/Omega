/*
Exhaustive `(Target × RegisterClass × TransferKind)` runtime-spill and
edge-transfer matrix tests across ALL SIX hosted targets:
  - `linux_x86_64`, `macos_x86_64`, `windows_x86_64`
  - `linux_arm64`, `macos_arm64`, `windows_arm64`

Verifies:
1. Every allocatable `RegisterClass` (`GPR64`, `Float32`, `Float64`, `Vector128`,
   and x86-64 AVX2 `Vector256`) under >40 live values and large stack frames
   (`> 4 KiB` and `> 32 KiB`), including frame-layout disjointness and
   `verify_function_register_homes`.
2. Diamond-CFG end-of-block spill (single + batch) and rematerialization
   sharing so multi-successor branches feeding one `SameHomeComponent` diamond
   never produce interfering reload registers (`UnsupportedEdgeTransfer`).
3. Live-across-call spilling & ABI preservation (`x18` never allocated on
   `macos_arm64` / `windows_arm64`; `d8..d15` callee-saved on AArch64;
   `xmm6..xmm15`, `rdi`, `rsi`, zero red zone on `windows_x86_64`).
4. Cyclic loop back-edge swaps under `reg->reg`, `reg->slot`, `slot->reg`, and
   `slot->slot` edge transfers.
*/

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
                    0,
                    selected,
                    initial_facts,
                    initial_err,
                    Vec::new(),
                    environment,
                    &availability,
                    budget(),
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
        for reg_home in &homes.assignments {
            assert_ne!(
                reg_home.view, x18_view.id,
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
    regs: &[u32],
) -> SelectedInstruction {
    let row = environment.constraint(key).unwrap();
    let vregs: Vec<_> = regs.iter().copied().map(VirtualRegisterId).collect();
    crate::allocation::rewrites::instruction(SelectedInstructionId(id), kind, row, &vregs)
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
            Architecture::Wasm32 | Architecture::Wasm64 => Vec::new(),
        }
    }

    fn expected_slot_shape(self) -> (u32, u16) {
        match self {
            Self::Gpr64 | Self::Float32 | Self::Float64 => (8, 8),
            Self::Vector128 => (16, 16),
            Self::Vector256 => (32, 32),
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
                    SpillTransferKind::Packed128DirectFrame
                } else {
                    SpillTransferKind::Packed128Indirect
                }
            }
            Self::Vector256 => SpillTransferKind::Packed256Indirect,
        }
    }
}

fn push_scratch_vreg(
    vregs: &mut Vec<VirtualRegister>,
    class: RegisterClassId,
    scalar_type: ScalarType,
    inst_id: SelectedInstructionId,
    operand: u16,
) -> u32 {
    let id = vregs.len() as u32;
    vregs.push(VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type,
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: inst_id,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

fn push_selected_inst(
    environment: &ValidatedTargetRegisterEnvironment,
    insts: &mut Vec<SelectedInstruction>,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    ops: &[u32],
) -> SelectedInstructionId {
    let id = insts.len() as u32;
    insts.push(make_inst(environment, id, kind, key, ops));
    SelectedInstructionId(id)
}

/// Builds a 42-live-value workload for `(target, class)` plus an optional
/// padding local slot (to test large frames `> 4 KiB` / `> 32 KiB`).
fn build_forty_two_live_workload(
    environment: &ValidatedTargetRegisterEnvironment,
    class: MatrixClass,
    padding_frame_bytes: u32,
) -> (SelectedProgram, RegisterClassId, ScalarType) {
    const COUNT: u32 = 42;
    let keys = environment.selected_keys();
    let frame_address = keys.frame_address.unwrap();
    let gpr_class = environment.constraint(frame_address).unwrap().operands[0].class;

    let mut insts = Vec::new();
    let mut vregs = Vec::new();

    let array_slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let mut slots = Vec::new();
    if padding_frame_bytes > 0 {
        slots.push(SelectedLocalStorageSlot {
            id: LocalStorageSlotId::Inlined {
                call_site: 99,
                slot_index: 0,
            },
            byte_size: padding_frame_bytes,
            alignment: 16,
        });
    }

    let (reg_class, scalar_type, stride, elem_align) = match class {
        MatrixClass::Gpr64 => (gpr_class, unsigned(64), 8u32, 8u16),
        MatrixClass::Float32 => {
            let b2f = keys.bits_to_float32.unwrap();
            let c = environment.constraint(b2f).unwrap().operands[1].class;
            (c, float32(), 8u32, 8u16)
        }
        MatrixClass::Float64 => {
            let b2f = keys.bits_to_float64.unwrap();
            let c = environment.constraint(b2f).unwrap().operands[1].class;
            (c, float64(), 8u32, 8u16)
        }
        MatrixClass::Vector128 => {
            let zero = keys.packed_materialize_zero.unwrap();
            let c = environment.constraint(zero).unwrap().operands[0].class;
            (c, unsigned(128), 16u32, 16u16)
        }
        MatrixClass::Vector256 => {
            let load = keys.packed_load_256.unwrap();
            let c = environment.constraint(load).unwrap().operands[1].class;
            (c, unsigned(256), 32u32, 32u16)
        }
    };
    slots.push(SelectedLocalStorageSlot {
        id: array_slot,
        byte_size: stride * COUNT,
        alignment: elem_align,
    });

    // Materialize 42 live values of `class` (non-rematerializable via Load/Copy/Add
    // so recovery must spill them to frame slots rather than rematerializing).
    let base_ptr_v = vregs.len() as u32;
    let base_ptr_id = push_selected_inst(
        environment,
        &mut insts,
        SelectedInstructionKind::FrameAddress {
            slot: slot_of(array_slot),
            byte_offset: 0,
        },
        frame_address,
        &[base_ptr_v],
    );
    let base_ptr = push_scratch_vreg(&mut vregs, gpr_class, unsigned(64), base_ptr_id, 0);

    let mut live_vals = Vec::with_capacity(COUNT as usize);
    for i in 0..COUNT {
        let val = match class {
            MatrixClass::Gpr64 => {
                let load_key = keys.load64.unwrap();
                let v = vregs.len() as u32;
                let id = push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::Load64 { byte_offset: i * 8 },
                    load_key,
                    &[base_ptr, v],
                );
                push_scratch_vreg(&mut vregs, reg_class, scalar_type, id, 1)
            }
            MatrixClass::Float32 => {
                let load_key = keys.load64.unwrap();
                let bits_v = vregs.len() as u32;
                let load_id = push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::Load64 { byte_offset: i * 8 },
                    load_key,
                    &[base_ptr, bits_v],
                );
                let bits = push_scratch_vreg(&mut vregs, gpr_class, unsigned(64), load_id, 1);
                let b2f_key = keys.bits_to_float32.unwrap();
                let f_v = vregs.len() as u32;
                let f_id = push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::BitsToFloat32,
                    b2f_key,
                    &[bits, f_v],
                );
                push_scratch_vreg(&mut vregs, reg_class, scalar_type, f_id, 1)
            }
            MatrixClass::Float64 => {
                let load_key = keys.load64.unwrap();
                let bits_v = vregs.len() as u32;
                let load_id = push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::Load64 { byte_offset: i * 8 },
                    load_key,
                    &[base_ptr, bits_v],
                );
                let bits = push_scratch_vreg(&mut vregs, gpr_class, unsigned(64), load_id, 1);
                let b2f_key = keys.bits_to_float64.unwrap();
                let f_v = vregs.len() as u32;
                let f_id = push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::BitsToFloat64,
                    b2f_key,
                    &[bits, f_v],
                );
                push_scratch_vreg(&mut vregs, reg_class, scalar_type, f_id, 1)
            }
            MatrixClass::Vector128 => {
                let load_key = keys.packed_load_128.unwrap();
                let v = vregs.len() as u32;
                let id = push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::PackedLoad128 {
                        byte_offset: i * 16,
                    },
                    load_key,
                    &[base_ptr, v],
                );
                push_scratch_vreg(&mut vregs, reg_class, scalar_type, id, 1)
            }
            MatrixClass::Vector256 => {
                let load_key = keys.packed_load_256.unwrap();
                let v = vregs.len() as u32;
                let id = push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::PackedLoad256 {
                        byte_offset: i * 32,
                    },
                    load_key,
                    &[base_ptr, v],
                );
                push_scratch_vreg(&mut vregs, reg_class, scalar_type, id, 1)
            }
        };
        live_vals.push(val);
    }

    // Consume all 42 live values in reverse order so all 42 overlap simultaneously.
    for (idx, &val) in live_vals.iter().enumerate().rev() {
        let offset = (idx as u32) * stride;
        match class {
            MatrixClass::Gpr64 => {
                let store_key = keys.store.unwrap();
                push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::Store {
                        byte_offset: offset,
                        byte_size: 8,
                    },
                    store_key,
                    &[base_ptr, val],
                );
            }
            MatrixClass::Float32 => {
                let f2b_key = keys.float32_to_bits.unwrap();
                let bits_v = vregs.len() as u32;
                let conv_id = push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::Float32ToBits,
                    f2b_key,
                    &[val, bits_v],
                );
                let bits = push_scratch_vreg(&mut vregs, gpr_class, unsigned(64), conv_id, 1);
                let store_key = keys.store.unwrap();
                push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::Store {
                        byte_offset: offset,
                        byte_size: 8,
                    },
                    store_key,
                    &[base_ptr, bits],
                );
            }
            MatrixClass::Float64 => {
                let f2b_key = keys.float64_to_bits.unwrap();
                let bits_v = vregs.len() as u32;
                let conv_id = push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::Float64ToBits,
                    f2b_key,
                    &[val, bits_v],
                );
                let bits = push_scratch_vreg(&mut vregs, gpr_class, unsigned(64), conv_id, 1);
                let store_key = keys.store.unwrap();
                push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::Store {
                        byte_offset: offset,
                        byte_size: 8,
                    },
                    store_key,
                    &[base_ptr, bits],
                );
            }
            MatrixClass::Vector128 => {
                let store_key = keys.packed_store_128.unwrap();
                push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::PackedStore128 {
                        byte_offset: offset,
                    },
                    store_key,
                    &[base_ptr, val],
                );
            }
            MatrixClass::Vector256 => {
                let store_key = keys.packed_store_256.unwrap();
                push_selected_inst(
                    environment,
                    &mut insts,
                    SelectedInstructionKind::PackedStore256 {
                        byte_offset: offset,
                    },
                    store_key,
                    &[base_ptr, val],
                );
            }
        }
    }

    let term = make_inst(
        environment,
        insts.len() as u32,
        SelectedInstructionKind::ReturnUnit,
        keys.return_unit,
        &[],
    );
    let block = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(block_id(0)),
        instructions: insts,
        terminator: SelectedTerminator::Return {
            instruction: term,
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    };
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
                    RuntimeSpillSpanPolicy::PerUse,
                    budget(),
                    &dom,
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
    let frame_address = keys.frame_address.unwrap();
    let gpr_class = environment.constraint(frame_address).unwrap().operands[0].class;

    let slot_in = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_out = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };
    let (reg_class, scalar_type, slot_size, slot_align) = match class {
        MatrixClass::Gpr64 => (gpr_class, unsigned(64), 8u32, 8u16),
        MatrixClass::Float32 => (
            environment
                .constraint(keys.bits_to_float32.unwrap())
                .unwrap()
                .operands[1]
                .class,
            float32(),
            8u32,
            8u16,
        ),
        MatrixClass::Float64 => (
            environment
                .constraint(keys.bits_to_float64.unwrap())
                .unwrap()
                .operands[1]
                .class,
            float64(),
            8u32,
            8u16,
        ),
        MatrixClass::Vector128 => (
            environment
                .constraint(keys.packed_materialize_zero.unwrap())
                .unwrap()
                .operands[0]
                .class,
            unsigned(128),
            16u32,
            16u16,
        ),
        MatrixClass::Vector256 => (
            environment
                .constraint(keys.packed_load_256.unwrap())
                .unwrap()
                .operands[1]
                .class,
            unsigned(256),
            32u32,
            32u16,
        ),
    };

    let mut next_inst = 0u32;
    let mut b0_insts = Vec::new();
    let mut vregs = Vec::new();
    let mut next_vreg = 0u32;

    let v_src_val = ValueId::new(1).unwrap();
    let v_p1_val = ValueId::new(2).unwrap();
    let v_p2_val = ValueId::new(3).unwrap();
    let v_p3_val = ValueId::new(4).unwrap();
    let v_cond_val = ValueId::new(5).unwrap();

    // v0: ptr to slot_in
    let i_fa_in = next_inst;
    next_inst += 1;
    let r_ptr_in = next_vreg;
    next_vreg += 1;
    b0_insts.push(make_inst(
        environment,
        i_fa_in,
        SelectedInstructionKind::FrameAddress {
            slot: slot_of(slot_in),
            byte_offset: 0,
        },
        frame_address,
        &[r_ptr_in],
    ));
    vregs.push(VirtualRegister {
        id: VirtualRegisterId(r_ptr_in),
        scalar_type: unsigned(64),
        class: gpr_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(i_fa_in),
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    });

    // r_val: value defined in Block 0 with `InstructionResult { source_value: v_src_val }`
    let r_val = if rematerializable_gpr {
        let i_mat = next_inst;
        next_inst += 1;
        let r = next_vreg;
        next_vreg += 1;
        b0_insts.push(make_inst(
            environment,
            i_mat,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(42),
            },
            keys.materialize_i64,
            &[r],
        ));
        vregs.push(VirtualRegister {
            id: VirtualRegisterId(r),
            scalar_type,
            class: reg_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(i_mat),
                source_value: v_src_val,
            },
            definition_site: Some(operation_evidence::provenance::ValueDefinitionSite::Node {
                block: block_id(0),
                node: 0,
            }),
            entry_fixed_view: None,
        });
        r
    } else {
        match class {
            MatrixClass::Gpr64 => {
                let i_ld = next_inst;
                next_inst += 1;
                let r = next_vreg;
                next_vreg += 1;
                b0_insts.push(make_inst(
                    environment,
                    i_ld,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    keys.load64.unwrap(),
                    &[r_ptr_in, r],
                ));
                vregs.push(VirtualRegister {
                    id: VirtualRegisterId(r),
                    scalar_type,
                    class: reg_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(i_ld),
                        source_value: v_src_val,
                    },
                    definition_site: Some(
                        operation_evidence::provenance::ValueDefinitionSite::Node {
                            block: block_id(0),
                            node: 0,
                        },
                    ),
                    entry_fixed_view: None,
                });
                r
            }
            MatrixClass::Float32 | MatrixClass::Float64 => {
                let i_ld = next_inst;
                next_inst += 1;
                let r_bits = next_vreg;
                next_vreg += 1;
                b0_insts.push(make_inst(
                    environment,
                    i_ld,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    keys.load64.unwrap(),
                    &[r_ptr_in, r_bits],
                ));
                vregs.push(VirtualRegister {
                    id: VirtualRegisterId(r_bits),
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(i_ld),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                let i_conv = next_inst;
                next_inst += 1;
                let r = next_vreg;
                next_vreg += 1;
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
                b0_insts.push(make_inst(environment, i_conv, kind, key, &[r_bits, r]));
                vregs.push(VirtualRegister {
                    id: VirtualRegisterId(r),
                    scalar_type,
                    class: reg_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(i_conv),
                        source_value: v_src_val,
                    },
                    definition_site: Some(
                        operation_evidence::provenance::ValueDefinitionSite::Node {
                            block: block_id(0),
                            node: 0,
                        },
                    ),
                    entry_fixed_view: None,
                });
                r
            }
            MatrixClass::Vector128 => {
                let i_ld = next_inst;
                next_inst += 1;
                let r = next_vreg;
                next_vreg += 1;
                b0_insts.push(make_inst(
                    environment,
                    i_ld,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    keys.packed_load_128.unwrap(),
                    &[r_ptr_in, r],
                ));
                vregs.push(VirtualRegister {
                    id: VirtualRegisterId(r),
                    scalar_type,
                    class: reg_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(i_ld),
                        source_value: v_src_val,
                    },
                    definition_site: Some(
                        operation_evidence::provenance::ValueDefinitionSite::Node {
                            block: block_id(0),
                            node: 0,
                        },
                    ),
                    entry_fixed_view: None,
                });
                r
            }
            MatrixClass::Vector256 => {
                let i_ld = next_inst;
                next_inst += 1;
                let r = next_vreg;
                next_vreg += 1;
                b0_insts.push(make_inst(
                    environment,
                    i_ld,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                    keys.packed_load_256.unwrap(),
                    &[r_ptr_in, r],
                ));
                vregs.push(VirtualRegister {
                    id: VirtualRegisterId(r),
                    scalar_type,
                    class: reg_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(i_ld),
                        source_value: v_src_val,
                    },
                    definition_site: Some(
                        operation_evidence::provenance::ValueDefinitionSite::Node {
                            block: block_id(0),
                            node: 0,
                        },
                    ),
                    entry_fixed_view: None,
                });
                r
            }
        }
    };

    // Condition register for BranchIfZeroI64
    let i_cond = next_inst;
    next_inst += 1;
    let r_cond = next_vreg;
    next_vreg += 1;
    b0_insts.push(make_inst(
        environment,
        i_cond,
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(1),
        },
        keys.materialize_i64,
        &[r_cond],
    ));
    vregs.push(VirtualRegister {
        id: VirtualRegisterId(r_cond),
        scalar_type: unsigned(64),
        class: gpr_class,
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(i_cond),
            source_value: v_cond_val,
        },
        definition_site: Some(operation_evidence::provenance::ValueDefinitionSite::Node {
            block: block_id(0),
            node: 1,
        }),
        entry_fixed_view: None,
    });

    // Block parameters p1 (B1), p2 (B2), p3 (B3)
    let r_p1 = next_vreg;
    next_vreg += 1;
    vregs.push(VirtualRegister {
        id: VirtualRegisterId(r_p1),
        scalar_type,
        class: reg_class,
        origin: VirtualRegisterOrigin::BlockParameter {
            source_value: v_p1_val,
            block: SelectedBlockId(1),
            parameter_index: 0,
        },
        definition_site: Some(
            operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                block: block_id(1),
                position: 0,
            },
        ),
        entry_fixed_view: None,
    });
    let r_p2 = next_vreg;
    next_vreg += 1;
    vregs.push(VirtualRegister {
        id: VirtualRegisterId(r_p2),
        scalar_type,
        class: reg_class,
        origin: VirtualRegisterOrigin::BlockParameter {
            source_value: v_p2_val,
            block: SelectedBlockId(2),
            parameter_index: 0,
        },
        definition_site: Some(
            operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                block: block_id(2),
                position: 0,
            },
        ),
        entry_fixed_view: None,
    });
    let r_p3 = next_vreg;
    next_vreg += 1;
    vregs.push(VirtualRegister {
        id: VirtualRegisterId(r_p3),
        scalar_type,
        class: reg_class,
        origin: VirtualRegisterOrigin::BlockParameter {
            source_value: v_p3_val,
            block: SelectedBlockId(3),
            parameter_index: 0,
        },
        definition_site: Some(
            operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                block: block_id(3),
                position: 0,
            },
        ),
        entry_fixed_view: None,
    });

    // B0 terminator: compare cond == 0 -> branch to B1 (zero) or B2 (nonzero),
    // BOTH outgoing edges passing `r_val` into the diamond!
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
            when_zero: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(1).unwrap()),
                block: SelectedBlockId(1),
                source_target: block_id(1),
                bindings: vec![SelectedValueBinding {
                    semantic: ValueBinding {
                        argument: v_src_val,
                        parameter: v_p1_val,
                        scalar_type,
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: VirtualRegisterId(r_val),
                        parameter: VirtualRegisterId(r_p1),
                    },
                }],
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            when_nonzero: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(2).unwrap()),
                block: SelectedBlockId(2),
                source_target: block_id(2),
                bindings: vec![SelectedValueBinding {
                    semantic: ValueBinding {
                        argument: v_src_val,
                        parameter: v_p2_val,
                        scalar_type,
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: VirtualRegisterId(r_val),
                        parameter: VirtualRegisterId(r_p2),
                    },
                }],
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    };

    // B1 -> B3 (p1 -> p3)
    let i_j1 = next_inst;
    next_inst += 1;
    let b1 = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(block_id(1)),
        instructions: Vec::new(),
        terminator: SelectedTerminator::Jump {
            instruction: make_inst(
                environment,
                i_j1,
                SelectedInstructionKind::Jump,
                keys.jump,
                &[],
            ),
            successor: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(3).unwrap()),
                block: SelectedBlockId(3),
                source_target: block_id(3),
                bindings: vec![SelectedValueBinding {
                    semantic: ValueBinding {
                        argument: v_p1_val,
                        parameter: v_p3_val,
                        scalar_type,
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: VirtualRegisterId(r_p1),
                        parameter: VirtualRegisterId(r_p3),
                    },
                }],
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    };

    // B2 -> B3 (p2 -> p3)
    let i_j2 = next_inst;
    next_inst += 1;
    let b2 = SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(block_id(2)),
        instructions: Vec::new(),
        terminator: SelectedTerminator::Jump {
            instruction: make_inst(
                environment,
                i_j2,
                SelectedInstructionKind::Jump,
                keys.jump,
                &[],
            ),
            successor: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(4).unwrap()),
                block: SelectedBlockId(3),
                source_target: block_id(3),
                bindings: vec![SelectedValueBinding {
                    semantic: ValueBinding {
                        argument: v_p2_val,
                        parameter: v_p3_val,
                        scalar_type,
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: VirtualRegisterId(r_p2),
                        parameter: VirtualRegisterId(r_p3),
                    },
                }],
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    };

    // B3: consume p3 into slot_out and return
    let mut b3_insts = Vec::new();
    let i_fa_out = next_inst;
    next_inst += 1;
    let r_ptr_out = next_vreg;
    next_vreg += 1;
    b3_insts.push(make_inst(
        environment,
        i_fa_out,
        SelectedInstructionKind::FrameAddress {
            slot: slot_of(slot_out),
            byte_offset: 0,
        },
        frame_address,
        &[r_ptr_out],
    ));
    vregs.push(VirtualRegister {
        id: VirtualRegisterId(r_ptr_out),
        scalar_type: unsigned(64),
        class: gpr_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(i_fa_out),
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    match class {
        MatrixClass::Gpr64 => {
            let i_st = next_inst;
            next_inst += 1;
            b3_insts.push(make_inst(
                environment,
                i_st,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[r_ptr_out, r_p3],
            ));
        }
        MatrixClass::Float32 | MatrixClass::Float64 => {
            let i_conv = next_inst;
            next_inst += 1;
            let r_bits = next_vreg;
            next_vreg += 1;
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
            b3_insts.push(make_inst(environment, i_conv, kind, key, &[r_p3, r_bits]));
            vregs.push(VirtualRegister {
                id: VirtualRegisterId(r_bits),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(i_conv),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            let i_st = next_inst;
            next_inst += 1;
            b3_insts.push(make_inst(
                environment,
                i_st,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[r_ptr_out, r_bits],
            ));
        }
        MatrixClass::Vector128 => {
            let i_st = next_inst;
            next_inst += 1;
            b3_insts.push(make_inst(
                environment,
                i_st,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                keys.packed_store_128.unwrap(),
                &[r_ptr_out, r_p3],
            ));
        }
        MatrixClass::Vector256 => {
            let i_st = next_inst;
            next_inst += 1;
            b3_insts.push(make_inst(
                environment,
                i_st,
                SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                keys.packed_store_256.unwrap(),
                &[r_ptr_out, r_p3],
            ));
        }
    }
    let i_ret = next_inst;
    let b3 = SelectedBlock {
        id: SelectedBlockId(3),
        origin: SelectedBlockOrigin::Source(block_id(3)),
        instructions: b3_insts,
        terminator: SelectedTerminator::Return {
            instruction: make_inst(
                environment,
                i_ret,
                SelectedInstructionKind::ReturnUnit,
                keys.return_unit,
                &[],
            ),
            psi_return_edge: EdgeId::new(5).unwrap(),
        },
    };

    let slots = vec![
        SelectedLocalStorageSlot {
            id: slot_in,
            byte_size: slot_size,
            alignment: slot_align,
        },
        SelectedLocalStorageSlot {
            id: slot_out,
            byte_size: slot_size,
            alignment: slot_align,
        },
    ];
    let _ = next_vreg;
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
                let res = spill_selected_runtime_value_with_crossing_status(
                    &selected,
                    0,
                    victim,
                    &environment,
                    budget(),
                    policy,
                    &dom,
                );
                if matches!(class, MatrixClass::Vector256) {
                    // On x86-64, 32-byte-aligned `FrameAddress` aligns RSP via `and` and
                    // clobbers `RFLAGS`, so reloading between `CompareI64Zero` and
                    // `ConditionalBranchZero` must fail closed (`UnsupportedUse`) to
                    // preserve live condition flags.
                    assert_eq!(
                        res.unwrap_err(),
                        crate::allocation::RuntimeSpillError::UnsupportedUse,
                        "{target:?} {class:?} {policy:?}: 32B-aligned FrameAddress reload must not clobber live RFLAGS"
                    );
                    continue;
                }
                let (spilled, _crossed) = res.unwrap_or_else(|err| {
                    panic!("{target:?} {class:?} {policy:?}: diamond spill failed: {err:?}")
                });

                // Verify BOTH outgoing edges of B0 now name the SAME reloaded argument
                // register (zero duplicate interfering end-of-block reloads).
                let b0 = &spilled.selected_plan().functions[0].blocks[0];
                let SelectedTerminator::ConditionalBranchZero {
                    when_zero,
                    when_nonzero,
                    ..
                } = &b0.terminator
                else {
                    panic!("expected ConditionalBranchZero");
                };
                let SelectedValueTransport::Registers { argument: arg0, .. } =
                    when_zero.bindings[0].transport
                else {
                    panic!("expected register transport");
                };
                let SelectedValueTransport::Registers { argument: arg1, .. } =
                    when_nonzero.bindings[0].transport
                else {
                    panic!("expected register transport");
                };
                assert_eq!(
                    arg0, arg1,
                    "{target:?} {class:?} {policy:?}: both diamond arms must share one end-of-block reload"
                );
                assert_ne!(arg0, victim);

                let homes = assign_and_verify(&environment, &spilled)
                    .unwrap_or_else(|err| {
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
        let b0 = &remat.selected_plan().functions[0].blocks[0];
        let SelectedTerminator::ConditionalBranchZero {
            when_zero,
            when_nonzero,
            ..
        } = &b0.terminator
        else {
            panic!("expected ConditionalBranchZero");
        };
        let SelectedValueTransport::Registers { argument: arg0, .. } =
            when_zero.bindings[0].transport
        else {
            panic!("expected register transport");
        };
        let SelectedValueTransport::Registers { argument: arg1, .. } =
            when_nonzero.bindings[0].transport
        else {
            panic!("expected register transport");
        };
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

        let slot_out = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        // B0: init a0=10, b0=20 -> jump B1(a0 -> pa, b0 -> pb)
        // B1(pa, pb): 3-copy cycle-breaker (tmp0 = pa; tmp_b = pb; tmp_a = tmp0) so pa
        //   dies before tmp_b is defined and pb dies before tmp_a is defined;
        //   branch if tmp_a==0 -> B2(tmp_a) else B1(tmp_b -> pa, tmp_a -> pb)
        // B2(exit_v): store exit_v -> slot_out; return
        let v_exit = ValueId::new(7).unwrap();
        let v_tmp0 = ValueId::new(8).unwrap();
        let vregs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: v_a0,
                },
                definition_site: Some(operation_evidence::provenance::ValueDefinitionSite::Node {
                    block: block_id(0),
                    node: 0,
                }),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: v_b0,
                },
                definition_site: Some(operation_evidence::provenance::ValueDefinitionSite::Node {
                    block: block_id(0),
                    node: 1,
                }),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::BlockParameter {
                    source_value: v_pa,
                    block: SelectedBlockId(1),
                    parameter_index: 0,
                },
                definition_site: Some(
                    operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                        block: block_id(1),
                        position: 0,
                    },
                ),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(3),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::BlockParameter {
                    source_value: v_pb,
                    block: SelectedBlockId(1),
                    parameter_index: 1,
                },
                definition_site: Some(
                    operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                        block: block_id(1),
                        position: 1,
                    },
                ),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(4),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(5),
                    source_value: v_tmp_a,
                },
                definition_site: Some(operation_evidence::provenance::ValueDefinitionSite::Node {
                    block: block_id(1),
                    node: 2,
                }),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(5),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: v_tmp_b,
                },
                definition_site: Some(operation_evidence::provenance::ValueDefinitionSite::Node {
                    block: block_id(1),
                    node: 1,
                }),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(6),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::BlockParameter {
                    source_value: v_exit,
                    block: SelectedBlockId(2),
                    parameter_index: 0,
                },
                definition_site: Some(
                    operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                        block: block_id(2),
                        position: 0,
                    },
                ),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(7),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(8),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(8),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: v_tmp0,
                },
                definition_site: Some(operation_evidence::provenance::ValueDefinitionSite::Node {
                    block: block_id(1),
                    node: 0,
                }),
                entry_fixed_view: None,
            },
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
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: block_id(1),
                    bindings: vec![
                        SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: v_a0,
                                parameter: v_pa,
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: VirtualRegisterId(0),
                                parameter: VirtualRegisterId(2),
                            },
                        },
                        SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: v_b0,
                                parameter: v_pb,
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: VirtualRegisterId(1),
                                parameter: VirtualRegisterId(3),
                            },
                        },
                    ],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };

        let b1 = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(block_id(1)),
            instructions: vec![
                // tmp0 (v8) = copy pa (v2) — last use of pa
                make_inst(
                    &environment,
                    3,
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    &[2, 8],
                ),
                // tmp_b (v5) = copy pb (v3) — last use of pb; pa is already dead
                make_inst(
                    &environment,
                    4,
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    &[3, 5],
                ),
                // tmp_a (v4) = copy tmp0 (v8) — pb is already dead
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
                when_zero: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: block_id(2),
                    bindings: vec![SelectedValueBinding {
                        semantic: ValueBinding {
                            argument: v_tmp_a,
                            parameter: v_exit,
                            scalar_type: unsigned(64),
                        },
                        transport: SelectedValueTransport::Registers {
                            argument: VirtualRegisterId(4),
                            parameter: VirtualRegisterId(6),
                        },
                    }],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_nonzero: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: block_id(1),
                    // Cyclic swap: tmp_b -> pa, tmp_a -> pb
                    bindings: vec![
                        SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: v_tmp_b,
                                parameter: v_pa,
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: VirtualRegisterId(5),
                                parameter: VirtualRegisterId(2),
                            },
                        },
                        SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: v_tmp_a,
                                parameter: v_pb,
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: VirtualRegisterId(4),
                                parameter: VirtualRegisterId(3),
                            },
                        },
                    ],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };

        let b2 = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(block_id(2)),
            instructions: vec![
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
            terminator: SelectedTerminator::Return {
                instruction: make_inst(
                    &environment,
                    10,
                    SelectedInstructionKind::ReturnUnit,
                    keys.return_unit,
                    &[],
                ),
                psi_return_edge: EdgeId::new(4).unwrap(),
            },
        };

        let prog = wrap_program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: slot_out,
                byte_size: 8,
                alignment: 8,
            }],
            vregs,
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
        let frame_address = keys.frame_address.unwrap();
        let gpr_class = environment.constraint(frame_address).unwrap().operands[0].class;
        let call_unit = keys.call_unit[0];

        for class in MatrixClass::for_target(target) {
            // 20 live values across a clobbering CallUnit exceed callee-saved capacity
            // on every hosted target and every register class (GPR64, Float32, Float64,
            // Vector128, and x86-64 AVX2 Vector256).
            const LIVE: u32 = 20;
            let (reg_class, scalar_type, stride, elem_align) = match class {
                MatrixClass::Gpr64 => (gpr_class, unsigned(64), 8u32, 8u16),
                MatrixClass::Float32 => (
                    environment
                        .constraint(keys.bits_to_float32.unwrap())
                        .unwrap()
                        .operands[1]
                        .class,
                    float32(),
                    8u32,
                    8u16,
                ),
                MatrixClass::Float64 => (
                    environment
                        .constraint(keys.bits_to_float64.unwrap())
                        .unwrap()
                        .operands[1]
                        .class,
                    float64(),
                    8u32,
                    8u16,
                ),
                MatrixClass::Vector128 => (
                    environment
                        .constraint(keys.packed_materialize_zero.unwrap())
                        .unwrap()
                        .operands[0]
                        .class,
                    unsigned(128),
                    16u32,
                    16u16,
                ),
                MatrixClass::Vector256 => (
                    environment
                        .constraint(keys.packed_load_256.unwrap())
                        .unwrap()
                        .operands[1]
                        .class,
                    unsigned(256),
                    32u32,
                    32u16,
                ),
            };
            let array_slot = LocalStorageSlotId::Inlined {
                call_site: 0,
                slot_index: 0,
            };
            let mut insts = Vec::new();
            let mut vregs = Vec::new();

            let base_v = vregs.len() as u32;
            let base_id = push_selected_inst(
                &environment,
                &mut insts,
                SelectedInstructionKind::FrameAddress {
                    slot: slot_of(array_slot),
                    byte_offset: 0,
                },
                frame_address,
                &[base_v],
            );
            let base = push_scratch_vreg(&mut vregs, gpr_class, unsigned(64), base_id, 0);

            let mut live_vals = Vec::new();
            for i in 0..LIVE {
                let v = match class {
                    MatrixClass::Gpr64 => {
                        let r = vregs.len() as u32;
                        let id = push_selected_inst(
                            &environment,
                            &mut insts,
                            SelectedInstructionKind::Load64 { byte_offset: i * 8 },
                            keys.load64.unwrap(),
                            &[base, r],
                        );
                        push_scratch_vreg(&mut vregs, reg_class, scalar_type, id, 1)
                    }
                    MatrixClass::Float32 | MatrixClass::Float64 => {
                        let rb = vregs.len() as u32;
                        let lid = push_selected_inst(
                            &environment,
                            &mut insts,
                            SelectedInstructionKind::Load64 { byte_offset: i * 8 },
                            keys.load64.unwrap(),
                            &[base, rb],
                        );
                        let bits = push_scratch_vreg(&mut vregs, gpr_class, unsigned(64), lid, 1);
                        let rf = vregs.len() as u32;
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
                        let fid =
                            push_selected_inst(&environment, &mut insts, kind, key, &[bits, rf]);
                        push_scratch_vreg(&mut vregs, reg_class, scalar_type, fid, 1)
                    }
                    MatrixClass::Vector128 => {
                        let r = vregs.len() as u32;
                        let id = push_selected_inst(
                            &environment,
                            &mut insts,
                            SelectedInstructionKind::PackedLoad128 {
                                byte_offset: i * 16,
                            },
                            keys.packed_load_128.unwrap(),
                            &[base, r],
                        );
                        push_scratch_vreg(&mut vregs, reg_class, scalar_type, id, 1)
                    }
                    MatrixClass::Vector256 => {
                        let r = vregs.len() as u32;
                        let id = push_selected_inst(
                            &environment,
                            &mut insts,
                            SelectedInstructionKind::PackedLoad256 {
                                byte_offset: i * 32,
                            },
                            keys.packed_load_256.unwrap(),
                            &[base, r],
                        );
                        push_scratch_vreg(&mut vregs, reg_class, scalar_type, id, 1)
                    }
                };
                live_vals.push(v);
            }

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

            // Recompute base after call and consume every live value.
            let base2_v = vregs.len() as u32;
            let base2_id = push_selected_inst(
                &environment,
                &mut insts,
                SelectedInstructionKind::FrameAddress {
                    slot: slot_of(array_slot),
                    byte_offset: 0,
                },
                frame_address,
                &[base2_v],
            );
            let base2 = push_scratch_vreg(&mut vregs, gpr_class, unsigned(64), base2_id, 0);
            for (idx, &val) in live_vals.iter().enumerate() {
                let offset = (idx as u32) * stride;
                match class {
                    MatrixClass::Gpr64 => {
                        push_selected_inst(
                            &environment,
                            &mut insts,
                            SelectedInstructionKind::Store {
                                byte_offset: offset,
                                byte_size: 8,
                            },
                            keys.store.unwrap(),
                            &[base2, val],
                        );
                    }
                    MatrixClass::Float32 | MatrixClass::Float64 => {
                        let rb = vregs.len() as u32;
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
                        let cid =
                            push_selected_inst(&environment, &mut insts, kind, key, &[val, rb]);
                        let bits = push_scratch_vreg(&mut vregs, gpr_class, unsigned(64), cid, 1);
                        push_selected_inst(
                            &environment,
                            &mut insts,
                            SelectedInstructionKind::Store {
                                byte_offset: offset,
                                byte_size: 8,
                            },
                            keys.store.unwrap(),
                            &[base2, bits],
                        );
                    }
                    MatrixClass::Vector128 => {
                        push_selected_inst(
                            &environment,
                            &mut insts,
                            SelectedInstructionKind::PackedStore128 {
                                byte_offset: offset,
                            },
                            keys.packed_store_128.unwrap(),
                            &[base2, val],
                        );
                    }
                    MatrixClass::Vector256 => {
                        push_selected_inst(
                            &environment,
                            &mut insts,
                            SelectedInstructionKind::PackedStore256 {
                                byte_offset: offset,
                            },
                            keys.packed_store_256.unwrap(),
                            &[base2, val],
                        );
                    }
                }
            }

            let term = make_inst(
                &environment,
                insts.len() as u32,
                SelectedInstructionKind::ReturnUnit,
                keys.return_unit,
                &[],
            );
            let block = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_id(0)),
                instructions: insts,
                terminator: SelectedTerminator::Return {
                    instruction: term,
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            };
            let prog = wrap_program(
                &environment,
                vec![SelectedLocalStorageSlot {
                    id: array_slot,
                    byte_size: stride * LIVE,
                    alignment: elem_align,
                }],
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

        // Test PackedMaterializeZero rematerialization across all 6 hosted targets.
        let pzero_key = keys.packed_materialize_zero.unwrap();
        let vec_class = environment.constraint(pzero_key).unwrap().operands[0].class;
        let slot_out = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let b0 = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(block_id(0)),
            instructions: vec![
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
            terminator: SelectedTerminator::Return {
                instruction: make_inst(
                    &environment,
                    3,
                    SelectedInstructionKind::ReturnUnit,
                    keys.return_unit,
                    &[],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        };
        let prog = wrap_program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: slot_out,
                byte_size: 16,
                alignment: 16,
            }],
            vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: unsigned(128),
                    class: vec_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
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
        let homes = assign_and_verify(&environment, &remat).unwrap();
        assert_abi_home_invariants(&environment, &homes);

        // Test MaterializeScalarFloatImmediate rematerialization across all 6 hosted targets.
        let fimm_key = keys.materialize_scalar_float_immediate.unwrap();
        let f64_class = environment.constraint(fimm_key).unwrap().operands[0].class;
        let b0_f = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(block_id(0)),
            instructions: vec![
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
            terminator: SelectedTerminator::Return {
                instruction: make_inst(
                    &environment,
                    4,
                    SelectedInstructionKind::ReturnUnit,
                    keys.return_unit,
                    &[],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        };
        let prog_f = wrap_program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: slot_out,
                byte_size: 8,
                alignment: 8,
            }],
            vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: float64(),
                    class: f64_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(2),
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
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
        let homes_f = assign_and_verify(&environment, &remat_f).unwrap();
        assert_abi_home_invariants(&environment, &homes_f);
    }
}
