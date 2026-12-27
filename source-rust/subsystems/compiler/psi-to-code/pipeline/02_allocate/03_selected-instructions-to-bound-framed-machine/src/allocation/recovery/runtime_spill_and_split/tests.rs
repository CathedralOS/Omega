// Unit tests for runtime spill, rematerialization, and split recovery using
// hand-built x86-64 and AArch64 selected programs with positive/negative twins.

use std::sync::Arc;

use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::{
    ValidatedTargetRegisterEnvironment, baseline_target_register_environment,
};
use register_homes::AllocatorAvailabilityPolicy;
use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
    SelectedFunction, SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionPlan, SelectedLocalStorageSlot,
    SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, SelectedProgram,
    SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{
    BlockId, EdgeId, IeeeFloatFormat, IntegerSign, IntegerType, IntegerValue, MachineId,
    OperationId, PlaceId, ScalarType, WorkScheduleIdentity,
};
use target::NativeTarget;
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

use super::runtime_spill::BlockDominance;
use crate::allocation::analyses::{
    analyze_allocation_legality, analyze_live_ranges, analyze_liveness,
    materialize_allocator_availability,
};
use crate::allocation::assignment::runtime_spill::recovery::candidates;
use crate::allocation::{
    RegisterHomeError, RuntimeRematerializationError, RuntimeSpillError, RuntimeSpillSpanPolicy,
    SelectedProgramView, assign_register_homes, rematerialize_selected_runtime_value,
    spill_selected_runtime_value, spill_selected_runtime_value_with_crossing_status,
};

fn environment() -> ValidatedTargetRegisterEnvironment {
    baseline_target_register_environment(NativeTarget::linux_x64()).unwrap()
}

fn budget() -> OptimizationWorkBudget {
    OptimizationWorkBudget::new(1 << 20, 1 << 20, 1 << 30, 1 << 20, 1 << 20).unwrap()
}

fn unsigned(bits: u16) -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap())
}

fn scratch(id: u32, class: RegisterClassId, scalar_type: ScalarType) -> VirtualRegister {
    VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type,
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(id),
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    }
}

/// Builds instructions whose ids count up from zero, so register `n` can name
/// the `n`th instruction as its definition.
struct Body<'environment> {
    environment: &'environment ValidatedTargetRegisterEnvironment,
    instructions: Vec<SelectedInstruction>,
}

impl Body<'_> {
    fn push(
        &mut self,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        registers: &[u32],
    ) -> SelectedInstructionId {
        let id = SelectedInstructionId(self.instructions.len() as u32);
        let row = self.environment.constraint(key).unwrap();
        let registers: Vec<_> = registers.iter().copied().map(VirtualRegisterId).collect();
        self.instructions
            .push(crate::allocation::rewrites::instruction(
                id, kind, row, &registers,
            ));
        id
    }
}

fn program(
    environment: &ValidatedTargetRegisterEnvironment,
    local_storage_slots: Vec<SelectedLocalStorageSlot>,
    virtual_registers: Vec<VirtualRegister>,
    body: Body<'_>,
    memory_accesses: Vec<SelectedMemoryAccess>,
) -> SelectedProgram {
    let instructions = body.instructions;
    let return_row = environment
        .constraint(environment.selected_keys().return_unit)
        .unwrap();
    let terminator = crate::allocation::rewrites::instruction(
        SelectedInstructionId(instructions.len() as u32),
        SelectedInstructionKind::ReturnUnit,
        return_row,
        &[],
    );
    let function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots,
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses,
            boundary_settlements: Vec::new(),
            virtual_registers,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                instruction: terminator,
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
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

/// Analyze the program from scratch and assign homes for every register.
fn assign(
    environment: &ValidatedTargetRegisterEnvironment,
    selected: &impl SelectedProgramView,
) -> Result<(), RegisterHomeError> {
    let keys = environment.allocation_constraint_keys();
    let availability = materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &keys,
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
    )
    .unwrap();
    let liveness = analyze_liveness(selected).unwrap();
    let ranges = analyze_live_ranges(selected, &liveness).unwrap();
    let legality = analyze_allocation_legality(
        &ranges,
        &availability,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &keys,
    )
    .unwrap();
    assign_register_homes(&legality, &ranges, environment).map(|_| ())
}

/// How many registers of `class` home assignment may choose from.
fn homes_in(environment: &ValidatedTargetRegisterEnvironment, class: RegisterClassId) -> usize {
    let physical = environment.physical().model();
    let reserved = environment.reservations().reserved_units();
    let class = physical.classes.iter().find(|row| row.id == class).unwrap();
    class
        .views
        .iter()
        .filter(|view| {
            let view = &physical.views[usize::from(view.0)];
            view.allocatable
                && view
                    .units
                    .iter()
                    .chain(&view.write_units)
                    .all(|unit| reserved.binary_search(unit).is_err())
        })
        .count()
}

fn dominance(selected: &SelectedProgram) -> BlockDominance {
    BlockDominance::of_function(0, &selected.plan().functions[0]).unwrap()
}

fn slot_of(slot: LocalStorageSlotId) -> FrameStorageSlotId {
    FrameStorageSlotId::Local(slot)
}

const VECTORS: u32 = 17;

/// One more live value than the baseline XMM register bank can hold.
fn seventeen_live_vectors(
    vector_type: ScalarType,
) -> (ValidatedTargetRegisterEnvironment, SelectedProgram) {
    live_vectors(vector_type, VECTORS)
}

// Define every vector before storing them in reverse order.
fn live_vectors(
    vector_type: ScalarType,
    count: u32,
) -> (ValidatedTargetRegisterEnvironment, SelectedProgram) {
    let environment = environment();
    let keys = environment.selected_keys();
    let zero = keys.packed_materialize_zero.unwrap();
    let store = keys.packed_store_128.unwrap();
    let frame_address = keys.frame_address.unwrap();
    let vector_class = environment.constraint(zero).unwrap().operands[0].class;
    let pointer_class = environment.constraint(frame_address).unwrap().operands[0].class;
    assert_eq!(homes_in(&environment, vector_class), 32);
    let array = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let mut body = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    let mut registers = Vec::new();
    for vector in 0..count {
        body.push(
            SelectedInstructionKind::PackedMaterializeZero,
            zero,
            &[vector],
        );
        registers.push(scratch(vector, vector_class, vector_type));
    }
    let pointer = count;
    body.push(
        SelectedInstructionKind::FrameAddress {
            slot: slot_of(array),
            byte_offset: 0,
        },
        frame_address,
        &[pointer],
    );
    registers.push(scratch(pointer, pointer_class, unsigned(64)));
    for vector in (0..count).rev() {
        body.push(
            SelectedInstructionKind::PackedStore128 {
                byte_offset: 16 * vector,
            },
            store,
            &[pointer, vector],
        );
    }
    let slots = vec![SelectedLocalStorageSlot {
        id: array,
        byte_size: 16 * count,
        alignment: 16,
        reason: selected_instructions::StackSlotReason::for_test_slot(array),
    }];
    let selected = program(&environment, slots, registers, body, Vec::new());
    (environment, selected)
}

#[test]
fn evex_vl_doubles_usable_xmm_homes_only_with_the_required_proof() {
    use target::{
        X86FeatureSet,
        X86TargetFeature::{Avx2, Avx512bw, Avx512vl},
    };
    for (feature, count, fits) in [
        (Avx2, 17, false),
        (Avx512bw, 17, false),
        (Avx512vl, 32, true),
        (Avx512vl, 33, false),
    ] {
        let (environment, mut selected) = live_vectors(unsigned(128), count);
        let plan = Arc::make_mut(&mut selected.plan);
        plan.contracts = Arc::new(
            (*plan.contracts)
                .clone()
                .with_x86_deployment_features(X86FeatureSet::from_feature(feature)),
        );
        let result = assign(&environment, &selected);
        if fits {
            result.expect("all 32 EVEX homes should be available without spill recovery");
        } else {
            assert!(
                matches!(result, Err(RegisterHomeError::NoCompatibleHome { .. })),
                "{feature:?} {count}: {result:?}"
            );
        }
    }
}

#[test]
fn wide_vector_pressure_uses_one_operand_frame_transfers() {
    use target::{X86FeatureSet, X86TargetFeature};
    let environment = environment();
    let keys = environment.selected_keys();
    let address = keys.frame_address.unwrap();
    let pointer_class = environment.constraint(address).unwrap().operands[0].class;
    let place = PlaceId::new(1).unwrap();
    let array = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place,
    };
    let victim = VirtualRegisterId(1);
    let spill = LocalStorageSlotId::Spill { register: victim };
    let slot = slot_of(spill);
    for (bits, count, feature, load, store, expected_load, expected_store) in [
        (
            256,
            17,
            X86TargetFeature::Avx2,
            keys.packed_load_256.unwrap(),
            keys.packed_store_256.unwrap(),
            SelectedInstructionKind::PackedLoad256Frame {
                slot,
                byte_offset: 0,
            },
            SelectedInstructionKind::PackedStore256Frame {
                slot,
                byte_offset: 0,
            },
        ),
        (
            512,
            33,
            X86TargetFeature::Avx512f,
            keys.packed_load_512.unwrap(),
            keys.packed_store_512.unwrap(),
            SelectedInstructionKind::PackedLoad512Frame {
                slot,
                byte_offset: 0,
            },
            SelectedInstructionKind::PackedStore512Frame {
                slot,
                byte_offset: 0,
            },
        ),
    ] {
        let bytes = u32::from(bits) / 8;
        let class = environment.constraint(load).unwrap().operands[1].class;
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        body.push(
            SelectedInstructionKind::FrameAddress {
                slot: slot_of(array),
                byte_offset: 0,
            },
            address,
            &[0],
        );
        let mut registers = vec![scratch(0, pointer_class, unsigned(64))];
        for vector in 1..=count {
            let byte_offset = (vector - 1) * bytes;
            let kind = if bits == 256 {
                SelectedInstructionKind::PackedLoad256 { byte_offset }
            } else {
                SelectedInstructionKind::PackedLoad512 { byte_offset }
            };
            let instruction = body.push(kind, load, &[0, vector]);
            let mut register = scratch(vector, class, unsigned(bits));
            register.origin = VirtualRegisterOrigin::AbiTransport {
                instruction,
                place,
                byte_offset,
            };
            registers.push(register);
        }
        for vector in (1..=count).rev() {
            let byte_offset = (count - vector) * bytes;
            let kind = if bits == 256 {
                SelectedInstructionKind::PackedStore256 { byte_offset }
            } else {
                SelectedInstructionKind::PackedStore512 { byte_offset }
            };
            body.push(kind, store, &[0, vector]);
        }
        let mut selected = program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: array,
                byte_size: count * bytes,
                alignment: 16,
                reason: selected_instructions::StackSlotReason::for_test_slot(array),
            }],
            registers,
            body,
            Vec::new(),
        );
        let plan = Arc::make_mut(&mut selected.plan);
        plan.contracts = Arc::new(
            (*plan.contracts)
                .clone()
                .with_x86_deployment_features(X86FeatureSet::from_feature(feature)),
        );
        assert!(matches!(
            assign(&environment, &selected),
            Err(RegisterHomeError::NoCompatibleHome { .. })
        ));
        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            victim,
            &environment,
            budget(),
            &dominance(&selected),
        )
        .unwrap();
        let function = &spilled.selected_plan().functions[0];
        let home = function
            .local_storage_slots
            .iter()
            .find(|row| row.id == spill)
            .unwrap();
        assert_eq!((home.byte_size, home.alignment), (bytes, 16));
        assert_eq!(
            crate::spill_cost::candidate_bytes(function),
            Some(2 * bytes as usize)
        );
        let instructions = &function.blocks[0].instructions;
        assert_eq!(
            instructions
                .iter()
                .filter(|row| matches!(row.kind, SelectedInstructionKind::FrameAddress { .. }))
                .count(),
            1
        );
        for kind in [expected_store, expected_load] {
            let transfer = instructions.iter().find(|row| row.kind == kind).unwrap();
            assert_eq!(transfer.operands.len(), 1);
            assert!(transfer.clobbers.is_empty());
        }
        assign(&environment, &spilled).unwrap();
    }
}

#[test]
fn seventeen_live_packed_vectors_spill_whole_through_a_sixteen_byte_slot() {
    let (environment, selected) = seventeen_live_vectors(unsigned(128));
    assert!(matches!(
        assign(&environment, &selected),
        Err(RegisterHomeError::NoCompatibleHome { function: 0, .. })
    ));
    let victim = VirtualRegisterId(0);
    assert!(candidates(selected.plan(), 0).contains(&(0, victim)));

    let spilled = spill_selected_runtime_value(
        &selected,
        0,
        victim,
        &environment,
        budget(),
        &dominance(&selected),
    )
    .unwrap();
    let function = &spilled.selected_plan().functions[0];
    let spill_slot = LocalStorageSlotId::Spill { register: victim };
    let home = function
        .local_storage_slots
        .iter()
        .find(|slot| slot.id == spill_slot)
        .unwrap();
    assert_eq!((home.byte_size, home.alignment), (16, 16));

    // The store and the reload each move all 16 bytes directly against the
    // spill slot via PackedStore128Frame/PackedLoad128Frame without emitting a
    // FrameAddress for the spill slot; no 8-byte move touches the vector.
    let instructions = &function.blocks[0].instructions;
    assert!(!instructions.iter().any(|row| {
        row.kind
            == SelectedInstructionKind::FrameAddress {
                slot: slot_of(spill_slot),
                byte_offset: 0,
            }
    }));
    let store = instructions
        .iter()
        .find(|row| {
            row.kind
                == SelectedInstructionKind::PackedStore128Frame {
                    slot: slot_of(spill_slot),
                    byte_offset: 0,
                }
                && row.operands[0].virtual_register == victim
        })
        .unwrap();
    assert_eq!(store.operands.len(), 2);
    let reload = instructions
        .iter()
        .find(|row| {
            row.kind
                == SelectedInstructionKind::PackedLoad128Frame {
                    slot: slot_of(spill_slot),
                    byte_offset: 0,
                }
        })
        .unwrap();
    assert_eq!(reload.operands.len(), 2);
    let reloaded = function
        .virtual_register(reload.operands[0].virtual_register)
        .unwrap();
    assert_eq!(reloaded.scalar_type, unsigned(128));
    assert_eq!(
        reloaded.origin,
        VirtualRegisterOrigin::InstructionScratch {
            instruction: reload.id,
            operand: 0,
        }
    );
    let last_store = instructions.last().unwrap();
    assert_eq!(
        last_store.kind,
        SelectedInstructionKind::PackedStore128 { byte_offset: 0 }
    );
    assert_eq!(last_store.operands[1].virtual_register, reloaded.id);
    assert!(!instructions.iter().any(|row| matches!(
        row.kind,
        SelectedInstructionKind::Load64 { .. } | SelectedInstructionKind::Store64 { .. }
    )));

    assign(&environment, &spilled).unwrap();
}

#[test]
fn aarch64_packed128_runtime_spill_emits_direct_frame_load_and_store() {
    let environment = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .unwrap();
    let keys = environment.selected_keys();
    let zero = keys.packed_materialize_zero.unwrap();
    let frame_address = keys.frame_address.unwrap();
    let store = keys.packed_store_128.unwrap();
    let vector_class = environment.constraint(zero).unwrap().operands[0].class;
    let pointer_class = environment.constraint(frame_address).unwrap().operands[0].class;
    let array = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let mut body = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    body.push(SelectedInstructionKind::PackedMaterializeZero, zero, &[0]);
    body.push(
        SelectedInstructionKind::FrameAddress {
            slot: slot_of(array),
            byte_offset: 0,
        },
        frame_address,
        &[1],
    );
    body.push(
        SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
        store,
        &[1, 0],
    );
    let registers = vec![
        scratch(0, vector_class, unsigned(128)),
        scratch(1, pointer_class, unsigned(64)),
    ];
    let slots = vec![SelectedLocalStorageSlot {
        id: array,
        byte_size: 16,
        alignment: 16,
        reason: selected_instructions::StackSlotReason::for_test_slot(array),
    }];
    let selected = program(&environment, slots, registers, body, Vec::new());
    let victim = VirtualRegisterId(0);
    let spilled = spill_selected_runtime_value(
        &selected,
        0,
        victim,
        &environment,
        budget(),
        &dominance(&selected),
    )
    .unwrap();
    let function = &spilled.selected_plan().functions[0];
    let spill_slot = LocalStorageSlotId::Spill { register: victim };
    let instructions = &function.blocks[0].instructions;
    assert!(!instructions.iter().any(|row| {
        row.kind
            == SelectedInstructionKind::FrameAddress {
                slot: slot_of(spill_slot),
                byte_offset: 0,
            }
    }));
    assert!(instructions.iter().any(|row| {
        row.kind
            == SelectedInstructionKind::PackedStore128Frame {
                slot: slot_of(spill_slot),
                byte_offset: 0,
            }
            && row.operands[0].virtual_register == victim
    }));
    assert!(instructions.iter().any(|row| {
        row.kind
            == SelectedInstructionKind::PackedLoad128Frame {
                slot: slot_of(spill_slot),
                byte_offset: 0,
            }
    }));
    assign(&environment, &spilled).unwrap();
}

#[test]
fn a_vector_register_typed_as_a_word_is_refused_instead_of_spilling_half() {
    // Vector promotion used to type these registers `f64`. Spilling by that type
    // would store only the low 8 bytes, so the spill refuses scratch that does
    // not state a whole 128-bit vector, and recovery never offers it.
    let (environment, selected) =
        seventeen_live_vectors(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64));
    let victim = VirtualRegisterId(0);
    assert!(!candidates(selected.plan(), 0).contains(&(0, victim)));
    assert_eq!(
        spill_selected_runtime_value(
            &selected,
            0,
            victim,
            &environment,
            budget(),
            &dominance(&selected),
        )
        .err(),
        Some(RuntimeSpillError::UnsupportedValue)
    );
}

#[test]
fn general_purpose_integer_scratch_spills_as_a_word_while_vector_class_word_scratch_refuses() {
    // Wide-width integer lowering produces 64-bit general-purpose scratch limbs
    // that must spill through an 8-byte slot under register pressure.
    let (environment, selected) = vector_through_bits(NativeTarget::linux_x64());
    let gpr_scratch = VirtualRegisterId(0);
    assert!(candidates(selected.plan(), 0).contains(&(0, gpr_scratch)));
    let spilled = spill_selected_runtime_value(
        &selected,
        0,
        gpr_scratch,
        &environment,
        budget(),
        &dominance(&selected),
    )
    .expect("64-bit integer scratch in the general-purpose carrier class must spill");
    let instructions = &spilled.selected_plan().functions[0].blocks[0].instructions;
    assert!(
        instructions
            .iter()
            .any(|row| matches!(row.kind, SelectedInstructionKind::Store64 { .. }))
            && instructions.iter().any(|row| matches!(
                row.kind,
                SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::Load64Frame { .. }
            ))
    );
    assign(&environment, &spilled).unwrap();

    // Negative twin: a vector-class scratch register typed as `u64` must still
    // be refused so spilling never truncates a 128-bit vector to 8 bytes.
    let (environment, vector_as_u64) = seventeen_live_vectors(unsigned(64));
    assert_eq!(
        spill_selected_runtime_value(
            &vector_as_u64,
            0,
            VirtualRegisterId(0),
            &environment,
            budget(),
            &dominance(&vector_as_u64),
        )
        .err(),
        Some(RuntimeSpillError::UnsupportedValue)
    );
}

/// One 128-bit value moves from a word into its vector class and back. Only
/// the target differs between the twins.
fn vector_through_bits(
    target: NativeTarget,
) -> (ValidatedTargetRegisterEnvironment, SelectedProgram) {
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let to_vector = keys.bits_to_float64.unwrap();
    let to_word = keys.float64_to_bits.unwrap();
    let word_class = environment.constraint(to_vector).unwrap().operands[0].class;
    let vector_class = environment.constraint(to_vector).unwrap().operands[1].class;
    let mut body = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    body.push(
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(7),
        },
        keys.materialize_i64,
        &[0],
    );
    body.push(SelectedInstructionKind::BitsToFloat64, to_vector, &[0, 1]);
    body.push(SelectedInstructionKind::Float64ToBits, to_word, &[1, 2]);
    let defined_as_result = |register: VirtualRegister| VirtualRegister {
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(register.id.0),
            operand: 1,
        },
        ..register
    };
    let registers = vec![
        scratch(0, word_class, unsigned(64)),
        defined_as_result(scratch(1, vector_class, unsigned(128))),
        defined_as_result(scratch(2, word_class, unsigned(64))),
    ];
    let selected = program(&environment, Vec::new(), registers, body, Vec::new());
    (environment, selected)
}

#[test]
fn a_target_without_sixteen_byte_packed_moves_refuses_to_spill_a_vector() {
    // Targets with 16-byte packed moves spill the 128-bit vector through a
    // 16-byte slot; a synthetic environment without `packed_load_128`/
    // `packed_store_128` refuses the spill instead of falling back to 8 bytes.
    let spill_with = |environment: ValidatedTargetRegisterEnvironment| {
        let keys = environment.selected_keys();
        let to_vector = keys.bits_to_float64.unwrap();
        let to_word = keys.float64_to_bits.unwrap();
        let word_class = environment.constraint(to_vector).unwrap().operands[0].class;
        let vector_class = environment.constraint(to_vector).unwrap().operands[1].class;
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(7),
            },
            keys.materialize_i64,
            &[0],
        );
        body.push(SelectedInstructionKind::BitsToFloat64, to_vector, &[0, 1]);
        body.push(SelectedInstructionKind::Float64ToBits, to_word, &[1, 2]);
        let defined_as_result = |register: VirtualRegister| VirtualRegister {
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(register.id.0),
                operand: 1,
            },
            ..register
        };
        let registers = vec![
            scratch(0, word_class, unsigned(64)),
            defined_as_result(scratch(1, vector_class, unsigned(128))),
            defined_as_result(scratch(2, word_class, unsigned(64))),
        ];
        let selected = program(&environment, Vec::new(), registers, body, Vec::new());
        spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(1),
            &environment,
            budget(),
            &dominance(&selected),
        )
    };
    let x64_env = environment();
    let x64_spilled = spill_with(x64_env.clone()).unwrap();
    assert!(
        x64_spilled.selected_plan().functions[0]
            .local_storage_slots
            .iter()
            .any(|slot| slot.byte_size == 16)
    );
    let mut keys_without_packed = x64_env.selected_keys();
    keys_without_packed.packed_load_128 = None;
    keys_without_packed.packed_store_128 = None;
    keys_without_packed.packed_load_128_frame = None;
    keys_without_packed.packed_store_128_frame = None;
    let without_packed = x64_env.with_selected_keys_for_test(keys_without_packed);
    assert_eq!(
        spill_with(without_packed).err(),
        Some(RuntimeSpillError::UnsupportedValue)
    );
    // When only indirect 128-bit packed moves are declared (no direct frame forms),
    // spilling falls back to FrameAddress + PackedLoad128/PackedStore128.
    let mut keys_indirect_only = x64_env.selected_keys();
    keys_indirect_only.packed_load_128_frame = None;
    keys_indirect_only.packed_store_128_frame = None;
    let indirect_only = x64_env.with_selected_keys_for_test(keys_indirect_only);
    let indirect_spilled = spill_with(indirect_only).unwrap();
    let indirect_insts = &indirect_spilled.selected_plan().functions[0].blocks[0].instructions;
    assert!(
        indirect_insts
            .iter()
            .any(|row| row.kind == SelectedInstructionKind::PackedStore128 { byte_offset: 0 })
            && indirect_insts
                .iter()
                .any(|row| row.kind == SelectedInstructionKind::PackedLoad128 { byte_offset: 0 })
    );
}

/// A pointer to a local array stays live while every general-purpose register
/// holds another value, and is used once afterwards.
fn pointer_live_across_pressure(
    evidence: Option<SelectedMemoryAccessOrigin>,
    transport: Option<(PlaceId, u32)>,
) -> (ValidatedTargetRegisterEnvironment, SelectedProgram) {
    let environment = environment();
    let keys = environment.selected_keys();
    let frame_address = keys.frame_address.unwrap();
    let materialize = keys.materialize_i64;
    let store = keys.store.unwrap();
    let pointer_class = environment.constraint(frame_address).unwrap().operands[0].class;
    let values = homes_in(&environment, pointer_class) as u32;
    let array = match transport {
        Some((place, _)) => LocalStorageSlotId::StructuralBlockParameter {
            block: BlockId::new(2).unwrap(),
            place,
        },
        None => LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        },
    };
    let mut body = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    let offset = transport.map_or(0, |(_, offset)| offset);
    let pointer = body.push(
        SelectedInstructionKind::FrameAddress {
            slot: slot_of(array),
            byte_offset: offset,
        },
        frame_address,
        &[0],
    );
    let mut registers = vec![scratch(0, pointer_class, unsigned(64))];
    if let Some((place, byte_offset)) = transport {
        registers[0].origin = VirtualRegisterOrigin::AbiTransport {
            instruction: pointer,
            place,
            byte_offset,
        };
    }
    for value in 1..=values {
        body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(u128::from(value)),
            },
            materialize,
            &[value],
        );
        registers.push(scratch(value, pointer_class, unsigned(64)));
    }
    // Each value is consumed by storing it through itself, so the values die
    // before the pointer's one use and leave a free register behind.
    for value in 1..=values {
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store,
            &[value, value],
        );
    }
    body.push(
        SelectedInstructionKind::Store {
            byte_offset: 0,
            byte_size: 8,
        },
        store,
        &[0, 0],
    );
    let memory_accesses = if let Some(origin) = evidence {
        vec![SelectedMemoryAccess {
            instruction: pointer,
            origin,
            place: transport.map_or(PlaceId::new(1).unwrap(), |(place, _)| place),
            byte_offset: offset,
            byte_count: 8,
            role: SelectedMemoryAccessRole::AddressLocal { slot: array },
        }]
    } else {
        Vec::new()
    };
    let slots = vec![SelectedLocalStorageSlot {
        id: array,
        byte_size: 8 + offset,
        alignment: 8,
        reason: selected_instructions::StackSlotReason::for_test_slot(array),
    }];
    let selected = program(&environment, slots, registers, body, memory_accesses);
    (environment, selected)
}

#[test]
fn constant_batch_preserves_sequential_victim_order_and_budget() {
    use super::runtime_rematerialization::constants::ConstantBatch;

    let environment = environment();
    let keys = environment.selected_keys();
    let class = environment
        .constraint(keys.materialize_i64)
        .unwrap()
        .operands[0]
        .class;
    let mut body = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    let mut registers = Vec::new();
    for value in 0..64 {
        body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(u128::from(value)),
            },
            keys.materialize_i64,
            &[value],
        );
        registers.push(scratch(value, class, unsigned(64)));
    }
    for address in (0..64).step_by(2) {
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            keys.store.unwrap(),
            &[address, address + 1],
        );
    }
    let selected = program(&environment, Vec::new(), registers, body, Vec::new());
    let tree = dominance(&selected);
    let mut sequential = selected.clone();
    let mut batch = ConstantBatch::default();
    // Reverse both the store order and the two operands within each store.
    for register in (0..64).rev().map(VirtualRegisterId) {
        batch
            .try_push(&selected, 0, register, &environment, budget(), &tree)
            .unwrap();
        sequential.plan = rematerialize_selected_runtime_value(
            &sequential,
            0,
            register,
            &environment,
            budget(),
            &tree,
        )
        .unwrap()
        .shared_transformed();
    }
    assert_eq!(batch.finish(&selected, 0).transformed(), sequential.plan());

    // 97 instructions, one function, one use and one block cost 102 steps.
    // The next victim must also pay for the preceding insertion.
    let tight = OptimizationWorkBudget::new(1, 1, 102, 1, 1).unwrap();
    batch
        .try_push(
            &selected,
            0,
            VirtualRegisterId(0),
            &environment,
            tight,
            &tree,
        )
        .unwrap();
    assert!(
        batch
            .try_push(
                &selected,
                0,
                VirtualRegisterId(1),
                &environment,
                tight,
                &tree
            )
            .is_none()
    );
    let first = rematerialize_selected_runtime_value(
        &selected,
        0,
        VirtualRegisterId(0),
        &environment,
        tight,
        &tree,
    )
    .unwrap();
    assert_eq!(
        batch.finish(&selected, 0).transformed(),
        first.transformed()
    );
}

#[test]
fn a_frame_address_under_pressure_is_rematerialized_before_its_use_not_spilled() {
    assert_address_recovery(None);
}

#[test]
fn an_abi_transport_frame_address_retains_its_place_and_offset_after_recovery() {
    assert_address_recovery(Some((PlaceId::new(13).unwrap(), 8)));
}

fn assert_address_recovery(transport: Option<(PlaceId, u32)>) {
    let (environment, selected) = pointer_live_across_pressure(
        transport.map(|_| SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap())),
        transport,
    );
    assert!(matches!(
        assign(&environment, &selected),
        Err(RegisterHomeError::NoCompatibleHome { function: 0, .. })
    ));
    let victim = VirtualRegisterId(0);
    assert!(candidates(selected.plan(), 0).contains(&(0, victim)));

    let rematerialized = rematerialize_selected_runtime_value(
        &selected,
        0,
        victim,
        &environment,
        budget(),
        &dominance(&selected),
    )
    .unwrap();
    let function = &rematerialized.selected_plan().functions[0];
    assert_eq!(
        function.local_storage_slots,
        selected.plan().functions[0].local_storage_slots
    );
    // Each use operand of the final store reads its own copy of the address,
    // defined just before the store by the same `FrameAddress`.
    let instructions = &function.blocks[0].instructions;
    let original = &instructions[0];
    assert_eq!(
        original,
        &selected.plan().functions[0].blocks[0].instructions[0]
    );
    assert_eq!(
        function.memory_accesses,
        selected.plan().functions[0].memory_accesses
    );
    let (last_store, before) = instructions.split_last().unwrap();
    let copies = &before[before.len() - last_store.operands.len()..];
    for (operand, copy) in last_store.operands.iter().zip(copies) {
        assert_eq!(
            (copy.kind, copy.constraint),
            (original.kind, original.constraint)
        );
        assert_eq!(copy.operands[0].access, RegisterOperandAccess::Def);
        let regenerated = copy.operands[0].virtual_register;
        assert_ne!(regenerated, victim);
        assert_eq!(operand.virtual_register, regenerated);
        assert_eq!(
            function.virtual_register(regenerated).unwrap().origin,
            match transport {
                Some((place, byte_offset)) => VirtualRegisterOrigin::AbiTransport {
                    instruction: copy.id,
                    place,
                    byte_offset,
                },
                None => VirtualRegisterOrigin::InstructionScratch {
                    instruction: copy.id,
                    operand: 0,
                },
            }
        );
    }

    assign(&environment, &rematerialized).unwrap();
}

#[test]
fn an_operation_owned_frame_address_keeps_its_one_instruction() {
    for transport in [None, Some((PlaceId::new(13).unwrap(), 8))] {
        // The row ties the address to its defining instruction's identity, which a
        // copy would not carry.
        let (environment, selected) = pointer_live_across_pressure(
            Some(SelectedMemoryAccessOrigin::Operation(
                OperationId::new(1).unwrap(),
            )),
            transport,
        );
        assert_eq!(
            rematerialize_selected_runtime_value(
                &selected,
                0,
                VirtualRegisterId(0),
                &environment,
                budget(),
                &dominance(&selected),
            )
            .err(),
            Some(RuntimeRematerializationError::UnsupportedValue)
        );
    }
}

/// A loop can pass a descriptor back in the slot it already occupies.
/// Selection keeps the binding as evidence but emits no copy on that edge.
#[test]
fn a_resident_descriptor_edge_keeps_its_original_address_evidence() {
    use selected_instructions::{SelectedStructuralBinding, SelectedStructuralTransport};

    let target = BlockId::new(2).unwrap();
    let edge = EdgeId::new(2).unwrap();
    let place = PlaceId::new(13).unwrap();
    let (environment, mut selected) = pointer_live_across_pressure(
        Some(SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap())),
        Some((place, 0)),
    );
    let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
    let mut entry = function.blocks[0].clone();
    let ret = entry.terminator.clone();
    let successor = |role, block, structural_bindings| SelectedSuccessor {
        role,
        psi_edge: Some(edge),
        block: SelectedBlockId(block),
        source_target: target,
        bindings: Vec::new(),
        structural_bindings,
        structural_case: None,
        work: Vec::new(),
    };
    let jump = |id, successor| SelectedTerminator::Jump {
        instruction: crate::allocation::rewrites::instruction(
            SelectedInstructionId(id),
            SelectedInstructionKind::Jump,
            environment
                .constraint(environment.selected_keys().jump)
                .unwrap(),
            &[],
        ),
        successor,
    };
    let first_free = selected_instructions::terminator_instruction(&ret).id.0 + 1;
    entry.terminator = jump(
        first_free,
        successor(SelectedSuccessorRole::Semantic, 1, vec![]),
    );
    let victim = VirtualRegisterId(0);
    let binding = SelectedStructuralBinding {
        semantic: operation_operands::values::AbstractStructuralBinding {
            parameter: place,
            argument: terminal_psi::StructuralArgument::whole(
                place,
                terminal_psi::StructuralAccess::SharedBorrow,
            ),
        },
        transport: SelectedStructuralTransport::WholeValue {
            argument: victim,
            source_byte_offset: 0,
            destination: function.local_storage_slots[0].id,
            byte_size: 8,
            alignment: 8,
        },
        source_indices: vec![],
    };
    // Other bindings may still need work on this edge.
    let unrelated = crate::allocation::rewrites::instruction(
        SelectedInstructionId(first_free + 2),
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(0),
        },
        environment
            .constraint(environment.selected_keys().materialize_i64)
            .unwrap(),
        &[VirtualRegisterId(function.virtual_registers.len() as u32)],
    );
    function.virtual_registers.push(VirtualRegister {
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: unrelated.id,
            operand: 0,
        },
        ..scratch(
            unrelated.operands[0].virtual_register.0,
            unrelated.operands[0].class,
            unsigned(64),
        )
    });
    let transfer = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::EdgeTransfer { edge, target },
        instructions: vec![unrelated],
        terminator: jump(
            first_free + 1,
            successor(
                SelectedSuccessorRole::EdgeTransferContinuation,
                2,
                vec![binding],
            ),
        ),
    };
    let end = SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(target),
        instructions: vec![],
        terminator: ret,
    };
    function.blocks = vec![entry, transfer.clone(), end].into();
    assert!(matches!(
        assign(&environment, &selected),
        Err(RegisterHomeError::NoCompatibleHome { .. })
    ));
    let recovered = rematerialize_selected_runtime_value(
        &selected,
        0,
        victim,
        &environment,
        budget(),
        &dominance(&selected),
    )
    .unwrap();
    assert_eq!(recovered.selected_plan().functions[0].blocks[1], transfer);
    assign(&environment, &recovered).unwrap();

    let spilled = spill_selected_runtime_value(
        &selected,
        0,
        victim,
        &environment,
        budget(),
        &dominance(&selected),
    )
    .unwrap();
    assert_eq!(spilled.selected_plan().functions[0].blocks[1], transfer);
    assign(&environment, &spilled).unwrap();

    let mut term = transfer.terminator.clone();
    let SelectedTerminator::Jump { successor, .. } = &mut term else {
        unreachable!()
    };
    let SelectedStructuralTransport::WholeValue {
        source_byte_offset, ..
    } = &mut successor.structural_bindings[0].transport
    else {
        unreachable!()
    };
    *source_byte_offset = 8;
    Arc::make_mut(&mut selected.plan).functions[0]
        .blocks
        .replace_block_contents(1, transfer.instructions, term);
    assert_eq!(
        rematerialize_selected_runtime_value(
            &selected,
            0,
            victim,
            &environment,
            budget(),
            &dominance(&selected),
        )
        .err(),
        Some(RuntimeRematerializationError::UnsupportedUse)
    );
    assert_eq!(
        spill_selected_runtime_value(
            &selected,
            0,
            victim,
            &environment,
            budget(),
            &dominance(&selected),
        )
        .err(),
        Some(RuntimeSpillError::UnsupportedUse)
    );
}

/// The dominator tree must answer exactly what "every path from the entry to
/// `block` passes through `anchor`" means, including on a loop and for a block
/// the entry never reaches.
#[test]
fn block_dominance_matches_paths_that_avoid_the_anchor() {
    // 0 -> {1, 2}; 1 -> 3; 2 -> 3; 3 -> {4, 1}; 4 returns; 5 -> 3 is unreachable.
    let edges: [&[u32]; 6] = [&[1, 2], &[3], &[3], &[4, 1], &[], &[3]];
    let environment = environment();
    let return_row = environment
        .constraint(environment.selected_keys().return_unit)
        .unwrap();
    let successor = |block: u32| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(u64::from(block) + 1).unwrap()),
        block: SelectedBlockId(block),
        source_target: BlockId::new(u64::from(block) + 1).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };
    let blocks: Vec<SelectedBlock> = edges
        .iter()
        .enumerate()
        .map(|(index, targets)| {
            let instruction = crate::allocation::rewrites::instruction(
                SelectedInstructionId(index as u32),
                SelectedInstructionKind::ReturnUnit,
                return_row,
                &[],
            );
            let terminator = match **targets {
                [] => SelectedTerminator::Return {
                    instruction,
                    psi_return_edge: EdgeId::new(99).unwrap(),
                },
                [only] => SelectedTerminator::Jump {
                    instruction,
                    successor: successor(only),
                },
                [first, second] => SelectedTerminator::ConditionalBranch {
                    instruction,
                    when_nonzero: successor(first),
                    when_zero: successor(second),
                },
                _ => unreachable!(),
            };
            SelectedBlock {
                id: SelectedBlockId(index as u32),
                origin: SelectedBlockOrigin::Source(BlockId::new(index as u64 + 1).unwrap()),
                instructions: Vec::new(),
                terminator,
            }
        })
        .collect();
    let (_, selected) = pointer_live_across_pressure(None, None);
    let mut function = selected.plan().functions[0].clone();
    function.blocks = blocks.into();
    let dominance = BlockDominance::of_function(0, &function).unwrap();

    let reaches_avoiding = |avoid: Option<usize>, target: usize| {
        let mut seen = [false; 6];
        let mut pending = vec![0usize];
        while let Some(block) = pending.pop() {
            if Some(block) == avoid || seen[block] {
                continue;
            }
            seen[block] = true;
            pending.extend(edges[block].iter().map(|&next| next as usize));
        }
        seen[target]
    };
    for anchor in 0..edges.len() {
        for block in 0..edges.len() {
            let expected = reaches_avoiding(None, block)
                && (anchor == block || !reaches_avoiding(Some(anchor), block));
            assert_eq!(
                dominance.dominates(anchor, block),
                expected,
                "{anchor} dominates {block}"
            );
        }
    }
}

/// On AArch64, `FrameAddress`, `Load64`, and `Store` have no unit-write
/// clobbers, so shared reloads inside a straight-line basic block span from
/// the first use all the way to the last use. When more values than allocatable
/// GPRs are all used twice across the same block, shared-reload spills do not
/// reduce peak pressure across the gap; retrying recovery with
/// `RuntimeSpillSpanPolicy::PerUse` emits short per-use reloads and succeeds.
#[test]
fn aarch64_intra_block_shared_reload_pressure_recovers_via_per_use_spills() {
    let environment = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = environment.selected_keys();
    let frame_address = keys.frame_address.unwrap();
    let load64 = keys.load64.unwrap();
    let store = keys.store.unwrap();
    let gpr_class = environment.constraint(frame_address).unwrap().operands[0].class;
    let allocatable_gprs = homes_in(&environment, gpr_class);
    let value_count = (allocatable_gprs + 2) as u32;

    let src_slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let dst_a_slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };
    let dst_b_slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 2,
    };
    let mut body = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    let mut registers = Vec::new();
    let src_ptr = 0u32;
    let dst_a_ptr = 1u32;
    let dst_b_ptr = 2u32;
    for (reg, slot) in [
        (src_ptr, src_slot),
        (dst_a_ptr, dst_a_slot),
        (dst_b_ptr, dst_b_slot),
    ] {
        body.push(
            SelectedInstructionKind::FrameAddress {
                slot: slot_of(slot),
                byte_offset: 0,
            },
            frame_address,
            &[reg],
        );
        registers.push(scratch(reg, gpr_class, unsigned(64)));
    }
    let first_val = 3u32;
    for i in 0..value_count {
        let reg = first_val + i;
        let inst_id = body.instructions.len() as u32;
        body.push(
            SelectedInstructionKind::Load64 { byte_offset: 8 * i },
            load64,
            &[src_ptr, reg],
        );
        registers.push(VirtualRegister {
            id: VirtualRegisterId(reg),
            scalar_type: unsigned(64),
            class: gpr_class,
            origin: VirtualRegisterOrigin::StructuralObservation {
                instruction: SelectedInstructionId(inst_id),
                place: PlaceId::new(1).unwrap(),
                byte_offset: 8 * i,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }
    // First pass: store every loaded value to dst_a.
    for i in 0..value_count {
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: 8 * i,
                byte_size: 8,
            },
            store,
            &[dst_a_ptr, first_val + i],
        );
    }
    // Second pass: store every loaded value to dst_b (no unit-writes between passes).
    for i in 0..value_count {
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: 8 * i,
                byte_size: 8,
            },
            store,
            &[dst_b_ptr, first_val + i],
        );
    }
    let byte_size = 8 * value_count;
    let slots = vec![
        SelectedLocalStorageSlot {
            id: src_slot,
            byte_size,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(src_slot),
        },
        SelectedLocalStorageSlot {
            id: dst_a_slot,
            byte_size,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(dst_a_slot),
        },
        SelectedLocalStorageSlot {
            id: dst_b_slot,
            byte_size,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(dst_b_slot),
        },
    ];
    let selected = program(&environment, slots, registers, body, Vec::new());

    // Initial assignment must refuse with NoCompatibleHome.
    let initial_err = assign(&environment, &selected).unwrap_err();
    assert!(matches!(
        initial_err,
        RegisterHomeError::NoCompatibleHome { function: 0, .. }
    ));

    // A PerUse spill emits two distinct reloads for the two uses (one before each store).
    let victim = VirtualRegisterId(first_val);
    let (per_use_spilled, _) = spill_selected_runtime_value_with_crossing_status(
        &selected,
        0,
        victim,
        &environment,
        budget(),
        RuntimeSpillSpanPolicy::PerUse,
        &dominance(&selected),
    )
    .unwrap();
    let spill_loads = per_use_spilled.selected_plan().functions[0].blocks[0]
        .instructions
        .iter()
        .filter(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register }),
                    ..
                } if register == victim
            )
        })
        .count();
    assert_eq!(spill_loads, 2, "expected one dedicated reload per use");

    // Full single-function recovery succeeds via the PerUse fallback pass.
    let alloc_keys = environment.allocation_constraint_keys();
    let availability = materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &alloc_keys,
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
    )
    .unwrap();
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
    let initial_facts = selected_instruction_analyses::UnsealedRecoveryFacts::from_validated(
        &liveness, &ranges, &legality,
    );
    let recovered = crate::allocation::assignment::runtime_spill::recovery::recover_single_function(
        crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecoveryInput {
            function_index: 0,
            initial_program: selected,
            initial_facts,
            initial_failure: initial_err,
            pending_pressure: Vec::new(),
            environment: &environment,
            availability: &availability,
            budget: budget(),
        },
    );
    assert!(
        recovered.is_ok(),
        "expected PerUse fallback recovery to succeed on AArch64, got: {:?}",
        recovered.err()
    );
}

#[test]
fn abi_transport_and_scratch_materialize_i64_rematerialize_unless_memory_access_present() {
    let environment = environment();
    let keys = environment.selected_keys();
    let materialize = keys.materialize_i64;
    let load64 = keys.load64.unwrap();
    let store = keys.store.unwrap();
    let frame_address = keys.frame_address.unwrap();
    let gpr_class = environment.constraint(materialize).unwrap().operands[0].class;

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let build_case = |origin: VirtualRegisterOrigin, with_access: bool| -> SelectedProgram {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let ptr_reg = 0u32;
        let imm_reg = 1u32;
        body.push(
            SelectedInstructionKind::FrameAddress {
                slot: slot_of(slot),
                byte_offset: 0,
            },
            frame_address,
            &[ptr_reg],
        );
        let imm_inst = body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(24),
            },
            materialize,
            &[imm_reg],
        );
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store,
            &[ptr_reg, imm_reg],
        );
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            store,
            &[ptr_reg, imm_reg],
        );
        let load_reg = 2u32;
        body.push(
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64,
            &[ptr_reg, load_reg],
        );
        let registers = vec![
            scratch(ptr_reg, gpr_class, unsigned(64)),
            VirtualRegister {
                id: VirtualRegisterId(imm_reg),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin,
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(load_reg, gpr_class, unsigned(64)),
        ];
        let accesses = if with_access {
            vec![SelectedMemoryAccess {
                instruction: imm_inst,
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                place: PlaceId::new(1).unwrap(),
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            }]
        } else {
            Vec::new()
        };
        program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            }],
            registers,
            body,
            accesses,
        )
    };

    // Positive 1: AbiTransport MaterializeI64 rematerializes cleanly.
    let abi_prog = build_case(
        VirtualRegisterOrigin::AbiTransport {
            instruction: SelectedInstructionId(1),
            place: PlaceId::new(1).unwrap(),
            byte_offset: 0,
        },
        false,
    );
    let remat_abi = rematerialize_selected_runtime_value(
        &abi_prog,
        0,
        VirtualRegisterId(1),
        &environment,
        budget(),
        &dominance(&abi_prog),
    );
    assert!(
        remat_abi.is_ok(),
        "expected AbiTransport MaterializeI64 to rematerialize, got: {:?}",
        remat_abi.err()
    );

    // Positive 2: InstructionScratch MaterializeI64 rematerializes cleanly.
    let scratch_prog = build_case(
        VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(1),
            operand: 0,
        },
        false,
    );
    let remat_scratch = rematerialize_selected_runtime_value(
        &scratch_prog,
        0,
        VirtualRegisterId(1),
        &environment,
        budget(),
        &dominance(&scratch_prog),
    );
    assert!(
        remat_scratch.is_ok(),
        "expected InstructionScratch MaterializeI64 to rematerialize, got: {:?}",
        remat_scratch.err()
    );

    // Negative twin: MaterializeI64 carrying a memory_accesses row must be refused.
    let with_access_prog = build_case(
        VirtualRegisterOrigin::AbiTransport {
            instruction: SelectedInstructionId(1),
            place: PlaceId::new(1).unwrap(),
            byte_offset: 0,
        },
        true,
    );
    let refused = rematerialize_selected_runtime_value(
        &with_access_prog,
        0,
        VirtualRegisterId(1),
        &environment,
        budget(),
        &dominance(&with_access_prog),
    );
    assert_eq!(
        refused.unwrap_err(),
        RuntimeRematerializationError::UnsupportedValue
    );
}

#[test]
fn materialize_i64_rematerializes_across_fixed_view_uses() {
    let environment = environment();
    let keys = environment.selected_keys();
    let materialize = keys.materialize_i64;
    let store = keys.store.unwrap();
    let gpr_class = environment.constraint(materialize).unwrap().operands[0].class;
    let allocatable_views: Vec<_> = environment
        .physical()
        .model()
        .classes
        .iter()
        .find(|row| row.id == gpr_class)
        .unwrap()
        .views
        .iter()
        .copied()
        .filter(|view_id| {
            environment
                .physical()
                .model()
                .views
                .get(usize::from(view_id.0))
                .is_some_and(|view| view.allocatable)
        })
        .take(2)
        .collect();
    assert_eq!(allocatable_views.len(), 2);

    let imm_reg = 0u32;
    let mut body = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    body.push(
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(1u128 << 26),
        },
        materialize,
        &[imm_reg],
    );
    body.push(
        SelectedInstructionKind::Store {
            byte_offset: 0,
            byte_size: 8,
        },
        store,
        &[imm_reg, imm_reg],
    );
    // Pin both uses on the store to distinct fixed views (as call arguments do).
    body.instructions[1].operands[0].fixed_view = Some(allocatable_views[0]);
    body.instructions[1].operands[1].fixed_view = Some(allocatable_views[1]);
    // Also add a second store pinning both uses to the same fixed view to verify reuse.
    body.push(
        SelectedInstructionKind::Store {
            byte_offset: 8,
            byte_size: 8,
        },
        store,
        &[imm_reg, imm_reg],
    );
    body.instructions[2].operands[0].fixed_view = Some(allocatable_views[0]);
    body.instructions[2].operands[1].fixed_view = Some(allocatable_views[0]);

    let registers = vec![scratch(imm_reg, gpr_class, unsigned(64))];
    let prog = program(&environment, Vec::new(), registers, body, Vec::new());

    let remat = rematerialize_selected_runtime_value(
        &prog,
        0,
        VirtualRegisterId(imm_reg),
        &environment,
        budget(),
        &dominance(&prog),
    )
    .expect("MaterializeI64 with fixed_view uses must rematerialize");

    let insts = &remat.transformed().functions[0].blocks[0].instructions;
    let stores: Vec<_> = insts
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Store { .. }))
        .collect();
    assert_eq!(stores.len(), 2);
    // Distinct fixed views get distinct regenerated registers; neither is the original imm_reg.
    assert_ne!(
        stores[0].operands[0].virtual_register,
        VirtualRegisterId(imm_reg)
    );
    assert_ne!(
        stores[0].operands[1].virtual_register,
        VirtualRegisterId(imm_reg)
    );
    assert_ne!(
        stores[0].operands[0].virtual_register,
        stores[0].operands[1].virtual_register
    );
    // Identical fixed views on the same instruction share one regenerated register.
    assert_ne!(
        stores[1].operands[0].virtual_register,
        VirtualRegisterId(imm_reg)
    );
    assert_eq!(
        stores[1].operands[0].virtual_register,
        stores[1].operands[1].virtual_register
    );
}

#[test]
fn materialize_i64_rematerializes_across_edge_transfer_arguments() {
    use operation_evidence::provenance::ValueDefinitionSite;
    use selected_instructions::{
        SelectedInstructionProvenance, SelectedOperand, SelectedValueBinding,
        SelectedValueTransport,
    };
    use semantic_vocabulary::ValueId;
    use target_vocabulary::ValueBinding;

    let environment = environment();
    let keys = environment.selected_keys();
    let materialize = keys.materialize_i64;
    let jump = keys.jump;
    let ret = keys.return_unit;
    let gpr_class = environment.constraint(materialize).unwrap().operands[0].class;

    let build_edge_prog = |arg_value: ValueId| -> SelectedProgram {
        let imm_reg = VirtualRegisterId(0);
        let param_reg = VirtualRegisterId(1);
        let imm_inst = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(1u128 << 30),
            },
            constraint: materialize,
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: imm_reg,
                access: RegisterOperandAccess::Def,
                class: gpr_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let jump_inst = SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::Jump,
            constraint: jump,
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let ret_inst = SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: ret,
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let b0 = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![imm_inst],
            terminator: SelectedTerminator::Jump {
                instruction: jump_inst,
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::EdgeTransferContinuation,
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: BlockId::new(2).unwrap(),
                    bindings: vec![SelectedValueBinding {
                        semantic: ValueBinding {
                            argument: arg_value,
                            parameter: ValueId::new(2).unwrap(),
                            scalar_type: unsigned(64),
                        },
                        transport: SelectedValueTransport::Registers {
                            argument: imm_reg,
                            parameter: param_reg,
                        },
                    }],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let b1 = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: ret_inst,
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        };
        let registers = vec![
            VirtualRegister {
                id: imm_reg,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: Some(ValueDefinitionSite::Node {
                    block: BlockId::new(1).unwrap(),
                    node: 0,
                }),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: param_reg,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::BlockParameter {
                    source_value: ValueId::new(2).unwrap(),
                    block: SelectedBlockId(1),
                    parameter_index: 0,
                },
                definition_site: Some(ValueDefinitionSite::BlockParameter {
                    block: BlockId::new(2).unwrap(),
                    position: 0,
                }),
                entry_fixed_view: None,
            },
        ];
        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![b0, b1].into(),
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
    };

    // Positive: matching source_value rematerializes before the edge transfer.
    let ok_prog = build_edge_prog(ValueId::new(1).unwrap());
    let remat = rematerialize_selected_runtime_value(
        &ok_prog,
        0,
        VirtualRegisterId(0),
        &environment,
        budget(),
        &dominance(&ok_prog),
    )
    .expect("MaterializeI64 passed in edge transfer must rematerialize");
    let b0 = &remat.transformed().functions[0].blocks[0];
    assert_eq!(b0.instructions.len(), 2);
    let SelectedTerminator::Jump { successor, .. } = &b0.terminator else {
        panic!("expected Jump terminator");
    };
    let SelectedValueTransport::Registers { argument, .. } = successor.bindings[0].transport else {
        panic!("expected Registers transport");
    };
    assert_ne!(argument, VirtualRegisterId(0));
    assert_eq!(b0.instructions[1].operands[0].virtual_register, argument);

    // Negative twin: mismatched semantic argument value refuses.
    let bad_prog = build_edge_prog(ValueId::new(99).unwrap());
    assert_eq!(
        rematerialize_selected_runtime_value(
            &bad_prog,
            0,
            VirtualRegisterId(0),
            &environment,
            budget(),
            &dominance(&bad_prog),
        )
        .unwrap_err(),
        RuntimeRematerializationError::UnsupportedUse
    );
}

#[test]
fn flag_only_clobbers_preserve_gpr_shared_reload_while_gpr_clobber_closes_span() {
    let environment = environment();
    let keys = environment.selected_keys();
    let frame_address = keys.frame_address.unwrap();
    let load64 = keys.load64.unwrap();
    let store = keys.store.unwrap();
    let mul_key = keys.multiply_i64;
    let gpr_class = environment.constraint(frame_address).unwrap().operands[0].class;

    // Verify multiply_i64 on x86-64 actually writes flags (implicit_defs or clobbers)
    // and does NOT write any allocatable GPR unit.
    let mul_row = environment.constraint(mul_key).unwrap();
    assert!(
        !mul_row.implicit_defs.is_empty() || !mul_row.clobbers.is_empty(),
        "expected x86-64 WrappingMultiplyI64 to record flag writes"
    );

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let build_prog = |clobber_gpr: bool| -> SelectedProgram {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let ptr_reg = 0u32;
        let victim_reg = 1u32;
        let other_reg = 2u32;
        let sum_reg = 3u32;
        body.push(
            SelectedInstructionKind::FrameAddress {
                slot: slot_of(slot),
                byte_offset: 0,
            },
            frame_address,
            &[ptr_reg],
        );
        body.push(
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64,
            &[ptr_reg, victim_reg],
        );
        body.push(
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            load64,
            &[ptr_reg, other_reg],
        );
        // Use 1 of victim_reg.
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: 16,
                byte_size: 8,
            },
            store,
            &[ptr_reg, victim_reg],
        );
        // Intervening flag-writing arithmetic instruction.
        body.push(
            SelectedInstructionKind::WrappingMultiplyI64,
            mul_key,
            &[other_reg, other_reg, sum_reg],
        );
        if clobber_gpr {
            // Negative twin: clobber an allocatable GPR unit on the intervening instruction.
            let gpr_unit = environment
                .physical()
                .model()
                .classes
                .iter()
                .find(|c| c.id == gpr_class)
                .and_then(|c| c.views.first())
                .and_then(|v| environment.physical().model().views.get(usize::from(v.0)))
                .and_then(|v| v.units.first().copied())
                .unwrap();
            body.instructions
                .last_mut()
                .unwrap()
                .clobbers
                .push(gpr_unit);
        }
        // Use 2 of victim_reg.
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: 24,
                byte_size: 8,
            },
            store,
            &[ptr_reg, victim_reg],
        );
        let registers = vec![
            scratch(ptr_reg, gpr_class, unsigned(64)),
            VirtualRegister {
                id: VirtualRegisterId(victim_reg),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralObservation {
                    instruction: SelectedInstructionId(1),
                    place: PlaceId::new(1).unwrap(),
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(other_reg, gpr_class, unsigned(64)),
            scratch(sum_reg, gpr_class, unsigned(64)),
        ];
        program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 32,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            }],
            registers,
            body,
            Vec::new(),
        )
    };

    let count_reloads = |spilled: &crate::allocation::ValidatedRuntimeSpill| -> usize {
        spilled.selected_plan().functions[0].blocks[0]
            .instructions
            .iter()
            .filter(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::Load64Frame { byte_offset: 0, .. }
                )
            })
            .count()
    };

    // Positive: flag-only intervening ExactAddI64 keeps one shared reload across both uses.
    let flag_only = build_prog(false);
    let spilled_shared = spill_selected_runtime_value(
        &flag_only,
        0,
        VirtualRegisterId(1),
        &environment,
        budget(),
        &dominance(&flag_only),
    )
    .unwrap();
    assert_eq!(
        count_reloads(&spilled_shared),
        1,
        "flag-only ExactAddI64 must not break GPR shared reload span"
    );

    // Negative twin: intervening GPR unit clobber closes the span under UnitWriteBounded.
    let gpr_clobber = build_prog(true);
    let spilled_split = spill_selected_runtime_value(
        &gpr_clobber,
        0,
        VirtualRegisterId(1),
        &environment,
        budget(),
        &dominance(&gpr_clobber),
    )
    .unwrap();
    assert_eq!(
        count_reloads(&spilled_split),
        2,
        "intervening GPR unit clobber must close shared reload span under UnitWriteBounded"
    );
}

#[test]
fn pre_legality_no_candidate_views_recovers_packed_vector_and_refuses_unspillable_scratch() {
    use crate::RegisterAllocationError;
    use crate::allocation::analyses::{
        AllocationLegalityError, AllocatorAvailabilityRequirement,
        OptimizedAllocationLegalityCustodyError, SelectedOptimizationInput,
        SelectedOptimizationRecord, stage_optimized_allocation_legality,
        stage_optimized_live_ranges, stage_optimized_liveness,
    };
    use crate::allocation::assignment::recovery::recover_without_candidate_views;
    use crate::allocation::assignment::runtime_spill::RuntimeSpillAllocationError;
    use crate::allocation::output::StagedAllocation;
    use crate::allocation::publication_validation;
    use optimization_core::OptimizationSelections;
    use selected_instructions::{SelectedCallTarget, StagedOptimizedCustodyCore};

    let build_ranges = |vector_type: ScalarType, machines: u64| {
        let environment = environment();
        let keys = environment.selected_keys();
        let load = keys.packed_load_128.unwrap();
        let store = keys.packed_store_128.unwrap();
        let frame_address = keys.frame_address.unwrap();
        let call_unit = keys.call_unit[0];
        let vector_class = environment.constraint(load).unwrap().operands[1].class;
        let pointer_class = environment.constraint(frame_address).unwrap().operands[0].class;
        let array = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        body.push(
            SelectedInstructionKind::FrameAddress {
                slot: slot_of(array),
                byte_offset: 0,
            },
            frame_address,
            &[1],
        );
        body.push(
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load,
            &[1, 0],
        );
        body.push(
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            store,
            &[1, 0],
        );
        body.push(
            SelectedInstructionKind::CallUnit {
                target: SelectedCallTarget::Machine(MachineId::new(1).unwrap()),
            },
            call_unit,
            &[],
        );
        body.push(
            SelectedInstructionKind::FrameAddress {
                slot: slot_of(array),
                byte_offset: 16,
            },
            frame_address,
            &[2],
        );
        body.push(
            SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
            store,
            &[2, 0],
        );
        let registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: vector_type,
                class: vector_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(64),
                class: pointer_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: unsigned(64),
                class: pointer_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(4),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        let mut selected = program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: array,
                byte_size: 32,
                alignment: 16,
                reason: selected_instructions::StackSlotReason::for_test_slot(array),
            }],
            registers,
            body,
            Vec::new(),
        );
        let template = &selected.plan.functions[0];
        let functions: Vec<_> = (1..=machines)
            .map(|identity| {
                let mut function = template.clone();
                Arc::make_mut(&mut function.contracts).machine = MachineId::new(identity).unwrap();
                function
            })
            .collect();
        Arc::make_mut(&mut selected.plan).functions = functions.into();
        let selections = OptimizationSelections::default();
        let custody = StagedOptimizedCustodyCore {
            psi: selected.plan().psi,
            target: selected.plan().target,
            entry: selected.plan().entry,
            selection: selections.identity(),
            budget_per_pass: budget(),
            optimization_unit: selected.optimization_unit,
            work_schedule: selected.work_schedule,
            register_environment: environment.identity(),
        };
        let input = SelectedOptimizationInput {
            program: selected,
            custody,
            register_environment: environment.clone(),
            selections,
            budget_per_pass: budget(),
            record: SelectedOptimizationRecord::default(),
        };
        let liveness = stage_optimized_liveness(input).unwrap();
        let ranges = stage_optimized_live_ranges(liveness).unwrap();
        let availability = materialize_allocator_availability(
            environment.identity(),
            environment.target(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &environment.allocation_constraint_keys(),
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .unwrap();
        (ranges, availability)
    };

    // Pin that plain AllocationLegality remains strict when a vector crosses a clobbering call.
    let (strict_ranges, _) = build_ranges(unsigned(128), 1);
    assert!(matches!(
        stage_optimized_allocation_legality(
            strict_ranges,
            AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews,
        ),
        Err(OptimizedAllocationLegalityCustodyError::Analysis(
            AllocationLegalityError::NoCandidateViews {
                function: 0,
                register: 0,
                ..
            }
        ))
    ));

    // Positive: Stage 07 pre-legality recovery spills the 128-bit vector across the call and passes audit.
    let (pos_ranges, pos_availability) = build_ranges(unsigned(128), 1);
    let staged = recover_without_candidate_views(
        pos_ranges,
        pos_availability,
        Vec::new(),
        Default::default(),
        true,
    )
    .unwrap();
    let StagedAllocation::RuntimeSpill(alloc) = staged else {
        panic!("expected RuntimeSpill allocation");
    };
    assert_eq!(
        publication_validation::validate(&alloc.project_allocation(), &[]),
        Ok(())
    );
    let recovered_fn = &alloc.last.rewrite.transformed().functions[0];
    assert!(recovered_fn.local_storage_slots.iter().any(|slot| {
        matches!(slot.id, LocalStorageSlotId::Spill { register } if register == VirtualRegisterId(0))
    }));
    assert!(
        recovered_fn.blocks[0].instructions.iter().any(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::PackedLoad128Frame { byte_offset: 0, .. }
            )
        }),
        "expected PackedLoad128Frame reload after clobbering CallUnit"
    );

    // Compare the entire rewritten program and its ordered homes across worker counts.
    let recover_batch = |workers| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let (ranges, availability) = build_ranges(unsigned(128), 8);
                let staged = recover_without_candidate_views(
                    ranges,
                    availability,
                    Vec::new(),
                    Default::default(),
                    true,
                )
                .unwrap();
                let StagedAllocation::RuntimeSpill(allocation) = staged else {
                    panic!("expected runtime spill recovery");
                };
                publication_validation::validate(&allocation.project_allocation(), &[]).unwrap();
                allocation.homes.plan().clone()
            })
    };
    assert_eq!(recover_batch(1), recover_batch(3));

    // Negative twin: unspillable non-integer, non-128-bit InstructionScratch fails closed without looping.
    let (neg_ranges, neg_availability) =
        build_ranges(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64), 1);
    let err = recover_without_candidate_views(
        neg_ranges,
        neg_availability,
        Vec::new(),
        Default::default(),
        true,
    )
    .unwrap_err();
    assert!(matches!(
        err,
        RegisterAllocationError::RuntimeSpill(RuntimeSpillAllocationError::Legality(
            AllocationLegalityError::NoCandidateViews {
                function: 0,
                register: 0,
                ..
            }
        ))
    ));
}

/// Local structural-case edge transfers emit a target `FrameAddress` whose
/// `implicit_uses` (stack pointer) and `clobbers` (x86-64 condition flags)
/// come from the target register environment, followed by width-matched loads
/// (`Load8` for `Boolean`, `Load8` + `SignExtendI8` for `i8`, `Load64` for `u64`).
/// Spilling any resulting block parameter must accept those real target
/// constraints (even after the incoming case-payload load was itself spilled),
/// while refusing mismatched `FrameAddress` clobbers or load widths.
#[test]
fn local_structural_case_payload_parameters_spill_across_widths_and_refuse_mismatched_producer() {
    use operation_evidence::provenance::ValueDefinitionSite;
    use selected_instructions::{
        SelectedCaseDispatchSource, SelectedCasePayloadBinding, SelectedCasePayloadTransport,
        SelectedInstructionProvenance, SelectedInstructionProvenanceData,
        SelectedStructuralCaseEdge,
    };
    use semantic_vocabulary::{
        ClosedIntegerType, ClosedScalarType, StructuralCaseId, StructuralFieldId, ValueId,
    };
    use target_vocabulary::{LegalizedStructuralCasePayload, LegalizedValueDefinition};

    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let frame_address = keys.frame_address.unwrap();
        let load8 = keys.load8.unwrap();
        let load64 = keys.load64.unwrap();
        let store = keys.store.unwrap();
        let copy_i64 = keys.copy_i64;
        let jump = keys.jump;
        let return_unit = keys.return_unit;
        let gpr_class = environment.constraint(frame_address).unwrap().operands[0].class;

        let edge = EdgeId::new(2).unwrap();
        let source_block_id = BlockId::new(1).unwrap();
        let target_block_id = BlockId::new(2).unwrap();
        let place = PlaceId::new(1).unwrap();
        let case_slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(3).unwrap(),
            place,
        };
        let sink_slot = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };

        let edge_prov = || {
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                edges: vec![edge],
                ..Default::default()
            })
        };
        let make_inst = |id: u32,
                         kind: SelectedInstructionKind,
                         key: RegisterConstraintKey,
                         regs: &[u32],
                         prov: SelectedInstructionProvenance| {
            let row = environment.constraint(key).unwrap();
            let regs: Vec<_> = regs.iter().copied().map(VirtualRegisterId).collect();
            let mut inst = crate::allocation::rewrites::instruction(
                SelectedInstructionId(id),
                kind,
                row,
                &regs,
            );
            inst.provenance = prov;
            inst
        };

        let signed8 = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 8).unwrap());
        let closed_i8 =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 8).unwrap());
        let closed_u64 =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let bool_param = VirtualRegisterId(0);
        let i8_param = VirtualRegisterId(1);
        let u64_param = VirtualRegisterId(2);
        let bool_addr = VirtualRegisterId(3);
        let bool_load = VirtualRegisterId(4);
        let i8_addr = VirtualRegisterId(5);
        let i8_raw = VirtualRegisterId(6);
        let i8_ext = VirtualRegisterId(7);
        let u64_addr = VirtualRegisterId(8);
        let u64_load = VirtualRegisterId(9);
        let sink_addr = VirtualRegisterId(10);

        let build_program = |corrupt_frame_clobber: bool, corrupt_bool_load_width: bool| {
            let mut fa_bool = make_inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(case_slot),
                    byte_offset: 0,
                },
                frame_address,
                &[bool_addr.0],
                edge_prov(),
            );
            if corrupt_frame_clobber {
                let extra_unit = environment.physical().model().units[0].id;
                if !fa_bool.clobbers.contains(&extra_unit) {
                    fa_bool.clobbers.push(extra_unit);
                }
            }
            let (bool_load_kind, bool_load_key) = if corrupt_bool_load_width {
                (
                    SelectedInstructionKind::Load32 { byte_offset: 8 },
                    keys.load32.unwrap(),
                )
            } else {
                (SelectedInstructionKind::Load8 { byte_offset: 8 }, load8)
            };
            let load_bool = make_inst(
                2,
                bool_load_kind,
                bool_load_key,
                &[bool_addr.0, bool_load.0],
                edge_prov(),
            );
            let fa_i8 = make_inst(
                3,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(case_slot),
                    byte_offset: 0,
                },
                frame_address,
                &[i8_addr.0],
                edge_prov(),
            );
            let load_i8 = make_inst(
                4,
                SelectedInstructionKind::Load8 { byte_offset: 9 },
                load8,
                &[i8_addr.0, i8_raw.0],
                edge_prov(),
            );
            let sext_i8 = make_inst(
                5,
                SelectedInstructionKind::SignExtendI8,
                copy_i64,
                &[i8_raw.0, i8_ext.0],
                edge_prov(),
            );
            let fa_u64 = make_inst(
                6,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(case_slot),
                    byte_offset: 0,
                },
                frame_address,
                &[u64_addr.0],
                edge_prov(),
            );
            let load_u64 = make_inst(
                7,
                SelectedInstructionKind::Load64 { byte_offset: 16 },
                load64,
                &[u64_addr.0, u64_load.0],
                edge_prov(),
            );
            let edge_jump = make_inst(
                8,
                SelectedInstructionKind::Jump,
                jump,
                &[],
                Default::default(),
            );

            let sink_fa = make_inst(
                9,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(sink_slot),
                    byte_offset: 0,
                },
                frame_address,
                &[sink_addr.0],
                Default::default(),
            );
            let store_bool = make_inst(
                10,
                SelectedInstructionKind::Store {
                    byte_size: 1,
                    byte_offset: 0,
                },
                store,
                &[sink_addr.0, bool_param.0],
                Default::default(),
            );
            let store_i8 = make_inst(
                11,
                SelectedInstructionKind::Store {
                    byte_size: 1,
                    byte_offset: 1,
                },
                store,
                &[sink_addr.0, i8_param.0],
                Default::default(),
            );
            let store_u64 = make_inst(
                12,
                SelectedInstructionKind::Store {
                    byte_size: 8,
                    byte_offset: 8,
                },
                store,
                &[sink_addr.0, u64_param.0],
                Default::default(),
            );
            let ret = make_inst(
                13,
                SelectedInstructionKind::ReturnUnit,
                return_unit,
                &[],
                Default::default(),
            );

            let entry_jump = make_inst(
                0,
                SelectedInstructionKind::Jump,
                jump,
                &[],
                Default::default(),
            );

            let blocks = vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(source_block_id),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: entry_jump,
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(edge),
                            block: SelectedBlockId(1),
                            source_target: target_block_id,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::EdgeTransfer {
                        edge,
                        target: target_block_id,
                    },
                    instructions: vec![
                        fa_bool, load_bool, fa_i8, load_i8, sext_i8, fa_u64, load_u64,
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: edge_jump,
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::EdgeTransferContinuation,
                            psi_edge: Some(edge),
                            block: SelectedBlockId(2),
                            source_target: target_block_id,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: Some(SelectedStructuralCaseEdge {
                                source: SelectedCaseDispatchSource::Local { slot: case_slot },
                                case: StructuralCaseId::new(1).unwrap(),
                                case_tag: 0,
                                payloads: vec![
                                    SelectedCasePayloadBinding {
                                        semantic: LegalizedStructuralCasePayload {
                                            field: StructuralFieldId::new(1).unwrap(),
                                            field_byte_offset: 8,
                                            parameter: LegalizedValueDefinition {
                                                value: ValueId::new(59).unwrap(),
                                                scalar_type: ClosedScalarType::Boolean,
                                                definition_site:
                                                    ValueDefinitionSite::BlockParameter {
                                                        block: target_block_id,
                                                        position: 0,
                                                    },
                                            },
                                        },
                                        transport: SelectedCasePayloadTransport::Registers {
                                            argument: bool_load,
                                            parameter: bool_param,
                                        },
                                    },
                                    SelectedCasePayloadBinding {
                                        semantic: LegalizedStructuralCasePayload {
                                            field: StructuralFieldId::new(2).unwrap(),
                                            field_byte_offset: 9,
                                            parameter: LegalizedValueDefinition {
                                                value: ValueId::new(60).unwrap(),
                                                scalar_type: closed_i8,
                                                definition_site:
                                                    ValueDefinitionSite::BlockParameter {
                                                        block: target_block_id,
                                                        position: 1,
                                                    },
                                            },
                                        },
                                        transport: SelectedCasePayloadTransport::Registers {
                                            argument: i8_ext,
                                            parameter: i8_param,
                                        },
                                    },
                                    SelectedCasePayloadBinding {
                                        semantic: LegalizedStructuralCasePayload {
                                            field: StructuralFieldId::new(3).unwrap(),
                                            field_byte_offset: 16,
                                            parameter: LegalizedValueDefinition {
                                                value: ValueId::new(61).unwrap(),
                                                scalar_type: closed_u64,
                                                definition_site:
                                                    ValueDefinitionSite::BlockParameter {
                                                        block: target_block_id,
                                                        position: 2,
                                                    },
                                            },
                                        },
                                        transport: SelectedCasePayloadTransport::Registers {
                                            argument: u64_load,
                                            parameter: u64_param,
                                        },
                                    },
                                ],
                                cleanup_actions: Vec::new(),
                            }),
                            work: Vec::new(),
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(target_block_id),
                    instructions: vec![sink_fa, store_bool, store_i8, store_u64],
                    terminator: SelectedTerminator::Return {
                        instruction: ret,
                        psi_return_edge: EdgeId::new(9).unwrap(),
                    },
                },
            ];

            let virtual_registers = vec![
                VirtualRegister {
                    id: bool_param,
                    scalar_type: ScalarType::Boolean,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        source_value: ValueId::new(59).unwrap(),
                        block: SelectedBlockId(2),
                        parameter_index: 0,
                    },
                    definition_site: Some(ValueDefinitionSite::BlockParameter {
                        block: target_block_id,
                        position: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: i8_param,
                    scalar_type: signed8,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        source_value: ValueId::new(60).unwrap(),
                        block: SelectedBlockId(2),
                        parameter_index: 1,
                    },
                    definition_site: Some(ValueDefinitionSite::BlockParameter {
                        block: target_block_id,
                        position: 1,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: u64_param,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        source_value: ValueId::new(61).unwrap(),
                        block: SelectedBlockId(2),
                        parameter_index: 2,
                    },
                    definition_site: Some(ValueDefinitionSite::BlockParameter {
                        block: target_block_id,
                        position: 2,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: bool_addr,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::AbiTransport {
                        instruction: SelectedInstructionId(1),
                        place,
                        byte_offset: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: bool_load,
                    scalar_type: ScalarType::Boolean,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::StructuralObservation {
                        instruction: SelectedInstructionId(2),
                        place,
                        byte_offset: 8,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: i8_addr,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::AbiTransport {
                        instruction: SelectedInstructionId(3),
                        place,
                        byte_offset: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: i8_raw,
                    scalar_type: signed8,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::StructuralObservation {
                        instruction: SelectedInstructionId(4),
                        place,
                        byte_offset: 9,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: i8_ext,
                    scalar_type: signed8,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::AbiTransport {
                        instruction: SelectedInstructionId(5),
                        place,
                        byte_offset: 9,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: u64_addr,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::AbiTransport {
                        instruction: SelectedInstructionId(6),
                        place,
                        byte_offset: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: u64_load,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::StructuralObservation {
                        instruction: SelectedInstructionId(7),
                        place,
                        byte_offset: 16,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: sink_addr,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(9),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];

            let memory_accesses = vec![
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(2),
                    origin: SelectedMemoryAccessOrigin::Edge(edge),
                    place,
                    byte_offset: 8,
                    byte_count: 1,
                    role: SelectedMemoryAccessRole::ReadPlace,
                },
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(4),
                    origin: SelectedMemoryAccessOrigin::Edge(edge),
                    place,
                    byte_offset: 9,
                    byte_count: 1,
                    role: SelectedMemoryAccessRole::ReadPlace,
                },
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(7),
                    origin: SelectedMemoryAccessOrigin::Edge(edge),
                    place,
                    byte_offset: 16,
                    byte_count: 8,
                    role: SelectedMemoryAccessRole::ReadPlace,
                },
            ];

            let function = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: vec![
                        SelectedLocalStorageSlot {
                            id: case_slot,
                            byte_size: 32,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(
                                case_slot,
                            ),
                        },
                        SelectedLocalStorageSlot {
                            id: sink_slot,
                            byte_size: 16,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(
                                sink_slot,
                            ),
                        },
                    ],
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses,
                    boundary_settlements: Vec::new(),
                    virtual_registers,
                }),
                entry_block: SelectedBlockId(0),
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
        };

        // Positive: spilling Boolean (Load8), i8 (Load8 + SignExtendI8), and u64 (Load64)
        // block parameters fed by a Local structural case succeeds on x86-64 and AArch64.
        let base = build_program(false, false);
        for victim in [bool_param, i8_param, u64_param] {
            let spilled = spill_selected_runtime_value(
                &base,
                0,
                victim,
                &environment,
                budget(),
                &dominance(&base),
            )
            .unwrap();
            assign(&environment, &spilled).unwrap();
        }

        // Positive: spilling the incoming payload load register first and then spilling
        // the destination block parameter still succeeds by tracing the local spill reload.
        let arg_spilled = spill_selected_runtime_value(
            &base,
            0,
            bool_load,
            &environment,
            budget(),
            &dominance(&base),
        )
        .unwrap();
        let arg_spilled_dom =
            BlockDominance::of_function(0, &arg_spilled.selected_plan().functions[0]).unwrap();
        let param_after_arg = spill_selected_runtime_value(
            &arg_spilled,
            0,
            bool_param,
            &environment,
            budget(),
            &arg_spilled_dom,
        )
        .unwrap();
        assign(&environment, &param_after_arg).unwrap();

        // Negative twin 1: FrameAddress with an extra clobber outside the target constraint refuses.
        let bad_clobber = build_program(true, false);
        assert_eq!(
            spill_selected_runtime_value(
                &bad_clobber,
                0,
                bool_param,
                &environment,
                budget(),
                &dominance(&bad_clobber),
            )
            .err(),
            Some(RuntimeSpillError::UnsupportedUse)
        );

        // Negative twin 2: Boolean case payload loaded with a mismatched width (Load32) refuses.
        let bad_width = build_program(false, true);
        assert_eq!(
            spill_selected_runtime_value(
                &bad_width,
                0,
                bool_param,
                &environment,
                budget(),
                &dominance(&bad_width),
            )
            .err(),
            Some(RuntimeSpillError::UnsupportedValue)
        );
    }
}

#[test]
fn frame_address_spill_retains_the_initializing_byte_destination() {
    let environment = environment();
    let keys = environment.selected_keys();
    for (kind, key, destination_operand) in [
        (
            SelectedInstructionKind::CopyBytes,
            keys.copy_bytes.unwrap(),
            1,
        ),
        (
            SelectedInstructionKind::VectorCopyBytes,
            keys.vector_copy_bytes.unwrap(),
            1,
        ),
        (
            SelectedInstructionKind::StreamingCopy,
            keys.streaming_copy.unwrap(),
            1,
        ),
        (
            SelectedInstructionKind::ZeroBytes,
            keys.zero_bytes.unwrap(),
            0,
        ),
        (
            SelectedInstructionKind::VectorZeroBytes,
            keys.vector_zero_bytes.unwrap(),
            0,
        ),
    ] {
        check_initializing_byte_destination(kind, key, destination_operand);
    }
}

fn check_initializing_byte_destination(
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    destination_operand: usize,
) {
    let environment = environment();
    let keys = environment.selected_keys();
    let frame_address = keys.frame_address.unwrap();
    let class = environment.constraint(frame_address).unwrap().operands[0].class;
    let operation = OperationId::new(1).unwrap();
    let place = PlaceId::new(1).unwrap();
    let destination_slot = LocalStorageSlotId::Structural { operation, place };
    let source_slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let victim = VirtualRegisterId(0);
    for destination in [true, false] {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let address = body.push(
            SelectedInstructionKind::FrameAddress {
                slot: slot_of(destination_slot),
                byte_offset: 0,
            },
            frame_address,
            &[victim.0],
        );
        body.push(
            SelectedInstructionKind::FrameAddress {
                slot: slot_of(source_slot),
                byte_offset: 0,
            },
            frame_address,
            &[1],
        );
        body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(64),
            },
            keys.materialize_i64,
            &[2],
        );
        let mut operands = if destination_operand == 1 {
            vec![1, victim.0, 2, 3, 4]
        } else {
            vec![victim.0, 2, 3]
        };
        if !destination {
            operands.swap(0, 1);
        }
        let initializer = body.push(kind, key, &operands);
        let late_store = body.push(
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            keys.store.unwrap(),
            &[victim.0, 2],
        );
        let mut registers = (0..4 + destination_operand as u32)
            .map(|register| scratch(register, class, unsigned(64)))
            .collect::<Vec<_>>();
        registers[0].origin = VirtualRegisterOrigin::AbiTransport {
            instruction: address,
            place,
            byte_offset: 0,
        };
        for (operand, &register) in operands.iter().enumerate().skip(2 + destination_operand) {
            registers[register as usize].origin = VirtualRegisterOrigin::InstructionScratch {
                instruction: initializer,
                operand: operand as u16,
            };
        }
        let slots = [destination_slot, source_slot]
            .into_iter()
            .map(|id| SelectedLocalStorageSlot {
                id,
                byte_size: 64,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(id),
            })
            .collect();
        let write = SelectedMemoryAccess {
            instruction: initializer,
            role: SelectedMemoryAccessRole::WritePlace,
            origin: SelectedMemoryAccessOrigin::Operation(operation),
            place,
            byte_offset: 0,
            byte_count: 64,
        };
        let evidence = vec![
            SelectedMemoryAccess {
                instruction: address,
                role: SelectedMemoryAccessRole::AddressLocal {
                    slot: destination_slot,
                },
                ..write
            },
            write,
        ];
        let selected = program(&environment, slots, registers, body, evidence);
        let result = spill_selected_runtime_value(
            &selected,
            0,
            victim,
            &environment,
            budget(),
            &dominance(&selected),
        );
        if !destination {
            assert!(matches!(result, Err(RuntimeSpillError::UnsupportedUse)));
            continue;
        }
        let rewrite = result.unwrap();
        let function = &rewrite.transformed().functions[0];
        assert_eq!(
            function.memory_accesses,
            selected.plan.functions[0].memory_accesses
        );
        let instructions = &function.blocks[0].instructions;
        let rewritten_initializer = instructions
            .iter()
            .find(|instruction| instruction.id == initializer)
            .unwrap();
        let rewritten_store = instructions
            .iter()
            .find(|instruction| instruction.id == late_store)
            .unwrap();
        assert_eq!(
            rewritten_initializer.operands[destination_operand].virtual_register,
            victim
        );
        assert_ne!(rewritten_store.operands[0].virtual_register, victim);
        assign(&environment, &rewrite).unwrap();
    }
}

#[test]
fn batched_local_addresses_keep_their_initializing_stores_and_require_unique_evidence() {
    let environment = environment();
    let keys = environment.selected_keys();
    let frame_address = keys.frame_address.unwrap();
    let class = environment.constraint(frame_address).unwrap().operands[0].class;
    let build = |duplicate_write| {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let mut slots = Vec::new();
        let mut registers = vec![scratch(0, class, unsigned(64))];
        let mut evidence = Vec::new();
        body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(17),
            },
            keys.materialize_i64,
            &[0],
        );
        for register in [1, 2] {
            let operation = OperationId::new(u64::from(register)).unwrap();
            let place = PlaceId::new(u64::from(register)).unwrap();
            let slot = LocalStorageSlotId::Structural { operation, place };
            slots.push(SelectedLocalStorageSlot {
                id: slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            });
            let address = body.push(
                SelectedInstructionKind::FrameAddress {
                    slot: slot_of(slot),
                    byte_offset: 0,
                },
                frame_address,
                &[register],
            );
            registers.push(VirtualRegister {
                id: VirtualRegisterId(register),
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: address,
                    place,
                    byte_offset: 0,
                },
                ..scratch(register, class, unsigned(64))
            });
            let store = body.push(
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[register, 0],
            );
            let write = SelectedMemoryAccess {
                instruction: store,
                origin: SelectedMemoryAccessOrigin::Operation(operation),
                place,
                byte_offset: 0,
                byte_count: 8,
                role: SelectedMemoryAccessRole::WritePlace,
            };
            evidence.push(SelectedMemoryAccess {
                instruction: address,
                role: SelectedMemoryAccessRole::AddressLocal { slot },
                ..write
            });
            evidence.push(write.clone());
            if duplicate_write && register == 1 {
                evidence.push(write);
            }
        }
        for register in [1, 2] {
            body.push(
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[register, 0],
            );
        }
        program(&environment, slots, registers, body, evidence)
    };
    for duplicate_write in [false, true] {
        let selected = build(duplicate_write);
        let function = &selected.plan.functions[0];
        let dominance = BlockDominance::of_function(0, function).unwrap();
        let result = super::runtime_rematerialization::rewrite::rematerialize_local_batch(
            &selected,
            0,
            [VirtualRegisterId(1), VirtualRegisterId(2)].into_iter(),
            &environment,
            budget(),
            &dominance,
        );
        if duplicate_write {
            assert!(result.is_none());
            continue;
        }
        let (rewrite, victims) = result.unwrap();
        assert_eq!(victims, [VirtualRegisterId(1), VirtualRegisterId(2)]);
        let rewritten = &rewrite.transformed().functions[0];
        assert_eq!(rewritten.memory_accesses, function.memory_accesses);
        let instructions = &rewritten.blocks[0].instructions;
        assert_eq!(&instructions[..5], &function.blocks[0].instructions[..5]);
        for (i, register) in [1, 2].into_iter().enumerate() {
            let address = &instructions[5 + i * 2];
            let store = &instructions[6 + i * 2];
            assert_eq!(
                address.kind,
                function.blocks[0].instructions[register * 2 - 1].kind
            );
            assert_eq!(store.id, function.blocks[0].instructions[5 + i].id);
            assert_eq!(
                address.operands[0].virtual_register,
                store.operands[0].virtual_register
            );
            assert_ne!(
                store.operands[0].virtual_register,
                VirtualRegisterId(register as u32)
            );
        }
        assign(&environment, &rewrite).unwrap();
    }
}

#[test]
fn batched_local_addresses_admit_bounded_headroom_and_skip_duplicates() {
    let environment = environment();
    let keys = environment.selected_keys();
    let frame_address = keys.frame_address.unwrap();
    let class = environment.constraint(frame_address).unwrap().operands[0].class;
    let mut body = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    let mut slots = Vec::new();
    let mut registers = vec![scratch(0, class, unsigned(64))];
    let mut evidence = Vec::new();
    body.push(
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(7),
        },
        keys.materialize_i64,
        &[0],
    );
    for register in 1..=4u32 {
        let operation = OperationId::new(u64::from(register)).unwrap();
        let place = PlaceId::new(u64::from(register)).unwrap();
        let slot = LocalStorageSlotId::Structural { operation, place };
        slots.push(SelectedLocalStorageSlot {
            id: slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        });
        let address = body.push(
            SelectedInstructionKind::FrameAddress {
                slot: slot_of(slot),
                byte_offset: 0,
            },
            frame_address,
            &[register],
        );
        registers.push(VirtualRegister {
            id: VirtualRegisterId(register),
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: address,
                place,
                byte_offset: 0,
            },
            ..scratch(register, class, unsigned(64))
        });
        let store = body.push(
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            keys.store.unwrap(),
            &[register, 0],
        );
        let write = SelectedMemoryAccess {
            instruction: store,
            origin: SelectedMemoryAccessOrigin::Operation(operation),
            place,
            byte_offset: 0,
            byte_count: 8,
            role: SelectedMemoryAccessRole::WritePlace,
        };
        evidence.push(SelectedMemoryAccess {
            instruction: address,
            role: SelectedMemoryAccessRole::AddressLocal { slot },
            ..write
        });
        evidence.push(write);
    }
    for register in 1..=4u32 {
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            keys.store.unwrap(),
            &[register, 0],
        );
    }
    let selected = program(&environment, slots, registers, body, evidence);
    let function = &selected.plan.functions[0];
    let dominance = BlockDominance::of_function(0, function).unwrap();
    // Primary failing set is [v1, v2]; headroom offers [v2 (duplicate), v0 (non-FrameAddress), v3, v4]
    // with max_headroom = 1, so exactly v3 is admitted alongside v1 and v2 while v4 stays untouched.
    let (rewrite, victims) =
        super::runtime_rematerialization::rewrite::rematerialize_local_batch_with_headroom(
            &selected,
            0,
            [VirtualRegisterId(1), VirtualRegisterId(2)].into_iter(),
            [
                VirtualRegisterId(2),
                VirtualRegisterId(0),
                VirtualRegisterId(3),
                VirtualRegisterId(4),
            ]
            .into_iter(),
            1,
            &environment,
            budget(),
            &dominance,
        )
        .expect("batch with headroom must admit primary + 1 headroom address");
    assert_eq!(
        victims,
        [
            VirtualRegisterId(1),
            VirtualRegisterId(2),
            VirtualRegisterId(3),
        ]
    );
    assign(&environment, &rewrite).unwrap();
}

#[test]
fn block_parameter_spill_elides_self_passing_back_edge_reload_and_store() {
    use operation_evidence::provenance::ValueDefinitionSite;
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId,
        SelectedBlockOrigin, SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionPlan, SelectedInstructionProvenance,
        SelectedOperand, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
        SelectedValueBinding, SelectedValueTransport,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
    use target_vocabulary::ValueBinding;

    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let environment = register_environment::baseline_target_register_environment(target)
            .expect("target environment");
        let keys = environment.selected_keys();
        let copy_row = environment.constraint(keys.copy_i64).unwrap();
        let gpr_class = copy_row.operands[0].class;
        let mat_row = environment.constraint(keys.materialize_i64).unwrap();
        let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
        let br_row = environment.constraint(keys.conditional_branch).unwrap();

        let make_inst = |id: u32,
                         kind: SelectedInstructionKind,
                         row: &register_model::RegisterInstructionConstraint,
                         regs: &[VirtualRegisterId]| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: row.key,
                operands: (row
                    .operands
                    .iter()
                    .zip(regs)
                    .map(|(op, &vr)| SelectedOperand {
                        operand: op.operand,
                        access: op.access,
                        class: op.class,
                        virtual_register: vr,
                        fixed_view: op.fixed_view,
                        tied_to: op.tied_to,
                        early_clobber: op.early_clobber,
                    })
                    .collect::<Vec<_>>())
                .into(),
                implicit_uses: (row.implicit_uses.as_slice()).into(),
                implicit_defs: (row.implicit_defs.as_slice()).into(),
                clobbers: (row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        let v_init = VirtualRegisterId(0);
        let v_init_copy = VirtualRegisterId(1);
        let v_param = VirtualRegisterId(2);
        let v_use = VirtualRegisterId(3);
        let v_snap = VirtualRegisterId(4);
        let v_back = VirtualRegisterId(5);

        let build_loop = |unchanged_back_edge: bool| -> SelectedProgram {
            let b0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![make_inst(
                    0,
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(42),
                    },
                    mat_row,
                    &[v_init],
                )],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(
                        1,
                        SelectedInstructionKind::Jump,
                        environment.constraint(keys.jump).unwrap(),
                        &[],
                    ),
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: ValueId::new(1).unwrap(),
                                parameter: ValueId::new(2).unwrap(),
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Unused,
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let b1 = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(1).unwrap(),
                    target: BlockId::new(2).unwrap(),
                },
                instructions: vec![make_inst(
                    2,
                    SelectedInstructionKind::CopyI64,
                    copy_row,
                    &[v_init, v_init_copy],
                )],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(
                        3,
                        SelectedInstructionKind::Jump,
                        environment.constraint(keys.jump).unwrap(),
                        &[],
                    ),
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::EdgeTransferContinuation,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: ValueId::new(1).unwrap(),
                                parameter: ValueId::new(2).unwrap(),
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: v_init_copy,
                                parameter: v_param,
                            },
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let b2 = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![
                    make_inst(
                        4,
                        SelectedInstructionKind::CopyI64,
                        copy_row,
                        &[v_param, v_use],
                    ),
                    make_inst(
                        10,
                        SelectedInstructionKind::CompareI64Zero,
                        cmp_row,
                        &[v_use],
                    ),
                ],
                terminator: SelectedTerminator::ConditionalBranchZero {
                    instruction: make_inst(
                        5,
                        SelectedInstructionKind::ConditionalBranchZero,
                        br_row,
                        &[],
                    ),
                    when_zero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(3).unwrap()),
                        block: SelectedBlockId(4),
                        source_target: BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_nonzero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: if unchanged_back_edge {
                                    ValueId::new(2).unwrap()
                                } else {
                                    ValueId::new(5).unwrap()
                                },
                                parameter: ValueId::new(2).unwrap(),
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Unused,
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let back_instructions = if unchanged_back_edge {
                // 2-step edge-transfer copy chain: v_snap = CopyI64(v_param); v_back = CopyI64(v_snap)
                vec![
                    make_inst(
                        6,
                        SelectedInstructionKind::CopyI64,
                        copy_row,
                        &[v_param, v_snap],
                    ),
                    make_inst(
                        7,
                        SelectedInstructionKind::CopyI64,
                        copy_row,
                        &[v_snap, v_back],
                    ),
                ]
            } else {
                vec![make_inst(
                    7,
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(99),
                    },
                    mat_row,
                    &[v_back],
                )]
            };
            let b3 = SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(2).unwrap(),
                    target: BlockId::new(2).unwrap(),
                },
                instructions: back_instructions,
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(
                        8,
                        SelectedInstructionKind::Jump,
                        environment.constraint(keys.jump).unwrap(),
                        &[],
                    ),
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::EdgeTransferContinuation,
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: if unchanged_back_edge {
                                    ValueId::new(2).unwrap()
                                } else {
                                    ValueId::new(5).unwrap()
                                },
                                parameter: ValueId::new(2).unwrap(),
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: v_back,
                                parameter: v_param,
                            },
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let b4 = SelectedBlock {
                id: SelectedBlockId(4),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: make_inst(
                        9,
                        SelectedInstructionKind::ReturnUnit,
                        environment.constraint(keys.return_unit).unwrap(),
                        &[],
                    ),
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            };
            let virtual_registers = vec![
                VirtualRegister {
                    id: v_init,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_init_copy,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_param,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        source_value: ValueId::new(2).unwrap(),
                        block: SelectedBlockId(2),
                        parameter_index: 0,
                    },
                    definition_site: Some(ValueDefinitionSite::BlockParameter {
                        block: BlockId::new(2).unwrap(),
                        position: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_use,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(4),
                        source_value: ValueId::new(3).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(2).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_snap,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(6),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::BlockParameter {
                        block: BlockId::new(2).unwrap(),
                        position: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_back,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(7),
                        source_value: if unchanged_back_edge {
                            ValueId::new(2).unwrap()
                        } else {
                            ValueId::new(5).unwrap()
                        },
                    },
                    definition_site: if unchanged_back_edge {
                        Some(ValueDefinitionSite::BlockParameter {
                            block: BlockId::new(2).unwrap(),
                            position: 0,
                        })
                    } else {
                        Some(ValueDefinitionSite::Node {
                            block: BlockId::new(2).unwrap(),
                            node: 1,
                        })
                    },
                    entry_fixed_view: None,
                },
            ];
            let function = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![b0, b1, b2, b3, b4].into(),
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
        };

        // Positive: unchanged back-edge (`v_param -> v_snap -> v_back -> v_param`) elides
        // the reload+copy+store on B3 while keeping the pre-header store on B1 and reload on B2.
        let unchanged = build_loop(true);
        let spilled = spill_selected_runtime_value(
            &unchanged,
            0,
            v_param,
            &environment,
            budget(),
            &dominance(&unchanged),
        )
        .expect("unchanged back-edge block parameter spill succeeds");
        assign(&environment, &spilled).expect("allocation succeeds after back-edge spill elision");

        let func = &spilled.transformed().functions[0];
        let spill_slot = FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register: v_param });
        assert!(
            func.blocks[1].instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Store64 { slot, .. } if slot == spill_slot
            )),
            "pre-header B1 must still initialize the spill slot"
        );
        assert!(
            func.blocks[3].instructions.is_empty(),
            "unchanged back-edge B3 must emit zero copy/reload/store instructions, got {:?}",
            func.blocks[3].instructions
        );
        let SelectedTerminator::Jump { successor, .. } = &func.blocks[3].terminator else {
            panic!("expected Jump terminator on B3");
        };
        assert_eq!(
            successor.bindings[0].transport,
            SelectedValueTransport::Registers {
                argument: v_param,
                parameter: v_param,
            }
        );

        // Negative twin: a back-edge passing a new value still emits a Store64 on B3.
        let modified = build_loop(false);
        let spilled_mod = spill_selected_runtime_value(
            &modified,
            0,
            v_param,
            &environment,
            budget(),
            &dominance(&modified),
        )
        .expect("modified back-edge block parameter spill succeeds");
        assign(&environment, &spilled_mod).expect("allocation succeeds on modified back-edge");
        let mod_func = &spilled_mod.transformed().functions[0];
        assert!(
            mod_func.blocks[3].instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Store64 { slot, .. } if slot == spill_slot
            )),
            "modified back-edge B3 must still store the updated value into the spill slot"
        );

        // B0 can also branch directly to B2, bypassing the B1 transfer.
        // Only B2 can store the chosen value. The B3 copy chain must now
        // deliver a real argument to the next iteration's entry store.
        let mut branched = build_loop(true);
        let entry = &mut Arc::make_mut(&mut branched.plan).functions[0].blocks[0];
        let SelectedTerminator::Jump { successor, .. } = &entry.terminator else {
            unreachable!();
        };
        let mut direct = successor.clone();
        direct.psi_edge = Some(EdgeId::new(5).unwrap());
        direct.block = SelectedBlockId(2);
        direct.bindings[0].transport = SelectedValueTransport::Registers {
            argument: v_init,
            parameter: v_param,
        };
        entry.instructions.push(make_inst(
            11,
            SelectedInstructionKind::CompareI64Zero,
            cmp_row,
            &[v_init],
        ));
        entry.terminator = SelectedTerminator::ConditionalBranchZero {
            instruction: make_inst(
                1,
                SelectedInstructionKind::ConditionalBranchZero,
                br_row,
                &[],
            ),
            when_zero: direct,
            when_nonzero: successor.clone(),
        };
        let spill = |program: &SelectedProgram| {
            spill_selected_runtime_value(
                program,
                0,
                v_param,
                &environment,
                budget(),
                &dominance(program),
            )
        };
        let spilled = spill(&branched).expect("spill parameter after conditional transfer");
        assign(&environment, &spilled).expect("allocate after conditional parameter spill");
        let blocks = &spilled.transformed().functions[0].blocks;
        let stores: Vec<_> = blocks.iter().flat_map(|block| block.instructions.iter())
            .filter(|inst| matches!(inst.kind, SelectedInstructionKind::Store64 { slot, .. } if slot == spill_slot))
            .collect();
        assert_eq!(stores, [&blocks[2].instructions[0]]);
        assert!(stores[0].operands.iter().any(|op| op.virtual_register == v_param && op.access == RegisterOperandAccess::Use));
        assert!(
            blocks[3]
                .instructions
                .iter()
                .any(|inst| inst.id == SelectedInstructionId(7))
        );

        let entry = &mut Arc::make_mut(&mut branched.plan).functions[0].blocks[0];
        let SelectedTerminator::ConditionalBranchZero { when_zero, .. } = &mut entry.terminator
        else {
            unreachable!();
        };
        when_zero.bindings[0].transport = SelectedValueTransport::Unused;
        assert!(matches!(
            spill(&branched),
            Err(RuntimeSpillError::UnsupportedUse)
        ));
    }
}

#[test]
fn x86_frame_address_alignment_1_rematerializes_across_live_flags_while_overaligned_rejects() {
    let environment = environment();
    let keys = environment.selected_keys();
    let gpr_class = environment
        .constraint(keys.materialize_i64)
        .unwrap()
        .operands[0]
        .class;
    let op = OperationId::new(1).unwrap();
    let place = PlaceId::new(1).unwrap();
    let slot = LocalStorageSlotId::Structural {
        operation: op,
        place,
    };

    let build = |alignment: u16| -> SelectedProgram {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let fa_id = body.push(
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            keys.frame_address.unwrap(),
            &[0],
        );
        body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(42),
            },
            keys.materialize_i64,
            &[1],
        );
        body.push(
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(0),
            },
            keys.compare_i64_immediate,
            &[1],
        );
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            keys.store.unwrap(),
            &[0, 1],
        );
        body.push(
            SelectedInstructionKind::MaterializeBooleanEqual,
            keys.materialize_boolean,
            &[2],
        );
        let registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: fa_id,
                    place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(1, gpr_class, unsigned(64)),
            scratch(2, gpr_class, unsigned(64)),
        ];
        let accesses = vec![SelectedMemoryAccess {
            instruction: fa_id,
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap()),
            place,
            byte_offset: 0,
            byte_count: 8,
            role: SelectedMemoryAccessRole::AddressLocal { slot },
        }];
        program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 32,
                alignment,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            }],
            registers,
            body,
            accesses,
        )
    };

    // Positive: alignment <= 16 encodes as `lea` (`alignment_bytes == 1`) without clobbering RFLAGS.
    let aligned_8 = build(8);
    assert!(
        rematerialize_selected_runtime_value(
            &aligned_8,
            0,
            VirtualRegisterId(0),
            &environment,
            budget(),
            &dominance(&aligned_8),
        )
        .is_ok(),
        "alignment <= 16 FrameAddress on x86_64 must rematerialize across live RFLAGS"
    );

    // Negative twin: alignment > 16 emits alignment arithmetic that clobbers RFLAGS, so it rejects.
    let overaligned_32 = build(32);
    assert_eq!(
        rematerialize_selected_runtime_value(
            &overaligned_32,
            0,
            VirtualRegisterId(0),
            &environment,
            budget(),
            &dominance(&overaligned_32),
        )
        .err(),
        Some(RuntimeRematerializationError::UnsupportedUse)
    );
}

#[test]
fn entry_result_pointer_tracks_its_surviving_spill_instruction() {
    let environment = environment();
    let keys = environment.selected_keys();
    let class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let place = PlaceId::new(1).unwrap();
    let pointer = VirtualRegisterId(0);
    let slot = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(1),
    };
    let view = environment.physical().model().view_named("rdi").unwrap().id;
    for keep_copy in [false, true] {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let copy = body.push(SelectedInstructionKind::CopyI64, keys.copy_i64, &[0, 1]);
        let direct_store = SelectedInstructionKind::Store64 {
            slot: slot_of(slot),
            byte_offset: 0,
        };
        let store = body.push(direct_store, keys.store64.unwrap(), &[1, 2]);
        let output = |id, instruction| VirtualRegister {
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand: 1,
            },
            ..scratch(id, class, unsigned(64))
        };
        let transport = |instruction| VirtualRegisterOrigin::AbiTransport {
            instruction,
            place,
            byte_offset: 0,
        };
        let mut registers = vec![
            VirtualRegister {
                origin: transport(copy),
                entry_fixed_view: Some(view),
                ..scratch(0, class, unsigned(64))
            },
            output(1, copy),
            output(2, store),
        ];
        // A second use of the copy's destination keeps its instruction live.
        if keep_copy {
            let other = body.push(SelectedInstructionKind::CopyI64, keys.copy_i64, &[1, 3]);
            registers.push(output(3, other));
        }
        let mut selected = program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            }],
            registers,
            body,
            Vec::new(),
        );
        let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
        Arc::make_mut(&mut function.contracts).structural =
            Some(target_vocabulary::LegalizedStructuralContract {
                result: Some(terminal_psi::StructuralResultDeclaration {
                    place,
                    structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    reference_sources: Vec::new(),
                }),
                structural_types: Default::default(),
                parameters: Vec::new(),
                structural_places: Vec::new(),
                entry_claims: Vec::new(),
                block_entry_claims: Vec::new(),
                published_service_ceiling: Vec::new(),
            });
        selected_instructions::verify_selected_function_invariants(function).unwrap();
        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            pointer,
            &environment,
            budget(),
            &dominance(&selected),
        )
        .unwrap();
        let result = &spilled.transformed().functions[0];
        selected_instructions::verify_selected_function_invariants(result).unwrap();
        let instructions = &result.blocks[0].instructions;
        assert_eq!(instructions.iter().any(|inst| inst.id == copy), keep_copy);
        let entry = result.virtual_register(pointer).unwrap();
        assert!(result.is_entry_register(entry));
        assert_eq!(entry.entry_fixed_view, Some(view));
        let anchor = if keep_copy {
            copy
        } else {
            let [direct] = instructions.as_slice() else {
                panic!("expected one direct entry store: {instructions:?}")
            };
            assert_eq!(direct.operands[0].virtual_register, pointer);
            assert_eq!(direct.kind, direct_store);
            direct.id
        };
        assert_eq!(entry.origin, transport(anchor));
        assign(&environment, &spilled).unwrap();
    }
}

#[test]
fn direction_a_same_slot_elision_preserves_other_surviving_origin() {
    let environment = environment();
    let keys = environment.selected_keys();
    let class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let place = PlaceId::new(1).unwrap();
    let victim = VirtualRegisterId(0);
    let slot = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(1),
    };
    let view = environment.physical().model().view_named("rdi").unwrap().id;
    for anchor_to_copy in [false, true] {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let copy = body.push(SelectedInstructionKind::CopyI64, keys.copy_i64, &[0, 1]);
        let store = body.push(
            SelectedInstructionKind::Store64 {
                slot: slot_of(slot),
                byte_offset: 0,
            },
            keys.store64.unwrap(),
            &[1, 2],
        );
        let use_other = body.push(SelectedInstructionKind::CopyI64, keys.copy_i64, &[3, 4]);
        let other_anchor = if anchor_to_copy { copy } else { use_other };
        let registers = vec![
            VirtualRegister {
                id: victim,
                scalar_type: unsigned(64),
                class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: Some(
                    operation_evidence::provenance::ValueDefinitionSite::FunctionParameter(0),
                ),
                entry_fixed_view: None,
            },
            VirtualRegister {
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: copy,
                    operand: 1,
                },
                ..scratch(1, class, unsigned(64))
            },
            VirtualRegister {
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: store,
                    operand: 1,
                },
                ..scratch(2, class, unsigned(64))
            },
            // When `anchor_to_copy` is true, this surviving entry_fixed_view AbiTransport
            // register anchors to `copy` (in `victim`'s Direction A elision chain).
            VirtualRegister {
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: other_anchor,
                    place,
                    byte_offset: 0,
                },
                entry_fixed_view: Some(view),
                ..scratch(3, class, unsigned(64))
            },
            VirtualRegister {
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: use_other,
                    operand: 1,
                },
                ..scratch(4, class, unsigned(64))
            },
        ];
        let selected = program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            }],
            registers,
            body,
            Vec::new(),
        );
        selected_instructions::verify_selected_function_invariants(&selected.plan.functions[0])
            .unwrap();
        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            victim,
            &environment,
            budget(),
            &dominance(&selected),
        )
        .unwrap();
        let result = &spilled.transformed().functions[0];
        selected_instructions::verify_selected_function_invariants(result).unwrap();
        assert_eq!(
            result.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.id == copy),
            anchor_to_copy,
            "Direction A must elide unanchored copy and preserve copy anchored by another surviving register"
        );
        assign(&environment, &spilled).unwrap();
    }
}

#[test]
fn direction_b_backward_load_chain_and_self_copy_chain_preserve_other_surviving_origins() {
    use operation_evidence::provenance::ValueDefinitionSite;
    use selected_instructions::{
        FrameStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedOperand, SelectedSuccessor, SelectedSuccessorRole,
        SelectedTerminator, SelectedValueBinding, SelectedValueTransport,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
    use target_vocabulary::ValueBinding;

    let environment = environment();
    let keys = environment.selected_keys();
    let copy_row = environment.constraint(keys.copy_i64).unwrap();
    let load_frame_row = environment.constraint(keys.load64_frame.unwrap()).unwrap();
    let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
    let br_row = environment.constraint(keys.conditional_branch).unwrap();
    let jump_row = environment.constraint(keys.jump).unwrap();
    let ret_row = environment.constraint(keys.return_unit).unwrap();
    let gpr_class = copy_row.operands[0].class;
    let view_b = environment.physical().model().view_named("rdi").unwrap().id;
    let view_self = environment.physical().model().view_named("rsi").unwrap().id;
    let place = PlaceId::new(1).unwrap();
    let make_inst = |id: u32,
                     kind: SelectedInstructionKind,
                     row: &register_model::RegisterInstructionConstraint,
                     regs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: row.key,
        operands: (row
            .operands
            .iter()
            .zip(regs)
            .map(|(op, &vr)| SelectedOperand {
                operand: op.operand,
                access: op.access,
                class: op.class,
                virtual_register: vr,
                fixed_view: op.fixed_view,
                tied_to: op.tied_to,
                early_clobber: op.early_clobber,
            })
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let slot_reuse = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(99),
    };
    let v_entry_load = VirtualRegisterId(0);
    let v_entry_arg = VirtualRegisterId(1);
    let v_param = VirtualRegisterId(2);
    let v_use = VirtualRegisterId(3);
    let v_snap = VirtualRegisterId(4);
    let v_back = VirtualRegisterId(5);
    let v_other_b = VirtualRegisterId(6);
    let v_other_self = VirtualRegisterId(7);
    let v_sink_b = VirtualRegisterId(8);
    let v_sink_self = VirtualRegisterId(9);
    let v_init_src = VirtualRegisterId(10);

    // Block 0: entry block with Direction B load+copy chain feeding v_param.
    // `v_other_b` (entry_fixed_view AbiTransport) anchors to inst 0 (Load64Frame).
    // `v_other_self` (entry_fixed_view AbiTransport) anchors to inst 5 (pure_self_copy_chain CopyI64).
    let b0 = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: vec![
            make_inst(
                0,
                SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(slot_reuse),
                    byte_offset: 0,
                },
                load_frame_row,
                &[v_entry_load],
            ),
            make_inst(
                1,
                SelectedInstructionKind::CopyI64,
                copy_row,
                &[v_entry_load, v_entry_arg],
            ),
            make_inst(
                12,
                SelectedInstructionKind::CopyI64,
                copy_row,
                &[v_init_src, v_init_src],
            ),
        ],
        terminator: SelectedTerminator::Jump {
            instruction: make_inst(2, SelectedInstructionKind::Jump, jump_row, &[]),
            successor: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(1).unwrap()),
                block: SelectedBlockId(1),
                source_target: BlockId::new(2).unwrap(),
                bindings: vec![SelectedValueBinding {
                    semantic: ValueBinding {
                        argument: ValueId::new(1).unwrap(),
                        parameter: ValueId::new(2).unwrap(),
                        scalar_type: unsigned(64),
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: v_entry_arg,
                        parameter: v_param,
                    },
                }],
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    };
    let b1 = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: vec![
            make_inst(
                3,
                SelectedInstructionKind::CopyI64,
                copy_row,
                &[v_param, v_use],
            ),
            make_inst(
                4,
                SelectedInstructionKind::CompareI64Zero,
                cmp_row,
                &[v_use],
            ),
        ],
        terminator: SelectedTerminator::ConditionalBranchZero {
            instruction: make_inst(
                11,
                SelectedInstructionKind::ConditionalBranchZero,
                br_row,
                &[],
            ),
            when_zero: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(3).unwrap()),
                block: SelectedBlockId(3),
                source_target: BlockId::new(3).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            when_nonzero: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(2).unwrap()),
                block: SelectedBlockId(2),
                source_target: BlockId::new(2).unwrap(),
                bindings: vec![SelectedValueBinding {
                    semantic: ValueBinding {
                        argument: ValueId::new(2).unwrap(),
                        parameter: ValueId::new(2).unwrap(),
                        scalar_type: unsigned(64),
                    },
                    transport: SelectedValueTransport::Unused,
                }],
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    };
    // Back-edge transfer block containing a pure_self_copy_chain (inst 5 -> inst 6).
    let b2 = SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::EdgeTransfer {
            edge: EdgeId::new(2).unwrap(),
            target: BlockId::new(2).unwrap(),
        },
        instructions: vec![
            make_inst(
                5,
                SelectedInstructionKind::CopyI64,
                copy_row,
                &[v_param, v_snap],
            ),
            make_inst(
                6,
                SelectedInstructionKind::CopyI64,
                copy_row,
                &[v_snap, v_back],
            ),
        ],
        terminator: SelectedTerminator::Jump {
            instruction: make_inst(7, SelectedInstructionKind::Jump, jump_row, &[]),
            successor: SelectedSuccessor {
                role: SelectedSuccessorRole::EdgeTransferContinuation,
                psi_edge: Some(EdgeId::new(2).unwrap()),
                block: SelectedBlockId(1),
                source_target: BlockId::new(2).unwrap(),
                bindings: vec![SelectedValueBinding {
                    semantic: ValueBinding {
                        argument: ValueId::new(2).unwrap(),
                        parameter: ValueId::new(2).unwrap(),
                        scalar_type: unsigned(64),
                    },
                    transport: SelectedValueTransport::Registers {
                        argument: v_back,
                        parameter: v_param,
                    },
                }],
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    };
    let b3 = SelectedBlock {
        id: SelectedBlockId(3),
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: vec![
            make_inst(
                8,
                SelectedInstructionKind::CopyI64,
                copy_row,
                &[v_other_b, v_sink_b],
            ),
            make_inst(
                9,
                SelectedInstructionKind::CopyI64,
                copy_row,
                &[v_other_self, v_sink_self],
            ),
        ],
        terminator: SelectedTerminator::Return {
            instruction: make_inst(10, SelectedInstructionKind::ReturnUnit, ret_row, &[]),
            psi_return_edge: EdgeId::new(4).unwrap(),
        },
    };
    let contracts = SelectedFunctionContracts {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: target_vocabulary::TerminalPsiProvenance::default(),
        structural: None,
        structural_block_parameters: Vec::new(),
        local_storage_slots: vec![SelectedLocalStorageSlot {
            id: slot_reuse,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot_reuse),
        }],
        outgoing_arguments: Vec::new(),
        calls: Vec::new(),
        normalized_foreign_calls: Vec::new(),
        memory_accesses: Vec::new(),
        boundary_settlements: Vec::new(),
        virtual_registers: vec![
            VirtualRegister {
                id: v_entry_load,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: Some(ValueDefinitionSite::Node {
                    block: BlockId::new(1).unwrap(),
                    node: 0,
                }),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_entry_arg,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: Some(ValueDefinitionSite::Node {
                    block: BlockId::new(1).unwrap(),
                    node: 1,
                }),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_param,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::BlockParameter {
                    block: SelectedBlockId(1),
                    parameter_index: 0,
                    source_value: ValueId::new(2).unwrap(),
                },
                definition_site: Some(ValueDefinitionSite::BlockParameter {
                    block: BlockId::new(2).unwrap(),
                    position: 0,
                }),
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_use,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(3).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_snap,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(5),
                    source_value: ValueId::new(2).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_back,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(6),
                    source_value: ValueId::new(2).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_other_b,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(0),
                    place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: Some(view_b),
            },
            VirtualRegister {
                id: v_other_self,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(5),
                    place,
                    byte_offset: 8,
                },
                definition_site: None,
                entry_fixed_view: Some(view_self),
            },
            VirtualRegister {
                id: v_sink_b,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(8),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_sink_self,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(9),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_init_src,
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ],
    };
    let function = selected_instructions::SelectedFunction {
        contracts: Arc::new(contracts),
        entry_block: SelectedBlockId(0),
        blocks: vec![b0, b1, b2, b3].into(),
    };
    selected_instructions::verify_selected_function_invariants(&function).unwrap();
    let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
    plan.target = NativeTarget::linux_x64();
    plan.entry = function.machine;
    plan.functions = vec![function].into();
    let selected = selected_instructions::SelectedProgram {
        work_schedule: plan.work_schedule,
        plan: Arc::new(plan),
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([9; 32]),
    };

    let spilled = spill_selected_runtime_value(
        &selected,
        0,
        v_param,
        &environment,
        budget(),
        &dominance(&selected),
    )
    .unwrap();
    let result = &spilled.transformed().functions[0];
    selected_instructions::verify_selected_function_invariants(result).unwrap();
    assert!(
        result.blocks[0]
            .instructions
            .iter()
            .any(|inst| inst.id == SelectedInstructionId(0)),
        "Direction B elision must preserve Load64Frame anchored by another surviving register"
    );
    assert!(
        result.blocks[2]
            .instructions
            .iter()
            .any(|inst| inst.id == SelectedInstructionId(5)),
        "pure_self_copy_chain must preserve CopyI64 anchored by another surviving register"
    );
    assign(&environment, &spilled).unwrap();
}

#[test]
fn spill_coalesces_into_store64_target_slot_and_elides_same_slot_copy() {
    use operation_evidence::provenance::ValueDefinitionSite;
    use register_model::RegisterInstructionConstraint;
    use selected_instructions::{
        SelectedBlockOrigin, SelectedInstructionProvenance, SelectedLocalStorageSlot,
        SelectedOperand, SelectedSuccessorRole, SelectedValueBinding, SelectedValueTransport,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
    use target_vocabulary::ValueBinding;

    for target in [NativeTarget::macos_x64(), NativeTarget::macos_arm64()] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let copy_row = environment.constraint(keys.copy_i64).unwrap();
        let mat_row = environment.constraint(keys.materialize_i64).unwrap();
        let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
        let br_row = environment.constraint(keys.conditional_branch).unwrap();
        let store64_row = environment.constraint(keys.store64.unwrap()).unwrap();
        let load64_frame_row = environment.constraint(keys.load64_frame.unwrap()).unwrap();
        let gpr_class = copy_row.operands[0].class;

        let make_inst = |id: u32,
                         kind: SelectedInstructionKind,
                         row: &RegisterInstructionConstraint,
                         vregs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: row.key,
            operands: (row
                .operands
                .iter()
                .zip(vregs.iter().copied())
                .map(|(op, virtual_register)| SelectedOperand {
                    operand: op.operand,
                    access: op.access,
                    class: op.class,
                    fixed_view: op.fixed_view,
                    tied_to: op.tied_to,
                    early_clobber: op.early_clobber,
                    virtual_register,
                })
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        // Pre-populate two existing spill slots: `slot_other` (index 0, unused)
        // followed by `slot_target` (index 1, holding a loop-carried parameter).
        // When `v_next` feeds `Store64(v_next, slot_target)` on B3, affinity-first
        // coalescing must pick `slot_target` (not `slot_other`) and elide B3's
        // redundant reload+store when `slot_target` is dead at `v_next`'s definition.
        let v_other_owner = VirtualRegisterId(0);
        let v_target_owner = VirtualRegisterId(1);
        let v_next = VirtualRegisterId(2);
        let v_read = VirtualRegisterId(3);
        let v_init_scratch = VirtualRegisterId(4);
        let v_back_scratch = VirtualRegisterId(5);
        let v_late_read = VirtualRegisterId(6);
        let slot_other = LocalStorageSlotId::Spill {
            register: v_other_owner,
        };
        let slot_target = LocalStorageSlotId::Spill {
            register: v_target_owner,
        };

        let build = |overlap_target_after_def: bool| -> SelectedProgram {
            let b0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    make_inst(
                        0,
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(1),
                        },
                        mat_row,
                        &[v_target_owner],
                    ),
                    make_inst(
                        1,
                        SelectedInstructionKind::Store64 {
                            slot: FrameStorageSlotId::Local(slot_target),
                            byte_offset: 0,
                        },
                        store64_row,
                        &[v_target_owner, v_init_scratch],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(
                        2,
                        SelectedInstructionKind::Jump,
                        environment.constraint(keys.jump).unwrap(),
                        &[],
                    ),
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let mut b1_insts = vec![
                make_inst(
                    3,
                    SelectedInstructionKind::Load64Frame {
                        slot: FrameStorageSlotId::Local(slot_target),
                        byte_offset: 0,
                    },
                    load64_frame_row,
                    &[v_read],
                ),
                make_inst(
                    4,
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(99),
                    },
                    mat_row,
                    &[v_next],
                ),
            ];
            if overlap_target_after_def {
                b1_insts.push(make_inst(
                    5,
                    SelectedInstructionKind::Load64Frame {
                        slot: FrameStorageSlotId::Local(slot_target),
                        byte_offset: 0,
                    },
                    load64_frame_row,
                    &[v_late_read],
                ));
                b1_insts.push(make_inst(
                    6,
                    SelectedInstructionKind::CompareI64Zero,
                    cmp_row,
                    &[v_late_read],
                ));
            } else {
                b1_insts.push(make_inst(
                    6,
                    SelectedInstructionKind::CompareI64Zero,
                    cmp_row,
                    &[v_read],
                ));
            }
            let b1 = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: b1_insts,
                terminator: SelectedTerminator::ConditionalBranchZero {
                    instruction: make_inst(
                        7,
                        SelectedInstructionKind::ConditionalBranchZero,
                        br_row,
                        &[],
                    ),
                    when_zero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(3).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_nonzero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let b2 = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(2).unwrap(),
                    target: BlockId::new(2).unwrap(),
                },
                instructions: vec![make_inst(
                    8,
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(slot_target),
                        byte_offset: 0,
                    },
                    store64_row,
                    &[v_next, v_back_scratch],
                )],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(
                        9,
                        SelectedInstructionKind::Jump,
                        environment.constraint(keys.jump).unwrap(),
                        &[],
                    ),
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::EdgeTransferContinuation,
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: ValueId::new(2).unwrap(),
                                parameter: ValueId::new(2).unwrap(),
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Unused,
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let b3 = SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: make_inst(
                        10,
                        SelectedInstructionKind::ReturnUnit,
                        environment.constraint(keys.return_unit).unwrap(),
                        &[],
                    ),
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            };
            let mut virtual_registers = vec![
                VirtualRegister {
                    id: v_other_owner,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(99),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_target_owner,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_next,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(4),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(2).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_read,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(3),
                        source_value: ValueId::new(3).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(2).unwrap(),
                        node: 1,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_init_scratch,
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
                    id: v_back_scratch,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(8),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];
            if overlap_target_after_def {
                virtual_registers.push(VirtualRegister {
                    id: v_late_read,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(5),
                        source_value: ValueId::new(4).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(2).unwrap(),
                        node: 2,
                    }),
                    entry_fixed_view: None,
                });
            }
            let function = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: vec![
                        SelectedLocalStorageSlot {
                            id: slot_other,
                            byte_size: 8,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(
                                slot_other,
                            ),
                        },
                        SelectedLocalStorageSlot {
                            id: slot_target,
                            byte_size: 8,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(
                                slot_target,
                            ),
                        },
                    ],
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![b0, b1, b2, b3].into(),
            };
            SelectedProgram {
                plan: Arc::new(SelectedInstructionPlan {
                    contracts: Default::default(),
                    psi: TerminalPsiIdentity {
                        vocabulary_marker: VocabularyMarker::CURRENT,
                        program_fingerprint: SemanticFingerprint::from_bytes([8; 32]),
                    },
                    work_schedule: WorkScheduleIdentity::new(1).unwrap(),
                    target: environment.target(),
                    entry: MachineId::new(1).unwrap(),
                    functions: vec![function].into(),
                }),
                optimization_unit: OptimizationUnitIdentity::from_bytes([4; 32]),
                work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            }
        };

        // Positive: `slot_target` is dead at `v_next`'s definition, so `v_next`
        // coalesces into `slot_target` (preferring it over `slot_other`) and
        // elides the redundant reload+Store64 on back-edge B2.
        let disjoint = build(false);
        let coalesced = spill_selected_runtime_value(
            &disjoint,
            0,
            v_next,
            &environment,
            budget(),
            &dominance(&disjoint),
        )
        .expect("coalesced spill succeeds");
        assign(&environment, &coalesced).expect("allocation succeeds after same-slot elision");
        let f = &coalesced.transformed().functions[0];
        assert_eq!(
            f.local_storage_slots.len(),
            2,
            "coalesced spill must not allocate a third slot"
        );
        assert!(
            f.blocks[1].instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset: 0,
                } if s == slot_target
            )),
            "v_next must spill directly into slot_target in B1"
        );
        assert!(
            f.blocks[2].instructions.is_empty(),
            "redundant reload+Store64 on back-edge B2 must be elided, got {:?}",
            f.blocks[2].instructions
        );

        // Negative twin: reading `slot_target` after `v_next`'s definition
        // prevents coalescing into `slot_target`, so `v_next` uses `slot_other`
        // and B2 keeps its reload + Store64(slot_target).
        let overlapping = build(true);
        let separate = spill_selected_runtime_value(
            &overlapping,
            0,
            v_next,
            &environment,
            budget(),
            &dominance(&overlapping),
        )
        .expect("overlapping spill falls back to slot_other");
        assign(&environment, &separate).expect("allocation succeeds on overlapping fallback");
        let f_sep = &separate.transformed().functions[0];
        assert!(
            f_sep.blocks[1].instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset: 0,
                } if s == slot_other
            )),
            "overlapping v_next must fall back to slot_other, not clobber live slot_target"
        );
        assert!(
            f_sep.blocks[2].instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset: 0,
                } if s == slot_target
            )),
            "back-edge B2 must retain Store64(slot_target) when v_next lives in a different slot"
        );
    }
}

#[test]
fn block_parameter_spill_prefers_loop_back_edge_slot_over_entry_slot() {
    use operation_evidence::provenance::ValueDefinitionSite;
    use register_model::RegisterInstructionConstraint;
    use selected_instructions::{
        SelectedBlockOrigin, SelectedInstructionProvenance, SelectedLocalStorageSlot,
        SelectedOperand, SelectedSuccessorRole, SelectedValueBinding, SelectedValueTransport,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
    use target_vocabulary::ValueBinding;

    for target in [NativeTarget::macos_x64(), NativeTarget::macos_arm64()] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let copy_row = environment.constraint(keys.copy_i64).unwrap();
        let mat_row = environment.constraint(keys.materialize_i64).unwrap();
        let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
        let br_row = environment.constraint(keys.conditional_branch).unwrap();
        let store64_row = environment.constraint(keys.store64.unwrap()).unwrap();
        let load64_frame_row = environment.constraint(keys.load64_frame.unwrap()).unwrap();
        let gpr_class = copy_row.operands[0].class;

        let make_inst = |id: u32,
                         kind: SelectedInstructionKind,
                         row: &RegisterInstructionConstraint,
                         vregs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: row.key,
            operands: (row
                .operands
                .iter()
                .zip(vregs.iter().copied())
                .map(|(op, virtual_register)| SelectedOperand {
                    operand: op.operand,
                    access: op.access,
                    class: op.class,
                    fixed_view: op.fixed_view,
                    tied_to: op.tied_to,
                    early_clobber: op.early_clobber,
                    virtual_register,
                })
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        // Entry block B0 reloads from `slot_entry` through a 2-step copy chain;
        // loop back-edge B2 reloads from `slot_back` through a 2-step copy chain.
        // Spilling loop parameter `v_param` must prefer `slot_back` over
        // `slot_entry` and elide the entire back-edge reload+copy+store chain.
        let v_init = VirtualRegisterId(0);
        let v_next = VirtualRegisterId(1);
        let v_param = VirtualRegisterId(2);
        let v_entry_load = VirtualRegisterId(3);
        let v_entry_snap = VirtualRegisterId(4);
        let v_entry_arg = VirtualRegisterId(5);
        let v_back_load = VirtualRegisterId(6);
        let v_back_snap = VirtualRegisterId(7);
        let v_back_arg = VirtualRegisterId(8);
        let v_entry_scratch = VirtualRegisterId(9);
        let v_back_scratch = VirtualRegisterId(10);
        let v_conflict_use = VirtualRegisterId(11);
        let slot_entry = LocalStorageSlotId::Spill { register: v_init };
        let slot_back = LocalStorageSlotId::Spill { register: v_next };

        let build = |overlap_back_slot: bool| -> SelectedProgram {
            let b0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    make_inst(
                        0,
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(1),
                        },
                        mat_row,
                        &[v_init],
                    ),
                    make_inst(
                        1,
                        SelectedInstructionKind::Store64 {
                            slot: FrameStorageSlotId::Local(slot_entry),
                            byte_offset: 0,
                        },
                        store64_row,
                        &[v_init, v_entry_scratch],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(
                        17,
                        SelectedInstructionKind::Jump,
                        environment.constraint(keys.jump).unwrap(),
                        &[],
                    ),
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: ValueId::new(1).unwrap(),
                                parameter: ValueId::new(3).unwrap(),
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Unused,
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let b1 = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(1).unwrap(),
                    target: BlockId::new(2).unwrap(),
                },
                instructions: vec![
                    make_inst(
                        2,
                        SelectedInstructionKind::Load64Frame {
                            slot: FrameStorageSlotId::Local(slot_entry),
                            byte_offset: 0,
                        },
                        load64_frame_row,
                        &[v_entry_load],
                    ),
                    make_inst(
                        3,
                        SelectedInstructionKind::CopyI64,
                        copy_row,
                        &[v_entry_load, v_entry_snap],
                    ),
                    make_inst(
                        4,
                        SelectedInstructionKind::CopyI64,
                        copy_row,
                        &[v_entry_snap, v_entry_arg],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(
                        5,
                        SelectedInstructionKind::Jump,
                        environment.constraint(keys.jump).unwrap(),
                        &[],
                    ),
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::EdgeTransferContinuation,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: ValueId::new(1).unwrap(),
                                parameter: ValueId::new(3).unwrap(),
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: v_entry_arg,
                                parameter: v_param,
                            },
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let mut b2_insts = Vec::new();
            if !overlap_back_slot {
                b2_insts.push(make_inst(
                    6,
                    SelectedInstructionKind::CompareI64Zero,
                    cmp_row,
                    &[v_param],
                ));
            }
            b2_insts.push(make_inst(
                7,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(2),
                },
                mat_row,
                &[v_next],
            ));
            b2_insts.push(make_inst(
                8,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot_back),
                    byte_offset: 0,
                },
                store64_row,
                &[v_next, v_back_scratch],
            ));
            if overlap_back_slot {
                // Read `v_param` AFTER `Store64(v_next, slot_back)` so
                // `slot_back` interferes with `v_param` in memory and cannot be coalesced.
                b2_insts.push(make_inst(
                    9,
                    SelectedInstructionKind::CopyI64,
                    copy_row,
                    &[v_param, v_conflict_use],
                ));
                b2_insts.push(make_inst(
                    10,
                    SelectedInstructionKind::CompareI64Zero,
                    cmp_row,
                    &[v_conflict_use],
                ));
            }
            let b2 = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: b2_insts,
                terminator: SelectedTerminator::ConditionalBranchZero {
                    instruction: make_inst(
                        11,
                        SelectedInstructionKind::ConditionalBranchZero,
                        br_row,
                        &[],
                    ),
                    when_zero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(4),
                        source_target: BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_nonzero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(3).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: ValueId::new(2).unwrap(),
                                parameter: ValueId::new(3).unwrap(),
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Unused,
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let b3 = SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(3).unwrap(),
                    target: BlockId::new(2).unwrap(),
                },
                instructions: vec![
                    make_inst(
                        12,
                        SelectedInstructionKind::Load64Frame {
                            slot: FrameStorageSlotId::Local(slot_back),
                            byte_offset: 0,
                        },
                        load64_frame_row,
                        &[v_back_load],
                    ),
                    make_inst(
                        13,
                        SelectedInstructionKind::CopyI64,
                        copy_row,
                        &[v_back_load, v_back_snap],
                    ),
                    make_inst(
                        14,
                        SelectedInstructionKind::CopyI64,
                        copy_row,
                        &[v_back_snap, v_back_arg],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(
                        15,
                        SelectedInstructionKind::Jump,
                        environment.constraint(keys.jump).unwrap(),
                        &[],
                    ),
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::EdgeTransferContinuation,
                        psi_edge: Some(EdgeId::new(3).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: ValueId::new(2).unwrap(),
                                parameter: ValueId::new(3).unwrap(),
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: v_back_arg,
                                parameter: v_param,
                            },
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let b4 = SelectedBlock {
                id: SelectedBlockId(4),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: make_inst(
                        16,
                        SelectedInstructionKind::ReturnUnit,
                        environment.constraint(keys.return_unit).unwrap(),
                        &[],
                    ),
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            };
            let mut virtual_registers = vec![
                VirtualRegister {
                    id: v_init,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_next,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(7),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(2).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_param,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(2),
                        parameter_index: 0,
                        source_value: ValueId::new(3).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::BlockParameter {
                        block: BlockId::new(2).unwrap(),
                        position: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_entry_load,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_entry_snap,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(3),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_entry_arg,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(4),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_back_load,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(12),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(2).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_back_snap,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(13),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(2).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_back_arg,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(14),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(2).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_entry_scratch,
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
                    id: v_back_scratch,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(8),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];
            if overlap_back_slot {
                virtual_registers.push(VirtualRegister {
                    id: v_conflict_use,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(9),
                        source_value: ValueId::new(4).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(2).unwrap(),
                        node: 1,
                    }),
                    entry_fixed_view: None,
                });
            }
            let function = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: vec![
                        SelectedLocalStorageSlot {
                            id: slot_entry,
                            byte_size: 8,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(
                                slot_entry,
                            ),
                        },
                        SelectedLocalStorageSlot {
                            id: slot_back,
                            byte_size: 8,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(
                                slot_back,
                            ),
                        },
                    ],
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![b0, b1, b2, b3, b4].into(),
            };
            SelectedProgram {
                plan: Arc::new(SelectedInstructionPlan {
                    contracts: Default::default(),
                    psi: TerminalPsiIdentity {
                        vocabulary_marker: VocabularyMarker::CURRENT,
                        program_fingerprint: SemanticFingerprint::from_bytes([9; 32]),
                    },
                    work_schedule: WorkScheduleIdentity::new(1).unwrap(),
                    target: environment.target(),
                    entry: MachineId::new(1).unwrap(),
                    functions: vec![function].into(),
                }),
                optimization_unit: OptimizationUnitIdentity::from_bytes([5; 32]),
                work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            }
        };

        // Positive: `v_param` prefers `slot_back` over `slot_entry` and elides
        // the entire back-edge Load64Frame + Copy + Copy + Store64 chain in B3.
        let hot_back = build(false);
        let coalesced = spill_selected_runtime_value(
            &hot_back,
            0,
            v_param,
            &environment,
            budget(),
            &dominance(&hot_back),
        )
        .expect("back-edge coalesced spill succeeds");
        assign(&environment, &coalesced).expect("allocation succeeds after back-edge elision");
        let f = &coalesced.transformed().functions[0];
        assert_eq!(f.local_storage_slots.len(), 2);
        assert!(
            f.blocks[3].instructions.is_empty(),
            "back-edge B3 reload+copy+store chain must be elided, got {:?}",
            f.blocks[3].instructions
        );
        assert!(
            f.blocks[1].instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset: 0,
                } if s == slot_back
            )),
            "cold entry edge B1 must initialize v_param into slot_back"
        );

        // Negative twin: when `v_param` stays live past `Store64(v_next, slot_back)`,
        // `slot_back` is not shareable so `v_param` falls back to `slot_entry` and
        // B3 keeps its Store64(slot_entry).
        let overlapping = build(true);
        let separate = spill_selected_runtime_value(
            &overlapping,
            0,
            v_param,
            &environment,
            budget(),
            &dominance(&overlapping),
        )
        .expect("overlapping back-edge falls back to slot_entry");
        assign(&environment, &separate).expect("allocation succeeds on fallback to slot_entry");
        let f_sep = &separate.transformed().functions[0];
        assert!(
            f_sep.blocks[3].instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset: 0,
                } if s == slot_entry
            )),
            "overlapping back-edge B3 must retain Store64(slot_entry)"
        );
    }
}

#[test]
fn non_back_edge_immediate_same_slot_spill_store_is_elided_and_different_slot_retained() {
    use operation_evidence::provenance::ValueDefinitionSite;
    use register_model::RegisterInstructionConstraint;
    use selected_instructions::{
        SelectedBlockOrigin, SelectedInstructionProvenance, SelectedLocalStorageSlot,
        SelectedOperand, SelectedSuccessorRole, SelectedValueBinding, SelectedValueTransport,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
    use target_vocabulary::ValueBinding;

    for target in [NativeTarget::macos_x64(), NativeTarget::macos_arm64()] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let load_frame_key = keys.load64_frame.expect("target has load64_frame");
        let load_frame_row = environment.constraint(load_frame_key).unwrap();
        let copy_row = environment.constraint(keys.copy_i64).unwrap();
        let mat_row = environment.constraint(keys.materialize_i64).unwrap();
        let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
        let cbr_row = environment.constraint(keys.conditional_branch).unwrap();
        let jump_row = environment.constraint(keys.jump).unwrap();
        let ret_row = environment.constraint(keys.return_unit).unwrap();
        let store64_row = environment.constraint(keys.store64.unwrap()).unwrap();
        let gpr_class = copy_row.operands[0].class;

        let make_inst = |id: u32,
                         kind: SelectedInstructionKind,
                         row: &RegisterInstructionConstraint,
                         vregs: &[VirtualRegisterId]|
         -> SelectedInstruction {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: row.key,
                operands: row
                    .operands
                    .iter()
                    .zip(vregs.iter().copied())
                    .map(|(spec, vreg)| SelectedOperand {
                        operand: spec.operand,
                        virtual_register: vreg,
                        access: spec.access,
                        class: spec.class,
                        fixed_view: spec.fixed_view,
                        tied_to: spec.tied_to,
                        early_clobber: spec.early_clobber,
                    })
                    .collect(),
                implicit_uses: row.implicit_uses.as_slice().into(),
                implicit_defs: row.implicit_defs.as_slice().into(),
                clobbers: row.clobbers.as_slice().into(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        let v_init = VirtualRegisterId(0);
        let v_cond = VirtualRegisterId(1);
        let v_param = VirtualRegisterId(2);
        let v_arm1_arg = VirtualRegisterId(3);
        let v_loaded = VirtualRegisterId(4);
        let v_arm2_arg = VirtualRegisterId(5);
        let v_use = VirtualRegisterId(6);
        let v_init2 = VirtualRegisterId(7);
        let slot_target = LocalStorageSlotId::Spill { register: v_init };
        let slot_other = LocalStorageSlotId::Spill { register: v_cond };

        let build = |use_other_slot: bool| -> SelectedProgram {
            let load_slot = if use_other_slot {
                slot_other
            } else {
                slot_target
            };
            let mut next_scratch = 8u32;
            let v_init2_scratch = (store64_row.operands.len() == 2).then(|| {
                let id = VirtualRegisterId(next_scratch);
                next_scratch += 1;
                id
            });
            let v_scratch = (load_frame_row.operands.len() == 2).then(|| {
                let id = VirtualRegisterId(next_scratch);
                next_scratch += 1;
                id
            });
            let v_store_scratch = (use_other_slot && store64_row.operands.len() == 2).then(|| {
                let id = VirtualRegisterId(next_scratch);
                next_scratch += 1;
                id
            });
            let load_vregs: Vec<VirtualRegisterId> = if let Some(s) = v_scratch {
                vec![v_loaded, s]
            } else {
                vec![v_loaded]
            };
            let b0_store_vregs: Vec<VirtualRegisterId> = if let Some(s) = v_init2_scratch {
                vec![v_init2, s]
            } else {
                vec![v_init2]
            };
            let b0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    make_inst(
                        0,
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(7),
                        },
                        mat_row,
                        &[v_init],
                    ),
                    make_inst(
                        12,
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(9),
                        },
                        mat_row,
                        &[v_init2],
                    ),
                    make_inst(
                        13,
                        SelectedInstructionKind::Store64 {
                            slot: FrameStorageSlotId::Local(load_slot),
                            byte_offset: 0,
                        },
                        store64_row,
                        &b0_store_vregs,
                    ),
                    make_inst(
                        1,
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(1),
                        },
                        mat_row,
                        &[v_cond],
                    ),
                    make_inst(
                        2,
                        SelectedInstructionKind::CompareI64Zero,
                        cmp_row,
                        &[v_cond],
                    ),
                ],
                terminator: SelectedTerminator::ConditionalBranchZero {
                    instruction: make_inst(
                        3,
                        SelectedInstructionKind::ConditionalBranchZero,
                        cbr_row,
                        &[],
                    ),
                    when_zero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: ValueId::new(1).unwrap(),
                                parameter: ValueId::new(3).unwrap(),
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Unused,
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_nonzero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: ValueId::new(2).unwrap(),
                                parameter: ValueId::new(3).unwrap(),
                                scalar_type: unsigned(64),
                            },
                            transport: SelectedValueTransport::Unused,
                        }],
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let join_succ =
                |edge_id: u64, arg: VirtualRegisterId, src_val: u64| SelectedSuccessor {
                    role: SelectedSuccessorRole::EdgeTransferContinuation,
                    psi_edge: Some(EdgeId::new(edge_id).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: BlockId::new(2).unwrap(),
                    bindings: vec![SelectedValueBinding {
                        semantic: ValueBinding {
                            argument: ValueId::new(src_val).unwrap(),
                            parameter: ValueId::new(3).unwrap(),
                            scalar_type: unsigned(64),
                        },
                        transport: SelectedValueTransport::Registers {
                            argument: arg,
                            parameter: v_param,
                        },
                    }],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                };
            // B1: non-back-edge join arm passing v_init.
            let b1 = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(1).unwrap(),
                    target: BlockId::new(2).unwrap(),
                },
                instructions: vec![make_inst(
                    4,
                    SelectedInstructionKind::CopyI64,
                    copy_row,
                    &[v_init, v_arm1_arg],
                )],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(5, SelectedInstructionKind::Jump, jump_row, &[]),
                    successor: join_succ(1, v_arm1_arg, 1),
                },
            };
            // B2: non-back-edge join arm loading from `load_slot` -> CopyI64 -> v_arm2_arg.
            let b2 = SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(2).unwrap(),
                    target: BlockId::new(2).unwrap(),
                },
                instructions: vec![
                    make_inst(
                        6,
                        SelectedInstructionKind::Load64Frame {
                            slot: FrameStorageSlotId::Local(load_slot),
                            byte_offset: 0,
                        },
                        load_frame_row,
                        &load_vregs,
                    ),
                    make_inst(
                        7,
                        SelectedInstructionKind::CopyI64,
                        copy_row,
                        &[v_loaded, v_arm2_arg],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(8, SelectedInstructionKind::Jump, jump_row, &[]),
                    successor: join_succ(2, v_arm2_arg, 2),
                },
            };
            // B3: join block using v_param. When `use_other_slot` is true, overwrite
            // `slot_other` before reading `v_param` so `slot_other` is not shareable
            // with `v_param`, forcing `v_param` to use `slot_target`.
            let mut b3_insts = Vec::new();
            if use_other_slot {
                let store_vregs: Vec<VirtualRegisterId> = if let Some(s) = v_store_scratch {
                    vec![v_init, s]
                } else {
                    vec![v_init]
                };
                b3_insts.push(make_inst(
                    11,
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(slot_other),
                        byte_offset: 0,
                    },
                    store64_row,
                    &store_vregs,
                ));
            }
            b3_insts.push(make_inst(
                9,
                SelectedInstructionKind::CopyI64,
                copy_row,
                &[v_param, v_use],
            ));
            let b3 = SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: b3_insts,
                terminator: SelectedTerminator::Return {
                    instruction: make_inst(10, SelectedInstructionKind::ReturnUnit, ret_row, &[]),
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            };

            let mut virtual_registers = vec![
                VirtualRegister {
                    id: v_init,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_cond,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: ValueId::new(4).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 1,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_param,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(3),
                        parameter_index: 0,
                        source_value: ValueId::new(3).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::BlockParameter {
                        block: BlockId::new(2).unwrap(),
                        position: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_arm1_arg,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(4),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_loaded,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(6),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 2,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_arm2_arg,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(7),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 2,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_use,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(9),
                        source_value: ValueId::new(5).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(2).unwrap(),
                        node: 0,
                    }),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_init2,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(12),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: Some(ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 2,
                    }),
                    entry_fixed_view: None,
                },
            ];
            if let Some(s) = v_init2_scratch {
                virtual_registers.push(VirtualRegister {
                    id: s,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(13),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
            }
            if let Some(s) = v_scratch {
                virtual_registers.push(VirtualRegister {
                    id: s,
                    scalar_type: unsigned(64),
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(6),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
            }
            let mut local_storage_slots = vec![SelectedLocalStorageSlot {
                id: slot_target,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot_target),
            }];
            if use_other_slot {
                if let Some(s) = v_store_scratch {
                    virtual_registers.push(VirtualRegister {
                        id: s,
                        scalar_type: unsigned(64),
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(11),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                }
                local_storage_slots.push(SelectedLocalStorageSlot {
                    id: slot_other,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot_other),
                });
            }
            virtual_registers.sort_by_key(|reg| reg.id);
            let function = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots,
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![b0, b1, b2, b3].into(),
            };
            SelectedProgram {
                plan: Arc::new(SelectedInstructionPlan {
                    contracts: Default::default(),
                    psi: TerminalPsiIdentity {
                        vocabulary_marker: VocabularyMarker::CURRENT,
                        program_fingerprint: SemanticFingerprint::from_bytes([11; 32]),
                    },
                    work_schedule: WorkScheduleIdentity::new(1).unwrap(),
                    target: environment.target(),
                    entry: MachineId::new(1).unwrap(),
                    functions: vec![function].into(),
                }),
                optimization_unit: OptimizationUnitIdentity::from_bytes([6; 32]),
                work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            }
        };

        // Positive twin: non-back-edge join B2 loads from `slot_target` -> CopyI64 -> v_arm2_arg,
        // and `v_param` coalesces into `slot_target`, so B2 emits zero `Store64(slot_target)`.
        let same_slot_plan = build(false);
        let spilled_same = spill_selected_runtime_value(
            &same_slot_plan,
            0,
            v_param,
            &environment,
            budget(),
            &dominance(&same_slot_plan),
        )
        .expect("same-slot non-back-edge join spill succeeds");
        assign(&environment, &spilled_same).expect("allocation succeeds after self-copy elision");
        let b2_same = &spilled_same.transformed().functions[0].blocks[2];
        assert!(
            !b2_same.instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset: 0,
                } if s == slot_target
            )),
            "{target:?}: non-back-edge join B2 must elide same-slot Store64(slot_target), got {:?}",
            b2_same.instructions
        );

        // Negative twin: when B2 loads from `slot_other` and B3 overwrites `slot_other`
        // before reading `v_param`, `v_param` uses `slot_target` and B2 retains
        // `Store64(slot_target)`.
        let diff_slot_plan = build(true);
        let spilled_diff = spill_selected_runtime_value(
            &diff_slot_plan,
            0,
            v_param,
            &environment,
            budget(),
            &dominance(&diff_slot_plan),
        )
        .expect("different-slot non-back-edge join spill succeeds");
        assign(&environment, &spilled_diff).expect("allocation succeeds with distinct spill slot");
        let b2_diff = &spilled_diff.transformed().functions[0].blocks[2];
        assert!(
            b2_diff.instructions.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset: 0,
                } if s == slot_target
            )),
            "{target:?}: non-back-edge join B2 must retain Store64(slot_target) when loading from slot_other, got {:?}",
            b2_diff.instructions
        );
    }
}

#[test]
fn runtime_spill_retains_immediate_post_def_use_unless_per_use_or_sole_use() {
    use selected_instructions::SelectedOperand;
    use semantic_vocabulary::ValueId;

    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let mat_row = environment.constraint(keys.materialize_i64).unwrap();
        let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
        let copy_row = environment.constraint(keys.copy_i64).unwrap();
        let jump_row = environment.constraint(keys.jump).unwrap();
        let ret_row = environment.constraint(keys.return_unit).unwrap();
        let gpr = mat_row.operands[0].class;

        let make_inst = |id: u32,
                         kind: SelectedInstructionKind,
                         row: &register_model::RegisterInstructionConstraint,
                         vregs: &[VirtualRegisterId]| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: row.key,
                operands: (row
                    .operands
                    .iter()
                    .zip(vregs)
                    .map(|(spec, &vr)| SelectedOperand {
                        operand: spec.operand,
                        virtual_register: vr,
                        access: spec.access,
                        class: spec.class,
                        fixed_view: spec.fixed_view,
                        tied_to: spec.tied_to,
                        early_clobber: spec.early_clobber,
                    })
                    .collect::<Vec<_>>())
                .into(),
                implicit_uses: (row.implicit_uses.as_slice()).into(),
                implicit_defs: (row.implicit_defs.as_slice()).into(),
                clobbers: (row.clobbers.as_slice()).into(),
                provenance: Default::default(),
            }
        };

        let v_victim = VirtualRegisterId(0);
        let v_copy_dst = VirtualRegisterId(1);

        let build = |include_second_use: bool| -> SelectedProgram {
            let mut virtual_registers = vec![VirtualRegister {
                id: v_victim,
                class: gpr,
                scalar_type: unsigned(64),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: Some(operation_evidence::provenance::ValueDefinitionSite::Node {
                    block: BlockId::new(1).unwrap(),
                    node: 0,
                }),
                entry_fixed_view: None,
            }];
            let mut b1_insts = Vec::new();
            if include_second_use {
                virtual_registers.push(VirtualRegister {
                    id: v_copy_dst,
                    class: gpr,
                    scalar_type: unsigned(64),
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(3),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                b1_insts.push(make_inst(
                    3,
                    SelectedInstructionKind::CopyI64,
                    copy_row,
                    &[v_victim, v_copy_dst],
                ));
            }
            let b0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    make_inst(
                        0,
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(42),
                        },
                        mat_row,
                        &[v_victim],
                    ),
                    make_inst(
                        1,
                        SelectedInstructionKind::CompareI64Zero,
                        cmp_row,
                        &[v_victim],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(2, SelectedInstructionKind::Jump, jump_row, &[]),
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let b1 = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: b1_insts,
                terminator: SelectedTerminator::Return {
                    psi_return_edge: EdgeId::new(2).unwrap(),
                    instruction: make_inst(4, SelectedInstructionKind::ReturnUnit, ret_row, &[]),
                },
            };
            let function = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![b0, b1].into(),
            };
            SelectedProgram {
                plan: Arc::new(SelectedInstructionPlan {
                    contracts: Default::default(),
                    psi: TerminalPsiIdentity {
                        vocabulary_marker: VocabularyMarker::CURRENT,
                        program_fingerprint: SemanticFingerprint::from_bytes([12; 32]),
                    },
                    work_schedule: WorkScheduleIdentity::new(1).unwrap(),
                    target: environment.target(),
                    entry: MachineId::new(1).unwrap(),
                    functions: vec![function].into(),
                }),
                optimization_unit: OptimizationUnitIdentity::from_bytes([7; 32]),
                work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            }
        };

        let has_frame_load = |block: &SelectedBlock| {
            block.instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::Load64Frame { .. }
                        | SelectedInstructionKind::Load64 { .. }
                )
            })
        };

        // Positive twin: under UnitWriteBounded with a later use in B1, B0 retains v_victim
        // at the immediate post-def CompareI64Zero (no reload in B0) while B1 reloads.
        let two_use_plan = build(true);
        let (spilled_bounded, _) = spill_selected_runtime_value_with_crossing_status(
            &two_use_plan,
            0,
            v_victim,
            &environment,
            budget(),
            RuntimeSpillSpanPolicy::UnitWriteBounded,
            &dominance(&two_use_plan),
        )
        .expect("bounded spill with immediate post-def use succeeds");
        assign(&environment, &spilled_bounded).expect("allocation succeeds after immediate retain");
        let b0_bounded = &spilled_bounded.transformed().functions[0].blocks[0];
        let b1_bounded = &spilled_bounded.transformed().functions[0].blocks[1];
        assert!(
            !has_frame_load(b0_bounded),
            "{target:?}: B0 must retain immediate post-def use without emitting a reload, got {:?}",
            b0_bounded.instructions
        );
        assert!(
            has_frame_load(b1_bounded),
            "{target:?}: B1 must reload v_victim for its cross-block use, got {:?}",
            b1_bounded.instructions
        );

        // Negative twin 1: PerUse fallback must still emit a reload in B0.
        let (spilled_per_use, _) = spill_selected_runtime_value_with_crossing_status(
            &two_use_plan,
            0,
            v_victim,
            &environment,
            budget(),
            RuntimeSpillSpanPolicy::PerUse,
            &dominance(&two_use_plan),
        )
        .expect("per-use spill succeeds");
        assign(&environment, &spilled_per_use).expect("allocation succeeds under PerUse");
        let b0_per_use = &spilled_per_use.transformed().functions[0].blocks[0];
        assert!(
            has_frame_load(b0_per_use),
            "{target:?}: PerUse must not retain immediate post-def use in B0, got {:?}",
            b0_per_use.instructions
        );

        // Negative twin 2: when the immediate use is the sole use in the function,
        // do not retain it so spilling still reloads and shortens the live range.
        let sole_use_plan = build(false);
        let (spilled_sole, _) = spill_selected_runtime_value_with_crossing_status(
            &sole_use_plan,
            0,
            v_victim,
            &environment,
            budget(),
            RuntimeSpillSpanPolicy::UnitWriteBounded,
            &dominance(&sole_use_plan),
        )
        .expect("sole-use spill succeeds");
        assign(&environment, &spilled_sole).expect("allocation succeeds on sole-use spill");
        let b0_sole = &spilled_sole.transformed().functions[0].blocks[0];
        assert!(
            has_frame_load(b0_sole),
            "{target:?}: sole immediate use must not be retained, got {:?}",
            b0_sole.instructions
        );
    }
}

#[test]
fn runtime_spill_retained_immediate_use_does_not_alias_slot_overwritten_before_later_reload() {
    use selected_instructions::{FrameStorageSlotId, SelectedLocalStorageSlot, SelectedOperand};
    use semantic_vocabulary::ValueId;

    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let mat_row = environment.constraint(keys.materialize_i64).unwrap();
        let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
        let copy_row = environment.constraint(keys.copy_i64).unwrap();
        let store64_row = environment
            .constraint(keys.store64.expect("target has store64"))
            .unwrap();
        let load64_frame_row = environment
            .constraint(keys.load64_frame.expect("target has load64_frame"))
            .unwrap();
        let jump_row = environment.constraint(keys.jump).unwrap();
        let ret_row = environment.constraint(keys.return_unit).unwrap();
        let gpr = mat_row.operands[0].class;

        let make_inst = |id: u32,
                         kind: SelectedInstructionKind,
                         row: &register_model::RegisterInstructionConstraint,
                         vregs: &[VirtualRegisterId]| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: row.key,
                operands: (row
                    .operands
                    .iter()
                    .zip(vregs)
                    .map(|(spec, &vr)| SelectedOperand {
                        operand: spec.operand,
                        virtual_register: vr,
                        access: spec.access,
                        class: spec.class,
                        fixed_view: spec.fixed_view,
                        tied_to: spec.tied_to,
                        early_clobber: spec.early_clobber,
                    })
                    .collect::<Vec<_>>())
                .into(),
                implicit_uses: (row.implicit_uses.as_slice()).into(),
                implicit_defs: (row.implicit_defs.as_slice()).into(),
                clobbers: (row.clobbers.as_slice()).into(),
                provenance: Default::default(),
            }
        };

        let v_victim = VirtualRegisterId(0);
        let v_other = VirtualRegisterId(1);
        let v_copy_dst = VirtualRegisterId(2);
        let v_other_reload = VirtualRegisterId(3);
        let existing_slot = LocalStorageSlotId::Spill { register: v_other };

        let build = |store_before_later_use: bool, restore_slot: bool| -> SelectedProgram {
            let mut b0_insts = vec![
                make_inst(
                    0,
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(42),
                    },
                    mat_row,
                    &[v_victim],
                ),
                make_inst(
                    1,
                    SelectedInstructionKind::CompareI64Zero,
                    cmp_row,
                    &[v_victim],
                ),
                make_inst(
                    2,
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(99),
                    },
                    mat_row,
                    &[v_other],
                ),
            ];
            let store_other = make_inst(
                3,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(existing_slot),
                    byte_offset: 0,
                },
                store64_row,
                &[v_other],
            );
            let later_victim_use = make_inst(
                4,
                SelectedInstructionKind::CopyI64,
                copy_row,
                &[v_victim, v_copy_dst],
            );
            if restore_slot {
                // Separate the first use from its definition. The compare opens
                // a shared reload and the copy and store use that register.
                b0_insts.swap(1, 2);
                b0_insts.push(later_victim_use);
                let restore = make_inst(
                    8,
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(existing_slot),
                        byte_offset: 0,
                    },
                    store64_row,
                    &[v_victim],
                );
                if store_before_later_use {
                    b0_insts.extend([store_other, restore]);
                } else {
                    b0_insts.extend([restore, store_other]);
                }
            } else if store_before_later_use {
                b0_insts.push(store_other);
                b0_insts.push(later_victim_use);
            } else {
                b0_insts.push(later_victim_use);
                b0_insts.push(store_other);
            }
            let b0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: b0_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(5, SelectedInstructionKind::Jump, jump_row, &[]),
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let b1 = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![make_inst(
                    6,
                    SelectedInstructionKind::Load64Frame {
                        slot: FrameStorageSlotId::Local(existing_slot),
                        byte_offset: 0,
                    },
                    load64_frame_row,
                    &[v_other_reload],
                )],
                terminator: SelectedTerminator::Return {
                    psi_return_edge: EdgeId::new(2).unwrap(),
                    instruction: make_inst(7, SelectedInstructionKind::ReturnUnit, ret_row, &[]),
                },
            };
            let virtual_registers = vec![
                VirtualRegister {
                    id: v_victim,
                    class: gpr,
                    scalar_type: unsigned(64),
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: Some(
                        operation_evidence::provenance::ValueDefinitionSite::Node {
                            block: BlockId::new(1).unwrap(),
                            node: 0,
                        },
                    ),
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_other,
                    class: gpr,
                    scalar_type: unsigned(64),
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_copy_dst,
                    class: gpr,
                    scalar_type: unsigned(64),
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(4),
                        source_value: ValueId::new(3).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_other_reload,
                    class: gpr,
                    scalar_type: unsigned(64),
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(6),
                        source_value: ValueId::new(4).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];
            let function = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: vec![SelectedLocalStorageSlot {
                        id: existing_slot,
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(
                            existing_slot,
                        ),
                    }],
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![b0, b1].into(),
            };
            SelectedProgram {
                plan: Arc::new(SelectedInstructionPlan {
                    contracts: Default::default(),
                    psi: TerminalPsiIdentity {
                        vocabulary_marker: VocabularyMarker::CURRENT,
                        program_fingerprint: SemanticFingerprint::from_bytes([13; 32]),
                    },
                    work_schedule: WorkScheduleIdentity::new(1).unwrap(),
                    target: environment.target(),
                    entry: MachineId::new(1).unwrap(),
                    functions: vec![function].into(),
                }),
                optimization_unit: OptimizationUnitIdentity::from_bytes([8; 32]),
                work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            }
        };

        // Negative twin: existing_slot is overwritten between the retained immediate
        // use (CompareI64Zero) and the later reloaded use (CopyI64). Spilling v_victim
        // must NOT reuse existing_slot.
        let interfering = build(true, false);
        let (spilled_interfering, _) = spill_selected_runtime_value_with_crossing_status(
            &interfering,
            0,
            v_victim,
            &environment,
            budget(),
            RuntimeSpillSpanPolicy::UnitWriteBounded,
            &dominance(&interfering),
        )
        .expect("interfering spill succeeds");
        assign(&environment, &spilled_interfering)
            .expect("allocation succeeds after non-aliasing spill");
        let b0_interfering = &spilled_interfering.transformed().functions[0].blocks[0];
        let b0_reload_slots: Vec<_> = b0_interfering
            .instructions
            .iter()
            .filter_map(|inst| {
                if let SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                } = inst.kind
                {
                    Some(slot)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(
            b0_reload_slots,
            vec![LocalStorageSlotId::Spill { register: v_victim }],
            "{target:?}: v_victim reload must use a private slot instead of aliased existing_slot, got {:?}",
            b0_interfering.instructions
        );

        // Positive twin: when existing_slot is written AFTER v_victim's later reload,
        // v_victim can still safely reuse existing_slot.
        let disjoint = build(false, false);
        let (spilled_disjoint, _) = spill_selected_runtime_value_with_crossing_status(
            &disjoint,
            0,
            v_victim,
            &environment,
            budget(),
            RuntimeSpillSpanPolicy::UnitWriteBounded,
            &dominance(&disjoint),
        )
        .expect("disjoint spill succeeds");
        assign(&environment, &spilled_disjoint)
            .expect("allocation succeeds after disjoint slot reuse");
        let b0_disjoint = &spilled_disjoint.transformed().functions[0].blocks[0];
        let b0_disjoint_reload_slots: Vec<_> = b0_disjoint
            .instructions
            .iter()
            .filter_map(|inst| {
                if let SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                } = inst.kind
                {
                    Some(slot)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(
            b0_disjoint_reload_slots,
            vec![existing_slot],
            "{target:?}: disjoint v_victim reload should still reuse existing_slot, got {:?}",
            b0_disjoint.instructions
        );

        // A register can keep 42 across a write of 99 to its slot. The
        // successor must see whichever value was stored last.
        for overwritten in [true, false] {
            let program = build(overwritten, true);
            let (spilled, _) = spill_selected_runtime_value_with_crossing_status(
                &program,
                0,
                v_victim,
                &environment,
                budget(),
                RuntimeSpillSpanPolicy::UnitWriteBounded,
                &dominance(&program),
            )
            .expect("shared reload spill succeeds");
            assign(&environment, &spilled).expect("shared spill remains allocatable");
            let block = &spilled.transformed().functions[0].blocks[0];
            assert!(
                block.instructions.iter().any(|inst| matches!(inst.kind,
                    SelectedInstructionKind::Load64Frame {
                        slot: FrameStorageSlotId::Local(slot), ..
                    } if slot == existing_slot)),
                "{target:?}: disjoint reload should reuse the existing slot"
            );
            assert_eq!(
                block
                    .instructions
                    .iter()
                    .any(|inst| inst.id == SelectedInstructionId(8)),
                overwritten,
                "{target:?}: restore only after an intervening write"
            );
        }
    }
}

#[test]
fn x86_word_and_packed_spills_preserve_live_flags() {
    use operation_evidence::provenance::ValueDefinitionSite;
    use semantic_vocabulary::ValueId;
    let environment = environment();
    let keys = environment.selected_keys();
    let gpr_class = environment
        .constraint(keys.materialize_i64)
        .unwrap()
        .operands[0]
        .class;
    let vec128_class = environment
        .constraint(keys.packed_load_128.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let vec256_class = environment
        .constraint(keys.packed_load_256.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let op = OperationId::new(1).unwrap();
    let place = PlaceId::new(1).unwrap();
    let local_slot = LocalStorageSlotId::Structural {
        operation: op,
        place,
    };

    // Positive twin 1: 64-bit Word spill (alignment 8 <= 16) across live condition_flags.
    {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let fa_id = body.push(
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 0,
            },
            keys.frame_address.unwrap(),
            &[0],
        );
        let def_id = body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(99),
            },
            keys.materialize_i64,
            &[1],
        );
        body.push(
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(0),
            },
            keys.compare_i64_immediate,
            &[0],
        );
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            keys.store.unwrap(),
            &[0, 1],
        );
        body.push(
            SelectedInstructionKind::MaterializeBooleanEqual,
            keys.materialize_boolean,
            &[2],
        );
        let registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: fa_id,
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: def_id,
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: Some(ValueDefinitionSite::Node {
                    block: BlockId::new(1).unwrap(),
                    node: 0,
                }),
                entry_fixed_view: None,
            },
            scratch(2, gpr_class, unsigned(64)),
        ];
        let selected = program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: local_slot,
                byte_size: 32,
                alignment: 16,
                reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
            }],
            registers,
            body,
            Vec::new(),
        );
        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(1),
            &environment,
            budget(),
            &dominance(&selected),
        )
        .expect("x86-64 8-byte spill slot (alignment <= 16) preserves RFLAGS");
        assign(&environment, &spilled).expect("home assignment succeeds after Word spill");
    }

    // Positive twin 2: 128-bit Packed128 spill (alignment 16 <= 16) across live condition_flags.
    {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let fa_id = body.push(
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 0,
            },
            keys.frame_address.unwrap(),
            &[0],
        );
        let load_id = body.push(
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            keys.packed_load_128.unwrap(),
            &[0, 1],
        );
        body.push(
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(0),
            },
            keys.compare_i64_immediate,
            &[0],
        );
        body.push(
            SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
            keys.packed_store_128.unwrap(),
            &[0, 1],
        );
        body.push(
            SelectedInstructionKind::MaterializeBooleanEqual,
            keys.materialize_boolean,
            &[2],
        );
        let registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: fa_id,
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(128),
                class: vec128_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: load_id,
                    place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, gpr_class, unsigned(64)),
        ];
        let selected = program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: local_slot,
                byte_size: 32,
                alignment: 16,
                reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
            }],
            registers,
            body,
            Vec::new(),
        );
        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(1),
            &environment,
            budget(),
            &dominance(&selected),
        )
        .expect("x86-64 16-byte packed spill slot (alignment <= 16) preserves RFLAGS");
        assign(&environment, &spilled).expect("home assignment succeeds after Packed128 spill");
    }

    // A direct unaligned YMM move preserves live flags.
    {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let fa_id = body.push(
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 0,
            },
            keys.frame_address.unwrap(),
            &[0],
        );
        let load_id = body.push(
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            keys.packed_load_256.unwrap(),
            &[0, 1],
        );
        body.push(
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(0),
            },
            keys.compare_i64_immediate,
            &[0],
        );
        body.push(
            SelectedInstructionKind::PackedStore256 { byte_offset: 32 },
            keys.packed_store_256.unwrap(),
            &[0, 1],
        );
        body.push(
            SelectedInstructionKind::MaterializeBooleanEqual,
            keys.materialize_boolean,
            &[2],
        );
        let registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: fa_id,
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(256),
                class: vec256_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: load_id,
                    place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, gpr_class, unsigned(64)),
        ];
        let selected = program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: local_slot,
                byte_size: 64,
                alignment: 32,
                reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
            }],
            registers,
            body,
            Vec::new(),
        );
        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(1),
            &environment,
            budget(),
            &dominance(&selected),
        )
        .expect("x86-64 16-byte aligned Packed256 spill slot preserves RFLAGS");
        assign(&environment, &spilled).expect("home assignment succeeds after Packed256 spill");
    }
}

#[test]
fn synthetic_instruction_result_without_definition_site_admits_spill_and_rematerialization() {
    use semantic_vocabulary::ValueId;
    let environment = environment();
    let keys = environment.selected_keys();
    let gpr_class = environment
        .constraint(keys.materialize_i64)
        .unwrap()
        .operands[0]
        .class;

    // Positive twin: synthetic InstructionResult with definition_site: None
    // (as emitted by if_convert / cfg_cleanup) admits both spill and rematerialization.
    let mut body = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    let def_id = body.push(
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(123),
        },
        keys.materialize_i64,
        &[0],
    );
    body.push(SelectedInstructionKind::CopyI64, keys.copy_i64, &[0, 1]);
    let registers = vec![
        VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: unsigned(64),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: def_id,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        scratch(1, gpr_class, unsigned(64)),
    ];
    let selected = program(&environment, Vec::new(), registers, body, Vec::new());

    let spilled = spill_selected_runtime_value(
        &selected,
        0,
        VirtualRegisterId(0),
        &environment,
        budget(),
        &dominance(&selected),
    )
    .expect("synthetic InstructionResult with definition_site: None must admit spill");
    assign(&environment, &spilled).expect("home assignment succeeds after synthetic spill");

    let remat = rematerialize_selected_runtime_value(
        &selected,
        0,
        VirtualRegisterId(0),
        &environment,
        budget(),
        &dominance(&selected),
    )
    .expect("synthetic InstructionResult with definition_site: None must admit rematerialization");
    assign(&environment, &remat).expect("home assignment succeeds after synthetic remat");

    // Negative twin: BlockParameter without definition_site still refuses.
    let mut bad_body = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    bad_body.push(SelectedInstructionKind::CopyI64, keys.copy_i64, &[0, 1]);
    let bad_registers = vec![
        VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: unsigned(64),
            class: gpr_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: ValueId::new(1).unwrap(),
                block: SelectedBlockId(0),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        scratch(1, gpr_class, unsigned(64)),
    ];
    let bad_selected = program(
        &environment,
        Vec::new(),
        bad_registers,
        bad_body,
        Vec::new(),
    );
    assert_eq!(
        spill_selected_runtime_value(
            &bad_selected,
            0,
            VirtualRegisterId(0),
            &environment,
            budget(),
            &dominance(&bad_selected),
        )
        .err(),
        Some(RuntimeSpillError::UnsupportedValue),
        "BlockParameter with missing definition_site must still refuse"
    );
}

#[test]
fn unreachable_block_uses_admit_spill_while_unreachable_def_to_reachable_use_rejects() {
    use operation_evidence::provenance::ValueDefinitionSite;
    use semantic_vocabulary::ValueId;
    let environment = environment();
    let keys = environment.selected_keys();
    let gpr_class = environment
        .constraint(keys.materialize_i64)
        .unwrap()
        .operands[0]
        .class;
    let return_row = environment.constraint(keys.return_unit).unwrap();
    let mat_row = environment.constraint(keys.materialize_i64).unwrap();
    let copy_row = environment.constraint(keys.copy_i64).unwrap();

    // Block 0 (entry) returns immediately; Block 1 is unreachable and holds a
    // self-contained def -> use pair (r0 -> r1).
    let entry_block = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: Vec::new(),
        terminator: SelectedTerminator::Return {
            instruction: crate::allocation::rewrites::instruction(
                SelectedInstructionId(0),
                SelectedInstructionKind::ReturnUnit,
                return_row,
                &[],
            ),
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    };
    let dead_def_id = SelectedInstructionId(1);
    let dead_use_id = SelectedInstructionId(2);
    let dead_block = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: vec![
            crate::allocation::rewrites::instruction(
                dead_def_id,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(77),
                },
                mat_row,
                &[VirtualRegisterId(0)],
            ),
            crate::allocation::rewrites::instruction(
                dead_use_id,
                SelectedInstructionKind::CopyI64,
                copy_row,
                &[VirtualRegisterId(0), VirtualRegisterId(1)],
            ),
        ],
        terminator: SelectedTerminator::Return {
            instruction: crate::allocation::rewrites::instruction(
                SelectedInstructionId(3),
                SelectedInstructionKind::ReturnUnit,
                return_row,
                &[],
            ),
            psi_return_edge: EdgeId::new(2).unwrap(),
        },
    };
    let (_, base) = pointer_live_across_pressure(None, None);
    let mut function = base.plan().functions[0].clone();
    function.entry_block = SelectedBlockId(0);
    function.blocks = vec![entry_block, dead_block].into();
    let mut contracts = (*function.contracts).clone();
    contracts.local_storage_slots.clear();
    contracts.memory_accesses.clear();
    contracts.boundary_settlements.clear();
    contracts.calls.clear();
    contracts.outgoing_arguments.clear();
    contracts.virtual_registers = vec![
        VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: unsigned(64),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: dead_def_id,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: Some(ValueDefinitionSite::Node {
                block: BlockId::new(2).unwrap(),
                node: 0,
            }),
            entry_fixed_view: None,
        },
        scratch(1, gpr_class, unsigned(64)),
    ];
    function.contracts = Arc::new(contracts);
    let mut plan = (*base.plan()).clone();
    plan.functions = vec![function].into();
    let selected = SelectedProgram {
        plan: Arc::new(plan),
        optimization_unit: base.optimization_unit,
        work_schedule: base.work_schedule,
    };

    let dom = dominance(&selected);
    assert!(dom.is_reachable(0));
    assert!(!dom.is_reachable(1));
    assert!(!dom.dominates(1, 1));
    // Positive dominance twins: unreachable-to-unreachable and reachable-to-unreachable.
    assert!(
        super::runtime_spill::require_dominated_uses(
            &dom,
            0,
            &selected.plan().functions[0],
            1,
            &[1]
        )
        .is_ok()
    );
    assert!(
        super::runtime_spill::require_dominated_uses(
            &dom,
            0,
            &selected.plan().functions[0],
            0,
            &[0, 1]
        )
        .is_ok()
    );
    // Negative dominance twin: unreachable definition cannot dominate a reachable use.
    assert_eq!(
        super::runtime_spill::require_dominated_uses(
            &dom,
            0,
            &selected.plan().functions[0],
            1,
            &[0]
        ),
        Err(RuntimeSpillError::UnsupportedUse)
    );

    // Spilling the register inside the unreachable block must succeed cleanly.
    let spilled = spill_selected_runtime_value(
        &selected,
        0,
        VirtualRegisterId(0),
        &environment,
        budget(),
        &dom,
    )
    .expect("value defined and used inside an unreachable block must admit spill");
    assign(&environment, &spilled).expect("home assignment succeeds after unreachable-block spill");
}

#[test]
fn deferred_spill_store_across_live_flags_admits_when_safe_and_refuses_on_early_use() {
    let environment = environment();
    let keys = environment.selected_keys();
    let gpr_class = environment
        .constraint(keys.materialize_i64)
        .unwrap()
        .operands[0]
        .class;
    let vec256_class = environment
        .constraint(keys.packed_load_256.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let op = OperationId::new(1).unwrap();
    let place = PlaceId::new(1).unwrap();
    let local_slot = LocalStorageSlotId::Structural {
        operation: op,
        place,
    };

    // Positive twin: Packed256 (32-byte aligned, store clobbers RFLAGS on x86-64)
    // is defined inside a live condition_flags span, followed by MaterializeBooleanEqual
    // (which ends the flag span without touching v1), and then used afterwards.
    // The spill store must be deferred until after MaterializeBooleanEqual.
    {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let fa_id = body.push(
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 0,
            },
            keys.frame_address.unwrap(),
            &[0],
        );
        body.push(
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(0),
            },
            keys.compare_i64_immediate,
            &[0],
        );
        let load_id = body.push(
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            keys.packed_load_256.unwrap(),
            &[0, 1],
        );
        let mat_bool_id = body.push(
            SelectedInstructionKind::MaterializeBooleanEqual,
            keys.materialize_boolean,
            &[2],
        );
        body.push(
            SelectedInstructionKind::PackedStore256 { byte_offset: 32 },
            keys.packed_store_256.unwrap(),
            &[0, 1],
        );
        let registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: fa_id,
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(256),
                class: vec256_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: load_id,
                    place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, gpr_class, unsigned(64)),
        ];
        let selected = program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: local_slot,
                byte_size: 64,
                alignment: 32,
                reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
            }],
            registers,
            body,
            Vec::new(),
        );
        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(1),
            &environment,
            budget(),
            &dominance(&selected),
        )
        .expect("Packed256 definition inside live flags must defer its spill store past flag end");
        let insts = &spilled.selected_plan().functions[0].blocks[0].instructions;
        assert!(
            insts.iter().any(|inst| inst.id == mat_bool_id),
            "MaterializeBooleanEqual remains in block"
        );
        assert!(
            insts.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedStore256Frame { byte_offset: 0, .. }
                ) && inst
                    .operands
                    .iter()
                    .any(|op| op.virtual_register == VirtualRegisterId(1))
            }),
            "PackedStore256 spill store must be emitted"
        );
        assign(&environment, &spilled)
            .expect("home assignment succeeds after 16-byte aligned Packed256 spill store");
    }

    // Negative twin 1: v1 is read before flags die, so deferring past the flag span
    // would move the store after a use and must refuse.
    {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let fa_id = body.push(
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_slot),
                byte_offset: 0,
            },
            keys.frame_address.unwrap(),
            &[0],
        );
        body.push(
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(0),
            },
            keys.compare_i64_immediate,
            &[0],
        );
        let load_id = body.push(
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            keys.packed_load_256.unwrap(),
            &[0, 1],
        );
        body.push(
            SelectedInstructionKind::PackedStore256 { byte_offset: 32 },
            keys.packed_store_256.unwrap(),
            &[0, 1],
        );
        body.push(
            SelectedInstructionKind::MaterializeBooleanEqual,
            keys.materialize_boolean,
            &[2],
        );
        let registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: fa_id,
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(256),
                class: vec256_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: load_id,
                    place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, gpr_class, unsigned(64)),
        ];
        let selected = program(
            &environment,
            vec![SelectedLocalStorageSlot {
                id: local_slot,
                byte_size: 64,
                alignment: 32,
                reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
            }],
            registers,
            body,
            Vec::new(),
        );
        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(1),
            &environment,
            budget(),
            &dominance(&selected),
        )
        .expect("16-byte aligned Packed256 spill does not clobber RFLAGS even with early use");
        assign(&environment, &spilled)
            .expect("home assignment succeeds after 16-byte aligned Packed256 spill");
    }

    // Negative twin 2: flags stay live until the block's conditional branch terminator
    // (no instruction in the block where condition_flags is dead), so deferral must refuse.
    {
        let cbr_row = environment.constraint(keys.conditional_branch).unwrap();
        let ret_row = environment.constraint(keys.return_unit).unwrap();
        let fa_row = environment.constraint(keys.frame_address.unwrap()).unwrap();
        let cmp_row = environment.constraint(keys.compare_i64_immediate).unwrap();
        let pload_row = environment
            .constraint(keys.packed_load_256.unwrap())
            .unwrap();
        let pstore_row = environment
            .constraint(keys.packed_store_256.unwrap())
            .unwrap();

        let fa_id = SelectedInstructionId(0);
        let load_id = SelectedInstructionId(2);
        let succ = |edge: u64| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            block: SelectedBlockId(1),
            source_target: BlockId::new(2).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };
        let b0 = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                crate::allocation::rewrites::instruction(
                    fa_id,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(local_slot),
                        byte_offset: 0,
                    },
                    fa_row,
                    &[VirtualRegisterId(0)],
                ),
                crate::allocation::rewrites::instruction(
                    SelectedInstructionId(1),
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(0),
                    },
                    cmp_row,
                    &[VirtualRegisterId(0)],
                ),
                crate::allocation::rewrites::instruction(
                    load_id,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                    pload_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(1)],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: crate::allocation::rewrites::instruction(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    cbr_row,
                    &[],
                ),
                when_nonzero: succ(1),
                when_zero: succ(2),
            },
        };
        let b1 = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![crate::allocation::rewrites::instruction(
                SelectedInstructionId(4),
                SelectedInstructionKind::PackedStore256 { byte_offset: 32 },
                pstore_row,
                &[VirtualRegisterId(0), VirtualRegisterId(1)],
            )],
            terminator: SelectedTerminator::Return {
                instruction: crate::allocation::rewrites::instruction(
                    SelectedInstructionId(5),
                    SelectedInstructionKind::ReturnUnit,
                    ret_row,
                    &[],
                ),
                psi_return_edge: EdgeId::new(3).unwrap(),
            },
        };
        let (_, base) = pointer_live_across_pressure(None, None);
        let mut function = base.plan().functions[0].clone();
        function.entry_block = SelectedBlockId(0);
        function.blocks = vec![b0, b1].into();
        let mut contracts = (*function.contracts).clone();
        contracts.local_storage_slots = vec![SelectedLocalStorageSlot {
            id: local_slot,
            byte_size: 64,
            alignment: 32,
            reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
        }];
        contracts.memory_accesses.clear();
        contracts.boundary_settlements.clear();
        contracts.calls.clear();
        contracts.outgoing_arguments.clear();
        contracts.virtual_registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: fa_id,
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(256),
                class: vec256_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: load_id,
                    place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        function.contracts = Arc::new(contracts);
        let mut plan = (*base.plan()).clone();
        plan.functions = vec![function].into();
        let selected = SelectedProgram {
            plan: Arc::new(plan),
            optimization_unit: base.optimization_unit,
            work_schedule: base.work_schedule,
        };
        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(1),
            &environment,
            budget(),
            &dominance(&selected),
        )
        .expect("16-byte aligned Packed256 spill preserves live flags across conditional branch");
        assign(&environment, &spilled)
            .expect("home assignment succeeds after 16-byte aligned Packed256 spill");
    }
}

#[test]
fn forty_live_scalar_float_scratch_registers_recover_via_direct_float_frame_spills() {
    const COUNT: u32 = 40;
    let add_form = selected_instructions::IeeeFloatArithmeticForm {
        operation: selected_instructions::IeeeFloatArithmeticOperation::Add,
        format: IeeeFloatFormat::Binary64,
    };
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let materialize_i64 = keys.materialize_i64;
        let bits_to_f64 = keys.bits_to_float64.unwrap();
        let f64_to_bits = keys.float64_to_bits.unwrap();
        let fadd = keys.scalar_float_binary_reg.unwrap();
        let frame_address = keys.frame_address.unwrap();
        let store = keys.store.unwrap();

        let gpr_class = environment.constraint(materialize_i64).unwrap().operands[0].class;
        let float_class = environment.constraint(fadd).unwrap().operands[0].class;
        let out_slot = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };

        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let mut registers = Vec::new();

        // Seed register 0 (GPR) -> register 1 (scalar float base in FLOAT64 / VECTOR128).
        body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0x3ff0_0000_0000_0000),
            },
            materialize_i64,
            &[0],
        );
        registers.push(scratch(0, gpr_class, unsigned(64)));
        body.push(SelectedInstructionKind::BitsToFloat64, bits_to_f64, &[0, 1]);
        registers.push(scratch(
            1,
            float_class,
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ));

        // Define 40 live scalar float InstructionScratch registers simultaneously.
        let first_val = 2u32;
        for i in 0..COUNT {
            let dst = first_val + i;
            let lhs = if i == 0 { 1 } else { dst - 1 };
            body.push(
                SelectedInstructionKind::ScalarFloatBinaryReg { form: add_form },
                fadd,
                &[lhs, 1, dst],
            );
            registers.push(scratch(
                dst,
                float_class,
                ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
            ));
        }

        // Keep all 40 live simultaneously by folding them in reverse order into one sum.
        let mut acc = first_val + COUNT - 1;
        let mut next_reg = first_val + COUNT;
        for i in (0..COUNT - 1).rev() {
            let sum_reg = next_reg;
            next_reg += 1;
            body.push(
                SelectedInstructionKind::ScalarFloatBinaryReg { form: add_form },
                fadd,
                &[acc, first_val + i, sum_reg],
            );
            registers.push(scratch(
                sum_reg,
                float_class,
                ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
            ));
            acc = sum_reg;
        }

        // Convert final sum to bits and store to local slot so nothing is dead.
        let bits_reg = next_reg;
        next_reg += 1;
        body.push(
            SelectedInstructionKind::Float64ToBits,
            f64_to_bits,
            &[acc, bits_reg],
        );
        registers.push(scratch(bits_reg, gpr_class, unsigned(64)));
        let ptr_reg = next_reg;
        body.push(
            SelectedInstructionKind::FrameAddress {
                slot: slot_of(out_slot),
                byte_offset: 0,
            },
            frame_address,
            &[ptr_reg],
        );
        registers.push(scratch(ptr_reg, gpr_class, unsigned(64)));
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store,
            &[ptr_reg, bits_reg],
        );

        let slots = vec![SelectedLocalStorageSlot {
            id: out_slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(out_slot),
        }];
        let selected = program(&environment, slots, registers, body, Vec::new());

        let initial_err = assign(&environment, &selected).unwrap_err();
        assert!(
            matches!(
                initial_err,
                RegisterHomeError::NoCompatibleHome { function: 0, .. }
            ),
            "{target:?}: expected initial NoCompatibleHome for 40 live floats, got {initial_err:?}"
        );

        let alloc_keys = environment.allocation_constraint_keys();
        let availability = materialize_allocator_availability(
            environment.identity(),
            environment.target(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &alloc_keys,
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .unwrap();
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
        let initial_facts = selected_instruction_analyses::UnsealedRecoveryFacts::from_validated(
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
                        environment: &environment,
                        availability: &availability,
                        budget: budget(),
                    },
                )
                .unwrap_or_else(|err| {
                    panic!("{target:?}: 40 live scalar float scratch registers must recover without NoCompatibleHome, got {err:?}")
                });

        let func = &recovered.function;
        let instrs = &func.blocks[0].instructions;
        let float_stores = instrs
            .iter()
            .filter(|inst| matches!(inst.kind, SelectedInstructionKind::StoreFloat64Frame { .. }))
            .count();
        let float_loads = instrs
            .iter()
            .filter(|inst| matches!(inst.kind, SelectedInstructionKind::LoadFloat64Frame { .. }))
            .count();
        assert!(
            float_stores > 0 && float_loads > 0,
            "{target:?}: expected direct StoreFloat64Frame/LoadFloat64Frame spills (stores={float_stores}, loads={float_loads})"
        );
        // Only the 1 original seed BitsToFloat64 and 1 final Float64ToBits should exist — zero spill bit-conversions.
        let to_bits_count = instrs
            .iter()
            .filter(|inst| matches!(inst.kind, SelectedInstructionKind::Float64ToBits))
            .count();
        assert_eq!(
            to_bits_count, 1,
            "{target:?}: direct float spilling must not emit Float64ToBits round-trips"
        );
        for slot in &func.local_storage_slots {
            if matches!(slot.id, LocalStorageSlotId::Spill { .. }) {
                assert_eq!(
                    (slot.byte_size, slot.alignment),
                    (8, 8),
                    "{target:?}: scalar float spill slot must be 8-byte aligned 8-byte storage"
                );
            }
        }
        crate::allocation::verify_function_register_homes(
            &recovered.function,
            &recovered.ranges,
            &recovered.homes,
            &environment,
        )
        .unwrap();
    }
}

#[test]
fn packed_zero_pressure_recovers_without_frame_spills() {
    check_packed_pressure(true);
}

#[test]
fn packed_load_pressure_recovers_via_aligned_frame_spills() {
    check_packed_pressure(false);
}

fn check_packed_pressure(zeros: bool) {
    const COUNT: u32 = 40;
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let zero = keys.packed_materialize_zero.unwrap();
        let store = keys.packed_store_128.unwrap();
        let frame_address = keys.frame_address.unwrap();
        let vector_class = environment.constraint(zero).unwrap().operands[0].class;
        let pointer_class = environment.constraint(frame_address).unwrap().operands[0].class;
        let array = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };

        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let mut registers = Vec::new();
        let ptr = 0;
        body.push(
            SelectedInstructionKind::FrameAddress {
                slot: slot_of(array),
                byte_offset: 0,
            },
            frame_address,
            &[ptr],
        );
        registers.push(scratch(ptr, pointer_class, unsigned(64)));
        for v in 1..=COUNT {
            if zeros {
                body.push(SelectedInstructionKind::PackedMaterializeZero, zero, &[v]);
            } else {
                body.push(
                    SelectedInstructionKind::PackedLoad128 {
                        byte_offset: 16 * (v - 1),
                    },
                    keys.packed_load_128.unwrap(),
                    &[ptr, v],
                );
            }
            registers.push(scratch(v, vector_class, unsigned(128)));
        }
        for v in (1..=COUNT).rev() {
            body.push(
                SelectedInstructionKind::PackedStore128 {
                    byte_offset: 16 * (v - 1),
                },
                store,
                &[ptr, v],
            );
        }
        let slots = vec![SelectedLocalStorageSlot {
            id: array,
            byte_size: 16 * COUNT,
            alignment: 16,
            reason: selected_instructions::StackSlotReason::for_test_slot(array),
        }];
        let selected = program(&environment, slots, registers, body, Vec::new());

        let initial_err = assign(&environment, &selected).unwrap_err();
        assert!(
            matches!(
                initial_err,
                RegisterHomeError::NoCompatibleHome { function: 0, .. }
            ),
            "{target:?}: expected initial NoCompatibleHome for 40 live Vector128s, got {initial_err:?}"
        );

        let alloc_keys = environment.allocation_constraint_keys();
        let availability = materialize_allocator_availability(
            environment.identity(),
            environment.target(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &alloc_keys,
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .unwrap();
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
        let initial_facts = selected_instruction_analyses::UnsealedRecoveryFacts::from_validated(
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
                    environment: &environment,
                    availability: &availability,
                    budget: budget(),
                },
            )
            .unwrap_or_else(|err| {
                panic!("{target:?}: 40 live Vector128 registers must recover cleanly, got {err:?}")
            });

        let func = &recovered.function;
        let instrs = &func.blocks[0].instructions;
        let stores = instrs
            .iter()
            .filter(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedStore128Frame { .. }
                )
            })
            .count();
        let loads = instrs
            .iter()
            .filter(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedLoad128Frame { .. }
                )
            })
            .count();
        let spill_slots = func
            .local_storage_slots
            .iter()
            .filter(|slot| matches!(slot.id, LocalStorageSlotId::Spill { .. }))
            .count();
        assert_eq!(
            instrs
                .iter()
                .filter(|inst| matches!(inst.kind, SelectedInstructionKind::PackedStore128 { .. }))
                .count(),
            COUNT as usize
        );
        if zeros {
            assert_eq!(
                (stores, loads, spill_slots),
                (0, 0, 0),
                "{target:?}: packed zero recovery"
            );
        } else {
            assert!(
                stores > 0 && loads > 0 && spill_slots > 0,
                "{target:?}: loaded vectors must spill"
            );
        }
        for slot in &func.local_storage_slots {
            if matches!(slot.id, LocalStorageSlotId::Spill { .. }) {
                assert_eq!(
                    (slot.byte_size, slot.alignment),
                    (16, 16),
                    "{target:?}: Vector128 spill slot must be 16-byte aligned 16-byte storage"
                );
            }
        }
        crate::allocation::verify_function_register_homes(
            &recovered.function,
            &recovered.ranges,
            &recovered.homes,
            &environment,
        )
        .unwrap();
    }
}

fn recover_full_pressure(
    environment: &ValidatedTargetRegisterEnvironment,
    selected: &SelectedProgram,
) -> (
    usize,
    crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecovered,
) {
    use crate::allocation::assignment::runtime_spill::recovery::recover_single_function;
    use crate::allocation::home_assignment::compute::compute_function;
    use selected_instruction_analyses::UnsealedRecoveryFacts;

    let liveness = analyze_liveness(selected).unwrap();
    let ranges = analyze_live_ranges(selected, &liveness).unwrap();
    let availability = materialize_allocator_availability(
        environment.identity(),
        environment.target(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
    )
    .unwrap();
    let legality = analyze_allocation_legality(
        &ranges,
        &availability,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &environment.allocation_constraint_keys(),
    )
    .unwrap();
    let mut pressure = vec![];
    let failure = compute_function(
        0,
        &legality.plan().functions[0],
        &ranges.plan().functions[0],
        Some(&selected.plan.functions[0]),
        environment.physical(),
        Some(&mut pressure),
    )
    .unwrap_err();
    let failure_count = pressure.len();
    pressure.reverse();
    pressure.pop();
    let facts = UnsealedRecoveryFacts::from_validated(&liveness, &ranges, &legality);
    let recovered = recover_single_function(
        crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecoveryInput {
            function_index: 0,
            initial_program: selected.clone(),
            initial_facts: facts,
            initial_failure: failure,
            pending_pressure: pressure,
            environment,
            availability: &availability,
            budget: budget(),
        },
    )
    .unwrap();
    (failure_count, recovered)
}

#[test]
fn direct_spill_batch_does_not_evict_extra_call_survivors() {
    check_call_pressure(false);
}

#[test]
fn short_lived_constants_do_not_disrupt_spilling_call_survivors() {
    check_call_pressure(true);
}

fn check_call_pressure(with_constants: bool) {
    use selected_instructions::SelectedCallTarget;

    let environment = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    let keys = environment.selected_keys();
    let class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let mut body = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    let call = |machine| SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(MachineId::new(machine).unwrap()),
    };
    let result = |id, instruction| VirtualRegister {
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand: 1,
        },
        ..scratch(id, class, unsigned(64))
    };

    // Copy the seed out of RAX and feed it to 24 opaque calls through RCX.
    body.push(call(2), keys.call_scalar[0], &[0]);
    body.push(SelectedInstructionKind::CopyI64, keys.copy_i64, &[0, 1]);
    let mut registers = vec![
        scratch(0, class, unsigned(64)),
        result(1, SelectedInstructionId(1)),
    ];
    let mut held_results = Vec::new();
    for call_index in 0..24 {
        let constant = registers.len() as u32;
        if with_constants {
            let instruction = body.push(
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(call_index + 1),
                },
                keys.materialize_i64,
                &[constant],
            );
            registers.push(VirtualRegister {
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand: 0,
                },
                ..scratch(constant, class, unsigned(64))
            });
        }
        let argument = registers.len() as u32;
        let returned = argument + 1;
        let held = argument + 2;
        let copy_argument = body.push(
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            &[1, argument],
        );
        let invoke = body.push(call(3), keys.call_scalar[1], &[argument, returned]);
        let copy_result = body.push(
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            &[returned, held],
        );
        registers.extend([
            result(argument, copy_argument),
            result(returned, invoke),
            result(held, copy_result),
        ]);
        if with_constants {
            body.push(
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                &[constant],
            );
        }
        held_results.push(held);
    }
    for held in held_results {
        body.push(
            SelectedInstructionKind::CompareI64Zero,
            keys.compare_i64_zero,
            &[held],
        );
    }
    let selected = program(&environment, vec![], registers, body, vec![]);
    let (failure_count, recovered) = recover_full_pressure(&environment, &selected);
    // At the last argument setup 23 earlier results and the seed compete
    // for eight call-preserved homes. In the second case each constant
    // also needs a home across its call. Recover the entire backlog.
    assert_eq!(failure_count, if with_constants { 34 } else { 16 });
    crate::allocation::verify_function_register_homes(
        &recovered.function,
        &recovered.ranges,
        &recovered.homes,
        &environment,
    )
    .unwrap();

    let mut constants = 0;
    let mut stores = 0;
    let mut reloads = 0;
    for row in &recovered.function.blocks[0].instructions {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
        )]
        match row.kind {
            SelectedInstructionKind::MaterializeI64 { .. } => constants += 1,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register }),
                ..
            } => {
                assert_ne!(register, VirtualRegisterId(1), "keep the seed resident");
                stores += 1;
            }
            SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
                ..
            } => reloads += 1,
            _ => {}
        }
    }
    // The 24 short-lived constants cross one call each. Rebuilding
    // neighbors used to add 18 more copies while leaving the same spills.
    if with_constants {
        assert!(constants <= 26, "unnecessary constant copies: {constants}");
    }
    assert_eq!((stores, reloads), (16, 16));
}

#[test]
fn loop_pressure_spills_the_vector_used_only_after_exit() {
    let (env, mut selected) = seventeen_live_vectors(unsigned(128));
    let keys = env.selected_keys();
    let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
    let entry = &mut function.blocks[0];
    let mut stores = entry.instructions.split_off((VECTORS + 1) as usize);
    let pointer = entry.instructions.pop().unwrap();
    let load = |id: u32| {
        crate::allocation::rewrites::instruction(
            SelectedInstructionId(id),
            SelectedInstructionKind::PackedLoad128 {
                byte_offset: 16 * id,
            },
            env.constraint(keys.packed_load_128.unwrap()).unwrap(),
            &[VirtualRegisterId(VECTORS), VirtualRegisterId(id)],
        )
    };
    let local_vector = load(entry.instructions.pop().unwrap().id.0);
    for row in &mut entry.instructions {
        *row = load(row.id.0);
    }
    entry.instructions.insert(0, pointer);
    let exit_use = stores.pop().unwrap();
    let successor = |id: u32, edge: u64| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(edge).unwrap()),
        block: SelectedBlockId(id),
        source_target: BlockId::new(u64::from(id) + 1).unwrap(),
        bindings: vec![],
        structural_bindings: vec![],
        structural_case: None,
        work: vec![],
    };
    let instruction = |id, kind, key, regs: &[VirtualRegisterId]| {
        crate::allocation::rewrites::instruction(
            SelectedInstructionId(id),
            kind,
            env.constraint(key).unwrap(),
            regs,
        )
    };
    let ret = std::mem::replace(
        &mut entry.terminator,
        SelectedTerminator::Jump {
            instruction: instruction(100, SelectedInstructionKind::Jump, keys.jump, &[]),
            successor: successor(1, 2),
        },
    );
    let branch = |id, block, edge| SelectedTerminator::ConditionalBranchZero {
        instruction: instruction(
            id,
            SelectedInstructionKind::ConditionalBranchZero,
            keys.conditional_branch,
            &[],
        ),
        when_nonzero: successor(block, edge),
        when_zero: successor(block + 1, edge + 1),
    };
    let compare = |id| {
        instruction(
            id,
            SelectedInstructionKind::CompareI64Zero,
            keys.compare_i64_zero,
            &[VirtualRegisterId(VECTORS)],
        )
    };
    let mut body = vec![local_vector];
    body.extend(stores);
    body.push(compare(101));
    // Several uses in a subsequent loop make v0 expensive under the old
    // whole-function frequency heuristic, although none execute here.
    let mut later = vec![exit_use.clone()];
    for id in 103..111 {
        let mut row = exit_use.clone();
        row.id = SelectedInstructionId(id);
        later.push(row);
    }
    later.push(compare(111));
    for (id, instructions, terminator) in [
        (1, body, branch(102, 1, 3)),
        (2, later, branch(112, 2, 5)),
        (3, vec![], ret),
    ] {
        function.blocks.push(SelectedBlock {
            id: SelectedBlockId(id),
            origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(id) + 1).unwrap()),
            instructions,
            terminator,
        });
    }
    let (_, recovered) = recover_full_pressure(&env, &selected);
    let traffic: Vec<_> = recovered
        .function
        .blocks
        .iter()
        .map(|block| {
            block
                .instructions
                .iter()
                .filter_map(|row| {
                    #[allow(
                        clippy::wildcard_enum_match_arm,
                        reason = "test filters full 595+ variant SelectedInstructionKind catalog for spill loads and stores"
                    )]
                    match row.kind {
                        SelectedInstructionKind::PackedLoad128Frame {
                            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register }),
                            ..
                        } => Some(("reload", register.0)),
                        SelectedInstructionKind::PackedStore128Frame {
                            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register }),
                            ..
                        } => Some(("store", register.0)),
                        _ => None,
                    }
                })
                .collect::<Vec<_>>()
        })
        .collect();

    assert_eq!(
        traffic,
        [vec![("store", 0)], vec![], vec![("reload", 0)], vec![]]
    );
    Arc::make_mut(&mut selected.plan)
        .functions
        .replace_shared(0, recovered.function);
    assign(&env, &selected).expect("the rewritten program assigns all 17 vector homes");
}

#[test]
fn x86_incoming_stack_arg_load_rematerializes_without_spill_slot_across_live_flags() {
    let environment = environment();
    let keys = environment.selected_keys();
    let gpr_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let incoming_slot = FrameStorageSlotId::Incoming {
        parameter_index: 6,
        abi_stack_byte_offset: 0,
    };

    let mut body = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    let load_id = body.push(
        SelectedInstructionKind::Load64Frame {
            slot: incoming_slot,
            byte_offset: 0,
        },
        keys.load64_frame.unwrap(),
        &[0],
    );
    body.push(
        SelectedInstructionKind::CompareI64Immediate {
            immediate: IntegerValue::Unsigned(0),
        },
        keys.compare_i64_immediate,
        &[0],
    );
    body.push(
        SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
        keys.add_i64_immediate,
        &[0, 1],
    );
    body.push(
        SelectedInstructionKind::MaterializeBooleanEqual,
        keys.materialize_boolean,
        &[2],
    );
    let registers = vec![
        VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: unsigned(64),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: load_id,
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        scratch(1, gpr_class, unsigned(64)),
        scratch(2, gpr_class, unsigned(64)),
    ];
    let selected = program(&environment, Vec::new(), registers, body, Vec::new());
    let remat = rematerialize_selected_runtime_value(
        &selected,
        0,
        VirtualRegisterId(0),
        &environment,
        budget(),
        &dominance(&selected),
    )
    .expect("incoming stack-arg Load64Frame must rematerialize cleanly across live flags");
    assert!(
        remat.selected_plan().functions[0]
            .contracts
            .local_storage_slots
            .is_empty(),
        "rematerializing an incoming stack arg must not allocate a local spill slot"
    );
    let incoming_loads = remat.selected_plan().functions[0].blocks[0]
        .instructions
        .iter()
        .filter(|inst| {
            inst.kind
                == SelectedInstructionKind::Load64Frame {
                    slot: incoming_slot,
                    byte_offset: 0,
                }
        })
        .count();
    assert!(
        incoming_loads >= 3,
        "expected incoming stack-arg load rematerialized before uses, got {incoming_loads}"
    );
    assign(&environment, &remat).expect("home assignment succeeds after incoming arg remat");
}

#[test]
fn x86_byte_literal_image_address_and_incoming_frame_address_rematerialize() {
    let environment = environment();
    let keys = environment.selected_keys();
    let gpr_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;

    // 1. ByteLiteral ImageAddress rematerializes cleanly without a spill slot.
    let img_kind = SelectedInstructionKind::ImageAddress {
        reference: selected_instructions::SelectedImageAddressReference::ByteLiteral {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        },
    };
    let mut body_img = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    let img_def = body_img.push(img_kind, keys.byte_literal_image_address.unwrap(), &[0]);
    body_img.push(
        SelectedInstructionKind::WrappingAddI64Immediate { offset: 4 },
        keys.add_i64_immediate,
        &[0, 1],
    );
    body_img.push(
        SelectedInstructionKind::WrappingAddI64Immediate { offset: 8 },
        keys.add_i64_immediate,
        &[0, 2],
    );
    let regs_img = vec![
        VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: unsigned(64),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: img_def,
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        scratch(1, gpr_class, unsigned(64)),
        scratch(2, gpr_class, unsigned(64)),
    ];
    let selected_img = program(&environment, Vec::new(), regs_img, body_img, Vec::new());
    let remat_img = rematerialize_selected_runtime_value(
        &selected_img,
        0,
        VirtualRegisterId(0),
        &environment,
        budget(),
        &dominance(&selected_img),
    )
    .expect("ByteLiteral ImageAddress must rematerialize cleanly");
    assert!(
        remat_img.selected_plan().functions[0]
            .contracts
            .local_storage_slots
            .is_empty(),
        "rematerializing ByteLiteral ImageAddress must not allocate a spill slot"
    );
    assign(&environment, &remat_img).expect("home assignment succeeds after ImageAddress remat");

    // 2. Incoming FrameAddress rematerializes cleanly across live RFLAGS without a spill slot.
    let incoming_slot = FrameStorageSlotId::Incoming {
        parameter_index: 6,
        abi_stack_byte_offset: 0,
    };
    let frame_kind = SelectedInstructionKind::FrameAddress {
        slot: incoming_slot,
        byte_offset: 0,
    };
    let mut body_in = Body {
        environment: &environment,
        instructions: Vec::new(),
    };
    let frame_def = body_in.push(frame_kind, keys.frame_address.unwrap(), &[0]);
    body_in.push(
        SelectedInstructionKind::CompareI64Immediate {
            immediate: IntegerValue::Unsigned(0),
        },
        keys.compare_i64_immediate,
        &[0],
    );
    body_in.push(
        SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
        keys.add_i64_immediate,
        &[0, 1],
    );
    body_in.push(
        SelectedInstructionKind::MaterializeBooleanEqual,
        keys.materialize_boolean,
        &[2],
    );
    let regs_in = vec![
        VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: unsigned(64),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: frame_def,
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        scratch(1, gpr_class, unsigned(64)),
        scratch(2, gpr_class, unsigned(64)),
    ];
    let selected_in = program(&environment, Vec::new(), regs_in, body_in, Vec::new());
    let remat_in = rematerialize_selected_runtime_value(
        &selected_in,
        0,
        VirtualRegisterId(0),
        &environment,
        budget(),
        &dominance(&selected_in),
    )
    .expect("Incoming FrameAddress must rematerialize cleanly across live flags");
    assert!(
        remat_in.selected_plan().functions[0]
            .contracts
            .local_storage_slots
            .is_empty(),
        "rematerializing Incoming FrameAddress must not allocate a spill slot"
    );
    assign(&environment, &remat_in)
        .expect("home assignment succeeds after Incoming FrameAddress remat");
}

#[test]
fn x86_call_boundary_split_and_call_free_loop_preheader_hoist_eliminate_loop_reloads() {
    let env = environment();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let call_key = keys.call_unit[0];
    let make_inst = |id, kind, key, regs: &[VirtualRegisterId]| {
        crate::allocation::rewrites::instruction(
            SelectedInstructionId(id),
            kind,
            env.constraint(key).unwrap(),
            regs,
        )
    };
    let succ = |id: u32, edge: u64| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(edge).unwrap()),
        block: SelectedBlockId(id),
        source_target: BlockId::new(u64::from(id) + 1).unwrap(),
        bindings: vec![],
        structural_bindings: vec![],
        structural_case: None,
        work: vec![],
    };
    let count_frame_loads = |block: &SelectedBlock| -> usize {
        block
            .instructions
            .iter()
            .filter(|inst| matches!(inst.kind, SelectedInstructionKind::Load64Frame { .. }))
            .count()
    };

    // Case 1: `B0 (def v0) -> B1 (call-free loop using v0) -> B2 (call; use v0; ret)`.
    // Call-boundary split must retain `v0` in B1 (0 reloads in loop) and reload only in B2.
    {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let def_id = body.push(
            SelectedInstructionKind::WrappingAddI64Immediate { offset: 7 },
            keys.add_i64_immediate,
            &[1, 0],
        );
        let registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: def_id,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, gpr_class, unsigned(64)),
            scratch(3, gpr_class, unsigned(64)),
        ];
        let mut selected = program(&env, Vec::new(), registers, body, Vec::new());
        let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
        let ret_term = std::mem::replace(
            &mut function.blocks[0].terminator,
            SelectedTerminator::Jump {
                instruction: make_inst(100, SelectedInstructionKind::Jump, keys.jump, &[]),
                successor: succ(1, 2),
            },
        );
        let loop_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![
                make_inst(
                    101,
                    SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
                    keys.add_i64_immediate,
                    &[VirtualRegisterId(0), VirtualRegisterId(2)],
                ),
                make_inst(
                    102,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    &[VirtualRegisterId(2)],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranchZero {
                instruction: make_inst(
                    103,
                    SelectedInstructionKind::ConditionalBranchZero,
                    keys.conditional_branch,
                    &[],
                ),
                when_nonzero: succ(1, 3),
                when_zero: succ(2, 4),
            },
        };
        let call_block = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![
                make_inst(
                    104,
                    SelectedInstructionKind::CallUnit {
                        target: selected_instructions::SelectedCallTarget::Machine(
                            MachineId::new(2).unwrap(),
                        ),
                    },
                    call_key,
                    &[],
                ),
                make_inst(
                    105,
                    SelectedInstructionKind::WrappingAddI64Immediate { offset: 2 },
                    keys.add_i64_immediate,
                    &[VirtualRegisterId(0), VirtualRegisterId(3)],
                ),
            ],
            terminator: ret_term,
        };
        function.blocks.push(loop_block);
        function.blocks.push(call_block);

        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(0),
            &env,
            budget(),
            &dominance(&selected),
        )
        .expect("call-boundary split spill succeeds");
        let f = &spilled.selected_plan().functions[0];
        assert_eq!(
            count_frame_loads(&f.blocks[1]),
            0,
            "hot call-free loop B1 must have ZERO stack reloads under call-boundary split"
        );
        assert_eq!(
            count_frame_loads(&f.blocks[2]),
            1,
            "cold post-call block B2 must reload v0 once after the call"
        );
        assign(&env, &spilled).expect("home assignment succeeds after call-boundary split");
    }

    // Case 2: `B0 (def v0; call; jmp B1) -> B1 (call-free loop using v0) -> B2 (ret)`.
    // Loop-preheader hoist must emit 1 Load64Frame at end of B0 and 0 reloads inside B1.
    {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let def_id = body.push(
            SelectedInstructionKind::WrappingAddI64Immediate { offset: 7 },
            keys.add_i64_immediate,
            &[1, 0],
        );
        body.push(
            SelectedInstructionKind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(2).unwrap(),
                ),
            },
            call_key,
            &[],
        );
        let registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: def_id,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, gpr_class, unsigned(64)),
        ];
        let mut selected = program(&env, Vec::new(), registers, body, Vec::new());
        let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
        let ret_term = std::mem::replace(
            &mut function.blocks[0].terminator,
            SelectedTerminator::Jump {
                instruction: make_inst(100, SelectedInstructionKind::Jump, keys.jump, &[]),
                successor: succ(1, 2),
            },
        );
        let loop_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![
                make_inst(
                    101,
                    SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
                    keys.add_i64_immediate,
                    &[VirtualRegisterId(0), VirtualRegisterId(2)],
                ),
                make_inst(
                    102,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    &[VirtualRegisterId(2)],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranchZero {
                instruction: make_inst(
                    103,
                    SelectedInstructionKind::ConditionalBranchZero,
                    keys.conditional_branch,
                    &[],
                ),
                when_nonzero: succ(1, 3),
                when_zero: succ(2, 4),
            },
        };
        let exit_block = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: ret_term,
        };
        function.blocks.push(loop_block);
        function.blocks.push(exit_block);

        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(0),
            &env,
            budget(),
            &dominance(&selected),
        )
        .expect("call-free loop preheader hoist spill succeeds");
        let f = &spilled.selected_plan().functions[0];
        assert_eq!(
            count_frame_loads(&f.blocks[0]),
            1,
            "preheader B0 must hoist exactly 1 Load64Frame after the call"
        );
        assert_eq!(
            count_frame_loads(&f.blocks[1]),
            0,
            "hot call-free loop B1 must have ZERO stack reloads after preheader hoisting"
        );
        assign(&env, &spilled).expect("home assignment succeeds after preheader hoist");
    }

    // Case 3: Leaf function (no calls) with multi-predecessor loop entry diamond:
    // `B0 (def v0; branch B1/B2) -> {B1, B2} -> B3 (loop using v0) -> B4 (ret)`.
    // Must hoist 1 Load64Frame into `idom(B3) == B0` and emit 0 reloads inside B3!
    {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let def_id = body.push(
            SelectedInstructionKind::WrappingAddI64Immediate { offset: 7 },
            keys.add_i64_immediate,
            &[1, 0],
        );
        body.push(
            SelectedInstructionKind::CompareI64Zero,
            keys.compare_i64_zero,
            &[1],
        );
        let registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: def_id,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, gpr_class, unsigned(64)),
        ];
        let mut selected = program(&env, Vec::new(), registers, body, Vec::new());
        let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
        let ret_term = std::mem::replace(
            &mut function.blocks[0].terminator,
            SelectedTerminator::ConditionalBranchZero {
                instruction: make_inst(
                    100,
                    SelectedInstructionKind::ConditionalBranchZero,
                    keys.conditional_branch,
                    &[],
                ),
                when_nonzero: succ(1, 2),
                when_zero: succ(2, 3),
            },
        );
        let b1 = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: make_inst(101, SelectedInstructionKind::Jump, keys.jump, &[]),
                successor: succ(3, 4),
            },
        };
        let b2 = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: make_inst(102, SelectedInstructionKind::Jump, keys.jump, &[]),
                successor: succ(3, 5),
            },
        };
        let b3_loop = SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![
                make_inst(
                    103,
                    SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
                    keys.add_i64_immediate,
                    &[VirtualRegisterId(0), VirtualRegisterId(2)],
                ),
                make_inst(
                    104,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    &[VirtualRegisterId(2)],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranchZero {
                instruction: make_inst(
                    105,
                    SelectedInstructionKind::ConditionalBranchZero,
                    keys.conditional_branch,
                    &[],
                ),
                when_nonzero: succ(3, 6),
                when_zero: succ(4, 7),
            },
        };
        let b4_exit = SelectedBlock {
            id: SelectedBlockId(4),
            origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
            instructions: Vec::new(),
            terminator: ret_term,
        };
        function.blocks.push(b1);
        function.blocks.push(b2);
        function.blocks.push(b3_loop);
        function.blocks.push(b4_exit);

        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(0),
            &env,
            budget(),
            &dominance(&selected),
        )
        .expect("leaf multi-predecessor loop idom hoist spill succeeds");
        let f = &spilled.selected_plan().functions[0];
        assert_eq!(
            count_frame_loads(&f.blocks[0]),
            1,
            "idom(B3)==B0 must hoist exactly 1 Load64Frame"
        );
        assert_eq!(
            count_frame_loads(&f.blocks[3]),
            0,
            "multi-predecessor loop B3 must have ZERO stack reloads"
        );
        assign(&env, &spilled).expect("home assignment succeeds after idom hoist");
    }
}

fn shared_borrow(selected: &mut SelectedProgram, shared_place: PlaceId) {
    let struct_ty = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
    let plan = std::sync::Arc::make_mut(&mut selected.plan);
    let contracts = std::sync::Arc::make_mut(&mut plan.functions[0].contracts);
    contracts.structural = Some(target_vocabulary::LegalizedStructuralContract {
        result: None,
        structural_types: Default::default(),
        parameters: vec![target_vocabulary::LegalizedCallUnitParameter {
            semantic: terminal_psi::StructuralParameterDeclaration {
                place: shared_place,
                position: 0,
                structural_type: struct_ty,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                access: terminal_psi::StructuralAccess::SharedBorrow,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            },
            target: target_vocabulary::TargetStructuralParameter {
                place: shared_place,
                structural_type: struct_ty,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                access: terminal_psi::StructuralAccess::SharedBorrow,
                projected_qualifications: std::sync::Arc::from([]),
                shape: calling_conventions::ValueShape::integer(8, 8),
                placement: calling_conventions::ValuePlacement {
                    shape: calling_conventions::ValueShape::integer(8, 8),
                    locations: Vec::new(),
                },
            },
        }],
        structural_places: Vec::new(),
        entry_claims: Vec::new(),
        block_entry_claims: Vec::new(),
        published_service_ceiling: Vec::new(),
    });
}

#[test]
fn packed_broadcast_requires_a_stable_scalar_and_load_requires_a_shared_base() {
    use SelectedInstructionKind as Kind;
    let environment = environment();
    let keys = environment.selected_keys();
    let scalar_class = environment
        .constraint(keys.materialize_i64)
        .unwrap()
        .operands[0]
        .class;
    for (kind, key, store, store_key, bits) in [
        (
            Kind::PackedBroadcastGpr {
                lane_bytes: 4,
                half_width: false,
            },
            keys.packed_broadcast_gpr,
            Kind::PackedStore128 { byte_offset: 0 },
            keys.packed_store_128,
            128,
        ),
        (
            Kind::PackedBroadcastGpr256 { lane_bytes: 4 },
            keys.packed_load_256,
            Kind::PackedStore256 { byte_offset: 0 },
            keys.packed_store_256,
            256,
        ),
        (
            Kind::PackedBroadcastGpr512 { lane_bytes: 4 },
            keys.packed_load_512,
            Kind::PackedStore512 { byte_offset: 0 },
            keys.packed_store_512,
            512,
        ),
        (
            Kind::PackedLoad512 { byte_offset: 64 },
            keys.packed_load_512,
            Kind::PackedStore512 { byte_offset: 0 },
            keys.packed_store_512,
            512,
        ),
    ] {
        let key = key.unwrap();
        let vector_class = environment.constraint(key).unwrap().operands[1].class;
        for redefine in [false, true] {
            let mut body = Body {
                environment: &environment,
                instructions: Vec::new(),
            };
            body.push(
                Kind::MaterializeI64 {
                    value: IntegerValue::Unsigned(7),
                },
                keys.materialize_i64,
                &[0],
            );
            body.push(kind, key, &[0, 1]);
            body.push(
                Kind::MaterializeI64 {
                    value: IntegerValue::Unsigned(9),
                },
                keys.materialize_i64,
                &[if redefine { 0 } else { 2 }],
            );
            body.push(store, store_key.unwrap(), &[0, 1]);
            let mut registers = vec![
                scratch(0, scalar_class, unsigned(64)),
                VirtualRegister {
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                    ..scratch(1, vector_class, unsigned(bits))
                },
            ];
            if !redefine {
                registers.push(scratch(2, scalar_class, unsigned(64)));
            }
            let selected = program(&environment, Vec::new(), registers, body, Vec::new());
            let result = rematerialize_selected_runtime_value(
                &selected,
                0,
                VirtualRegisterId(1),
                &environment,
                budget(),
                &dominance(&selected),
            );
            if redefine || matches!(kind, Kind::PackedLoad512 { .. }) {
                assert!(matches!(
                    result,
                    Err(RuntimeRematerializationError::UnsupportedValue)
                ));
            } else {
                let remat = result.unwrap();
                let regenerated = &remat.selected_plan().functions[0].blocks[0].instructions[3];
                assert_eq!(regenerated.kind, kind);
                assert_eq!(
                    regenerated.operands[0].virtual_register,
                    VirtualRegisterId(0)
                );
            }
        }
    }
}

#[test]
fn zmm_pressure_rematerializes_without_spill_slots() {
    use SelectedInstructionKind as Kind;
    use target::{X86FeatureSet, X86TargetFeature};
    let environment = environment();
    let keys = environment.selected_keys();
    let load = keys.packed_load_512.unwrap();
    let vector_class = environment.constraint(load).unwrap().operands[1].class;
    let scalar_class = environment.constraint(load).unwrap().operands[0].class;
    assert_eq!(homes_in(&environment, vector_class), 32);
    for (kind, key) in [
        (
            Kind::PackedMaterializeZero512,
            keys.packed_materialize_zero_512.unwrap(),
        ),
        (Kind::PackedLoad512 { byte_offset: 64 }, load),
        (Kind::PackedBroadcastGpr512 { lane_bytes: 4 }, load),
    ] {
        let mut body = Body {
            environment: &environment,
            instructions: Vec::new(),
        };
        let place = PlaceId::new(1).unwrap();
        let mut registers = vec![scratch(0, scalar_class, unsigned(64))];
        if matches!(kind, Kind::PackedLoad512 { .. }) {
            registers[0].origin = VirtualRegisterOrigin::StructuralParameter {
                parameter_index: 0,
                place,
            };
        } else {
            body.push(
                Kind::MaterializeI64 {
                    value: IntegerValue::Unsigned(7),
                },
                keys.materialize_i64,
                &[0],
            );
        }
        for vector in 1..=33 {
            let operands = [0, vector];
            let first = usize::from(kind == Kind::PackedMaterializeZero512);
            let instruction = body.push(kind, key, &operands[first..]);
            registers.push(VirtualRegister {
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand: (1 - first) as u16,
                },
                ..scratch(vector, vector_class, unsigned(512))
            });
        }
        let output = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let instruction = body.push(
            Kind::FrameAddress {
                slot: slot_of(output),
                byte_offset: 0,
            },
            keys.frame_address.unwrap(),
            &[34],
        );
        registers.push(VirtualRegister {
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand: 0,
            },
            ..scratch(34, scalar_class, unsigned(64))
        });
        for vector in (1..=33).rev() {
            body.push(
                Kind::PackedStore512 {
                    byte_offset: (vector - 1) * 64,
                },
                keys.packed_store_512.unwrap(),
                &[34, vector],
            );
        }
        let slots = vec![SelectedLocalStorageSlot {
            id: output,
            byte_size: 33 * 64,
            alignment: 16,
            reason: selected_instructions::StackSlotReason::for_test_slot(output),
        }];
        let mut selected = program(&environment, slots, registers, body, Vec::new());
        if matches!(kind, Kind::PackedLoad512 { .. }) {
            shared_borrow(&mut selected, place);
        }
        let plan = Arc::make_mut(&mut selected.plan);
        plan.contracts =
            Arc::new((*plan.contracts).clone().with_x86_deployment_features(
                X86FeatureSet::from_feature(X86TargetFeature::Avx512f),
            ));
        let initial_err = assign(&environment, &selected).unwrap_err();
        assert!(matches!(
            initial_err,
            RegisterHomeError::NoCompatibleHome { .. }
        ));
        let alloc_keys = environment.allocation_constraint_keys();
        let availability = materialize_allocator_availability(
            environment.identity(),
            environment.target(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &alloc_keys,
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .unwrap();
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
        let initial_facts = selected_instruction_analyses::UnsealedRecoveryFacts::from_validated(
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
                        environment: &environment,
                        availability: &availability,
                        budget: budget(),
                    },
                )
.unwrap();
        let function = &recovered.function;
        assert_eq!(function.local_storage_slots.len(), 1, "{kind:?} spilled");
        assert_eq!(function.local_storage_slots[0].id, output);
        assert!(
            function.blocks[0]
                .instructions
                .windows(2)
                .any(|pair| pair[0].kind == kind
                    && matches!(pair[1].kind, Kind::PackedStore512 { .. })
                    && pair[0].operands.last().unwrap().virtual_register
                        == pair[1].operands[1].virtual_register),
            "{kind:?} was not regenerated"
        );
    }
}

#[test]
fn x86_readonly_packed_load256_rematerializes_without_spill_slot_while_unknown_base_rejects() {
    let env = environment();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let load256_key = keys.packed_load_256.unwrap();
    let vec256_class = env.constraint(load256_key).unwrap().operands[1].class;
    let vec256_ty = unsigned(256);

    // 1. Positive: PackedLoad256 from a SharedBorrow structural parameter rematerializes cleanly.
    {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let load_def = body.push(
            SelectedInstructionKind::PackedLoad256 { byte_offset: 32 },
            load256_key,
            &[0, 1],
        );
        let add_key = keys
            .for_semantic(selected_instructions::MachineSemanticKind::PackedAddI16x16Reg)
            .unwrap();
        body.push(
            SelectedInstructionKind::PackedAddI16x16Reg,
            add_key,
            &[1, 1, 2],
        );
        body.push(
            SelectedInstructionKind::PackedAddI16x16Reg,
            add_key,
            &[1, 2, 3],
        );
        let shared_place = PlaceId::new(1).unwrap();
        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    parameter_index: 0,
                    place: shared_place,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: vec256_ty,
                class: vec256_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: load_def,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, vec256_class, vec256_ty),
            scratch(3, vec256_class, vec256_ty),
        ];
        let mut selected = program(&env, Vec::new(), regs, body, Vec::new());
        shared_borrow(&mut selected, shared_place);
        let remat = rematerialize_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(1),
            &env,
            budget(),
            &dominance(&selected),
        )
        .expect("read-only SharedBorrow PackedLoad256 must rematerialize cleanly");
        assert!(
            remat.selected_plan().functions[0]
                .contracts
                .local_storage_slots
                .is_empty(),
            "rematerializing read-only PackedLoad256 must not allocate a spill slot"
        );
        assign(&env, &remat).expect("home assignment succeeds after PackedLoad256 remat");
    }

    // 2. Negative: PackedLoad256 from an unknown EntryParameter pointer (not SharedBorrow) rejects.
    {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let load_def = body.push(
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            &[0, 1],
        );
        let add_key = keys
            .for_semantic(selected_instructions::MachineSemanticKind::PackedAddI16x16Reg)
            .unwrap();
        body.push(
            SelectedInstructionKind::PackedAddI16x16Reg,
            add_key,
            &[1, 1, 2],
        );
        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: vec256_ty,
                class: vec256_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: load_def,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, vec256_class, vec256_ty),
        ];
        let selected = program(&env, Vec::new(), regs, body, Vec::new());
        let err = rematerialize_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(1),
            &env,
            budget(),
            &dominance(&selected),
        );
        assert!(
            err.is_err(),
            "PackedLoad256 from non-proven-readonly base must NOT rematerialize"
        );
    }
}

#[test]
fn runtime_spill_and_rematerialization_refuse_borrowed_case_dispatch_pointer() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();

    let build_program = |attach_borrowed_case: bool| {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let def_v0 = body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(42),
            },
            keys.materialize_i64,
            &[0],
        );
        body.push(SelectedInstructionKind::CopyI64, keys.copy_i64, &[0, 1]);
        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: def_v0,
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(1, gpr_class, unsigned(64)),
        ];
        let mut selected = program(&env, Vec::new(), regs, body, Vec::new());
        let plan = Arc::make_mut(&mut selected.plan);
        let func = &mut plan.functions[0];
        let b0_insts = std::mem::take(&mut func.blocks[0].instructions);
        let target_b = BlockId::new(2).unwrap();
        let structural_case =
            attach_borrowed_case.then(|| selected_instructions::SelectedStructuralCaseEdge {
                source: selected_instructions::SelectedCaseDispatchSource::Borrowed {
                    place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    pointer: VirtualRegisterId(0),
                    byte_size: 16,
                },
                case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                case_tag: 0,
                payloads: Vec::new(),
                cleanup_actions: Vec::new(),
            });
        func.blocks = vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: b0_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(10),
                        kind: SelectedInstructionKind::Jump,
                        constraint: jump_row.key,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: Default::default(),
                    },
                    successor: SelectedSuccessor {
                        block: SelectedBlockId(1),
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        source_target: target_b,
                        role: SelectedSuccessorRole::Semantic,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case,
                        work: Vec::new(),
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(target_b),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(11),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_row.key,
                        operands: Default::default(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: Default::default(),
                    },
                    psi_return_edge: EdgeId::new(2).unwrap(),
                },
            },
        ]
        .into();
        selected
    };

    // Positive control without Borrowed case dispatch pointer: both rematerialization and spill succeed.
    let without_case = build_program(false);
    assert!(
        rematerialize_selected_runtime_value(
            &without_case,
            0,
            VirtualRegisterId(0),
            &env,
            budget(),
            &dominance(&without_case),
        )
        .is_ok(),
        "control constant v0 without Borrowed case pointer should rematerialize"
    );
    assert!(
        spill_selected_runtime_value(
            &without_case,
            0,
            VirtualRegisterId(0),
            &env,
            budget(),
            &dominance(&without_case),
        )
        .is_ok(),
        "control constant v0 without Borrowed case pointer should spill"
    );

    // With Borrowed { pointer: v0 }: rematerialization still fails closed, while
    // runtime spill admits v0 by emitting an end-of-block reload and rewriting
    // `structural_case.source.pointer` to the reloaded register.
    let with_case = build_program(true);
    assert!(matches!(
        rematerialize_selected_runtime_value(
            &with_case,
            0,
            VirtualRegisterId(0),
            &env,
            budget(),
            &dominance(&with_case),
        ),
        Err(RuntimeRematerializationError::UnsupportedUse)
    ));
    let spilled = spill_selected_runtime_value(
        &with_case,
        0,
        VirtualRegisterId(0),
        &env,
        budget(),
        &dominance(&with_case),
    )
    .expect("runtime spill should reload and rewrite Borrowed case dispatch pointer");
    let rewritten_fn = &spilled.transformed().functions[0];
    let SelectedTerminator::Jump { successor, .. } = &rewritten_fn.blocks[0].terminator else {
        panic!("expected Jump terminator");
    };
    let case = successor
        .structural_case
        .as_ref()
        .expect("expected preserved structural_case");
    let selected_instructions::SelectedCaseDispatchSource::Borrowed {
        pointer: rewritten_pointer,
        ..
    } = case.source
    else {
        panic!("expected Borrowed case dispatch source");
    };
    assert_ne!(
        rewritten_pointer,
        VirtualRegisterId(0),
        "Borrowed case dispatch pointer must be rewritten to the reloaded register"
    );
    assert!(
        rewritten_fn.blocks[0]
            .instructions
            .iter()
            .any(|inst| inst.operands.iter().any(|op| {
                op.virtual_register == rewritten_pointer
                    && op.access == register_model::RegisterOperandAccess::Def
            })),
        "reloaded Borrowed case dispatch pointer must be defined in the block"
    );
}

#[test]
fn multi_def_instruction_result_with_pre_origin_use_admits_spill_and_refuses_undefined_path() {
    let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();

    // CFG:
    //   b0 (entry/preheader): optionally defines v0 via CopyI64(v1 -> v0), jumps to b1
    //   b1 (sibling block): uses v0 (CopyI64(v0 -> v2)), jumps to b2
    //   b2 (origin block): uses v0 BEFORE origin def (CopyI64(v0 -> v3)),
    //                      redefines v0 at origin instruction (CopyI64(v4 -> v0)),
    //                      uses v0 AFTER origin def (CopyI64(v0 -> v5)), returns.
    // v0 has origin InstructionResult { instruction: origin_def_in_b2 }.
    // Positive: b0 defines v0 -> every path to b1 and b2 passes through b0's def.
    // Negative: b0 omits the def -> path entry -> b1/b2 reaches use before def -> UnsupportedUse.
    let build_program = |define_in_preheader: bool| {
        let mut next_id = 1u32;
        let mut make_inst = |kind: SelectedInstructionKind,
                             key: register_model::RegisterConstraintKey,
                             ops: &[u32]| {
            let row = env.constraint(key).unwrap();
            let id = SelectedInstructionId(next_id);
            next_id += 1;
            SelectedInstruction {
                id,
                kind,
                constraint: row.key,
                operands: (row
                    .operands
                    .iter()
                    .zip(ops)
                    .map(|(spec, &reg)| selected_instructions::SelectedOperand {
                        operand: spec.operand,
                        virtual_register: VirtualRegisterId(reg),
                        access: spec.access,
                        class: spec.class,
                        fixed_view: spec.fixed_view,
                        tied_to: spec.tied_to,
                        early_clobber: spec.early_clobber,
                    })
                    .collect::<Vec<_>>())
                .into(),
                implicit_uses: (row.implicit_uses.as_slice()).into(),
                implicit_defs: (row.implicit_defs.as_slice()).into(),
                clobbers: (row.clobbers.as_slice()).into(),
                provenance: Default::default(),
            }
        };

        let mut b0_insts = vec![
            make_inst(
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(11),
                },
                keys.materialize_i64,
                &[1],
            ),
            make_inst(
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(22),
                },
                keys.materialize_i64,
                &[4],
            ),
        ];
        if define_in_preheader {
            b0_insts.push(make_inst(
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                &[1, 0],
            ));
        }

        let b1_insts = vec![make_inst(
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            &[0, 2],
        )];

        let use_before_origin = make_inst(SelectedInstructionKind::CopyI64, keys.copy_i64, &[0, 3]);
        let origin_def = make_inst(SelectedInstructionKind::CopyI64, keys.copy_i64, &[4, 0]);
        let origin_def_id = origin_def.id;
        let use_after_origin = make_inst(SelectedInstructionKind::CopyI64, keys.copy_i64, &[0, 5]);
        let b2_insts = vec![use_before_origin, origin_def, use_after_origin];

        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: origin_def_id,
                    source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(1, gpr_class, unsigned(64)),
            scratch(2, gpr_class, unsigned(64)),
            scratch(3, gpr_class, unsigned(64)),
            scratch(4, gpr_class, unsigned(64)),
            scratch(5, gpr_class, unsigned(64)),
        ];

        let dummy_body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let mut selected = program(&env, Vec::new(), regs, dummy_body, Vec::new());
        let plan = Arc::make_mut(&mut selected.plan);
        let func = &mut plan.functions[0];
        let b1_source = BlockId::new(2).unwrap();
        let b2_source = BlockId::new(3).unwrap();
        func.blocks = vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: b0_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(100),
                        kind: SelectedInstructionKind::Jump,
                        constraint: jump_row.key,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: Default::default(),
                    },
                    successor: SelectedSuccessor {
                        block: SelectedBlockId(1),
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        source_target: b1_source,
                        role: SelectedSuccessorRole::Semantic,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(b1_source),
                instructions: b1_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(101),
                        kind: SelectedInstructionKind::Jump,
                        constraint: jump_row.key,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: Default::default(),
                    },
                    successor: SelectedSuccessor {
                        block: SelectedBlockId(2),
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        source_target: b2_source,
                        role: SelectedSuccessorRole::Semantic,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(b2_source),
                instructions: b2_insts,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(102),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_row.key,
                        operands: Default::default(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: Default::default(),
                    },
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            },
        ]
        .into();
        selected
    };

    // Positive: preheader defines v0 before any use in b1 or b2.
    let valid = build_program(true);
    let spilled = spill_selected_runtime_value(
        &valid,
        0,
        VirtualRegisterId(0),
        &env,
        budget(),
        &dominance(&valid),
    )
    .expect("multi-def InstructionResult defined on all paths must admit spill");
    assign(&env, &spilled).expect("home assignment succeeds after multi-def spill");

    // Verify both preheader def (b0) and origin def (b2) emitted spill stores,
    // and b2 reloaded before the origin def without leaking across it.
    let transformed_fn = &spilled.transformed().functions[0];
    let is_spill_store = |inst: &SelectedInstruction| {
        matches!(
            inst.kind,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
                ..
            }
        )
    };
    let is_spill_load = |inst: &SelectedInstruction| {
        matches!(
            inst.kind,
            SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill { .. }),
                ..
            }
        )
    };
    assert_eq!(
        transformed_fn.blocks[0]
            .instructions
            .iter()
            .filter(|inst| is_spill_store(inst))
            .count(),
        1,
        "preheader def must emit a spill store"
    );
    assert_eq!(
        transformed_fn.blocks[2]
            .instructions
            .iter()
            .filter(|inst| is_spill_store(inst))
            .count(),
        1,
        "origin def in b2 must emit a spill store"
    );
    assert!(
        transformed_fn.blocks[2]
            .instructions
            .iter()
            .any(is_spill_load),
        "pre-origin use in b2 must reload from the spill slot"
    );

    // Negative twin: without the preheader def, b1 and b2 use v0 before any definition.
    let invalid = build_program(false);
    assert_eq!(
        spill_selected_runtime_value(
            &invalid,
            0,
            VirtualRegisterId(0),
            &env,
            budget(),
            &dominance(&invalid),
        )
        .err(),
        Some(RuntimeSpillError::UnsupportedUse),
        "single-def InstructionResult with use-before-def must still fail closed"
    );
}

#[test]
fn read_only_packed_load_refuses_loaded_abi_transport_pointer_and_duplicate_work() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let load256_key = keys.packed_load_256.unwrap();
    let load64_key = keys.load64.unwrap();
    let add_key = keys
        .for_semantic(selected_instructions::MachineSemanticKind::PackedAddI16x16Reg)
        .unwrap();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let vec256_class = env.constraint(load256_key).unwrap().operands[1].class;
    let vec256_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).unwrap());
    let shared_place = PlaceId::new(1).unwrap();
    let struct_ty = semantic_vocabulary::StructuralTypeId::new(1).unwrap();

    let attach_shared_borrow = |selected: &mut SelectedProgram| {
        let plan = std::sync::Arc::make_mut(&mut selected.plan);
        let contracts = std::sync::Arc::make_mut(&mut plan.functions[0].contracts);
        contracts.structural = Some(target_vocabulary::LegalizedStructuralContract {
            result: None,
            structural_types: Default::default(),
            parameters: vec![target_vocabulary::LegalizedCallUnitParameter {
                semantic: terminal_psi::StructuralParameterDeclaration {
                    place: shared_place,
                    position: 0,
                    structural_type: struct_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    access: terminal_psi::StructuralAccess::SharedBorrow,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                },
                target: target_vocabulary::TargetStructuralParameter {
                    place: shared_place,
                    structural_type: struct_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    access: terminal_psi::StructuralAccess::SharedBorrow,
                    projected_qualifications: std::sync::Arc::from([]),
                    shape: calling_conventions::ValueShape::integer(8, 8),
                    placement: calling_conventions::ValuePlacement {
                        shape: calling_conventions::ValueShape::integer(8, 8),
                        locations: Vec::new(),
                    },
                },
            }],
            structural_places: Vec::new(),
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
        });
    };

    // 1. Negative: an `AbiTransport { place, byte_offset: 0 }` produced by `Load64`
    //    (loading a pointer field out of a SharedBorrow struct) may point to mutable
    //    memory and must NOT be treated as a provably read-only base.
    {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let ptr_load = body.push(
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_key,
            &[0, 1],
        );
        let load_def = body.push(
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            &[1, 2],
        );
        body.push(
            SelectedInstructionKind::PackedAddI16x16Reg,
            add_key,
            &[2, 2, 3],
        );
        body.push(
            SelectedInstructionKind::PackedAddI16x16Reg,
            add_key,
            &[2, 3, 4],
        );
        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    parameter_index: 0,
                    place: shared_place,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: ptr_load,
                    place: shared_place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: vec256_ty,
                class: vec256_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: load_def,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(3, vec256_class, vec256_ty),
            scratch(4, vec256_class, vec256_ty),
        ];
        let mut selected = program(&env, Vec::new(), regs, body, Vec::new());
        attach_shared_borrow(&mut selected);
        assert!(
            rematerialize_selected_runtime_value(
                &selected,
                0,
                VirtualRegisterId(2),
                &env,
                budget(),
                &dominance(&selected),
            )
            .is_err(),
            "PackedLoad256 off a Load64-defined AbiTransport pointer must be refused"
        );
    }

    // 2. Negative: a multi-use `ReadOnlyPackedLoad` carrying a `WorkSettlement`
    //    must be refused so rematerialization does not duplicate settled work.
    {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let load_def = body.push(
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            &[0, 1],
        );
        body.push(
            SelectedInstructionKind::PackedAddI16x16Reg,
            add_key,
            &[1, 1, 2],
        );
        body.push(
            SelectedInstructionKind::PackedAddI16x16Reg,
            add_key,
            &[1, 2, 3],
        );
        let op_id = semantic_vocabulary::OperationId::new(1).unwrap();
        body.instructions[0].provenance =
            selected_instructions::SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![op_id],
                    work: vec![operation_evidence::provenance::WorkSettlement {
                        site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                        units: 1,
                    }],
                    ..Default::default()
                },
            );
        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    parameter_index: 0,
                    place: shared_place,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: vec256_ty,
                class: vec256_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: load_def,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, vec256_class, vec256_ty),
            scratch(3, vec256_class, vec256_ty),
        ];
        let mut selected = program(&env, Vec::new(), regs, body, Vec::new());
        attach_shared_borrow(&mut selected);
        assert!(
            rematerialize_selected_runtime_value(
                &selected,
                0,
                VirtualRegisterId(1),
                &env,
                budget(),
                &dominance(&selected),
            )
            .is_err(),
            "multi-use non-constant rematerialization with provenance.work must be refused"
        );
    }
}

#[test]
fn remat_and_spill_preserve_terminator_claim_completion_and_hosted_exit_anchors() {
    use selected_instructions::{SelectedBoundarySettlement, SelectedBoundarySettlementPayload};
    use semantic_vocabulary::{IntegerValue, ValueId};

    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let exit_key = keys.hosted_exit_process_i32.unwrap();
    let exit_row = env.constraint(exit_key).unwrap();
    let exit_edge = EdgeId::new(9).unwrap();
    let exit_value = ValueId::new(5).unwrap();
    let claim_op = OperationId::new(11).unwrap();

    let claim_settlement = |instruction_index: u32| SelectedBoundarySettlement {
        block: SelectedBlockId(0),
        instruction_index,
        settlement: SelectedBoundarySettlementPayload::ClaimCompletion(
            target_vocabulary::LegalizedBoundarySettlement {
                operation: claim_op,
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                provider_execution:
                    target_vocabulary::ProviderExecutionBinding::from_execution_record(
                        target_vocabulary::ProviderPlanReportIdentity::new(1).unwrap(),
                        1,
                        2,
                        3,
                        4,
                    )
                    .unwrap(),
                realization: target_vocabulary::ClaimCompletionOnlyRealization,
                arguments: vec![],
                completion_claim_sources: vec![],
                completion_receipts: vec![],
                work: vec![],
                effect: operation_evidence::provenance::EffectLink {
                    input: 1,
                    output: 2,
                },
                ownership: vec![],
            },
        ),
    };
    let hosted_exit_settlement = |instruction_index: u32| SelectedBoundarySettlement {
        block: SelectedBlockId(0),
        instruction_index,
        settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
            edge: exit_edge,
            execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
            ),
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            source: exit_value,
        },
    };

    let build_exit_program = |body: Body<'_>, regs: Vec<VirtualRegister>, exit_vreg: u32| {
        let old_len = body.instructions.len() as u32;
        let mut selected = program(&env, Vec::new(), regs, body, Vec::new());
        let plan = Arc::make_mut(&mut selected.plan);
        let func = &mut plan.functions[0];
        let mut term_inst = crate::allocation::rewrites::instruction(
            SelectedInstructionId(old_len),
            SelectedInstructionKind::HostedExitProcessI32,
            exit_row,
            &[VirtualRegisterId(exit_vreg)],
        );
        term_inst.provenance = selected_instructions::SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                edges: vec![exit_edge],
                values: vec![exit_value],
                ..Default::default()
            },
        );
        func.blocks.replace_block_contents(
            0,
            func.blocks[0].instructions.clone(),
            SelectedTerminator::HostedExitProcess {
                instruction: term_inst,
                completion_edge: exit_edge,
            },
        );
        let contracts = Arc::make_mut(&mut func.contracts);
        contracts.boundary_settlements =
            vec![claim_settlement(old_len), hosted_exit_settlement(old_len)];
        selected
    };

    // 1. Runtime rematerialization at terminator keeps ClaimCompletion before
    //    the pre-terminator materialization and HostedExitProcessI32 on the terminator.
    {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let def_id = body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(42),
            },
            keys.materialize_i64,
            &[0],
        );
        body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(99),
            },
            keys.materialize_i64,
            &[1],
        );
        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: def_id,
                    source_value: exit_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(1, gpr_class, unsigned(64)),
        ];
        let selected = build_exit_program(body, regs, 0);
        let rewritten = rematerialize_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(0),
            &env,
            budget(),
            &dominance(&selected),
        )
        .expect("terminator rematerialization must succeed");
        let func = &rewritten.selected_plan().functions[0];
        assert_eq!(func.blocks[0].instructions.len(), 3);
        assert_eq!(
            func.boundary_settlements[0].instruction_index, 2,
            "ClaimCompletion must remain at pre-remat terminator gap (index 2)"
        );
        assert_eq!(
            func.boundary_settlements[1].instruction_index, 3,
            "HostedExitProcessI32 must advance to terminator index (index 3)"
        );
        crate::boundary_settlements::capture_function(func)
            .expect("captured settlements after remat must validate");
    }

    // 2. Single runtime spill and batch runtime spill at terminator keep
    //    ClaimCompletion before the pre-terminator reload and HostedExitProcessI32
    //    on the terminator.
    let build_spill_case = || {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let def0 = body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(7),
            },
            keys.materialize_i64,
            &[0],
        );
        let def1 = body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(11),
            },
            keys.materialize_i64,
            &[1],
        );
        body.push(SelectedInstructionKind::CopyI64, keys.copy_i64, &[1, 2]);
        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: def0,
                    source_value: exit_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: def1,
                    source_value: ValueId::new(6).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, gpr_class, unsigned(64)),
        ];
        build_exit_program(body, regs, 0)
    };

    {
        let selected = build_spill_case();
        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(0),
            &env,
            budget(),
            &dominance(&selected),
        )
        .expect("single terminator spill must succeed");
        let func = &spilled.selected_plan().functions[0];
        let new_len = func.blocks[0].instructions.len() as u32;
        assert!(new_len > 3);
        assert_eq!(
            func.boundary_settlements[0].instruction_index,
            new_len - 1,
            "single spill ClaimCompletion must stay before pre-terminator reload"
        );
        assert_eq!(
            func.boundary_settlements[1].instruction_index, new_len,
            "single spill HostedExitProcessI32 must track terminator index"
        );
        crate::boundary_settlements::capture_function(func)
            .expect("captured settlements after single spill must validate");
    }

    {
        let selected = build_spill_case();
        let dom = dominance(&selected);
        let d0 = crate::allocation::rewrites::runtime_spill::derive_runtime_spill(
            &selected,
            0,
            VirtualRegisterId(0),
            &env,
            &dom,
            crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions::new(
                crate::allocation::rewrites::runtime_spill::RuntimeSpillSpanPolicy::UnitWriteBounded,
                budget(),
            ),
        )
        .expect("derive spill 0");
        let d1 = crate::allocation::rewrites::runtime_spill::derive_runtime_spill(
            &selected,
            0,
            VirtualRegisterId(1),
            &env,
            &dom,
            crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions::new(
                crate::allocation::rewrites::runtime_spill::RuntimeSpillSpanPolicy::UnitWriteBounded,
                budget(),
            ),
        )
        .expect("derive spill 1");
        let batched =
            crate::allocation::rewrites::runtime_spill::rewrite::apply_runtime_spills_batch(
                selected.selected_plan().clone(),
                0,
                vec![(VirtualRegisterId(0), d0), (VirtualRegisterId(1), d1)],
            )
            .expect("batch terminator spill must succeed");
        let func = &batched.functions[0];
        let new_len = func.blocks[0].instructions.len() as u32;
        assert_eq!(
            func.boundary_settlements[0].instruction_index,
            new_len - 1,
            "batch spill ClaimCompletion must stay before pre-terminator reload"
        );
        assert_eq!(
            func.boundary_settlements[1].instruction_index, new_len,
            "batch spill HostedExitProcessI32 must track terminator index"
        );
        crate::boundary_settlements::capture_function(func)
            .expect("captured settlements after batch spill must validate");
    }
}

#[test]
fn runtime_spill_single_and_batch_dedup_duplicate_fixed_view_uses_on_same_instruction() {
    use semantic_vocabulary::{IntegerValue, ValueId};

    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let rax_view = env.physical().model().view_named("rax").unwrap().id;
    let add_key = keys
        .for_semantic(selected_instructions::MachineSemanticKind::WrappingAddI64)
        .unwrap();

    let build_case = || {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let def0 = body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(5),
            },
            keys.materialize_i64,
            &[0],
        );
        let def1 = body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(9),
            },
            keys.materialize_i64,
            &[1],
        );
        body.push(SelectedInstructionKind::CopyI64, keys.copy_i64, &[1, 3]);
        // Construct a synthetic instruction with two uses of v0 both pinned to `rax`.
        let use_id = body.push(SelectedInstructionKind::WrappingAddI64, add_key, &[0, 0, 2]);
        let use_inst = body
            .instructions
            .iter_mut()
            .find(|inst| inst.id == use_id)
            .unwrap();
        use_inst.operands[0].fixed_view = Some(rax_view);
        use_inst.operands[1].fixed_view = Some(rax_view);
        use_inst.operands[2].tied_to = None;

        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: def0,
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: def1,
                    source_value: ValueId::new(2).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, gpr_class, unsigned(64)),
            scratch(3, gpr_class, unsigned(64)),
        ];
        (program(&env, Vec::new(), regs, body, Vec::new()), use_id)
    };

    // Single spill
    {
        let (selected, use_id) = build_case();
        let spilled = spill_selected_runtime_value(
            &selected,
            0,
            VirtualRegisterId(0),
            &env,
            budget(),
            &dominance(&selected),
        )
        .expect("single spill with duplicate fixed_view must succeed");
        let rewritten = spilled.selected_plan().functions[0].blocks[0]
            .instructions
            .iter()
            .find(|inst| inst.id == use_id)
            .unwrap();
        assert_eq!(
            rewritten.operands[0].virtual_register, rewritten.operands[1].virtual_register,
            "single spill must reuse one reload for duplicate fixed_view uses on one instruction"
        );
        assert_ne!(rewritten.operands[0].virtual_register, VirtualRegisterId(0));
    }

    // Batch spill
    {
        let (selected, use_id) = build_case();
        let dom = dominance(&selected);
        let d0 = crate::allocation::rewrites::runtime_spill::derive_runtime_spill(
            &selected,
            0,
            VirtualRegisterId(0),
            &env,
            &dom,
            crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions::new(
                crate::allocation::rewrites::runtime_spill::RuntimeSpillSpanPolicy::UnitWriteBounded,
                budget(),
            ),
        )
        .expect("derive spill 0");
        let d1 = crate::allocation::rewrites::runtime_spill::derive_runtime_spill(
            &selected,
            0,
            VirtualRegisterId(1),
            &env,
            &dom,
            crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions::new(
                crate::allocation::rewrites::runtime_spill::RuntimeSpillSpanPolicy::UnitWriteBounded,
                budget(),
            ),
        )
        .expect("derive spill 1");
        let batched =
            crate::allocation::rewrites::runtime_spill::rewrite::apply_runtime_spills_batch(
                selected.selected_plan().clone(),
                0,
                vec![(VirtualRegisterId(0), d0), (VirtualRegisterId(1), d1)],
            )
            .expect("batch spill with duplicate fixed_view must succeed");
        let rewritten = batched.functions[0].blocks[0]
            .instructions
            .iter()
            .find(|inst| inst.id == use_id)
            .unwrap();
        assert_eq!(
            rewritten.operands[0].virtual_register, rewritten.operands[1].virtual_register,
            "batch spill must reuse one reload for duplicate fixed_view uses on one instruction"
        );
        assert_ne!(rewritten.operands[0].virtual_register, VirtualRegisterId(0));
    }
}

#[test]
fn apply_runtime_spills_batch_rejects_clobbered_shared_spill_slot_reload() {
    use semantic_vocabulary::{IntegerValue, ValueId};

    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let shared_slot = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(99),
    };

    let mut body = Body {
        environment: &env,
        instructions: Vec::new(),
    };
    let def0 = body.push(
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(1),
        },
        keys.materialize_i64,
        &[0],
    );
    let def1 = body.push(
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(2),
        },
        keys.materialize_i64,
        &[1],
    );
    // Clobber `shared_slot` between `def0`/`def1` and their uses.
    body.push(
        SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Local(shared_slot),
            byte_offset: 0,
        },
        keys.store64.unwrap(),
        &[2, 3],
    );
    body.push(SelectedInstructionKind::CopyI64, keys.copy_i64, &[0, 4]);
    body.push(SelectedInstructionKind::CopyI64, keys.copy_i64, &[1, 5]);
    let regs = vec![
        VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: unsigned(64),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: def0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(1),
            scalar_type: unsigned(64),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: def1,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        scratch(2, gpr_class, unsigned(64)),
        scratch(3, gpr_class, unsigned(64)),
        scratch(4, gpr_class, unsigned(64)),
        scratch(5, gpr_class, unsigned(64)),
    ];
    let selected = program(
        &env,
        vec![SelectedLocalStorageSlot {
            id: shared_slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(shared_slot),
        }],
        regs,
        body,
        Vec::new(),
    );
    let dom = dominance(&selected);
    let mut d0 = crate::allocation::rewrites::runtime_spill::derive_runtime_spill(
        &selected,
        0,
        VirtualRegisterId(0),
        &env,
        &dom,
        crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions::new(
            crate::allocation::rewrites::runtime_spill::RuntimeSpillSpanPolicy::UnitWriteBounded,
            budget(),
        ),
    )
    .expect("derive spill 0");
    let d1 = crate::allocation::rewrites::runtime_spill::derive_runtime_spill(
        &selected,
        0,
        VirtualRegisterId(1),
        &env,
        &dom,
        crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions::new(
            crate::allocation::rewrites::runtime_spill::RuntimeSpillSpanPolicy::UnitWriteBounded,
            budget(),
        ),
    )
    .expect("derive spill 1");
    // Force spill 0 to assign its store and reload to the clobbered shared slot.
    d0.assignment.stores.fill(shared_slot);
    d0.assignment.fill_load_slots(shared_slot);
    let result = crate::allocation::rewrites::runtime_spill::rewrite::apply_runtime_spills_batch(
        selected.selected_plan().clone(),
        0,
        vec![(VirtualRegisterId(0), d0), (VirtualRegisterId(1), d1)],
    );
    assert_eq!(
        result.err(),
        Some(RuntimeSpillError::ClobberedSpillReload),
        "batch runtime spill must verify shared-slot reloads against clobbering stores"
    );
}

#[test]
fn read_only_packed_load_refuses_non_write_place_writes_and_single_use_work_settlement() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let load256_key = keys.packed_load_256.unwrap();
    let add_key = keys
        .for_semantic(selected_instructions::MachineSemanticKind::PackedAddI16x16Reg)
        .unwrap();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let vec256_class = env.constraint(load256_key).unwrap().operands[1].class;
    let vec256_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).unwrap());
    let shared_place = PlaceId::new(1).unwrap();
    let struct_ty = semantic_vocabulary::StructuralTypeId::new(1).unwrap();

    let attach_shared_borrow = |selected: &mut SelectedProgram| {
        let plan = std::sync::Arc::make_mut(&mut selected.plan);
        let contracts = std::sync::Arc::make_mut(&mut plan.functions[0].contracts);
        contracts.structural = Some(target_vocabulary::LegalizedStructuralContract {
            result: None,
            structural_types: Default::default(),
            parameters: vec![target_vocabulary::LegalizedCallUnitParameter {
                semantic: terminal_psi::StructuralParameterDeclaration {
                    place: shared_place,
                    position: 0,
                    structural_type: struct_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    access: terminal_psi::StructuralAccess::SharedBorrow,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                },
                target: target_vocabulary::TargetStructuralParameter {
                    place: shared_place,
                    structural_type: struct_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    access: terminal_psi::StructuralAccess::SharedBorrow,
                    projected_qualifications: std::sync::Arc::from([]),
                    shape: calling_conventions::ValueShape::integer(8, 8),
                    placement: calling_conventions::ValuePlacement {
                        shape: calling_conventions::ValueShape::integer(8, 8),
                        locations: Vec::new(),
                    },
                },
            }],
            structural_places: Vec::new(),
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
        });
    };

    // 1. Negative: a `WriteBacking` access on `shared_place` must disqualify
    //    `ReadOnlyPackedLoad` rematerialization even without a `WritePlace` row.
    {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let load_def = body.push(
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            &[0, 1],
        );
        let write_inst = body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(0),
            },
            keys.materialize_i64,
            &[4],
        );
        body.push(
            SelectedInstructionKind::PackedAddI16x16Reg,
            add_key,
            &[1, 1, 2],
        );
        body.push(
            SelectedInstructionKind::PackedAddI16x16Reg,
            add_key,
            &[1, 2, 3],
        );
        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    parameter_index: 0,
                    place: shared_place,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: vec256_ty,
                class: vec256_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: load_def,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, vec256_class, vec256_ty),
            scratch(3, vec256_class, vec256_ty),
            scratch(4, gpr_class, unsigned(64)),
        ];
        let accesses = vec![SelectedMemoryAccess {
            instruction: write_inst,
            origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(
                OperationId::new(1).unwrap(),
            ),
            place: shared_place,
            byte_offset: 0,
            byte_count: 32,
            role: selected_instructions::SelectedMemoryAccessRole::WriteBacking,
        }];
        let mut selected = program(&env, Vec::new(), regs, body, accesses);
        attach_shared_borrow(&mut selected);
        assert!(
            rematerialize_selected_runtime_value(
                &selected,
                0,
                VirtualRegisterId(1),
                &env,
                budget(),
                &dominance(&selected),
            )
            .is_err(),
            "ReadOnlyPackedLoad must refuse places written by non-WritePlace roles"
        );
    }

    // 2. Negative: a single-use `ReadOnlyPackedLoad` carrying a `WorkSettlement`
    //    must also be refused because the original definition remains in the block.
    {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let load_def = body.push(
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            &[0, 1],
        );
        body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(99),
            },
            keys.materialize_i64,
            &[3],
        );
        body.push(
            SelectedInstructionKind::PackedAddI16x16Reg,
            add_key,
            &[1, 1, 2],
        );
        let op_id = semantic_vocabulary::OperationId::new(1).unwrap();
        body.instructions[0].provenance =
            selected_instructions::SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![op_id],
                    work: vec![operation_evidence::provenance::WorkSettlement {
                        site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                        units: 1,
                    }],
                    ..Default::default()
                },
            );
        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    parameter_index: 0,
                    place: shared_place,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: vec256_ty,
                class: vec256_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: load_def,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(2, vec256_class, vec256_ty),
            scratch(3, gpr_class, unsigned(64)),
        ];
        let mut selected = program(&env, Vec::new(), regs, body, Vec::new());
        attach_shared_borrow(&mut selected);
        assert!(
            rematerialize_selected_runtime_value(
                &selected,
                0,
                VirtualRegisterId(1),
                &env,
                budget(),
                &dominance(&selected),
            )
            .is_err(),
            "single-use non-constant rematerialization with provenance.work must be refused"
        );

        // 5b. Direct and inlined obligations on a non-constant rematerialization must also be
        //     refused so obligations are never duplicated across regenerated copies.
        let mut with_direct_obl = selected.clone();
        std::sync::Arc::make_mut(&mut with_direct_obl.plan).functions[0].blocks[0].instructions
            [0]
        .provenance = selected_instructions::SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                obligations: vec![semantic_vocabulary::ObligationId::new(1).unwrap()],
                ..Default::default()
            },
        );
        assert_eq!(
            rematerialize_selected_runtime_value(
                &with_direct_obl,
                0,
                VirtualRegisterId(1),
                &env,
                budget(),
                &dominance(&with_direct_obl),
            )
            .err(),
            Some(RuntimeRematerializationError::UnsupportedValue),
            "non-constant rematerialization with direct obligations must be refused"
        );

        let mut with_inlined_obl = selected.clone();
        let mut inlined_prov = selected_instructions::SelectedInstructionProvenance::default();
        inlined_prov.push_inlined_obligation(
            semantic_vocabulary::MachineId::new(9).unwrap(),
            semantic_vocabulary::ObligationId::new(2).unwrap(),
        );
        std::sync::Arc::make_mut(&mut with_inlined_obl.plan).functions[0].blocks[0].instructions
            [0]
        .provenance = inlined_prov;
        assert_eq!(
            rematerialize_selected_runtime_value(
                &with_inlined_obl,
                0,
                VirtualRegisterId(1),
                &env,
                budget(),
                &dominance(&with_inlined_obl),
            )
            .err(),
            Some(RuntimeRematerializationError::UnsupportedValue),
            "non-constant rematerialization with inlined obligations must be refused"
        );

        // Positive twin: clearing provenance obligations/work admits the same rematerialization.
        let mut clean = selected;
        std::sync::Arc::make_mut(&mut clean.plan).functions[0].blocks[0].instructions[0]
            .provenance = selected_instructions::SelectedInstructionProvenance::default();
        assert!(
            rematerialize_selected_runtime_value(
                &clean,
                0,
                VirtualRegisterId(1),
                &env,
                budget(),
                &dominance(&clean),
            )
            .is_ok(),
            "clean non-constant rematerialization without work or obligations should succeed"
        );
    }
}

#[test]
fn foreign_register_arguments_follow_fixed_splits_and_spill_reloads() {
    use crate::allocation::ValidatedRuntimeSplit;
    use crate::allocation::rewrites::runtime_spill::{
        derive_runtime_spill, rewrite::apply_runtime_spills_batch,
    };
    use selected_instructions::calls::normalized_foreign::{
        ForeignCallTransport, ScalarArgumentTransport,
    };
    use semantic_vocabulary::{BoundaryMachineId, ValueId};
    use target_vocabulary::{
        NativeBindingExecution, NormalizedForeignCallBinding, NormalizedForeignCallMechanism,
        TargetBoundaryResult, TargetUnitScalarArgumentSource, TargetUnitScalarCallArgument,
        TargetUnitScalarHomeRequirement,
    };

    let target = target::TargetProfile::WindowsX64;
    let env = baseline_target_register_environment(target.native_target()).unwrap();
    let keys = env.selected_keys_ref();
    let class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let shape = calling_conventions::ValueShape {
        class: calling_conventions::ValueClass::Integer,
        byte_size: 8,
        alignment: 8,
    };
    let plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        calling_conventions::CallingPolicy::native_for_target(target.native_target()),
        &calling_conventions::CallSignature {
            parameters: vec![shape; 2],
            result: None,
        },
    )
    .unwrap()
    .plan()
    .clone();
    let locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::PeByName {
            library: b"fixture.dll".to_vec(),
            export: b"take_pair".to_vec(),
        },
        target,
    )
    .unwrap();
    let mut body = Body {
        environment: &env,
        instructions: Vec::new(),
    };
    let mut registers = Vec::new();
    let mut arguments = Vec::new();
    let mut transports = Vec::new();
    for index in 0..2u32 {
        let source_value = ValueId::new(u64::from(index) + 1).unwrap();
        let def = body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(11),
            },
            keys.materialize_i64,
            &[index * 2],
        );
        let copy = body.push(
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            &[index * 2, index * 2 + 1],
        );
        for instruction in [def, copy] {
            registers.push(VirtualRegister {
                id: VirtualRegisterId(instruction.0),
                scalar_type: unsigned(64),
                class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction,
                    source_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }
        arguments.push(TargetUnitScalarCallArgument {
            parameter_index: index,
            source: TargetUnitScalarArgumentSource::Home(TargetUnitScalarHomeRequirement {
                defining_operation: OperationId::new(u64::from(index) + 1).unwrap(),
                source_value,
                scalar_type: unsigned(64),
                shape,
            }),
            placement: plan.call.parameters[index as usize].clone(),
        });
        transports.push(ScalarArgumentTransport::Register(copy));
    }
    let boundary = BoundaryMachineId::new(1).unwrap();
    let call = target_vocabulary::LegalizedNormalizedForeignCall {
        suspension_crossing: None,
        boundary,
        provider_execution: target_vocabulary::ExternalExecutionBinding::NativeBinding(
            NativeBindingExecution::from_commitments([1; 32], [2; 32], [3; 32]).unwrap(),
        ),
        binding: NormalizedForeignCallBinding {
            boundary_entry_plan: plan,
            mechanism: NormalizedForeignCallMechanism::BuildImport {
                stack: target_vocabulary::NativeBindingStack::Hosted,
                locator,
                receipt: [1; 32],
                requirement_identity: "Foreign::take_pair".into(),
            },
        },
        scalar_arguments: arguments.into(),
        structural_arguments: std::sync::Arc::from([]),
        structural_indices: std::sync::Arc::from([]),
        descriptor_input: None,
        result: TargetBoundaryResult::Unit,
        callbacks: std::sync::Arc::from([]),
    };
    let constraint = keys
        .call_normalized_foreign
        .iter()
        .find_map(|key| {
            selected_instructions::calls::constraints::instantiate_foreign_call_constraint(
                &call,
                env.constraint(*key)?,
                env.physical(),
                |reg| env.fixed_register_view(reg),
            )
        })
        .unwrap();
    let instruction = SelectedInstructionId(4);
    body.instructions
        .push(crate::allocation::rewrites::instruction(
            instruction,
            SelectedInstructionKind::NormalizedForeignCall {
                boundary,
                ordinal: 0,
            },
            &constraint,
            &[VirtualRegisterId(1), VirtualRegisterId(3)],
        ));
    let mut selected = program(&env, Vec::new(), registers, body, Vec::new());
    Arc::make_mut(&mut selected.plan).functions[0]
        .normalized_foreign_calls
        .push(selected_instructions::SelectedNormalizedForeignCall {
            instruction,
            transport: ForeignCallTransport {
                scalar_arguments: transports,
                ..Default::default()
            },
            invocation_site: OperationId::new(3).unwrap().into(),
            call,
            effect: operation_evidence::provenance::EffectLink {
                input: 1,
                output: 2,
            },
            ownership: Vec::new(),
        });
    let victim = VirtualRegisterId(1);
    let dom = dominance(&selected);
    let split =
        ValidatedRuntimeSplit::before_fixed_use(&selected, 0, victim, &env, budget()).unwrap();
    let spill = spill_selected_runtime_value(&selected, 0, victim, &env, budget(), &dom).unwrap();
    let batch = apply_runtime_spills_batch(
        selected.selected_plan().clone(),
        0,
        [victim, VirtualRegisterId(3)]
            .into_iter()
            .map(|reg| {
                (
                    reg,
                    derive_runtime_spill(
                        &selected,
                        0,
                        reg,
                        &env,
                        &dom,
                        crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions::new(
                            RuntimeSpillSpanPolicy::UnitWriteBounded,
                            budget(),
                        ),
                    )
                    .unwrap(),
                )
            })
            .collect(),
    )
    .unwrap();
    let mut stale = Vec::new();
    for (kind, plan) in [
        ("split", split.selected_plan()),
        ("spill", spill.selected_plan()),
        ("batch", &batch),
    ] {
        let function = &plan.functions[0];
        let record = &function.normalized_foreign_calls[0];
        let consumer = function.blocks[0]
            .instructions
            .iter()
            .find(|op| op.id == instruction)
            .unwrap();
        assert_ne!(consumer.operands[0].virtual_register, victim, "{kind}");
        for (index, operand) in consumer.operands.iter().enumerate() {
            let VirtualRegisterOrigin::InstructionResult {
                instruction: producer,
                source_value,
            } = function
                .virtual_register(operand.virtual_register)
                .unwrap()
                .origin
            else {
                panic!("missing {kind} argument producer");
            };
            assert_eq!(
                source_value,
                record.call.scalar_arguments[index].source_value()
            );
            let recorded = record.transport.scalar_arguments[index];
            if recorded != ScalarArgumentTransport::Register(producer) {
                stale.push((kind, index, recorded, producer));
            }
        }
    }
    assert!(
        stale.is_empty(),
        "stale foreign argument producers: {stale:?}"
    );

    // A fresh copy must not certify an already mismatched input.
    let record = &mut Arc::make_mut(&mut selected.plan).functions[0].normalized_foreign_calls[0];
    record.transport.scalar_arguments[0] = record.transport.scalar_arguments[1];
    assert!(matches!(
        ValidatedRuntimeSplit::before_fixed_use(&selected, 0, victim, &env, budget()),
        Err(crate::allocation::RuntimeSplitError::SourceMismatch)
    ));
}

#[test]
fn runtime_split_before_fixed_use_rebinds_duplicate_same_view_and_refuses_usedef_conflict() {
    use crate::allocation::{RuntimeSplitError, ValidatedRuntimeSplit};
    use semantic_vocabulary::{IntegerValue, ValueId};

    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let rax_view = env.physical().model().view_named("rax").unwrap().id;
    let add_key = keys
        .for_semantic(selected_instructions::MachineSemanticKind::WrappingAddI64)
        .unwrap();

    // 1. Positive: two untied uses of `v0` pinned to the same `fixed_view` (`rax`)
    //    on one instruction must both rebind to the single fresh split register.
    {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let def0 = body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(5),
            },
            keys.materialize_i64,
            &[0],
        );
        let use_id = body.push(SelectedInstructionKind::WrappingAddI64, add_key, &[0, 0, 1]);
        let use_inst = body
            .instructions
            .iter_mut()
            .find(|inst| inst.id == use_id)
            .unwrap();
        use_inst.operands[0].fixed_view = Some(rax_view);
        use_inst.operands[1].fixed_view = Some(rax_view);
        use_inst.operands[2].tied_to = None;

        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: def0,
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(1, gpr_class, unsigned(64)),
        ];
        let selected = program(&env, Vec::new(), regs, body, Vec::new());
        let split = ValidatedRuntimeSplit::before_fixed_use(
            &selected,
            0,
            VirtualRegisterId(0),
            &env,
            budget(),
        )
        .expect("splitting duplicate untied same-fixed-view uses must succeed");
        let rewritten = split.selected_plan().functions[0].blocks[0]
            .instructions
            .iter()
            .find(|inst| inst.id == use_id)
            .unwrap();
        assert_eq!(
            rewritten.operands[0].virtual_register, rewritten.operands[1].virtual_register,
            "both uses sharing fixed_view must be rebound to the same split register"
        );
        assert_ne!(rewritten.operands[0].virtual_register, VirtualRegisterId(0));
    }

    // 2. Negative: a `Use` and a `UseDef` of `v0` sharing the same `fixed_view`
    //    on one instruction must be refused rather than splitting only the `Use`.
    {
        let mut body = Body {
            environment: &env,
            instructions: Vec::new(),
        };
        let def0 = body.push(
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(5),
            },
            keys.materialize_i64,
            &[0],
        );
        let use_id = body.push(SelectedInstructionKind::WrappingAddI64, add_key, &[0, 0, 1]);
        let use_inst = body
            .instructions
            .iter_mut()
            .find(|inst| inst.id == use_id)
            .unwrap();
        use_inst.operands[0].fixed_view = Some(rax_view);
        use_inst.operands[1].fixed_view = Some(rax_view);
        use_inst.operands[1].access = RegisterOperandAccess::UseDef;
        use_inst.operands[2].tied_to = None;

        let regs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: unsigned(64),
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: def0,
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            scratch(1, gpr_class, unsigned(64)),
        ];
        let selected = program(&env, Vec::new(), regs, body, Vec::new());
        assert_eq!(
            ValidatedRuntimeSplit::before_fixed_use(
                &selected,
                0,
                VirtualRegisterId(0),
                &env,
                budget(),
            )
            .err(),
            Some(RuntimeSplitError::UnsupportedUse),
            "before_fixed_use must refuse splitting when a non-rebindable operand shares the same fixed_view"
        );
    }
}

#[test]
fn x86_loop_state_survives_heavy_exit_use() {
    check_loop_state(false);
}

#[test]
fn x86_loop_state_prefers_local_updates_to_sparse_inputs() {
    check_loop_state(true);
}

fn check_loop_state(local: bool) {
    use operation_evidence::provenance::ValueDefinitionSite;
    use selected_instructions::{SelectedValueBinding, SelectedValueTransport};
    use semantic_vocabulary::ValueId;
    use target_vocabulary::ValueBinding;

    let env = environment();
    let keys = env.selected_keys();
    let class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    // The live output pointer occupies one of the 15 allocatable views.
    assert_eq!(homes_in(&env, class) - 1, 14);
    let mut body = Body {
        environment: &env,
        instructions: vec![],
    };
    let mut registers = vec![VirtualRegister {
        origin: VirtualRegisterOrigin::EntryParameter {
            parameter_index: 0,
            source_value: ValueId::new(1).unwrap(),
        },
        ..scratch(0, class, unsigned(64))
    }];
    // Five values live through the loop, eleven inputs and one counter.
    for register in 1..=17 {
        let instruction = body.push(
            SelectedInstructionKind::Load64 {
                byte_offset: register * 8,
            },
            keys.load64.unwrap(),
            &[0, register],
        );
        // In the local variant only the five sparse inputs and counter seed
        // are defined in the entry block. The other loads start the loop.
        let (block, node) = match register {
            6..=16 if local => (2, register - 6),
            17 if local => (1, 5),
            _ => (1, register - 1),
        };
        registers.push(VirtualRegister {
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value: ValueId::new(u64::from(register) + 1).unwrap(),
            },
            definition_site: Some(ValueDefinitionSite::Node {
                block: BlockId::new(block).unwrap(),
                node,
            }),
            ..scratch(register, class, unsigned(64))
        });
    }
    body.push(SelectedInstructionKind::Jump, keys.jump, &[]);
    // Emit every store before the counter update, compare and branch.
    let sparse_inputs = if local { 5 } else { 0 };
    for input in (6..=16).chain(1..=sparse_inputs) {
        body.push(
            SelectedInstructionKind::Store {
                byte_offset: input * 8,
                byte_size: 8,
            },
            keys.store.unwrap(),
            &[0, input],
        );
    }
    let update = body.push(
        SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
        keys.add_i64_immediate,
        &[18, 19],
    );
    registers.push(VirtualRegister {
        origin: VirtualRegisterOrigin::BlockParameter {
            source_value: ValueId::new(19).unwrap(),
            block: SelectedBlockId(1),
            parameter_index: 0,
        },
        definition_site: Some(ValueDefinitionSite::BlockParameter {
            block: BlockId::new(2).unwrap(),
            position: 0,
        }),
        ..scratch(18, class, unsigned(64))
    });
    registers.push(VirtualRegister {
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: update,
            source_value: ValueId::new(20).unwrap(),
        },
        definition_site: Some(ValueDefinitionSite::Node {
            block: BlockId::new(2).unwrap(),
            node: if local { 27 } else { 11 },
        }),
        ..scratch(19, class, unsigned(64))
    });
    body.push(
        SelectedInstructionKind::CompareI64Zero,
        keys.compare_i64_zero,
        &[19],
    );
    body.push(
        SelectedInstructionKind::ConditionalBranchZero,
        keys.conditional_branch,
        &[],
    );
    let exit_start = body.instructions.len();
    for register in 1..=5 {
        for _ in 0..40 {
            body.push(
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                &[register],
            );
        }
    }
    let successor = |block: u32, edge, argument: Option<u32>| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(edge).unwrap()),
        block: SelectedBlockId(block),
        source_target: BlockId::new(u64::from(block) + 1).unwrap(),
        bindings: argument
            .into_iter()
            .map(|register| SelectedValueBinding {
                semantic: ValueBinding {
                    argument: ValueId::new(u64::from(register) + 1).unwrap(),
                    parameter: ValueId::new(19).unwrap(),
                    scalar_type: unsigned(64),
                },
                transport: SelectedValueTransport::Registers {
                    argument: VirtualRegisterId(register),
                    parameter: VirtualRegisterId(18),
                },
            })
            .collect(),
        structural_bindings: vec![],
        structural_case: None,
        work: vec![],
    };
    let mut selected = program(&env, vec![], registers, body, vec![]);
    let function = &mut Arc::make_mut(&mut selected.plan).functions[0];
    let entry = &mut function.blocks[0];
    let exit = entry.instructions.split_off(exit_start);
    let mut inner = entry.instructions.split_off(18);
    if local {
        inner.splice(0..0, entry.instructions.drain(5..16));
    }
    let ret = std::mem::replace(
        &mut entry.terminator,
        SelectedTerminator::Jump {
            instruction: entry.instructions.pop().unwrap(),
            successor: successor(1, 2, Some(17)),
        },
    );
    assert!(matches!(
        inner.last().unwrap().kind,
        SelectedInstructionKind::ConditionalBranchZero
    ));
    assert!(matches!(
        inner[inner.len() - 2].kind,
        SelectedInstructionKind::CompareI64Zero
    ));
    let branch = SelectedTerminator::ConditionalBranchZero {
        instruction: inner.pop().unwrap(),
        when_nonzero: successor(1, 3, Some(19)),
        when_zero: successor(2, 4, None),
    };
    for (block, instructions, terminator) in [(1, inner, branch), (2, exit, ret)] {
        function.blocks.push(SelectedBlock {
            id: SelectedBlockId(block),
            origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(block) + 1).unwrap()),
            instructions,
            terminator,
        });
    }
    for register in &function.virtual_registers {
        if let (
            VirtualRegisterOrigin::InstructionResult { instruction, .. },
            Some(ValueDefinitionSite::Node { block, .. }),
        ) = (register.origin, register.definition_site)
        {
            let owner = function.blocks.instruction_block(instruction).unwrap();
            assert_eq!(function.blocks[owner].source_block(), block);
        }
    }
    let (_, recovered) = recover_full_pressure(&env, &selected);
    let traffic: Vec<_> = recovered
        .function
        .blocks
        .iter()
        .map(|block| {
            block
                .instructions
                .iter()
                .filter(|row| {
                    matches!(
                        row.kind,
                        SelectedInstructionKind::Load64Frame { .. }
                            | SelectedInstructionKind::Store64 { .. }
                    )
                })
                .count()
        })
        .collect();
    eprintln!("{traffic:?}");
    for block in &recovered.function.blocks {
        for row in &block.instructions {
            if let Some((FrameStorageSlotId::Local(LocalStorageSlotId::Spill { register }), ..)) =
                row.kind.direct_frame_access()
            {
                assert!(register.0 <= 5, "hot spill {register:?} {traffic:?}");
            }
        }
    }
    assert_eq!(traffic[1], if local { 3 } else { 0 }, "{traffic:?}");
    assert!(traffic[0] >= 3 && traffic[2] >= 3, "{traffic:?}");
}

mod cheap_rematerialization;
