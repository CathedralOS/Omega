// Tests verifying pointer-displacement limits and machine-effect catalog memory,
// address-register, and trap invariants for every selected memory rule across targets.

use super::{
    Architecture, EffectRejection, RegisterConstraintKey, abi_case_context,
    baseline_target_register_environment, binds_catalog_provenance, declaration_mut,
    declared_pairs, encoded_mut, flags_view, produced_effects, row_and_declaration,
    scalar_abi_cases, sole_alternative, sorted_unique, stack_pointer_view, units_for_names,
    validate_effects, validated_effects,
};
use register_model::{RegisterOperandAccess, RegisterViewId};
use selected_instructions::{
    AccessorScalarForm, MachineBarrier, MachineCallEffect, MachineCleanupEffect,
    MachineEffectCatalogValidationError, MachineEncodedControlEffect, MachineEncodedMemoryEffect,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior, MachineMemoryEffect,
    MachineSemanticKind, MachineSizeKnowledge, MachineTrapBehavior,
};

#[test]
fn scalar_pointer_displacements_follow_the_selected_isa_limits() {
    for target in [
        target::NativeTarget::macos_arm64(),
        target::NativeTarget::linux_x64(),
    ] {
        let environment = baseline_target_register_environment(target).unwrap();
        for width in [1, 2, 4, 8] {
            assert!(environment.admits_pointer_displacement(4095 * width, width));
            if target.architecture == Architecture::Aarch64 {
                assert!(!environment.admits_pointer_displacement(4096 * width, width));
                assert_eq!(
                    environment.admits_pointer_displacement(1, width),
                    width == 1
                );
            } else {
                assert!(environment.admits_pointer_displacement(i32::MAX as u32, width));
                assert!(!environment.admits_pointer_displacement(1 << 31, width));
            }
        }
        for width in [0, 3, 16] {
            assert!(!environment.admits_pointer_displacement(0, width));
        }
    }
}

fn selected_memory_rules(
    environment: &crate::ValidatedTargetRegisterEnvironment,
) -> Vec<(RegisterConstraintKey, MachineSemanticKind)> {
    let keys = environment.selected_keys();
    [
        (keys.copy_bytes, MachineSemanticKind::CopyBytes),
        (keys.vector_copy_bytes, MachineSemanticKind::VectorCopyBytes),
        (keys.streaming_copy, MachineSemanticKind::StreamingCopy),
        (keys.zero_bytes, MachineSemanticKind::ZeroBytes),
        (keys.vector_zero_bytes, MachineSemanticKind::VectorZeroBytes),
        (keys.store, MachineSemanticKind::Store),
        (keys.address_offset, MachineSemanticKind::AddressOffset),
        (keys.load64, MachineSemanticKind::Load64),
        (keys.load64_pair, MachineSemanticKind::Load64Pair),
        (keys.store64_pair, MachineSemanticKind::Store64Pair),
        (keys.load8, MachineSemanticKind::Load8),
        (keys.load16, MachineSemanticKind::Load16),
        (keys.load32, MachineSemanticKind::Load32),
        (keys.load8_indexed, MachineSemanticKind::Load8Indexed),
        (keys.store_indexed, MachineSemanticKind::StoreIndexed),
        (keys.compare_mem_i64, MachineSemanticKind::CompareMemI64),
        (keys.add_mem_i64, MachineSemanticKind::AddMemI64),
        (keys.store_packed, MachineSemanticKind::StorePacked),
        (keys.store64, MachineSemanticKind::Store64),
        (keys.load8_frame, MachineSemanticKind::Load8Frame),
        (keys.load16_frame, MachineSemanticKind::Load16Frame),
        (keys.load32_frame, MachineSemanticKind::Load32Frame),
        (keys.load64_frame, MachineSemanticKind::Load64Frame),
        (keys.store8_frame, MachineSemanticKind::Store8Frame),
        (keys.store16_frame, MachineSemanticKind::Store16Frame),
        (keys.store32_frame, MachineSemanticKind::Store32Frame),
        (
            keys.packed_load_128_frame,
            MachineSemanticKind::PackedLoad128Frame,
        ),
        (
            keys.packed_store_128_frame,
            MachineSemanticKind::PackedStore128Frame,
        ),
        (
            keys.packed_load_256_frame,
            MachineSemanticKind::PackedLoad256Frame,
        ),
        (
            keys.packed_store_256_frame,
            MachineSemanticKind::PackedStore256Frame,
        ),
        (
            keys.packed_load_512_frame,
            MachineSemanticKind::PackedLoad512Frame,
        ),
        (
            keys.packed_store_512_frame,
            MachineSemanticKind::PackedStore512Frame,
        ),
        (
            keys.packed_load_128_frame_pair,
            MachineSemanticKind::PackedLoad128FramePair,
        ),
        (
            keys.packed_store_128_frame_pair,
            MachineSemanticKind::PackedStore128FramePair,
        ),
        (
            keys.load_float64_frame,
            MachineSemanticKind::LoadFloat64Frame,
        ),
        (
            keys.store_float64_frame,
            MachineSemanticKind::StoreFloat64Frame,
        ),
        (keys.frame_address, MachineSemanticKind::FrameAddress),
    ]
    .into_iter()
    .flat_map(|(key, semantic)| key.map(|key| (key, semantic)))
    .chain(keys.scaled_indexed_load.into_iter().flat_map(|key| {
        [
            MachineSemanticKind::Load16Indexed,
            MachineSemanticKind::Load32Indexed,
            MachineSemanticKind::Load64Indexed,
        ]
        .into_iter()
        .map(move |semantic| (key, semantic))
    }))
    .chain(keys.load_packed.into_iter().flat_map(|key| {
        [
            MachineSemanticKind::LoadPacked3,
            MachineSemanticKind::LoadPacked5,
            MachineSemanticKind::LoadPacked6,
            MachineSemanticKind::LoadPacked7,
        ]
        .into_iter()
        .map(move |semantic| (key, semantic))
    }))
    .chain(keys.load_indexed.into_iter().flat_map(|key| {
        [
            MachineSemanticKind::LoadIndexed8,
            MachineSemanticKind::LoadIndexed16,
            MachineSemanticKind::LoadIndexed32,
            MachineSemanticKind::LoadIndexed64,
        ]
        .into_iter()
        .map(move |semantic| (key, semantic))
    }))
    .chain(keys.compare_mem_i64_immediate.into_iter().flat_map(|key| {
        [
            MachineSemanticKind::CompareMemByteImmediate,
            MachineSemanticKind::CompareMemI64Immediate,
        ]
        .into_iter()
        .map(move |semantic| (key, semantic))
    }))
    .collect()
}

fn accessor_scalar_rules(
    environment: &crate::ValidatedTargetRegisterEnvironment,
) -> Vec<(RegisterConstraintKey, MachineSemanticKind)> {
    let keys = environment.selected_keys();
    AccessorScalarForm::ALL
        .into_iter()
        .flat_map(|form| {
            if form.write {
                keys.access_write
            } else {
                keys.access_read
            }
            .map(|key| (key, MachineSemanticKind::AccessorScalarAccess(form)))
        })
        .collect()
}

fn floating_control_rules(
    environment: &crate::ValidatedTargetRegisterEnvironment,
) -> [(RegisterConstraintKey, MachineSemanticKind); 2] {
    let keys = environment.selected_keys();
    [
        (
            keys.save_floating_control.unwrap(),
            MachineSemanticKind::SaveFloatingControl,
        ),
        (
            keys.restore_floating_control.unwrap(),
            MachineSemanticKind::RestoreFloatingControl,
        ),
    ]
}

fn descriptor_table_rules(
    environment: &crate::ValidatedTargetRegisterEnvironment,
) -> Vec<(RegisterConstraintKey, MachineSemanticKind)> {
    let keys = environment.selected_keys();
    let mut rules: Vec<_> = keys
        .global_descriptor_table
        .into_iter()
        .flat_map(|key| {
            [
                (key, MachineSemanticKind::GlobalDescriptorTableLoad),
                (key, MachineSemanticKind::GlobalDescriptorTableStore),
            ]
        })
        .collect();
    for (key, semantic) in [
        (keys.fx_state_save, MachineSemanticKind::FxStateSave),
        (keys.fx_state_restore, MachineSemanticKind::FxStateRestore),
        (
            keys.privilege_interrupt_return_full_context,
            MachineSemanticKind::PrivilegeInterruptReturnFullContext,
        ),
        (
            keys.privilege_system_return_full_context,
            MachineSemanticKind::PrivilegeSystemReturnFullContext,
        ),
    ] {
        if let Some(key) = key {
            rules.push((key, semantic));
        }
    }
    rules
}

#[test]
fn floating_control_storage_binds_exact_architectural_state_on_every_target() {
    for case in scalar_abi_cases() {
        let environment = baseline_target_register_environment(case.target).unwrap();
        let catalog = validated_effects(case, environment.constraints());
        let model = environment.physical().model();
        let (stack_name, controls_name, byte_count) = match case.target.architecture {
            Architecture::X86_64 => ("rsp", "mxcsr", 4),
            Architecture::Aarch64 => ("sp", "fpcr", 8),
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64 => unreachable!(),
        };
        let stack = model.view_named(stack_name).unwrap();
        let controls = model.view_named(controls_name).unwrap();
        for (key, semantic) in floating_control_rules(&environment) {
            let restore = semantic == MachineSemanticKind::RestoreFloatingControl;
            let row = environment.constraint(key).unwrap();
            let declaration = catalog.catalog().declaration(key).unwrap();
            let mut uses = stack.units.clone();
            // AArch64 compares the current FPCR with the saved value before writing it.
            if !restore || case.target.architecture == Architecture::Aarch64 {
                uses.extend(&controls.units);
            }
            uses.sort_unstable();
            let definitions = if restore {
                controls.units.clone()
            } else {
                Vec::new()
            };
            let clobbers = if case.target.architecture == Architecture::Aarch64 {
                let mut units = model.view_named("x9").unwrap().units.clone();
                units.extend(&model.view_named("x16").unwrap().units);
                units.sort_unstable();
                units
            } else {
                Vec::new()
            };
            assert!(row.operands.is_empty());
            assert_eq!(row.implicit_uses, uses);
            assert_eq!(row.implicit_defs, definitions);
            assert_eq!(row.clobbers, clobbers);
            assert_eq!(declaration.barrier, MachineBarrier::ExternalEffect);
            assert_eq!(declaration.call, MachineCallEffect::NoneV1);
            assert_eq!(
                declaration.memory,
                if restore {
                    MachineMemoryEffect::ReadFrameStorageV1
                } else {
                    MachineMemoryEffect::WriteFrameStorageV1
                }
            );
            let [alternative] = &*declaration.alternatives else {
                panic!("one control form");
            };
            let encoded = &alternative.encoded;
            assert!(encoded.external_operand_reads.is_empty());
            assert!(encoded.external_operand_writes.is_empty());
            assert_eq!(encoded.implicit_unit_uses, uses);
            assert_eq!(encoded.implicit_unit_defs, definitions);
            assert_eq!(encoded.implicit_unit_clobbers, clobbers);
            assert_eq!(
                encoded.memory,
                if restore {
                    MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                        stack_pointer: stack.id,
                        byte_count,
                    }
                } else {
                    MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                        stack_pointer: stack.id,
                        byte_count,
                    }
                }
            );
            assert_eq!(encoded.stack, MachineEncodedStackEffect::UnchangedV1);
            assert_eq!(encoded.control, MachineEncodedControlEffect::FallThroughV1);
            assert_eq!(
                encoded.trap,
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            );
        }
    }
}

struct MemoryContract {
    accesses: &'static [RegisterOperandAccess],
    early_clobbers: &'static [u16],
    reads: &'static [u16],
    writes: &'static [u16],
    memory: MachineMemoryEffect,
    faulting: bool,
    uses_stack_pointer: bool,
    defines_flags: bool,
}

fn memory_contract(semantic: MachineSemanticKind) -> MemoryContract {
    use MachineSemanticKind::*;
    use RegisterOperandAccess::{Def, Use};
    match semantic {
        CopyBytes | VectorCopyBytes | StreamingCopy => MemoryContract {
            accesses: &[Use, Use, Use, Def, Def],
            early_clobbers: &[3, 4],
            reads: &[0, 1, 2],
            writes: &[3, 4],
            memory: MachineMemoryEffect::CopyBytesV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: false,
        },
        ZeroBytes | VectorZeroBytes => MemoryContract {
            accesses: &[Use, Use, Def],
            early_clobbers: &[2],
            reads: &[0, 1],
            writes: &[2],
            memory: MachineMemoryEffect::ZeroBytesV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: false,
        },
        LoadPacked3 | LoadPacked5 | LoadPacked6 | LoadPacked7 => MemoryContract {
            accesses: &[Use, Def, Def],
            early_clobbers: &[1, 2],
            reads: &[0],
            writes: &[1, 2],
            memory: MachineMemoryEffect::ReadPointerV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: false,
        },
        StorePacked => MemoryContract {
            accesses: &[Use, Use, Def],
            early_clobbers: &[2],
            reads: &[0, 1],
            writes: &[2],
            memory: MachineMemoryEffect::WritePointerV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: false,
        },
        Load64Pair => MemoryContract {
            accesses: &[Use, Def, Def],
            early_clobbers: &[],
            reads: &[0],
            writes: &[1, 2],
            memory: MachineMemoryEffect::ReadPointerV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: false,
        },
        Store64Pair => MemoryContract {
            accesses: &[Use, Use, Use],
            early_clobbers: &[],
            reads: &[0, 1, 2],
            writes: &[],
            memory: MachineMemoryEffect::WritePointerV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: false,
        },
        Store => MemoryContract {
            accesses: &[Use, Use],
            early_clobbers: &[],
            reads: &[0, 1],
            writes: &[],
            memory: MachineMemoryEffect::WritePointerV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: false,
        },
        AddressOffset => MemoryContract {
            accesses: &[Use, Def],
            early_clobbers: &[],
            reads: &[0],
            writes: &[1],
            memory: MachineMemoryEffect::NoneV1,
            faulting: false,
            uses_stack_pointer: false,
            defines_flags: false,
        },
        Load8Indexed | Load16Indexed | Load32Indexed | Load64Indexed | LoadIndexed8
        | LoadIndexed16 | LoadIndexed32 | LoadIndexed64 => MemoryContract {
            accesses: &[Use, Use, Def],
            early_clobbers: &[],
            reads: &[0, 1],
            writes: &[2],
            memory: MachineMemoryEffect::ReadPointerV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: false,
        },
        StoreIndexed => MemoryContract {
            accesses: &[Use, Use, Use],
            early_clobbers: &[],
            reads: &[0, 1, 2],
            writes: &[],
            memory: MachineMemoryEffect::WritePointerV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: false,
        },
        CompareMemI64 => MemoryContract {
            accesses: &[Use, Use],
            early_clobbers: &[],
            reads: &[0, 1],
            writes: &[],
            memory: MachineMemoryEffect::ReadPointerV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: true,
        },
        CompareMemByteImmediate | CompareMemI64Immediate => MemoryContract {
            accesses: &[Use],
            early_clobbers: &[],
            reads: &[0],
            writes: &[],
            memory: MachineMemoryEffect::ReadPointerV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: true,
        },
        AddMemI64 => MemoryContract {
            accesses: &[Use, Use, Def],
            early_clobbers: &[],
            reads: &[0, 1],
            writes: &[2],
            memory: MachineMemoryEffect::ReadPointerV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: false,
        },
        Load8 | Load16 | Load32 | Load64 => MemoryContract {
            accesses: &[Use, Def],
            early_clobbers: &[],
            reads: &[0],
            writes: &[1],
            memory: MachineMemoryEffect::ReadPointerV1,
            faulting: true,
            uses_stack_pointer: false,
            defines_flags: false,
        },
        Store64 | Store8Frame | Store16Frame | Store32Frame => MemoryContract {
            accesses: &[Use, Def],
            early_clobbers: &[1],
            reads: &[0],
            writes: &[1],
            memory: MachineMemoryEffect::WriteFrameStorageV1,
            faulting: true,
            uses_stack_pointer: true,
            defines_flags: false,
        },
        PackedStore256Frame | PackedStore512Frame => MemoryContract {
            accesses: &[Use],
            early_clobbers: &[],
            reads: &[0],
            writes: &[],
            memory: MachineMemoryEffect::WriteFrameStorageV1,
            faulting: true,
            uses_stack_pointer: true,
            defines_flags: false,
        },
        PackedStore128Frame | StoreFloat64Frame => MemoryContract {
            accesses: &[Use, Def],
            early_clobbers: &[],
            reads: &[0],
            writes: &[1],
            memory: MachineMemoryEffect::WriteFrameStorageV1,
            faulting: true,
            uses_stack_pointer: true,
            defines_flags: false,
        },
        Load8Frame | Load16Frame | Load32Frame | Load64Frame | PackedLoad256Frame
        | PackedLoad512Frame => MemoryContract {
            accesses: &[Def],
            early_clobbers: &[],
            reads: &[],
            writes: &[0],
            memory: MachineMemoryEffect::ReadFrameStorageV1,
            faulting: true,
            uses_stack_pointer: true,
            defines_flags: false,
        },
        PackedLoad128Frame | LoadFloat64Frame => MemoryContract {
            accesses: &[Def, Def],
            early_clobbers: &[],
            reads: &[],
            writes: &[0, 1],
            memory: MachineMemoryEffect::ReadFrameStorageV1,
            faulting: true,
            uses_stack_pointer: true,
            defines_flags: false,
        },
        PackedLoad128FramePair => MemoryContract {
            accesses: &[Def, Def, Def],
            early_clobbers: &[],
            reads: &[],
            writes: &[0, 1, 2],
            memory: MachineMemoryEffect::ReadFrameStorageV1,
            faulting: true,
            uses_stack_pointer: true,
            defines_flags: false,
        },
        PackedStore128FramePair => MemoryContract {
            accesses: &[Use, Use, Def],
            early_clobbers: &[],
            reads: &[0, 1],
            writes: &[2],
            memory: MachineMemoryEffect::WriteFrameStorageV1,
            faulting: true,
            uses_stack_pointer: true,
            defines_flags: false,
        },
        FrameAddress => MemoryContract {
            accesses: &[Def],
            early_clobbers: &[],
            reads: &[],
            writes: &[0],
            memory: MachineMemoryEffect::NoneV1,
            faulting: false,
            uses_stack_pointer: true,
            defines_flags: false,
        },
        other => panic!("{other:?} is not a selected memory rule"),
    }
}

fn row_clobbers_flags(semantic: MachineSemanticKind, architecture: Architecture) -> bool {
    match semantic {
        MachineSemanticKind::CopyBytes
        | MachineSemanticKind::VectorCopyBytes
        | MachineSemanticKind::StreamingCopy
        | MachineSemanticKind::ZeroBytes
        | MachineSemanticKind::VectorZeroBytes => true,
        MachineSemanticKind::LoadPacked3
        | MachineSemanticKind::LoadPacked5
        | MachineSemanticKind::LoadPacked6
        | MachineSemanticKind::LoadPacked7
        | MachineSemanticKind::StorePacked
        | MachineSemanticKind::Store64
        | MachineSemanticKind::Load8Frame
        | MachineSemanticKind::Load16Frame
        | MachineSemanticKind::Load32Frame
        | MachineSemanticKind::Load64Frame
        | MachineSemanticKind::Store8Frame
        | MachineSemanticKind::Store16Frame
        | MachineSemanticKind::Store32Frame
        | MachineSemanticKind::PackedLoad128Frame
        | MachineSemanticKind::PackedStore128Frame
        | MachineSemanticKind::LoadFloat64Frame
        | MachineSemanticKind::StoreFloat64Frame
        | MachineSemanticKind::FrameAddress
        | MachineSemanticKind::AddMemI64 => architecture == Architecture::X86_64,
        _ => false,
    }
}

const fn scaled_index_width(semantic: MachineSemanticKind) -> u16 {
    match semantic {
        MachineSemanticKind::Load16Indexed => 2,
        MachineSemanticKind::Load32Indexed => 4,
        MachineSemanticKind::Load64Indexed => 8,
        _ => 0,
    }
}

const fn packed_load_width(semantic: MachineSemanticKind) -> u16 {
    match semantic {
        MachineSemanticKind::LoadPacked3 => 3,
        MachineSemanticKind::LoadPacked5 => 5,
        MachineSemanticKind::LoadPacked6 => 6,
        MachineSemanticKind::LoadPacked7 => 7,
        _ => 0,
    }
}

fn expected_encoded_memory(
    semantic: MachineSemanticKind,
    stack_pointer: RegisterViewId,
) -> MachineEncodedMemoryEffect {
    use MachineSemanticKind::*;
    match semantic {
        CopyBytes | VectorCopyBytes | StreamingCopy => MachineEncodedMemoryEffect::CopyBytesV1 {
            source_pointer_operand: 0,
            destination_pointer_operand: 1,
            count_operand: 2,
        },
        ZeroBytes | VectorZeroBytes => MachineEncodedMemoryEffect::ZeroBytesV1 {
            destination_pointer_operand: 0,
            count_operand: 1,
        },
        LoadPacked3 | LoadPacked5 | LoadPacked6 | LoadPacked7 => {
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: packed_load_width(semantic),
            }
        }
        StorePacked | Store | Store64Pair => {
            MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 }
        }
        Load8Indexed => MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
            pointer_operand: 0,
            index_operand: 1,
            byte_count: 1,
        },
        Load16Indexed | Load32Indexed | Load64Indexed => {
            MachineEncodedMemoryEffect::ReadScaledIndexV1 {
                pointer_operand: 0,
                index_operand: 1,
                element_bytes: scaled_index_width(semantic),
            }
        }
        Load8
        | Load16
        | Load32
        | Load64
        | Load64Pair
        | CompareMemI64
        | CompareMemByteImmediate
        | CompareMemI64Immediate
        | AddMemI64 => MachineEncodedMemoryEffect::ReadPointerV1 {
            pointer_operand: if matches!(semantic, CompareMemI64 | AddMemI64) {
                1
            } else {
                0
            },
            byte_count: match semantic {
                Load8 | CompareMemByteImmediate => 1,
                Load16 => 2,
                Load32 => 4,
                Load64Pair => 16,
                _ => 8,
            },
        },
        LoadIndexed8 | LoadIndexed16 | LoadIndexed32 | LoadIndexed64 => {
            MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 1,
                byte_count: match semantic {
                    LoadIndexed8 => 1,
                    LoadIndexed16 => 2,
                    LoadIndexed32 => 4,
                    _ => 8,
                },
            }
        }
        StoreIndexed => MachineEncodedMemoryEffect::WriteIndexedPointerV1 {
            pointer_operand: 0,
            index_operand: 1,
        },
        Store64 | StoreFloat64Frame => MachineEncodedMemoryEffect::WriteFrameStorageV1 {
            stack_pointer,
            byte_count: 8,
        },
        Store8Frame => MachineEncodedMemoryEffect::WriteFrameStorageV1 {
            stack_pointer,
            byte_count: 1,
        },
        Store16Frame => MachineEncodedMemoryEffect::WriteFrameStorageV1 {
            stack_pointer,
            byte_count: 2,
        },
        Store32Frame => MachineEncodedMemoryEffect::WriteFrameStorageV1 {
            stack_pointer,
            byte_count: 4,
        },
        PackedStore128Frame => MachineEncodedMemoryEffect::WriteFrameStorageV1 {
            stack_pointer,
            byte_count: 16,
        },
        Load8Frame => MachineEncodedMemoryEffect::ReadFrameStorageV1 {
            stack_pointer,
            byte_count: 1,
        },
        Load16Frame => MachineEncodedMemoryEffect::ReadFrameStorageV1 {
            stack_pointer,
            byte_count: 2,
        },
        Load32Frame => MachineEncodedMemoryEffect::ReadFrameStorageV1 {
            stack_pointer,
            byte_count: 4,
        },
        Load64Frame | LoadFloat64Frame => MachineEncodedMemoryEffect::ReadFrameStorageV1 {
            stack_pointer,
            byte_count: 8,
        },
        PackedLoad128Frame => MachineEncodedMemoryEffect::ReadFrameStorageV1 {
            stack_pointer,
            byte_count: 16,
        },
        PackedLoad512Frame => MachineEncodedMemoryEffect::ReadFrameStorageV1 {
            stack_pointer,
            byte_count: 64,
        },
        PackedStore512Frame => MachineEncodedMemoryEffect::WriteFrameStorageV1 {
            stack_pointer,
            byte_count: 64,
        },
        PackedLoad256Frame | PackedLoad128FramePair => {
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                stack_pointer,
                byte_count: 32,
            }
        }
        PackedStore256Frame | PackedStore128FramePair => {
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                stack_pointer,
                byte_count: 32,
            }
        }
        AddressOffset | FrameAddress => MachineEncodedMemoryEffect::NoneV1,
        other => panic!("{other:?} is not a selected memory rule"),
    }
}

fn expected_size(
    semantic: MachineSemanticKind,
    architecture: Architecture,
) -> MachineSizeKnowledge {
    use MachineSemanticKind::*;
    let resolved = |minimum_bytes: u16, maximum_bytes: u16| MachineSizeKnowledge::EncoderResolved {
        minimum_bytes,
        maximum_bytes: Some(maximum_bytes),
    };
    match architecture {
        Architecture::X86_64 => match semantic {
            CopyBytes => MachineSizeKnowledge::ExactBytes(60),
            VectorCopyBytes => MachineSizeKnowledge::ExactBytes(94),
            StreamingCopy => resolved(138, 150),
            ZeroBytes => MachineSizeKnowledge::ExactBytes(54),
            VectorZeroBytes => MachineSizeKnowledge::ExactBytes(85),
            LoadPacked3 | LoadPacked5 | LoadPacked6 | LoadPacked7 => {
                let width = packed_load_width(semantic);
                resolved(width * 8 + (width - 1) * 7, width * 9 + (width - 1) * 7)
            }
            StorePacked => resolved(32, 83),
            Store => resolved(2, 9),
            AddressOffset => resolved(3, 21),
            Load32 | Load64 => resolved(2, 8),
            Load8 | Load16 => resolved(3, 9),
            // Optional REX, opcode, ModRM and SIB, plus a zero disp8 for an rbp or r13
            // base; the 8-bit and 16-bit forms add the 0F escape byte.
            Load8Indexed | Load16Indexed => resolved(4, 6),
            Load32Indexed => resolved(3, 5),
            Load64Indexed => resolved(4, 5),
            LoadIndexed8 | LoadIndexed16 => resolved(4, 10),
            LoadIndexed32 => resolved(3, 9),
            LoadIndexed64 => resolved(4, 9),
            StoreIndexed => resolved(3, 10),
            CompareMemI64 => resolved(3, 8),
            CompareMemByteImmediate => resolved(3, 9),
            CompareMemI64Immediate => resolved(4, 12),
            AddMemI64 => resolved(3, 11),
            Store64 => resolved(4, 27),
            Load8Frame | Load16Frame => resolved(4, 28),
            Load32Frame => resolved(3, 27),
            Load64Frame => resolved(4, 27),
            Store8Frame | Store32Frame => resolved(3, 27),
            Store16Frame => resolved(4, 28),
            PackedLoad128Frame | PackedStore128Frame | LoadFloat64Frame | StoreFloat64Frame => {
                resolved(4, 30)
            }
            PackedLoad256Frame | PackedStore256Frame => resolved(5, 11),
            PackedLoad512Frame | PackedStore512Frame => resolved(7, 11),
            FrameAddress => resolved(4, 23),
            other => panic!("{other:?} is not a selected memory rule"),
        },
        Architecture::Aarch64 => match semantic {
            CopyBytes => MachineSizeKnowledge::ExactBytes(68),
            StreamingCopy => MachineSizeKnowledge::ExactBytes(104),
            ZeroBytes => MachineSizeKnowledge::ExactBytes(124),
            LoadPacked3 | LoadPacked5 | LoadPacked6 | LoadPacked7 => {
                MachineSizeKnowledge::ExactBytes((2 * packed_load_width(semantic) - 1) * 4)
            }
            StorePacked => resolved(24, 56),
            AddressOffset => resolved(4, 1_032),
            FrameAddress => resolved(4, 2_068),
            Store64
            | Load8Frame
            | Load16Frame
            | Load32Frame
            | Load64Frame
            | Store8Frame
            | Store16Frame
            | Store32Frame
            | PackedLoad128Frame
            | PackedStore128Frame
            | LoadFloat64Frame
            | StoreFloat64Frame
            | PackedLoad128FramePair
            | PackedStore128FramePair => resolved(4, 2_072),
            Store | Load8Indexed | Load16Indexed | Load32Indexed | Load64Indexed | LoadIndexed8
            | LoadIndexed16 | LoadIndexed32 | LoadIndexed64 | StoreIndexed | Load8 | Load16
            | Load32 | Load64 | Load64Pair | Store64Pair => MachineSizeKnowledge::ExactBytes(4),
            other => panic!("{other:?} is not a selected memory rule"),
        },
        Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Alpha
        | Architecture::Riscv64 => unreachable!(),
    }
}

#[test]
fn every_selected_memory_rule_binds_the_declared_abi_memory_contract() {
    for case in scalar_abi_cases() {
        let environment = baseline_target_register_environment(case.target).unwrap();
        let (model, convention, catalog, keys) = abi_case_context(&environment, case);
        let memory_rules = selected_memory_rules(&environment);

        let declared = declared_pairs(&catalog, |declaration| {
            matches!(
                declaration.memory,
                MachineMemoryEffect::CopyBytesV1
                    | MachineMemoryEffect::ZeroBytesV1
                    | MachineMemoryEffect::ReadPointerV1
                    | MachineMemoryEffect::WritePointerV1
                    | MachineMemoryEffect::WriteFrameStorageV1
                    | MachineMemoryEffect::ReadFrameStorageV1
            )
        });
        assert_eq!(
            declared,
            sorted_unique(
                memory_rules
                    .iter()
                    .copied()
                    .filter(|(_, semantic)| {
                        memory_contract(*semantic).memory != MachineMemoryEffect::NoneV1
                    })
                    .chain(accessor_scalar_rules(&environment))
                    .chain(floating_control_rules(&environment))
                    .chain(descriptor_table_rules(&environment)),
            ),
            "{}",
            case.convention
        );

        binds_catalog_provenance(&catalog, case, &environment, keys);

        let stack_pointer = stack_pointer_view(model, case);
        let flags = flags_view(model, case);
        let integer_class = model.view_named(case.arguments[0]).unwrap().class;
        let float_class = model.view_named(case.float_result).unwrap().class;
        let vector_class = model
            .view_named(if model.architecture == Architecture::Aarch64 {
                "q0"
            } else {
                "xmm0"
            })
            .unwrap()
            .class;
        assert!(
            stack_pointer
                .units
                .iter()
                .all(|unit| convention.fixed.contains(unit)),
            "{} must fix the stack pointer",
            case.convention
        );

        for (key, semantic) in &memory_rules {
            let contract = memory_contract(*semantic);
            let (row, declaration) = row_and_declaration(&environment, &catalog, *key, *semantic);
            assert_eq!(declaration.semantic, *semantic, "{key:?}");
            assert_eq!(declaration.barrier, MachineBarrier::None, "{key:?}");
            assert_eq!(declaration.call, MachineCallEffect::NoneV1, "{key:?}");
            assert_eq!(declaration.cleanup, MachineCleanupEffect::NoneV1, "{key:?}");
            assert_eq!(declaration.memory, contract.memory, "{key:?}");
            assert_eq!(
                declaration.trap,
                if contract.faulting {
                    MachineTrapBehavior::MayArchitecturalFaultV1
                } else {
                    MachineTrapBehavior::NeverV1
                },
                "{key:?}"
            );

            assert_eq!(row.operands.len(), contract.accesses.len(), "{key:?}");
            for (position, operand) in row.operands.iter().enumerate() {
                assert_eq!(operand.operand as usize, position, "{key:?}");
                assert_eq!(operand.access, contract.accesses[position], "{key:?}");
                assert_eq!(
                    operand.early_clobber,
                    contract.early_clobbers.contains(&(position as u16)),
                    "{key:?}"
                );
                assert!(operand.tied_to.is_none(), "{key:?}");
                assert!(operand.fixed_view.is_none(), "{key:?}");
                use MachineSemanticKind::*;
                let expected_class = match semantic {
                    PackedLoad256Frame | PackedStore256Frame => {
                        model.view_named("ymm0").unwrap().class
                    }
                    PackedLoad512Frame | PackedStore512Frame => {
                        model.view_named("zmm0").unwrap().class
                    }
                    PackedLoad128Frame | PackedStore128Frame if position == 0 => vector_class,
                    PackedLoad128FramePair | PackedStore128FramePair if position < 2 => {
                        vector_class
                    }
                    LoadFloat64Frame | StoreFloat64Frame if position == 0 => float_class,
                    _ => integer_class,
                };
                assert_eq!(operand.class, expected_class, "{key:?}");
            }

            assert_eq!(
                row.implicit_uses,
                if contract.uses_stack_pointer {
                    stack_pointer.units.clone()
                } else {
                    Vec::new()
                },
                "{key:?}"
            );
            assert_eq!(
                row.implicit_defs,
                if contract.defines_flags {
                    flags.units.clone()
                } else {
                    Vec::new()
                },
                "{key:?}"
            );
            assert_eq!(
                row.clobbers,
                if *semantic == MachineSemanticKind::StreamingCopy
                    && model.architecture == Architecture::X86_64
                {
                    units_for_names(model, &["condition_flags", "xmm0", "xmm1"])
                } else if matches!(
                    *semantic,
                    MachineSemanticKind::VectorCopyBytes | MachineSemanticKind::VectorZeroBytes
                ) && model.architecture == Architecture::X86_64
                {
                    units_for_names(model, &["condition_flags", "ymm0"])
                } else if row_clobbers_flags(*semantic, case.target.architecture) {
                    flags.units.clone()
                } else {
                    Vec::new()
                },
                "{key:?}"
            );
            assert!(
                row.implicit_uses
                    .iter()
                    .all(|unit| convention.fixed.contains(unit))
                    && row.implicit_defs.iter().all(|unit| {
                        convention.fixed.contains(unit)
                            || (contract.defines_flags && flags.units.contains(unit))
                    }),
                "{key:?} implicit state must stay inside ABI-fixed units"
            );
            assert!(
                row.clobbers.iter().all(|unit| {
                    convention.caller_saved.contains(unit)
                        && !convention.callee_saved.contains(unit)
                        && !convention.fixed.contains(unit)
                }),
                "{key:?} clobbers must stay inside the caller-saved set"
            );

            let alternative = sole_alternative(declaration, *semantic, *key);
            assert_eq!(
                alternative.size,
                expected_size(*semantic, case.target.architecture),
                "{key:?}"
            );
            let encoded = &alternative.encoded;
            assert_eq!(encoded.external_operand_reads, contract.reads, "{key:?}");
            assert_eq!(encoded.external_operand_writes, contract.writes, "{key:?}");
            assert_eq!(encoded.implicit_unit_uses, row.implicit_uses, "{key:?}");
            assert_eq!(encoded.implicit_unit_defs, row.implicit_defs, "{key:?}");
            assert_eq!(encoded.implicit_unit_clobbers, row.clobbers, "{key:?}");
            assert_eq!(
                encoded.memory,
                expected_encoded_memory(*semantic, stack_pointer.id),
                "{key:?}"
            );
            assert_eq!(
                encoded.stack,
                MachineEncodedStackEffect::UnchangedV1,
                "{key:?}"
            );
            assert_eq!(
                encoded.trap,
                if contract.faulting {
                    MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                } else {
                    MachineEncodedTrapBehavior::NeverV1
                },
                "{key:?}"
            );
            assert_eq!(
                encoded.control,
                MachineEncodedControlEffect::FallThroughV1,
                "{key:?}"
            );
        }
    }
}

#[test]
fn every_selected_memory_rule_rejects_encoded_memory_forgery_on_every_target() {
    for case in scalar_abi_cases() {
        let environment = baseline_target_register_environment(case.target).unwrap();
        let model = environment.physical().model();
        let catalog = produced_effects(case, environment.constraints());
        let stack_pointer = stack_pointer_view(model, case).id;
        let foreign_unit = flags_view(model, case).units[0];
        for (key, semantic) in selected_memory_rules(&environment) {
            let contract = memory_contract(semantic);
            let row = environment.constraint(key).unwrap();
            macro_rules! reject_encoded {
                ($corrupted:expr, $message:literal $(, $arg:expr)*) => {
                    assert_eq!(
                        validate_effects(case, environment.constraints(), $corrupted),
                        Err(EffectRejection::Structural(
                            MachineEffectCatalogValidationError::InvalidEncodedEffects(semantic)
                        )),
                        $message $(, $arg)*
                    );
                };
            }

            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0).memory =
                if contract.memory == MachineMemoryEffect::NoneV1 {
                    MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 }
                } else {
                    MachineEncodedMemoryEffect::NoneV1
                };
            reject_encoded!(
                corrupted,
                "{key:?} memory-footprint substitution must reject"
            );

            let drifted = match expected_encoded_memory(semantic, stack_pointer) {
                MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand,
                    byte_count,
                } => Some(MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand,
                    byte_count: byte_count + 1,
                }),
                MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                    pointer_operand,
                    index_operand,
                    byte_count,
                } => Some(MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                    pointer_operand,
                    index_operand,
                    byte_count: if byte_count == 2 { 4 } else { 2 },
                }),
                MachineEncodedMemoryEffect::WriteIndexedPointerV1 { .. } => {
                    Some(MachineEncodedMemoryEffect::WriteIndexedPointerV1 {
                        pointer_operand: 1,
                        index_operand: 0,
                    })
                }
                MachineEncodedMemoryEffect::ReadScaledIndexV1 {
                    pointer_operand,
                    index_operand,
                    element_bytes,
                } => Some(MachineEncodedMemoryEffect::ReadScaledIndexV1 {
                    pointer_operand,
                    index_operand,
                    element_bytes: element_bytes / 2,
                }),
                MachineEncodedMemoryEffect::WritePointerV1 { .. } => {
                    Some(MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 1 })
                }
                MachineEncodedMemoryEffect::CopyBytesV1 { .. } => {
                    Some(MachineEncodedMemoryEffect::CopyBytesV1 {
                        source_pointer_operand: 1,
                        destination_pointer_operand: 0,
                        count_operand: 2,
                    })
                }
                MachineEncodedMemoryEffect::ZeroBytesV1 { .. } => {
                    Some(MachineEncodedMemoryEffect::ZeroBytesV1 {
                        destination_pointer_operand: 1,
                        count_operand: 0,
                    })
                }
                MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                    stack_pointer,
                    byte_count,
                } => Some(MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                    stack_pointer,
                    byte_count: if byte_count == 4 { 8 } else { 4 },
                }),
                MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                    stack_pointer,
                    byte_count,
                } => Some(MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                    stack_pointer,
                    byte_count: if byte_count == 4 { 8 } else { 4 },
                }),
                _ => None,
            };
            if let Some(drifted) = drifted {
                let mut corrupted = catalog.clone();
                encoded_mut(&mut corrupted, key, semantic, 0).memory = drifted;
                reject_encoded!(corrupted, "{key:?} drifted footprint must reject");
            }

            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0).trap = if contract.faulting {
                MachineEncodedTrapBehavior::NeverV1
            } else {
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            };
            let expected = if contract.faulting {
                EffectRejection::Structural(
                    MachineEffectCatalogValidationError::InvalidEncodedEffects(semantic),
                )
            } else {
                EffectRejection::SemanticMismatch
            };
            assert_eq!(
                validate_effects(case, environment.constraints(), corrupted),
                Err(expected),
                "{key:?} encoded trap drift must reject"
            );

            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0).control =
                MachineEncodedControlEffect::ConditionalRelativeBranchV1;
            reject_encoded!(corrupted, "{key:?} branch-encoded memory rule must reject");

            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0).stack =
                MachineEncodedStackEffect::PopBytesV1 {
                    stack_pointer,
                    byte_count: 8,
                };
            reject_encoded!(corrupted, "{key:?} forged stack lifecycle must reject");

            if contract.uses_stack_pointer {
                let mut corrupted = catalog.clone();
                let encoded = encoded_mut(&mut corrupted, key, semantic, 0);
                assert!(
                    !encoded.implicit_unit_uses.is_empty(),
                    "{key:?} declares no stack-pointer use"
                );
                encoded.implicit_unit_uses.remove(0);
                reject_encoded!(corrupted, "{key:?} lost stack-pointer use must reject");
            }

            if !row.clobbers.is_empty() {
                let mut corrupted = catalog.clone();
                encoded_mut(&mut corrupted, key, semantic, 0)
                    .implicit_unit_clobbers
                    .remove(0);
                reject_encoded!(corrupted, "{key:?} lost encoded clobber must reject");
            }

            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0)
                .implicit_unit_defs
                .push(foreign_unit);
            reject_encoded!(corrupted, "{key:?} forged implicit def must reject");

            if let Some(&dropped) = contract.writes.last() {
                let mut corrupted = catalog.clone();
                let writes =
                    &mut encoded_mut(&mut corrupted, key, semantic, 0).external_operand_writes;
                writes.retain(|write| *write != dropped);
                reject_encoded!(corrupted, "{key:?} lost operand write must reject");
            }

            if let Some(&dropped) = contract.reads.last() {
                let mut corrupted = catalog.clone();
                let reads =
                    &mut encoded_mut(&mut corrupted, key, semantic, 0).external_operand_reads;
                reads.retain(|read| *read != dropped);
                reject_encoded!(corrupted, "{key:?} lost operand read must reject");
            }

            let mut corrupted = catalog.clone();
            declaration_mut(&mut corrupted, key, semantic).edit_alternatives(|alts| {
                alts[0].size = MachineSizeKnowledge::ExactBytes(997);
            });
            assert_eq!(
                validate_effects(case, environment.constraints(), corrupted),
                Err(EffectRejection::SemanticMismatch),
                "{key:?} size drift must reject"
            );
        }
    }
}
