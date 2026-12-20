// Tests verifying that every supported native target builds a closed register environment
// whose selected constraint keys match its machine-effect catalog and core ABI primitives.

use super::super::baseline_target_register_environment;
use target::{Architecture, NativeTarget, ObjectFormat};
use target_aarch64::{
    AARCH64_ADD_I64, AARCH64_ADD_I64_IMMEDIATE, AARCH64_COPY_I64, AARCH64_SUBTRACT_I64,
};
use target_x86_64::{
    X86_64_ADD_I64, X86_64_ADD_I64_IMMEDIATE, X86_64_COPY_I64, X86_64_FRAME_ADDRESS, X86_64_LOAD64,
    X86_64_MICROSOFT_CALL_UNIT, X86_64_STORE64, X86_64_SUBTRACT_I64,
};

#[test]
fn selected_keys_match_machine_effect_catalog_on_every_supported_target() {
    for target in [
        NativeTarget::linux_x64(),
        NativeTarget::macos_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::uefi_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
    ] {
        let environment = baseline_target_register_environment(target).unwrap();
        let catalog = match target.architecture {
            Architecture::X86_64 => {
                target_x86_64::x86_64_machine_effect_catalog(target, environment.constraints())
                    .unwrap()
            }
            Architecture::Aarch64 => {
                target_aarch64::aarch64_machine_effect_catalog(target, environment.constraints())
                    .unwrap()
            }
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64 => unreachable!(),
        };
        assert_eq!(
            environment.selected_keys(),
            catalog.selected_keys,
            "selected constraint declarations disagree on {target:?}"
        );
    }
}

#[test]
fn every_supported_native_target_builds_a_matching_closed_environment() {
    macro_rules! eq {
        ($left:expr => $right:expr) => {
            assert_eq!($left, $right);
        };
    }
    for target in [
        NativeTarget::linux_x64(),
        NativeTarget::macos_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::uefi_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
    ] {
        let environment = baseline_target_register_environment(target).unwrap();
        assert_eq!(environment.target(), target);
        eq!(environment.physical().model().architecture => target.architecture);
        eq!(environment.constraints().architecture() => target.architecture);
        assert_eq!(
            environment.constraints().catalog().required,
            environment
                .constraints()
                .catalog()
                .constraints
                .iter()
                .map(|constraint| constraint.key)
                .collect::<Vec<_>>()
        );
        assert_eq!(
            environment.identity(),
            baseline_target_register_environment(target)
                .unwrap()
                .identity()
        );
        let (expected_copy, expected_add, expected_add_immediate, expected_subtract) =
            match target.architecture {
                Architecture::X86_64 => (
                    X86_64_COPY_I64,
                    X86_64_ADD_I64,
                    X86_64_ADD_I64_IMMEDIATE,
                    X86_64_SUBTRACT_I64,
                ),
                Architecture::Aarch64 => (
                    AARCH64_COPY_I64,
                    AARCH64_ADD_I64,
                    AARCH64_ADD_I64_IMMEDIATE,
                    AARCH64_SUBTRACT_I64,
                ),
                Architecture::Wasm32
                | Architecture::Wasm64
                | Architecture::Alpha
                | Architecture::Riscv64 => unreachable!(),
            };
        assert_eq!(environment.selected_keys().copy_i64, expected_copy);
        assert_eq!(environment.selected_keys().add_i64, expected_add);
        eq!(environment.selected_keys().add_i64_immediate => expected_add_immediate);
        assert_eq!(environment.selected_keys().subtract_i64, expected_subtract);
        eq!(environment.allocation_constraint_keys().copy_i64 => expected_copy);
        eq!(environment.allocation_constraint_keys().add_i64 => expected_add);
        eq!(environment.allocation_constraint_keys().add_i64_immediate => expected_add_immediate);
        eq!(environment.allocation_constraint_keys().subtract_i64 => expected_subtract);
        assert!(environment.constraint(expected_copy).is_some());
        assert!(environment.constraint(expected_add).is_some());
        assert!(environment.constraint(expected_add_immediate).is_some());
        assert!(environment.constraint(expected_subtract).is_some());
        let microsoft = matches!(
            (target.architecture, target.object_format),
            (Architecture::X86_64, ObjectFormat::Coff)
        );
        let unit_keys = &environment.selected_keys().call_unit;
        let expected_exit =
            if target == NativeTarget::linux_x64() || target == NativeTarget::macos_x64() {
                Some(target_x86_64::X86_64_HOSTED_EXIT_PROCESS_I32)
            } else if target == NativeTarget::linux_arm64() {
                Some(target_aarch64::AARCH64_HOSTED_EXIT_PROCESS_I32)
            } else if target == NativeTarget::macos_arm64() {
                Some(target_aarch64::AARCH64_DARWIN_HOSTED_EXIT_PROCESS_I32)
            } else {
                None
            };
        eq!(environment.selected_keys().hosted_exit_process_i32 => expected_exit);
        assert_eq!(
            environment
                .allocation_constraint_keys()
                .hosted_exit_process_i32,
            expected_exit
        );
        if let Some(key) = expected_exit {
            let row = environment.constraint(key).unwrap();
            assert_eq!(row.operands.len(), 1);
            eq!(row.operands[0].access => register_model::RegisterOperandAccess::Use);
            assert!(row.implicit_defs.is_empty());
            assert!(!row.clobbers.is_empty());
        }
        let expected_write = match (target.architecture, target.object_format) {
            (Architecture::X86_64, ObjectFormat::Elf | ObjectFormat::MachO) => {
                Some(target_x86_64::X86_64_HOSTED_WRITE_BYTE_I32)
            }
            (Architecture::Aarch64, ObjectFormat::Elf) => {
                Some(target_aarch64::AARCH64_HOSTED_WRITE_BYTE_I32)
            }
            (Architecture::Aarch64, ObjectFormat::MachO) => {
                Some(target_aarch64::AARCH64_DARWIN_HOSTED_WRITE_BYTE_I32)
            }
            _ => None,
        };
        eq!(environment.selected_keys().hosted_write_byte_i32 => expected_write);
        assert_eq!(
            environment
                .allocation_constraint_keys()
                .hosted_write_byte_i32,
            expected_write
        );
        if let Some(key) = expected_write {
            let row = environment.constraint(key).unwrap();
            assert_eq!(row.operands.len(), 1);
            eq!(row.operands[0].access => register_model::RegisterOperandAccess::Use);
            assert!(!row.clobbers.is_empty());
        }
        eq!(unit_keys => &environment.allocation_constraint_keys().call_unit);
        let native = environment
            .call_keys(
                calling_conventions::CallingPolicy::native_for_target(target),
                false,
            )
            .unwrap();
        if microsoft {
            let private = environment
                .call_keys(calling_conventions::CallingPolicy::SystemVAMD64, true)
                .unwrap();
            assert!(
                environment
                    .call_keys(calling_conventions::CallingPolicy::SystemVAMD64, false)
                    .is_none()
            );
            assert_eq!(
                unit_keys.strip_prefix(native.call_unit.as_slice()),
                Some(private.call_unit.as_slice())
            );
            for (arity, key) in private.call_unit.iter().enumerate() {
                assert_eq!(environment.constraint(*key).unwrap().operands.len(), arity);
            }
        }
        let unit_keys = &native.call_unit;
        assert!(unit_keys.len() < native.call_scalar.len());
        for (arity, key) in native.call_scalar.iter().take(unit_keys.len()).enumerate() {
            eq!(environment.constraint(*key).unwrap().operands.len() => arity + 1);
        }
        if microsoft {
            assert_eq!(unit_keys[2], X86_64_MICROSOFT_CALL_UNIT);
        }
        for (arity, key) in unit_keys.iter().enumerate() {
            let row = environment.constraint(*key).unwrap();
            assert_eq!(row.operands.len(), arity);
            assert!(
                row.operands
                    .iter()
                    .all(|operand| operand.access == register_model::RegisterOperandAccess::Use)
            );
        }
        let load = match target.architecture {
            Architecture::X86_64 => X86_64_LOAD64,
            Architecture::Aarch64 => target_aarch64::AARCH64_LOAD64,
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64 => unreachable!(),
        };
        assert_eq!(environment.selected_keys().load64, Some(load));
        assert_eq!(environment.allocation_constraint_keys().load64, Some(load));
        assert_eq!(environment.constraint(load).unwrap().operands.len(), 2);
        let indexed_load = match target.architecture {
            Architecture::X86_64 => target_x86_64::X86_64_LOAD8_INDEXED,
            Architecture::Aarch64 => target_aarch64::AARCH64_LOAD8_INDEXED,
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64 => unreachable!(),
        };
        eq!(environment.selected_keys().load8_indexed => Some(indexed_load));
        eq!(environment.allocation_constraint_keys().load8_indexed => Some(indexed_load));
        eq!(environment.constraint(indexed_load).unwrap().operands.len() => 3);
        for (selected_key, allocation_key, key, operands) in [
            (
                environment.selected_keys().store,
                environment.allocation_constraint_keys().store,
                match target.architecture {
                    Architecture::X86_64 => target_x86_64::X86_64_STORE,
                    Architecture::Aarch64 => target_aarch64::AARCH64_STORE,
                    Architecture::Wasm32
                    | Architecture::Wasm64
                    | Architecture::Alpha
                    | Architecture::Riscv64 => {
                        unreachable!()
                    }
                },
                2,
            ),
            (
                environment.selected_keys().address_offset,
                environment.allocation_constraint_keys().address_offset,
                match target.architecture {
                    Architecture::X86_64 => target_x86_64::X86_64_ADDRESS_OFFSET,
                    Architecture::Aarch64 => target_aarch64::AARCH64_ADDRESS_OFFSET,
                    Architecture::Wasm32
                    | Architecture::Wasm64
                    | Architecture::Alpha
                    | Architecture::Riscv64 => {
                        unreachable!()
                    }
                },
                2,
            ),
            (
                environment.selected_keys().store64,
                environment.allocation_constraint_keys().store64,
                match target.architecture {
                    Architecture::X86_64 => X86_64_STORE64,
                    Architecture::Aarch64 => target_aarch64::AARCH64_STORE64,
                    Architecture::Wasm32
                    | Architecture::Wasm64
                    | Architecture::Alpha
                    | Architecture::Riscv64 => {
                        unreachable!()
                    }
                },
                2,
            ),
            (
                environment.selected_keys().frame_address,
                environment.allocation_constraint_keys().frame_address,
                match target.architecture {
                    Architecture::X86_64 => X86_64_FRAME_ADDRESS,
                    Architecture::Aarch64 => target_aarch64::AARCH64_FRAME_ADDRESS,
                    Architecture::Wasm32
                    | Architecture::Wasm64
                    | Architecture::Alpha
                    | Architecture::Riscv64 => {
                        unreachable!()
                    }
                },
                1,
            ),
        ] {
            let expected = Some(key);
            assert_eq!(selected_key, expected);
            assert_eq!(allocation_key, expected);
            if let Some(key) = expected {
                assert_eq!(
                    environment
                        .constraint(key)
                        .expect("applicable ordinary ABI primitive")
                        .operands
                        .len(),
                    operands
                );
            }
        }
    }
}
