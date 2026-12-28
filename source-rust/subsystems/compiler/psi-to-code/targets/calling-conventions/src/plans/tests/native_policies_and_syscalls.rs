// We test target-to-policy mapping, syscall register/clobber validation, Darwin vs. generic AAPCS64 stack packing, direct-only AArch64 integer banks, and RISC-V/Alpha/Wasm calling plans.

use super::{call_signature, integer_signature};
use crate::plans::{
    CallingPolicy, EntryControl, IndirectPointerLocation, MachineRegister, RegisterSet,
    ValueLocation, ValueShape, evaluate_call_plan, validate_call_plan,
};
use target::Architecture;

#[test]
fn native_for_target_maps_each_declared_pair_to_its_policy() {
    for (target, policy) in [
        (
            target::NativeTarget::alpha_bootstrap(),
            CallingPolicy::Alpha,
        ),
        (
            target::NativeTarget::windows_x64(),
            CallingPolicy::MicrosoftX64,
        ),
        (
            target::NativeTarget::uefi_x64(),
            CallingPolicy::MicrosoftX64,
        ),
        (
            target::NativeTarget::linux_x64(),
            CallingPolicy::SystemVAMD64,
        ),
        (target::NativeTarget::linux_arm64(), CallingPolicy::Aapcs64),
        (
            target::NativeTarget::linux_riscv64(),
            CallingPolicy::RiscvLp64d,
        ),
        // Windows ARM64 places fixed arguments as AAPCS64 does.
        (
            target::NativeTarget::windows_arm64(),
            CallingPolicy::Aapcs64,
        ),
        (
            target::NativeTarget::macos_arm64(),
            CallingPolicy::DarwinAapcs64,
        ),
        (
            target::NativeTarget::macos_x64(),
            CallingPolicy::SystemVAMD64,
        ),
    ] {
        assert_eq!(CallingPolicy::native_for_target(target), policy);
        assert_eq!(policy.architecture(), target.architecture);
    }
}

#[test]
fn native_syscall_for_target_maps_each_supported_target_to_its_row() {
    for (target, policy) in [
        (
            target::NativeTarget::linux_x64(),
            Some(CallingPolicy::LinuxSyscallX86_64),
        ),
        (
            target::NativeTarget::linux_arm64(),
            Some(CallingPolicy::LinuxSyscallAarch64),
        ),
        (
            target::NativeTarget::linux_riscv64(),
            Some(CallingPolicy::LinuxSyscallRiscv64),
        ),
        (target::NativeTarget::windows_x64(), None),
        (target::NativeTarget::windows_arm64(), None),
        (target::NativeTarget::uefi_x64(), None),
        (target::NativeTarget::macos_arm64(), None),
        (target::NativeTarget::macos_x64(), None),
        (target::NativeTarget::wasm32_wasi(), None),
        (target::NativeTarget::wasm32_freestanding(), None),
        (target::NativeTarget::wasm32_wasi_p2(), None),
        (target::NativeTarget::wasm64_wasi(), None),
        (target::NativeTarget::wasm64_freestanding(), None),
        (target::NativeTarget::alpha_bootstrap(), None),
    ] {
        assert_eq!(CallingPolicy::native_syscall_for_target(target), policy);
        if let Some(policy) = policy {
            assert_eq!(policy.architecture(), target.architecture);
        }
    }
}

#[test]
fn syscall_matrix_rows_evaluate_and_reject_architecture_drift() {
    let signature = integer_signature(4);
    for target in [
        target::NativeTarget::linux_x64(),
        target::NativeTarget::linux_arm64(),
        target::NativeTarget::linux_riscv64(),
    ] {
        let policy = CallingPolicy::native_syscall_for_target(target)
            .expect("linux targets declare a syscall row");
        let plan = evaluate_call_plan(policy, &signature).expect("syscall plan");
        validate_call_plan(&plan, &signature).expect("declared row validates");

        let foreign = match target.architecture {
            Architecture::X86_64 => MachineRegister::Aarch64X(0),
            Architecture::Aarch64 | Architecture::Riscv64 => MachineRegister::X86Rax,
            Architecture::Wasm32 | Architecture::Wasm64 | Architecture::Alpha => {
                unreachable!("target declares no Linux syscall row")
            }
        };
        let mut drifted = plan.clone();
        drifted.ordinary_clobbers = RegisterSet::new([foreign]);
        assert!(
            validate_call_plan(&drifted, &signature).is_err(),
            "a clobber from the wrong architecture must reject"
        );

        let mut drifted = plan;
        drifted.entry_control = EntryControl::SupervisorCall {
            number_register: foreign,
            immediate: 0,
        };
        assert!(
            validate_call_plan(&drifted, &signature).is_err(),
            "an entry-control register from the wrong architecture must reject"
        );
    }
}

#[test]
fn syscall_two_word_formals_use_physical_slot_capacity() {
    for (policy, registers) in [
        (
            CallingPolicy::LinuxSyscallX86_64,
            vec![
                MachineRegister::X86Rdi,
                MachineRegister::X86Rsi,
                MachineRegister::X86Rdx,
                MachineRegister::X86R10,
                MachineRegister::X86R8,
                MachineRegister::X86R9,
            ],
        ),
        (
            CallingPolicy::LinuxSyscallAarch64,
            (0..6).map(MachineRegister::Aarch64X).collect(),
        ),
        (
            CallingPolicy::LinuxSyscallRiscv64,
            (10..16).map(MachineRegister::RiscvX).collect(),
        ),
    ] {
        let mut signature = call_signature(
            vec![
                ValueShape::integer(4, 4),
                ValueShape::integer(0, 1),
                ValueShape::integer(16, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(16, 8),
            ],
            Some(ValueShape::integer(8, 8)),
        );
        let plan = evaluate_call_plan(policy, &signature).expect("six-word syscall plan");
        assert_eq!(plan.parameters.len(), 5);
        assert!(plan.parameters[1].locations.is_empty());
        let expected: Vec<_> = registers
            .iter()
            .copied()
            .zip([4, 8, 8, 8, 8, 8])
            .zip([0, 0, 8, 0, 0, 8])
            .map(|((register, byte_size), value_byte_offset)| {
                ValueLocation::register(register, value_byte_offset, byte_size)
            })
            .collect();
        assert_eq!(
            plan.parameters
                .iter()
                .flat_map(|parameter| parameter.locations.iter().cloned())
                .collect::<Vec<_>>(),
            expected
        );
        validate_call_plan(&plan, &signature).expect("fragmented formals validate");

        signature.parameters.push(ValueShape::integer(8, 8));
        assert!(
            evaluate_call_plan(policy, &signature).is_err(),
            "seven physical words reject"
        );
        signature.parameters.pop();
        signature.result = Some(ValueShape::integer(16, 8));
        assert!(
            evaluate_call_plan(policy, &signature).is_err(),
            "result remains one word"
        );
        signature.result = None;
        signature.parameters[2] = ValueShape::integer(17, 8);
        assert!(
            evaluate_call_plan(policy, &signature).is_err(),
            "three-word formal makes this signature exceed six words"
        );
        signature.parameters[2] = ValueShape::float(8);
        assert!(
            evaluate_call_plan(policy, &signature).is_err(),
            "floating formal rejects"
        );

        let three_words = call_signature(vec![ValueShape::integer(17, 8)], None);
        let plan = evaluate_call_plan(policy, &three_words).expect("three physical words fit");
        assert_eq!(
            plan.parameters[0].locations,
            vec![
                ValueLocation::register(registers[0], 0, 8),
                ValueLocation::register(registers[1], 8, 8),
                ValueLocation::register(registers[2], 16, 1),
            ]
        );
        validate_call_plan(&plan, &three_words).expect("partial final word retains exact coverage");
        let seven_words = call_signature(vec![ValueShape::integer(49, 8)], None);
        assert!(
            evaluate_call_plan(policy, &seven_words).is_err(),
            "one formal cannot consume seven words"
        );
    }
}

// Apple arm64 packs stack arguments at their natural alignment, while generic
// AAPCS64 gives each one at least an 8-byte slot. Both policies send the first
// eight integers in x0..x7, so the 9th and 10th `u32` and a following `u64`
// show the difference: an Apple callee reads the 10th argument at sp+4.
#[test]
fn darwin_aapcs64_packs_narrow_stack_arguments_and_generic_aapcs64_does_not() {
    let mut parameters = vec![ValueShape::integer(8, 8); 8];
    parameters.extend([
        ValueShape::integer(4, 4),
        ValueShape::integer(4, 4),
        ValueShape::integer(8, 8),
    ]);
    let signature = call_signature(parameters, None);
    let stack_offsets = |policy| {
        let plan = evaluate_call_plan(policy, &signature).expect("call plan");
        validate_call_plan(&plan, &signature).expect("valid plan");
        assert_eq!(
            plan.parameters[7].locations,
            [ValueLocation::register(MachineRegister::Aarch64X(7), 0, 8)]
        );
        plan.parameters[8..]
            .iter()
            .map(|placement| match placement.locations.as_slice() {
                [
                    ValueLocation::Stack {
                        stack_byte_offset, ..
                    },
                ] => *stack_byte_offset,
                other => panic!("expected one stack location, found {other:?}"),
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(stack_offsets(CallingPolicy::DarwinAapcs64), [0, 4, 8]);
    assert_eq!(stack_offsets(CallingPolicy::Aapcs64), [0, 8, 16]);

    // Floats past v7 pack the same way on Apple arm64.
    let floats = call_signature(vec![ValueShape::float(4); 10], None);
    let darwin = evaluate_call_plan(CallingPolicy::DarwinAapcs64, &floats).expect("call plan");
    assert_eq!(
        darwin.parameters[9].locations,
        [ValueLocation::stack(4, 0, 4, 4)]
    );
    let generic = evaluate_call_plan(CallingPolicy::Aapcs64, &floats).expect("call plan");
    assert_eq!(
        generic.parameters[9].locations,
        [ValueLocation::stack(8, 0, 4, 4)]
    );
}

#[test]
fn wasm_policies_evaluate_stack_placed_calls_without_hardware_registers() {
    for (target, policy) in [
        (
            target::NativeTarget::wasm32_wasi(),
            CallingPolicy::Wasm32Core,
        ),
        (
            target::NativeTarget::wasm32_freestanding(),
            CallingPolicy::Wasm32Core,
        ),
        (
            target::NativeTarget::wasm32_wasi_p2(),
            CallingPolicy::WasmCanonicalAbi,
        ),
        (
            target::NativeTarget::wasm64_wasi(),
            CallingPolicy::Wasm64Core,
        ),
        (
            target::NativeTarget::wasm64_freestanding(),
            CallingPolicy::Wasm64Core,
        ),
    ] {
        assert_eq!(CallingPolicy::native_for_target(target), policy);
        assert!(policy.is_wasm());
        assert_eq!(CallingPolicy::native_syscall_for_target(target), None);
        let signature = call_signature(
            vec![ValueShape::integer(4, 4), ValueShape::integer(8, 8)],
            Some(ValueShape::integer(4, 4)),
        );
        let plan = evaluate_call_plan(policy, &signature).expect("wasm call plan");
        validate_call_plan(&plan, &signature).expect("wasm call plan validates");
        assert!(plan.ordinary_clobbers.as_slice().is_empty());
        assert_eq!(plan.entry_control, EntryControl::CallReturn);
    }
}

#[test]
fn wasm_canonical_abi_entry_plan_drives_flat_and_indirect_decisions() {
    use crate::{CANONICAL_ABI_MAX_FLAT_PARAMS, CallSignature, evaluate_wasm_canonical_abi_entry};

    let flat_signature = CallSignature {
        parameters: vec![ValueShape::integer(4, 4); CANONICAL_ABI_MAX_FLAT_PARAMS],
        result: Some(ValueShape::integer(4, 4)),
    };
    let flat_counts = [1usize; CANONICAL_ABI_MAX_FLAT_PARAMS];
    let flat_plan =
        evaluate_wasm_canonical_abi_entry(&flat_signature, &flat_counts, 1, false, false)
            .expect("flat canonical ABI plan");
    assert!(!flat_plan.indirect_params);
    assert!(!flat_plan.indirect_result);
    assert!(!flat_plan.needs_memory);
    assert_eq!(flat_plan.flat_param_count, CANONICAL_ABI_MAX_FLAT_PARAMS);
    assert_eq!(flat_plan.flat_result_count, 1);

    let indirect_signature = CallSignature {
        parameters: vec![ValueShape::integer(4, 4); CANONICAL_ABI_MAX_FLAT_PARAMS + 1],
        result: Some(ValueShape::integer(8, 4)),
    };
    let indirect_counts = [1usize; CANONICAL_ABI_MAX_FLAT_PARAMS + 1];
    let indirect_plan =
        evaluate_wasm_canonical_abi_entry(&indirect_signature, &indirect_counts, 2, false, true)
            .expect("indirect canonical ABI plan");
    assert!(indirect_plan.indirect_params);
    assert!(indirect_plan.indirect_result);
    assert!(indirect_plan.needs_memory);

    let mem_only = evaluate_wasm_canonical_abi_entry(&flat_signature, &flat_counts, 1, true, false)
        .expect("memory-bearing canonical ABI plan");
    assert!(!mem_only.indirect_params);
    assert!(mem_only.needs_memory);

    assert!(
        evaluate_wasm_canonical_abi_entry(&flat_signature, &flat_counts[..2], 1, false, false)
            .is_err()
    );
}

#[test]
fn direct_only_integer_bank_skips_x8_and_stacks_the_sixteenth_argument() {
    for policy in [CallingPolicy::Aapcs64, CallingPolicy::DarwinAapcs64] {
        for arity in [8, 9, 13, 15, 16, 19] {
            let signature = integer_signature(arity);
            let ordinary = evaluate_call_plan(policy, &signature).unwrap();
            let private = crate::evaluate_direct_only_call_plan(policy, &signature).unwrap();
            assert_eq!(private.result, ordinary.result);
            assert_eq!(private.parameters[..8], ordinary.parameters[..8]);
            for (index, placement) in private.parameters.iter().enumerate().skip(8) {
                let expected = if index < 15 {
                    ValueLocation::register(MachineRegister::Aarch64X(index as u8 + 1), 0, 8)
                } else {
                    ValueLocation::stack((index as u32 - 15) * 8, 0, 8, 8)
                };
                assert_eq!(placement.locations, [expected]);
                assert_eq!(
                    ordinary.parameters[index].locations,
                    [ValueLocation::stack((index as u32 - 8) * 8, 0, 8, 8)]
                );
            }
        }
    }
}

#[test]
fn private_aarch64_plans_place_pairs_and_simd_arguments_in_independent_banks() {
    let word = ValueShape::integer(8, 8);
    let vector = ValueShape::vector128(16);
    for policy in [CallingPolicy::Aapcs64, CallingPolicy::DarwinAapcs64] {
        let pair = if policy == CallingPolicy::DarwinAapcs64 {
            ValueShape::integer_aggregate(16, 8)
        } else {
            ValueShape::integer(16, 8)
        };
        for (parameters, stack_words) in [
            ([&[pair; 3][..], &[word; 6]].concat(), 4),
            ([&[word; 9][..], &[vector, word, vector]].concat(), 2),
        ] {
            let signature = call_signature(parameters, Some(word));
            let ordinary = evaluate_call_plan(policy, &signature).unwrap();
            assert_eq!(
                ordinary
                    .parameters
                    .iter()
                    .flat_map(|p| &p.locations)
                    .filter(|loc| matches!(loc, ValueLocation::Stack { .. }))
                    .count(),
                stack_words
            );
            let private = crate::evaluate_direct_only_call_plan(policy, &signature).unwrap();
            let mut integers = [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12].into_iter();
            let mut vectors = 0..2;
            for placement in private.parameters {
                if placement.shape == vector {
                    assert_eq!(
                        placement.locations,
                        [ValueLocation::register(
                            MachineRegister::Aarch64V(vectors.next().unwrap()),
                            0,
                            16
                        )]
                    );
                } else {
                    let expected: Vec<_> = (0..placement.shape.byte_size)
                        .step_by(8)
                        .map(|offset| {
                            ValueLocation::register(
                                MachineRegister::Aarch64X(integers.next().unwrap()),
                                offset,
                                8,
                            )
                        })
                        .collect();
                    assert_eq!(placement.locations, expected);
                }
            }
        }
    }
}

#[test]
fn private_aarch64_borrowed_descriptors_use_one_integer_input_each() {
    use crate::IndirectPointerLocation;

    let word = ValueShape::integer(8, 8);
    let view = ValueShape::borrowed_reference(16, 8);
    let vector = ValueShape::vector128(16);
    for policy in [CallingPolicy::Aapcs64, CallingPolicy::DarwinAapcs64] {
        // Match the lowered three_byte_views and mixed_vectors fixture signatures.
        for (words, vectors, views) in [(6, 0, 3), (10, 2, 1)] {
            let mut parameters = vec![word; words];
            parameters.extend(std::iter::repeat_n(vector, vectors));
            parameters.extend(std::iter::repeat_n(view, views));
            let signature = call_signature(parameters, Some(word));
            let plan = crate::evaluate_direct_only_call_plan(policy, &signature).unwrap();
            assert!(plan.uses_extended_aarch64_inputs());

            let mut integers = (0..8).chain(9..=15).map(MachineRegister::Aarch64X);
            let mut simd = (0..8).map(MachineRegister::Aarch64V);
            for placement in plan.parameters {
                let expected = if placement.shape == view {
                    ValueLocation::indirect(
                        IndirectPointerLocation::Register(integers.next().unwrap()),
                        None,
                        16,
                        8,
                    )
                } else if placement.shape == vector {
                    ValueLocation::register(simd.next().unwrap(), 0, 16)
                } else {
                    ValueLocation::register(integers.next().unwrap(), 0, 8)
                };
                assert_eq!(placement.locations, [expected]);
            }
        }
    }
}

#[test]
fn riscv_integer_calls_fill_a0_through_a7_and_spill_by_word() {
    let policy = CallingPolicy::RiscvLp64d;
    let mut signature = integer_signature(7);
    signature.parameters.extend([
        ValueShape::integer(16, 8),
        ValueShape::integer(4, 4),
        ValueShape::borrowed_reference(24, 8),
    ]);
    let mut plan = evaluate_call_plan(policy, &signature).unwrap();
    assert_eq!(plan.stack_alignment, 16);
    for (parameter, number) in plan.parameters[..7].iter().zip(10..17) {
        assert_eq!(
            parameter.locations,
            [ValueLocation::register(
                MachineRegister::RiscvX(number),
                0,
                8
            )]
        );
    }
    assert_eq!(
        plan.parameters[7].locations,
        [
            ValueLocation::register(MachineRegister::RiscvX(17), 0, 8),
            ValueLocation::stack(0, 8, 8, 8),
        ]
    );
    assert_eq!(
        plan.parameters[8].locations,
        [ValueLocation::stack(8, 0, 4, 8)]
    );
    assert_eq!(
        plan.parameters[9].locations,
        [ValueLocation::indirect(
            IndirectPointerLocation::Stack {
                stack_byte_offset: 16,
                alignment: 8
            },
            None,
            24,
            8
        )]
    );
    assert_eq!(
        plan.result.as_ref().unwrap().locations,
        [ValueLocation::register(MachineRegister::RiscvX(10), 0, 8)]
    );
    plan.parameters[0].locations[0] = ValueLocation::register(MachineRegister::RiscvX(5), 0, 8);
    assert!(validate_call_plan(&plan, &signature).is_err());
    // LP64D float arguments use fa0..fa7, then a0..a7, then stack; float results use fa0.
    let float_signature =
        call_signature(vec![ValueShape::float(8); 10], Some(ValueShape::float(4)));
    let float_plan = evaluate_call_plan(policy, &float_signature).unwrap();
    for (parameter_index, number) in (10..18).enumerate() {
        assert_eq!(
            float_plan.parameters[parameter_index].locations,
            [ValueLocation::register(
                MachineRegister::RiscvF(number),
                0,
                8
            )]
        );
    }
    assert_eq!(
        float_plan.parameters[8].locations,
        [ValueLocation::register(MachineRegister::RiscvX(10), 0, 8)]
    );
    assert_eq!(
        float_plan.parameters[9].locations,
        [ValueLocation::register(MachineRegister::RiscvX(11), 0, 8)]
    );
    assert_eq!(
        float_plan.result.as_ref().unwrap().locations,
        [ValueLocation::register(MachineRegister::RiscvF(10), 0, 4)]
    );

    // LP64D aggregates > 16 bytes pass via caller-copy indirect pointer and return via a0 sret.
    let large = ValueShape::integer(24, 8);
    let large_signature = call_signature(vec![large, ValueShape::integer(8, 8)], Some(large));
    let large_plan = evaluate_call_plan(policy, &large_signature).unwrap();
    assert_eq!(
        large_plan.result.as_ref().unwrap().locations,
        [ValueLocation::indirect(
            IndirectPointerLocation::Register(MachineRegister::RiscvX(10)),
            None,
            24,
            8
        )]
    );
    assert_eq!(
        large_plan.parameters[0].locations,
        [ValueLocation::indirect(
            IndirectPointerLocation::Register(MachineRegister::RiscvX(11)),
            Some(0),
            24,
            8
        )]
    );
    assert_eq!(
        large_plan.parameters[1].locations,
        [ValueLocation::register(MachineRegister::RiscvX(12), 0, 8)]
    );
}

#[test]
fn riscv_linux_loader_and_syscall_use_a7_and_return_in_a0() {
    let arrival = crate::process_entry::exact_hosted_physical_boundary_entry_plan(
        target::ProgramEntryPhysicalContractPackage::LinuxRiscv64,
    )
    .unwrap();
    let call = &arrival.plan().call;
    assert_eq!(
        arrival.plan().state.initial_regime,
        crate::MachineRegime::Riscv64
    );
    assert_eq!(
        call.parameters[0].locations,
        [ValueLocation::stack(0, 0, 8, 8)]
    );
    assert_eq!(
        call.entry_control,
        EntryControl::SupervisorCall {
            number_register: MachineRegister::RiscvX(17),
            immediate: 94
        }
    );
    assert_eq!(
        call.result.as_ref().unwrap().locations,
        [ValueLocation::register(MachineRegister::RiscvX(10), 0, 4)]
    );

    let signature = integer_signature(3);
    let mut write = evaluate_call_plan(CallingPolicy::LinuxSyscallRiscv64, &signature).unwrap();
    assert_eq!(
        write.entry_control,
        EntryControl::SupervisorCall {
            number_register: MachineRegister::RiscvX(17),
            immediate: 0
        }
    );
    assert_eq!(
        write.result.as_ref().unwrap().locations,
        [ValueLocation::register(MachineRegister::RiscvX(10), 0, 8)]
    );
    write.entry_control = EntryControl::SupervisorCall {
        number_register: MachineRegister::RiscvX(16),
        immediate: 0,
    };
    assert!(validate_call_plan(&write, &signature).is_err());
}

#[test]
fn alpha_uses_a_bounded_bank_of_word_arguments_and_one_result() {
    let plan = evaluate_call_plan(CallingPolicy::Alpha, &integer_signature(8)).unwrap();
    assert_eq!(plan.parameters.len(), 8);
    for (parameter, number) in plan.parameters.iter().zip(16..24) {
        assert_eq!(
            parameter.locations,
            [ValueLocation::register(
                MachineRegister::Alpha(number),
                0,
                8
            )]
        );
    }
    assert_eq!(
        plan.result.unwrap().locations,
        [ValueLocation::register(MachineRegister::Alpha(0), 0, 8)]
    );
    let nine = evaluate_call_plan(CallingPolicy::Alpha, &integer_signature(9)).unwrap();
    assert_eq!(
        nine.parameters[8].locations,
        [ValueLocation::stack(0, 0, 8, 8)]
    );
    let mut bad_ninth_register = nine;
    bad_ninth_register.parameters[8].locations[0] =
        ValueLocation::register(MachineRegister::Alpha(24), 0, 8);
    assert!(validate_call_plan(&bad_ninth_register, &integer_signature(9)).is_err());

    let overflow_mixed = call_signature(
        vec![
            ValueShape::integer(8, 8),
            ValueShape::integer(8, 8),
            ValueShape::integer(8, 8),
            ValueShape::integer(8, 8),
            ValueShape::integer(8, 8),
            ValueShape::integer(8, 8),
            ValueShape::integer(8, 8),
            ValueShape::integer(8, 8),
            ValueShape::integer(4, 4),
            ValueShape::borrowed_reference(24, 8),
            ValueShape::integer(24, 16),
        ],
        Some(ValueShape::integer(8, 8)),
    );
    let overflow_plan = evaluate_call_plan(CallingPolicy::Alpha, &overflow_mixed).unwrap();
    assert_eq!(
        overflow_plan.parameters[8].locations,
        [ValueLocation::stack(0, 0, 4, 8)]
    );
    assert_eq!(
        overflow_plan.parameters[9].locations,
        [ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Stack {
                stack_byte_offset: 8,
                alignment: 8,
            },
            copy_stack_byte_offset: None,
            byte_size: 24,
            alignment: 8,
        }]
    );
    assert_eq!(
        overflow_plan.parameters[10].locations,
        [ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Stack {
                stack_byte_offset: 16,
                alignment: 8,
            },
            copy_stack_byte_offset: Some(32),
            byte_size: 24,
            alignment: 16,
        }]
    );
    validate_call_plan(&overflow_plan, &overflow_mixed).unwrap();

    let float_signature = call_signature(
        vec![
            ValueShape::float(4),
            ValueShape::float(8),
            ValueShape::integer(8, 8),
            ValueShape::integer(8, 8),
            ValueShape::integer(8, 8),
            ValueShape::integer(8, 8),
            ValueShape::integer(8, 8),
            ValueShape::integer(8, 8),
            ValueShape::float(8),
            ValueShape::float(4),
        ],
        Some(ValueShape::float(8)),
    );
    let float_plan = evaluate_call_plan(CallingPolicy::Alpha, &float_signature).unwrap();
    assert_eq!(
        float_plan.parameters[0].locations,
        [ValueLocation::register(MachineRegister::Alpha(16), 0, 4)]
    );
    assert_eq!(
        float_plan.parameters[1].locations,
        [ValueLocation::register(MachineRegister::Alpha(17), 0, 8)]
    );
    assert_eq!(
        float_plan.parameters[8].locations,
        [ValueLocation::stack(0, 0, 8, 8)]
    );
    assert_eq!(
        float_plan.parameters[9].locations,
        [ValueLocation::stack(8, 0, 4, 8)]
    );
    assert_eq!(
        float_plan.result.as_ref().unwrap().locations,
        [ValueLocation::register(MachineRegister::Alpha(0), 0, 8)]
    );
    validate_call_plan(&float_plan, &float_signature).unwrap();

    let vector_signature = call_signature(vec![ValueShape::vector128(16)], None);
    assert!(evaluate_call_plan(CallingPolicy::Alpha, &vector_signature).is_err());

    let aggregate = call_signature(
        vec![
            ValueShape::integer(16, 8),
            ValueShape::integer(24, 16),
            ValueShape::integer(4, 4),
        ],
        Some(ValueShape::integer(24, 8)),
    );
    let agg_plan = evaluate_call_plan(CallingPolicy::Alpha, &aggregate).unwrap();
    assert_eq!(
        agg_plan.parameters[0].locations,
        [ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(16)),
            copy_stack_byte_offset: Some(0),
            byte_size: 16,
            alignment: 8,
        }]
    );
    assert_eq!(
        agg_plan.parameters[1].locations,
        [ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(17)),
            copy_stack_byte_offset: Some(16),
            byte_size: 24,
            alignment: 16,
        }]
    );
    assert_eq!(
        agg_plan.parameters[2].locations,
        [ValueLocation::register(MachineRegister::Alpha(18), 0, 4)]
    );
    assert_eq!(
        agg_plan.result.as_ref().unwrap().locations,
        [ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(0)),
            copy_stack_byte_offset: None,
            byte_size: 24,
            alignment: 8,
        }]
    );
    let mut bad_sret = agg_plan;
    bad_sret.result.as_mut().unwrap().locations[0] = ValueLocation::Indirect {
        pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(16)),
        copy_stack_byte_offset: None,
        byte_size: 24,
        alignment: 8,
    };
    assert!(validate_call_plan(&bad_sret, &aggregate).is_err());

    let borrowed = call_signature(
        vec![
            ValueShape::borrowed_reference(24, 8),
            ValueShape::integer(4, 4),
            ValueShape::borrowed_scalar_reference(),
            ValueShape::borrowed_reference(0, 1),
        ],
        Some(ValueShape::integer(8, 8)),
    );
    let borrowed_plan = evaluate_call_plan(CallingPolicy::Alpha, &borrowed).unwrap();
    assert_eq!(
        borrowed_plan.parameters[0].locations,
        [ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(16)),
            copy_stack_byte_offset: None,
            byte_size: 24,
            alignment: 8,
        }]
    );
    assert_eq!(
        borrowed_plan.parameters[1].locations,
        [ValueLocation::register(MachineRegister::Alpha(17), 0, 4)]
    );
    assert_eq!(
        borrowed_plan.parameters[2].locations,
        [ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(18)),
            copy_stack_byte_offset: None,
            byte_size: 16,
            alignment: 8,
        }]
    );
    assert_eq!(
        borrowed_plan.parameters[3].locations,
        [ValueLocation::Indirect {
            pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(19)),
            copy_stack_byte_offset: None,
            byte_size: 0,
            alignment: 1,
        }]
    );
    let mut wrong_pointer_register = borrowed_plan.clone();
    wrong_pointer_register.parameters[0].locations[0] = ValueLocation::Indirect {
        pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(24)),
        copy_stack_byte_offset: None,
        byte_size: 24,
        alignment: 8,
    };
    assert!(validate_call_plan(&wrong_pointer_register, &borrowed).is_err());
    let mut stack_pointer = borrowed_plan;
    stack_pointer.parameters[0].locations[0] = ValueLocation::Indirect {
        pointer: IndirectPointerLocation::Stack {
            stack_byte_offset: 0,
            alignment: 8,
        },
        copy_stack_byte_offset: None,
        byte_size: 24,
        alignment: 8,
    };
    assert!(validate_call_plan(&stack_pointer, &borrowed).is_err());
}

#[test]
fn alpha_rejects_forged_calls_outside_the_abi() {
    let signature = integer_signature(8);
    let plan = evaluate_call_plan(CallingPolicy::Alpha, &signature).unwrap();
    for number in [1, 2, 24, 31] {
        let mut drift = plan.clone();
        drift.ordinary_clobbers = RegisterSet::new([MachineRegister::Alpha(number)]);
        assert!(validate_call_plan(&drift, &signature).is_err());
    }
    let mut drift = plan.clone();
    drift.parameters[7].locations[0] = ValueLocation::register(MachineRegister::Alpha(24), 0, 8);
    assert!(validate_call_plan(&drift, &signature).is_err());
    let mut drift = plan.clone();
    drift.result.as_mut().unwrap().locations[0] =
        ValueLocation::register(MachineRegister::Alpha(16), 0, 8);
    assert!(validate_call_plan(&drift, &signature).is_err());
    let mut drift = plan;
    let mut ninth = drift.parameters[7].clone();
    ninth.locations[0] = ValueLocation::register(MachineRegister::Alpha(24), 0, 8);
    drift.parameters.push(ninth);
    assert!(validate_call_plan(&drift, &integer_signature(9)).is_err());
}

#[test]
fn alpha_tape_arrival_has_no_inputs_result_or_caller() {
    let entry = crate::process_entry::exact_hosted_physical_boundary_entry_plan(
        target::ProgramEntryPhysicalContractPackage::AlphaBootstrap,
    )
    .unwrap();
    let plan = entry.plan();
    assert_eq!(plan.state.initial_regime, crate::MachineRegime::Alpha);
    assert!(plan.call.parameters.is_empty());
    assert_eq!(plan.call.result, None);
    assert_eq!(plan.call.ordinary_clobbers, RegisterSet::default());
    assert_eq!(plan.call.stack_alignment, 16);
}
