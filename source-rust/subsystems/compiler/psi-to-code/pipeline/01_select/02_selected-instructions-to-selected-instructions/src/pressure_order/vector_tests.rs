use super::*;
use selected_instructions::instructions::IntegerBinary512;
use target::{X86FeatureSet, X86TargetFeature};

fn filter(target: NativeTarget, width: u16, taps: u32) -> SelectedFunction {
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let (load, add, binary, store, store_key) = match width {
        128 => (
            keys.packed_load_128,
            Kind::PackedAddU8x16Reg,
            keys.packed_add_u8x16_reg,
            Kind::PackedStore128 { byte_offset: 0 },
            keys.packed_store_128,
        ),
        256 => (
            keys.packed_load_256,
            Kind::PackedAddU8x32Reg,
            keys.packed_add_f32x8_reg,
            Kind::PackedStore256 { byte_offset: 0 },
            keys.packed_store_256,
        ),
        512 => (
            keys.packed_load_512,
            Kind::PackedIntegerBinary512 {
                operation: IntegerBinary512::AddByte,
            },
            keys.packed_add_f32x16,
            Kind::PackedStore512 { byte_offset: 0 },
            keys.packed_store_512,
        ),
        _ => unreachable!(),
    };
    let mut function = example(target, [0, 1, 2, 3]);
    function.calls.clear();
    function.virtual_registers.truncate(1);
    let address = VirtualRegisterId(0);
    function.virtual_registers[0].origin = VirtualRegisterOrigin::EntryParameter {
        source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
        parameter_index: 0,
    };
    let mut rows = Vec::new();
    let mut emit = |kind, key, inputs: &[VirtualRegisterId]| {
        let position = SelectedInstructionId(rows.len() as u32);
        let result = VirtualRegisterId(function.virtual_registers.len() as u32);
        let mut operands = inputs.to_vec();
        operands.push(result);
        let row = instruction(
            position,
            kind,
            environment.constraint(key).unwrap(),
            &operands,
        );
        let output = row.operands.last().unwrap();
        function.virtual_registers.push(VirtualRegister {
            id: result,
            scalar_type: ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, width).unwrap(),
            ),
            class: output.class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: position,
                operand: output.operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        rows.push(row);
        result
    };
    // One shared center, then three rows per tap and a trailing fold.
    let mut inputs = Vec::new();
    for index in 0..=taps {
        let byte_offset = index * u32::from(width / 8);
        let kind = match width {
            128 => Kind::PackedLoad128 { byte_offset },
            256 => Kind::PackedLoad256 { byte_offset },
            512 => Kind::PackedLoad512 { byte_offset },
            _ => unreachable!(),
        };
        inputs.push(emit(kind, load.unwrap(), &[address]));
    }
    let center = inputs[0];
    for input in &mut inputs[1..] {
        *input = emit(add, binary.unwrap(), &[*input, center]);
        *input = emit(add, binary.unwrap(), &[*input, *input]);
    }
    let mut accumulator = inputs[1];
    for &input in &inputs[2..] {
        accumulator = emit(add, binary.unwrap(), &[accumulator, input]);
    }
    rows.push(instruction(
        SelectedInstructionId(rows.len() as u32),
        store,
        environment.constraint(store_key.unwrap()).unwrap(),
        &[address, accumulator],
    ));
    let count = rows.len();
    function.blocks[0].instructions = rows;
    let terminal = terminator_instruction_mut(&mut function.blocks[0].terminator);
    terminal.id = SelectedInstructionId(count as u32);
    terminal.operands[0].virtual_register = address;
    function
}

pub(super) fn schedule(function: &mut SelectedFunction, target: NativeTarget, width: u16) -> usize {
    let environment = baseline_target_register_environment(target).unwrap();
    let features = match width {
        512 => X86FeatureSet::from_feature(X86TargetFeature::Avx512bw),
        256 => X86FeatureSet::from_feature(X86TargetFeature::Avx2),
        _ => X86FeatureSet::EMPTY,
    };
    let contracts = crate::machine_fixture::machine_contracts(
        target,
        function.machine,
        calling_conventions::CallingPolicy::native_for_target(target),
    )
    .with_x86_deployment_features(features);
    apply_with_capacity(
        std::slice::from_mut(function),
        Mode {
            schedule: true,
            reassociate: false,
        },
        OptimizationWorkBudget::new(65536, 8, 65536, 4, 1).unwrap(),
        |body| Capacity::new(body, &contracts, &environment),
    )
    .len()
}

// Evaluate wrapping byte lanes independently of the scheduler. Uninitialized
// operands catch use-before-definition even if the final bytes would match.
fn evaluate(function: &SelectedFunction, width: u16) -> (Vec<u32>, Vec<u8>) {
    let mut loads = Vec::new();
    let mut values = vec![None::<Vec<u8>>; function.virtual_registers.len()];
    for row in function.instructions() {
        let mut inputs = row
            .vreg_uses()
            .filter(|value| value.0 != 0)
            .map(|value| values[value.0 as usize].as_ref().unwrap());
        let result = if let Kind::PackedLoad128 { byte_offset }
        | Kind::PackedLoad256 { byte_offset }
        | Kind::PackedLoad512 { byte_offset } = row.kind
        {
            loads.push(byte_offset);
            (0..width / 8)
                .map(|lane| ((byte_offset / 16 + 7 * u32::from(lane)) % 251) as u8)
                .collect()
        } else if matches!(
            row.kind,
            Kind::PackedAddU8x16Reg
                | Kind::PackedAddU8x32Reg
                | Kind::PackedIntegerBinary512 {
                    operation: IntegerBinary512::AddByte,
                }
        ) {
            inputs
                .next()
                .unwrap()
                .iter()
                .zip(inputs.next().unwrap())
                .map(|(left, right)| left.wrapping_add(*right))
                .collect()
        } else {
            assert!(matches!(
                row.kind,
                Kind::PackedStore128 { .. }
                    | Kind::PackedStore256 { .. }
                    | Kind::PackedStore512 { .. }
            ));
            return (loads, inputs.next().unwrap().clone());
        };
        values[row.vreg_defs().next().unwrap().0 as usize] = Some(result);
    }
    panic!("missing store")
}

#[test]
fn packed_filters_release_taps_in_load_order() {
    for (target, width, limit) in [
        (NativeTarget::linux_x64(), 128, 14),
        (NativeTarget::linux_x64(), 256, 14),
        (NativeTarget::linux_x64(), 512, 32),
        (NativeTarget::macos_arm64(), 128, 30),
    ] {
        let mut fits = filter(target, width, limit - 1);
        let original = fits.clone();
        assert_eq!(schedule(&mut fits, target, width), 0, "{target:?} {width}");
        assert_eq!(fits, original);
        let mut over = filter(target, width, limit);
        assert_eq!(schedule(&mut over, target, width), 1, "{target:?} {width}");
        let mut function = filter(target, width, 64);
        assert_eq!(function.blocks[0].instructions.len(), 257);
        // The base pointer is the only GPR and remains live through return.
        assert_eq!(cost(&function).peak - 1, 65);
        let expected = evaluate(&function, width);
        let first_sum = function.blocks[0].instructions[1 + 3 * 64]
            .vreg_defs()
            .next()
            .unwrap();
        assert_eq!(schedule(&mut function, target, width), 1);
        assert!(cost(&function).peak <= 13);
        // The first partial sum consumes two processed taps before tap three loads.
        let rows = &function.blocks[0].instructions;
        assert!(
            rows[..8]
                .iter()
                .any(|row| row.vreg_defs().next() == Some(first_sum))
        );
        assert_eq!(evaluate(&function, width), expected);
        assert!(function.ids_are_positions());
    }
}

#[test]
fn mixed_function_with_many_registers_can_reduce_scalar_pressure() {
    let target = NativeTarget::linux_x64();
    let mut function = in_loop(load_fold(), target);
    // Selection may retain unused IDs after rewrites. A single vector
    // register must not hide a scalar overflow in this loop.
    let mut register = filter(target, 128, 2).virtual_registers[1].clone();
    while function.virtual_registers.len() <= 1024 {
        register.id = VirtualRegisterId(function.virtual_registers.len() as u32);
        function.virtual_registers.push(register.clone());
    }
    let peak = cost(&function).peak;
    assert_eq!(schedule(&mut function, target, 128), 1);
    assert!(cost(&function).peak < peak);
}

#[test]
fn pressure_schedule_preserves_loop_loads_and_results_across_both_vector_banks() {
    for (target, width, limit) in [
        (NativeTarget::linux_x64(), 256, 14),
        (NativeTarget::macos_arm64(), 128, 30),
    ] {
        let mut function = in_loop(filter(target, width, limit), target);
        let expected = evaluate(&function, width);
        assert_eq!(schedule(&mut function, target, width), 1);
        assert_eq!(evaluate(&function, width), expected);
        assert!(cost(&function).peak <= limit as usize + 1);
    }
}

#[test]
fn vector_windows_never_pull_computation_across_a_barrier() {
    let target = NativeTarget::linux_x64();
    let template = filter(target, 256, 24);
    for kind in [
        Kind::PackedStore256 { byte_offset: 0 },
        Kind::PackedDivF32x4Reg,
        Kind::TrappingInteger {
            form: selected_instructions::TrappingForm::ALL[0],
        },
        example(target, [0, 1, 2, 3]).blocks[0].instructions[0].kind,
        Kind::PackedAddU8x32Reg,
    ] {
        let mut function = template.clone();
        let barrier = &mut function.blocks[0].instructions[25];
        barrier.kind = kind;
        if kind == Kind::PackedAddU8x32Reg {
            barrier
                .implicit_defs
                .push(register_model::RegisterUnitId(96));
        }
        let original = function.clone();
        assert_eq!(schedule(&mut function, target, 256), 0);
        assert_eq!(function, original);
    }
}
