// We evaluate deterministic `CallPlan`s for every supported calling policy and validate that proposed plans satisfy exact byte coverage, register/stack disjointness, alignment, and architecture constraints.

use crate::plans::{
    CallPlan, CallSignature, CallingPolicy, EntryControl, IndirectPointerLocation, MachineRegister,
    PlanDiagnostic, RegisterSet, SystemVEightbyteClass, ValueClass, ValueLocation, ValuePlacement,
    ValueShape,
};
use language_core::native_call::NativeCallingConvention;
use target::Architecture;

fn borrowed_class(class: ValueClass) -> bool {
    matches!(
        class,
        ValueClass::BorrowedReference | ValueClass::BorrowedScalarReference
    )
}

pub fn evaluate_call_plan(
    policy: CallingPolicy,
    signature: &CallSignature,
) -> Result<CallPlan, PlanDiagnostic> {
    evaluate_signature(policy, signature, SystemVInputs::External)
}

#[derive(Clone, Copy)]
enum SystemVInputs {
    External,
    DirectOnly,
}

#[derive(Clone, Copy)]
enum LargeArguments {
    Inline,
    IndirectCopy,
}

fn evaluate_signature(
    policy: CallingPolicy,
    signature: &CallSignature,
    system_v_arguments: SystemVInputs,
) -> Result<CallPlan, PlanDiagnostic> {
    validate_signature_shapes(policy, signature)?;
    let has_zst_parameter = signature
        .parameters
        .iter()
        .any(|shape| shape.byte_size == 0 && !borrowed_class(shape.class));
    let has_zst_result = signature.result.is_some_and(|shape| shape.byte_size == 0);
    let mut plan = if !has_zst_parameter && !has_zst_result {
        evaluate_policy_call_plan(policy, signature, system_v_arguments)?
    } else {
        let runtime_signature = CallSignature {
            parameters: signature
                .parameters
                .iter()
                .copied()
                .filter(|shape| shape.byte_size != 0 || borrowed_class(shape.class))
                .collect(),
            result: signature.result.filter(|shape| shape.byte_size != 0),
        };
        let mut plan = evaluate_policy_call_plan(policy, &runtime_signature, system_v_arguments)?;
        if has_zst_parameter {
            let mut runtime_parameters = plan.parameters.into_iter();
            plan.parameters = signature
                .parameters
                .iter()
                .copied()
                .map(|shape| {
                    if shape.byte_size == 0 && !borrowed_class(shape.class) {
                        ValuePlacement {
                            shape,
                            locations: Vec::new(),
                        }
                    } else {
                        runtime_parameters
                            .next()
                            .expect("runtime call plan covers every nonempty parameter")
                    }
                })
                .collect();
            debug_assert!(runtime_parameters.next().is_none());
        }
        if has_zst_result {
            plan.result = Some(ValuePlacement {
                shape: signature.result.expect("zero-sized result exists"),
                locations: Vec::new(),
            });
        }
        plan
    };
    plan.policy = policy;
    validate_call_plan(&plan, signature)?;
    Ok(plan)
}

const RISCV64_SYSCALL_ARGUMENTS: [MachineRegister; 6] = [
    MachineRegister::RiscvX(10),
    MachineRegister::RiscvX(11),
    MachineRegister::RiscvX(12),
    MachineRegister::RiscvX(13),
    MachineRegister::RiscvX(14),
    MachineRegister::RiscvX(15),
];

/// A native adapter receives a single frame pointer and returns no value.
pub(super) fn adapter_frame_register(policy: CallingPolicy) -> Option<MachineRegister> {
    match policy {
        CallingPolicy::MicrosoftX64 => Some(MICROSOFT_INTEGER_INPUTS[0]),
        CallingPolicy::SystemVAMD64 => Some(SYSTEM_V_INTEGER_INPUTS[0]),
        CallingPolicy::Aapcs64 | CallingPolicy::DarwinAapcs64 => Some(AARCH64_INTEGER_INPUTS[0]),
        CallingPolicy::Alpha
        | CallingPolicy::RiscvLp64d
        | CallingPolicy::LinuxSyscallRiscv64
        | CallingPolicy::LinuxSyscallX86_64
        | CallingPolicy::LinuxSyscallAarch64
        | CallingPolicy::Wasm32Core
        | CallingPolicy::Wasm64Core
        | CallingPolicy::WasmCanonicalAbi => None,
    }
}

fn evaluate_policy_call_plan(
    policy: CallingPolicy,
    signature: &CallSignature,
    system_v_arguments: SystemVInputs,
) -> Result<CallPlan, PlanDiagnostic> {
    match policy {
        CallingPolicy::MicrosoftX64 => evaluate_microsoft_x64(signature),
        CallingPolicy::Alpha => evaluate_alpha_call(signature),
        CallingPolicy::RiscvLp64d => evaluate_riscv_scalar_call(signature),
        CallingPolicy::LinuxSyscallRiscv64 => evaluate_syscall(
            policy,
            signature,
            &RISCV64_SYSCALL_ARGUMENTS,
            MachineRegister::RiscvX(17),
            MachineRegister::RiscvX(10),
            policy.ordinary_clobbers(),
        ),
        CallingPolicy::SystemVAMD64 => evaluate_system_v_amd64(signature, system_v_arguments),
        CallingPolicy::Aapcs64 | CallingPolicy::DarwinAapcs64 => {
            evaluate_aapcs64(policy, signature, &AARCH64_INTEGER_INPUTS[..8])
        }
        CallingPolicy::LinuxSyscallX86_64 => evaluate_linux_syscall_x86_64(signature),
        CallingPolicy::LinuxSyscallAarch64 => evaluate_linux_syscall_aarch64(signature),
        CallingPolicy::Wasm32Core | CallingPolicy::Wasm64Core => {
            evaluate_wasm_call(policy, signature)
        }
        CallingPolicy::WasmCanonicalAbi => evaluate_wasm_canonical_abi_call(signature),
    }
}

fn validate_signature_shapes(
    policy: CallingPolicy,
    signature: &CallSignature,
) -> Result<(), PlanDiagnostic> {
    if signature
        .result
        .is_some_and(|shape| borrowed_class(shape.class))
    {
        return Err(PlanDiagnostic(
            "borrowed references are parameter-only call values".into(),
        ));
    }
    for shape in signature.parameters.iter().chain(signature.result.iter()) {
        if shape.alignment == 0 || !shape.alignment.is_power_of_two() {
            return Err(PlanDiagnostic(
                "call-signature values need power-of-two alignment".into(),
            ));
        }
        if shape.byte_size == 0
            && !borrowed_class(shape.class)
            && (shape.class != ValueClass::Integer || shape.alignment != 1)
        {
            return Err(PlanDiagnostic(
                "zero-sized call values must use the canonical integer-class shape".into(),
            ));
        }
        match shape.class {
            ValueClass::IntegerAggregate if policy != CallingPolicy::DarwinAapcs64 => {
                return Err(PlanDiagnostic(
                    "integer-aggregate class requires the Darwin arm64 policy".into(),
                ));
            }
            ValueClass::Float if !matches!(shape.byte_size, 4 | 8) => {
                return Err(PlanDiagnostic(
                    "scalar floating-point call values must be f32 or f64 sized".into(),
                ));
            }
            ValueClass::Vector128
                if !(policy.is_aapcs64()
                    || policy == CallingPolicy::SystemVAMD64
                    || matches!(
                        policy,
                        CallingPolicy::Wasm32Core | CallingPolicy::Wasm64Core
                    ))
                    || shape.byte_size != 16 =>
            {
                return Err(PlanDiagnostic(
                    "128-bit vector call values require a supported native policy and a 16-byte shape"
                        .into(),
                ));
            }
            ValueClass::HomogeneousFloatAggregate { members }
                if !(policy.is_aapcs64()
                    || policy == CallingPolicy::SystemVAMD64
                    || policy == CallingPolicy::RiscvLp64d)
                    || !(1..=4).contains(&members)
                    || shape.byte_size % u32::from(members.max(1)) != 0 =>
            {
                return Err(PlanDiagnostic(
                    "homogeneous float aggregates require a supported native policy and equal members"
                        .into(),
                ));
            }
            ValueClass::HomogeneousFloatAggregate { members }
                if policy == CallingPolicy::RiscvLp64d
                    && !(matches!(members, 1..=2)
                        && matches!(shape.alignment, 4 | 8)
                        && shape.byte_size == u32::from(members) * u32::from(shape.alignment)) =>
            {
                return Err(PlanDiagnostic(
                    "LP64D homogeneous-float normalization requires one or two f32/f64 members"
                        .into(),
                ));
            }
            ValueClass::HomogeneousFloatAggregate { members }
                if policy == CallingPolicy::SystemVAMD64
                    && !(matches!(members, 2..=4)
                        && shape.byte_size <= 16
                        && matches!(shape.alignment, 4 | 8)
                        && shape.byte_size == u32::from(members) * u32::from(shape.alignment)) =>
            {
                return Err(PlanDiagnostic(
                    "SysV AMD64 homogeneous-float normalization requires two to four f32/f64 members totaling at most two eightbytes"
                        .into(),
                ));
            }
            ValueClass::SystemVAggregate { first, second }
                if policy != CallingPolicy::SystemVAMD64
                    || !(9..=16).contains(&shape.byte_size)
                    || shape.alignment > 8
                    || matches!(
                        (first, second),
                        (
                            SystemVEightbyteClass::Integer,
                            SystemVEightbyteClass::Integer
                        )
                    ) =>
            {
                return Err(PlanDiagnostic(
                    "classified SysV aggregates require at least one SSE eightbyte, a 9-16 byte shape, and at most eight-byte alignment"
                        .into(),
                ));
            }
            ValueClass::Integer
            | ValueClass::IntegerAggregate
            | ValueClass::Float
            | ValueClass::Vector128
            | ValueClass::BorrowedReference
            | ValueClass::BorrowedScalarReference
            | ValueClass::HomogeneousFloatAggregate { .. }
            | ValueClass::SystemVAggregate { .. } => {}
        }
    }
    Ok(())
}

pub(crate) fn validate_call_plan(
    plan: &CallPlan,
    signature: &CallSignature,
) -> Result<(), PlanDiagnostic> {
    validate_call_plan_structure(plan, signature)?;
    if !plan.callback_materializations.is_empty() {
        return Err(PlanDiagnostic(
            "callback materializations require their nominal binder and native-place context"
                .into(),
        ));
    }
    Ok(())
}

// @Volatile: bitset packing depends on `MachineRegister::wire_class_index()`
// assigning classes 1..=4 (x86/AArch64 GPR+vector, <32 each) and 6..=7
// (RISC-V X+F, <32 each); any other class falls back to `overflow`.
struct OccupiedRegisters {
    bits: u128,
    riscv_bits: u64,
    overflow: Vec<MachineRegister>,
}

impl OccupiedRegisters {
    const fn new() -> Self {
        Self {
            bits: 0,
            riscv_bits: 0,
            overflow: Vec::new(),
        }
    }

    fn insert(&mut self, register: MachineRegister) -> bool {
        let (class, index) = register.wire_class_index();
        if (1..=4).contains(&class) && index < 32 {
            let bit = 1u128 << (u32::from(class - 1) * 32 + u32::from(index));
            if (self.bits & bit) != 0 {
                return false;
            }
            self.bits |= bit;
            true
        } else if matches!(class, 6 | 7) && index < 32 {
            let bit = 1u64 << (u32::from(class - 6) * 32 + u32::from(index));
            if (self.riscv_bits & bit) != 0 {
                return false;
            }
            self.riscv_bits |= bit;
            true
        } else if self.overflow.contains(&register) {
            false
        } else {
            self.overflow.push(register);
            true
        }
    }
}

// A single by-value argument can occupy millions of consecutive eightbytes.
// Keep the occupied union as sorted disjoint runs, so the next fragment
// extends the last run in constant time. Copies and pointer slots can arrive
// out of order, and an alignment gap is still available to another argument.
#[derive(Default)]
struct OccupiedStack {
    ranges: Vec<(u32, u32)>,
}

impl OccupiedStack {
    fn insert(&mut self, start: u32, end: u32) -> bool {
        debug_assert!(start < end);
        if let Some((_, last_end)) = self.ranges.last_mut() {
            if start == *last_end {
                *last_end = end;
                return true;
            }
            if start > *last_end {
                self.ranges.push((start, end));
                return true;
            }
        }

        // Skip runs ending at or before start. Only the first remaining
        // run can begin inside the proposed range without an earlier clash.
        let next = self
            .ranges
            .partition_point(|&(_, prior_end)| prior_end <= start);
        if self
            .ranges
            .get(next)
            .is_some_and(|&(next_start, _)| next_start < end)
        {
            return false;
        }
        let touches_left = next > 0 && self.ranges[next - 1].1 == start;
        let touches_right = self
            .ranges
            .get(next)
            .is_some_and(|&(next_start, _)| next_start == end);
        match (touches_left, touches_right) {
            (true, true) => {
                let (_, right_end) = self.ranges.remove(next);
                self.ranges[next - 1].1 = right_end;
            }
            (true, false) => self.ranges[next - 1].1 = end,
            (false, true) => self.ranges[next].0 = start,
            (false, false) => self.ranges.insert(next, (start, end)),
        }
        true
    }
}

pub(crate) fn validate_call_plan_structure(
    plan: &CallPlan,
    signature: &CallSignature,
) -> Result<(), PlanDiagnostic> {
    if plan.parameters.len() != signature.parameters.len() {
        return Err(PlanDiagnostic(
            format!(
                "call plan places {} parameters but the signature declares {}",
                plan.parameters.len(),
                signature.parameters.len()
            )
            .into(),
        ));
    }
    if plan.result.as_ref().map(|value| value.shape) != signature.result {
        return Err(PlanDiagnostic(
            "call-plan result placement does not match the signature".into(),
        ));
    }
    if plan.stack_alignment == 0 || !plan.stack_alignment.is_power_of_two() {
        return Err(PlanDiagnostic(
            "call-plan stack alignment must be a nonzero power of two".into(),
        ));
    }
    if plan.policy.architecture() == Architecture::Riscv64 {
        validate_riscv_registers(plan)?;
    }
    if plan.policy == CallingPolicy::Alpha {
        // Source-authored tape entry plans may carry storage extents on the
        // stack. Zero-sized values occupy no argument slots.
        let mut arguments = crate::ALPHA_ARGUMENT_REGISTERS;
        for placement in plan
            .parameters
            .iter()
            .filter(|value| !value.locations.is_empty())
        {
            let expected_register = arguments.next();
            for location in &placement.locations {
                match location {
                    ValueLocation::Register { register, .. }
                    | ValueLocation::Indirect {
                        pointer: IndirectPointerLocation::Register(register),
                        ..
                    } => {
                        if expected_register.map(MachineRegister::Alpha) != Some(*register) {
                            return Err(PlanDiagnostic(
                                "Alpha argument uses the wrong register".into(),
                            ));
                        }
                    }
                    ValueLocation::Indirect {
                        pointer: IndirectPointerLocation::Stack { .. },
                        ..
                    } => {
                        if expected_register.is_some() {
                            return Err(PlanDiagnostic(
                                "Alpha argument uses the wrong register".into(),
                            ));
                        }
                    }
                    ValueLocation::Stack { .. } => {}
                }
            }
        }
        if let Some(result) = &plan.result
            && result.locations.iter().any(|location| {
                !matches!(
                    location,
                    ValueLocation::Register {
                        register: MachineRegister::Alpha(0),
                        ..
                    } | ValueLocation::Indirect {
                        pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(0)),
                        copy_stack_byte_offset: None,
                        ..
                    }
                )
            })
        {
            return Err(PlanDiagnostic("Alpha result must use R0".into()));
        }
    }
    let architecture = plan.policy.architecture();
    let mut occupied_registers = OccupiedRegisters::new();
    let mut occupied_stack = OccupiedStack::default();
    for (index, (placement, shape)) in plan
        .parameters
        .iter()
        .zip(signature.parameters.iter())
        .enumerate()
    {
        if placement.shape != *shape {
            return Err(PlanDiagnostic(
                format!("parameter {index} placement shape does not match the signature").into(),
            ));
        }
        validate_value_placement(placement, architecture, index)?;
        for location in &placement.locations {
            match *location {
                ValueLocation::Register { register, .. } => {
                    if !occupied_registers.insert(register) {
                        return Err(PlanDiagnostic(
                            format!(
                                "parameter {index} reuses a register occupied by another parameter"
                            )
                            .into(),
                        ));
                    }
                }
                ValueLocation::Stack {
                    stack_byte_offset,
                    byte_size,
                    ..
                } => {
                    let end = stack_end(stack_byte_offset, byte_size)?;
                    if !occupied_stack.insert(stack_byte_offset, end) {
                        return Err(PlanDiagnostic(
                            format!(
                                "parameter {index} overlaps another parameter's stack placement"
                            )
                            .into(),
                        ));
                    }
                }
                ValueLocation::Indirect {
                    pointer,
                    copy_stack_byte_offset,
                    byte_size,
                    alignment,
                } => {
                    match pointer {
                        IndirectPointerLocation::Register(register) => {
                            if !occupied_registers.insert(register) {
                                return Err(PlanDiagnostic(
                                    format!(
                                        "parameter {index} reuses a register occupied by another parameter"
                                    )
                                    .into(),
                                ));
                            }
                        }
                        IndirectPointerLocation::Stack {
                            stack_byte_offset, ..
                        } => {
                            let end = stack_end(stack_byte_offset, 8)?;
                            if !occupied_stack.insert(stack_byte_offset, end) {
                                return Err(PlanDiagnostic(
                                    format!(
                                        "parameter {index} indirect pointer overlaps another stack placement"
                                    )
                                    .into(),
                                ));
                            }
                        }
                    }
                    if let Some(copy_stack_byte_offset) = copy_stack_byte_offset {
                        let reserved = byte_size
                            .checked_add(u32::from(alignment.saturating_sub(plan.stack_alignment)))
                            .ok_or_else(|| {
                                PlanDiagnostic("indirect copy reservation overflows".into())
                            })?;
                        let end = stack_end(copy_stack_byte_offset, reserved)?;
                        if !occupied_stack.insert(copy_stack_byte_offset, end) {
                            return Err(PlanDiagnostic(
                                format!(
                                    "parameter {index} indirect copy overlaps another stack placement"
                                )
                                .into(),
                            ));
                        }
                    }
                }
            }
        }
    }
    if let Some(result) = &plan.result {
        validate_value_placement(result, architecture, signature.parameters.len())?;
    }
    for register in plan.ordinary_clobbers.as_slice() {
        if let MachineRegister::Alpha(number) = register
            && !crate::alpha_caller_saved(*number)
        {
            return Err(PlanDiagnostic(
                "Alpha call clobbers a fixed or callee-saved register".into(),
            ));
        }
        if register.architecture() != architecture {
            return Err(PlanDiagnostic(
                "ordinary clobber set contains a register from the wrong architecture".into(),
            ));
        }
    }
    if let EntryControl::SupervisorCall {
        number_register, ..
    } = plan.entry_control
        && number_register.architecture() != architecture
    {
        return Err(PlanDiagnostic(
            "entry-control register belongs to the wrong architecture".into(),
        ));
    }
    Ok(())
}

fn validate_value_placement(
    placement: &ValuePlacement,
    architecture: Architecture,
    value_index: usize,
) -> Result<(), PlanDiagnostic> {
    if borrowed_class(placement.shape.class)
        && !matches!(
            placement.locations.as_slice(),
            [ValueLocation::Indirect {
                copy_stack_byte_offset: None,
                ..
            }]
        )
    {
        return Err(PlanDiagnostic(
            format!(
                "borrowed value {value_index} must retain one direct pointer to its caller-owned carrier"
            )
            .into(),
        ));
    }
    let mut contiguous_end: Option<u32> = Some(0);
    let mut ranges: Vec<(u32, u32)> = Vec::new();
    for (location_index, location) in placement.locations.iter().enumerate() {
        let (value_byte_offset, byte_size) = match *location {
            ValueLocation::Register {
                register,
                value_byte_offset,
                byte_size,
            } => {
                if register.architecture() != architecture {
                    return Err(PlanDiagnostic(
                        format!("value {value_index} uses a register from the wrong architecture")
                            .into(),
                    ));
                }
                (value_byte_offset, byte_size)
            }
            ValueLocation::Stack {
                value_byte_offset,
                byte_size,
                alignment,
                stack_byte_offset,
            } => {
                if alignment == 0
                    || !alignment.is_power_of_two()
                    || stack_byte_offset % u32::from(alignment) != 0
                {
                    return Err(PlanDiagnostic(
                        format!("value {value_index} has a misaligned stack placement").into(),
                    ));
                }
                (value_byte_offset, byte_size)
            }
            ValueLocation::Indirect {
                pointer,
                copy_stack_byte_offset,
                byte_size,
                alignment,
            } => {
                if byte_size != placement.shape.byte_size
                    || alignment != placement.shape.alignment
                    || alignment == 0
                    || !alignment.is_power_of_two()
                {
                    return Err(PlanDiagnostic(
                        format!("value {value_index} has an invalid indirect shape").into(),
                    ));
                }
                match pointer {
                    IndirectPointerLocation::Register(register) => {
                        if register.architecture() != architecture {
                            return Err(PlanDiagnostic(
                                format!(
                                    "value {value_index} uses an indirect pointer register from the wrong architecture"
                                )
                                .into(),
                            ));
                        }
                    }
                    IndirectPointerLocation::Stack {
                        stack_byte_offset,
                        alignment,
                    } => {
                        if alignment == 0
                            || !alignment.is_power_of_two()
                            || stack_byte_offset % u32::from(alignment) != 0
                        {
                            return Err(PlanDiagnostic(
                                format!("value {value_index} has a misaligned indirect pointer")
                                    .into(),
                            ));
                        }
                    }
                }
                if let Some(copy_stack_byte_offset) = copy_stack_byte_offset
                    && copy_stack_byte_offset % u32::from(alignment.clamp(8, 16)) != 0
                {
                    return Err(PlanDiagnostic(
                        format!("value {value_index} has a misaligned indirect copy").into(),
                    ));
                }
                (0, byte_size)
            }
        };
        let end = value_byte_offset.checked_add(byte_size).ok_or_else(|| {
            PlanDiagnostic(
                format!("value {value_index} placement exceeds its declared shape").into(),
            )
        })?;
        if (byte_size == 0 && !borrowed_class(placement.shape.class))
            || end > placement.shape.byte_size
        {
            return Err(PlanDiagnostic(
                format!("value {value_index} placement exceeds its declared shape").into(),
            ));
        }
        if contiguous_end == Some(value_byte_offset) {
            contiguous_end = Some(end);
        } else {
            if let Some(prefix_end) = contiguous_end.take() {
                ranges.reserve(
                    placement.locations.len() - location_index + usize::from(prefix_end > 0),
                );
                if prefix_end > 0 {
                    ranges.push((0, prefix_end));
                }
            }
            ranges.push((value_byte_offset, end));
        }
    }
    if let Some(covered_end) = contiguous_end {
        if covered_end != placement.shape.byte_size {
            return Err(PlanDiagnostic(
                format!("value {value_index} placement does not cover every source byte").into(),
            ));
        }
        return Ok(());
    }
    if ranges.len() > 1 && !ranges.is_sorted() {
        ranges.sort_unstable();
    }
    let mut covered_end = 0;
    for (start, end) in ranges {
        if start < covered_end {
            return Err(PlanDiagnostic(
                format!("value {value_index} placement writes one source byte more than once")
                    .into(),
            ));
        }
        if start != covered_end {
            return Err(PlanDiagnostic(
                format!("value {value_index} placement does not cover every source byte").into(),
            ));
        }
        covered_end = end;
    }
    if covered_end != placement.shape.byte_size {
        return Err(PlanDiagnostic(
            format!("value {value_index} placement does not cover every source byte").into(),
        ));
    }
    Ok(())
}

const MICROSOFT_INTEGER_INPUTS: [MachineRegister; 4] = [
    MachineRegister::X86Rcx,
    MachineRegister::X86Rdx,
    MachineRegister::X86R8,
    MachineRegister::X86R9,
];

fn evaluate_microsoft_x64(signature: &CallSignature) -> Result<CallPlan, PlanDiagnostic> {
    let integer = MICROSOFT_INTEGER_INPUTS;
    let indirect_result = signature.result.is_some_and(|shape| {
        matches!(shape.class, ValueClass::Integer) && !matches!(shape.byte_size, 1 | 2 | 4 | 8)
    });
    let parameter_slot_base = usize::from(indirect_result);
    let mut parameters = Vec::with_capacity(signature.parameters.len());
    for (index, shape) in signature.parameters.iter().copied().enumerate() {
        if matches!(
            shape.class,
            ValueClass::HomogeneousFloatAggregate { .. } | ValueClass::SystemVAggregate { .. }
        ) {
            return Err(PlanDiagnostic(
                "Microsoft x64 aggregate classification is not normalized yet".into(),
            ));
        }
        let slot = parameter_slot_base + index;
        let indirect = borrowed_class(shape.class)
            || (matches!(shape.class, ValueClass::Integer)
                && !matches!(shape.byte_size, 1 | 2 | 4 | 8));
        let location = if indirect {
            let pointer = if slot < 4 {
                IndirectPointerLocation::Register(integer[slot])
            } else {
                IndirectPointerLocation::Stack {
                    stack_byte_offset: 32 + ((slot - 4) * 8) as u32,
                    alignment: 8,
                }
            };
            ValueLocation::indirect(pointer, None, shape.byte_size, shape.alignment)
        } else if slot < 4 {
            let register = if matches!(shape.class, ValueClass::Float) {
                MachineRegister::X86Xmm(slot as u8)
            } else {
                integer[slot]
            };
            register_location(register, shape)
        } else {
            stack_location(32 + ((slot - 4) * 8) as u32, shape)
        };
        parameters.push(ValuePlacement {
            shape,
            locations: vec![location],
        });
    }
    let stack_parameter_slots = (parameter_slot_base + parameters.len()).saturating_sub(4);
    let copy_stack_offset = 32 + (stack_parameter_slots * 8) as u32;
    reserve_indirect_copies(&mut parameters, copy_stack_offset, |_| 16, 16)?;
    Ok(CallPlan {
        policy: CallingPolicy::MicrosoftX64,
        parameters,
        result: if indirect_result {
            let shape = signature.result.expect("indirect result shape was present");
            Some(ValuePlacement {
                shape,
                locations: vec![ValueLocation::indirect(
                    IndirectPointerLocation::Register(MachineRegister::X86Rcx),
                    None,
                    shape.byte_size,
                    shape.alignment,
                )],
            })
        } else {
            result_placement(
                signature.result,
                NativeCallingConvention::MicrosoftX64.integer_result_registers(),
                MachineRegister::X86Xmm,
            )?
        },
        callback_materializations: Vec::new(),
        ordinary_clobbers: CallingPolicy::MicrosoftX64.ordinary_clobbers(),
        stack_alignment: 16,
        shadow_bytes: 32,
        entry_control: EntryControl::CallReturn,
    })
}

const SYSTEM_V_INTEGER_INPUTS: [MachineRegister; 9] = [
    MachineRegister::X86Rdi,
    MachineRegister::X86Rsi,
    MachineRegister::X86Rdx,
    MachineRegister::X86Rcx,
    MachineRegister::X86R8,
    MachineRegister::X86R9,
    MachineRegister::X86R10,
    MachineRegister::X86R11,
    MachineRegister::X86Rax,
];

fn evaluate_system_v_amd64(
    signature: &CallSignature,
    inputs: SystemVInputs,
) -> Result<CallPlan, PlanDiagnostic> {
    let integer = SYSTEM_V_INTEGER_INPUTS;
    // Direct calls consume the last input before defining the result in rax.
    // Indirect dispatch uses both scratch registers. Only the direct GPR
    // constraint bank admits these extra inputs.
    let (registers, large_arguments) = match inputs {
        SystemVInputs::External => (&integer[..6], LargeArguments::Inline),
        SystemVInputs::DirectOnly => {
            let integer_only = signature
                .result
                .is_none_or(|shape| shape.class.is_integer())
                && signature
                    .parameters
                    .iter()
                    .all(|shape| shape.class.is_integer() || borrowed_class(shape.class));
            let registers = if integer_only {
                &integer[..]
            } else {
                &integer[..6]
            };
            (registers, LargeArguments::IndirectCopy)
        }
    };
    let mut plan = evaluate_split_bank_call(
        CallingPolicy::SystemVAMD64,
        signature,
        registers,
        8,
        MachineRegister::X86Xmm,
        NativeCallingConvention::SystemVAMD64.integer_result_registers(),
        16,
        large_arguments,
    )?;
    if let Some(result) = plan.result.as_mut()
        && result.shape.class.is_integer()
        && result.shape.byte_size > 8
    {
        result.locations = if result.shape.byte_size > 16 {
            vec![ValueLocation::indirect(
                IndirectPointerLocation::Register(MachineRegister::X86Rdi),
                None,
                result.shape.byte_size,
                result.shape.alignment,
            )]
        } else {
            register_fragments(result.shape, 8, 0, |index| {
                NativeCallingConvention::SystemVAMD64.integer_result_registers()[usize::from(index)]
            })
        };
    }
    if let Some(result) = plan.result.as_mut()
        && matches!(
            result.shape.class,
            ValueClass::HomogeneousFloatAggregate { .. }
        )
    {
        result.locations = register_fragments(result.shape, 8, 0, MachineRegister::X86Xmm);
    }
    Ok(plan)
}

// Skips `x8` because AAPCS64 reserves `x8` as the indirect-result (`sret`)
// pointer register; `x9..=x15` are volatile caller-saved temporaries used only
// by direct-only internal calls (`evaluate_direct_only_call_plan`).
const AARCH64_INTEGER_INPUTS: [MachineRegister; 15] = [
    MachineRegister::Aarch64X(0),
    MachineRegister::Aarch64X(1),
    MachineRegister::Aarch64X(2),
    MachineRegister::Aarch64X(3),
    MachineRegister::Aarch64X(4),
    MachineRegister::Aarch64X(5),
    MachineRegister::Aarch64X(6),
    MachineRegister::Aarch64X(7),
    MachineRegister::Aarch64X(9),
    MachineRegister::Aarch64X(10),
    MachineRegister::Aarch64X(11),
    MachineRegister::Aarch64X(12),
    MachineRegister::Aarch64X(13),
    MachineRegister::Aarch64X(14),
    MachineRegister::Aarch64X(15),
];

/// Both endpoints of a direct-only call are lowered together. System V can
/// pass a pointer to a private by-value copy for memory-class arguments,
/// avoiding one placement and virtual register per eightbyte. Both System V
/// and AAPCS64 can use a larger general-purpose bank on private calls.
pub fn evaluate_direct_only_call_plan(
    policy: CallingPolicy,
    signature: &CallSignature,
) -> Result<CallPlan, PlanDiagnostic> {
    if policy == CallingPolicy::SystemVAMD64 {
        return evaluate_signature(policy, signature, SystemVInputs::DirectOnly);
    }
    let mut integer_slots = 0usize;
    if !policy.is_aapcs64()
        || signature.result.is_some_and(|result| {
            result.class != ValueClass::Integer || !matches!(result.byte_size, 1 | 2 | 4 | 8)
        })
    {
        return evaluate_call_plan(policy, signature);
    }
    for shape in &signature.parameters {
        integer_slots += match (shape.class, shape.byte_size) {
            (ValueClass::Integer, 1 | 2 | 4 | 8) => 1,
            (ValueClass::Integer | ValueClass::IntegerAggregate, 16) if shape.alignment <= 8 => 2,
            (class, _) if borrowed_class(class) => 1,
            (ValueClass::Vector128, 16) => 0,
            _ => return evaluate_call_plan(policy, signature),
        };
    }
    if integer_slots <= 8 {
        return evaluate_call_plan(policy, signature);
    }
    validate_signature_shapes(policy, signature)?;
    let plan = evaluate_aapcs64(policy, signature, &AARCH64_INTEGER_INPUTS)?;
    validate_call_plan(&plan, signature)?;
    Ok(plan)
}

fn evaluate_aapcs64(
    policy: CallingPolicy,
    signature: &CallSignature,
    integer_registers: &[MachineRegister],
) -> Result<CallPlan, PlanDiagnostic> {
    debug_assert!(policy.is_aapcs64());
    let mut plan = evaluate_split_bank_call(
        policy,
        signature,
        integer_registers,
        8,
        MachineRegister::Aarch64V,
        NativeCallingConvention::Aapcs64.integer_result_registers(),
        16,
        LargeArguments::IndirectCopy,
    )?;
    if let Some(result) = plan.result.as_mut()
        && result.shape.class.is_integer()
    {
        if result.shape.byte_size > 16 {
            result.locations = vec![ValueLocation::indirect(
                IndirectPointerLocation::Register(MachineRegister::Aarch64X(8)),
                None,
                result.shape.byte_size,
                result.shape.alignment,
            )];
        } else if result.shape.byte_size > 8 {
            result.locations = register_fragments(result.shape, 8, 0, |index| {
                NativeCallingConvention::Aapcs64.integer_result_registers()[usize::from(index)]
            });
        }
    }
    Ok(plan)
}

fn evaluate_split_bank_call(
    policy: CallingPolicy,
    signature: &CallSignature,
    integer_registers: &[MachineRegister],
    float_register_count: u8,
    float_register: impl Fn(u8) -> MachineRegister + Copy,
    integer_results: &[MachineRegister],
    stack_alignment: u16,
    large_arguments: LargeArguments,
) -> Result<CallPlan, PlanDiagnostic> {
    let mut integer_index = usize::from(
        policy == CallingPolicy::SystemVAMD64
            && signature.result.is_some_and(|shape| {
                matches!(shape.class, ValueClass::Integer) && shape.byte_size > 16
            }),
    );
    let mut float_index = 0u8;
    let mut stack_offset = 0u32;
    let mut parameters = Vec::with_capacity(signature.parameters.len());
    for shape in signature.parameters.iter().copied() {
        let mut locations = Vec::new();
        if borrowed_class(shape.class) {
            let pointer =
                indirect_pointer(integer_registers, &mut integer_index, &mut stack_offset)?;
            locations.push(ValueLocation::indirect(
                pointer,
                None,
                shape.byte_size,
                shape.alignment,
            ));
            parameters.push(ValuePlacement { shape, locations });
            continue;
        }
        if let ValueClass::SystemVAggregate { first, second } = shape.class {
            debug_assert_eq!(policy, CallingPolicy::SystemVAMD64);
            let classes = [first, second];
            let integer_registers_needed = classes
                .iter()
                .filter(|class| matches!(class, SystemVEightbyteClass::Integer))
                .count();
            let float_registers_needed = classes
                .iter()
                .filter(|class| matches!(class, SystemVEightbyteClass::Sse))
                .count() as u8;
            if integer_index + integer_registers_needed <= integer_registers.len()
                && float_index.saturating_add(float_registers_needed) <= float_register_count
            {
                let mut aggregate_integer_index = integer_index;
                let mut aggregate_float_index = float_index;
                for (fragment, class) in classes.into_iter().enumerate() {
                    let register = match class {
                        SystemVEightbyteClass::Integer => {
                            let register = integer_registers[aggregate_integer_index];
                            aggregate_integer_index += 1;
                            register
                        }
                        SystemVEightbyteClass::Sse => {
                            let register = float_register(aggregate_float_index);
                            aggregate_float_index += 1;
                            register
                        }
                    };
                    let value_byte_offset = fragment as u32 * 8;
                    locations.push(ValueLocation::register(
                        register,
                        value_byte_offset,
                        (shape.byte_size - value_byte_offset).min(8),
                    ));
                }
                integer_index = aggregate_integer_index;
                float_index = aggregate_float_index;
            } else {
                spill_integer_fragments(shape, &mut stack_offset, &mut locations)?;
            }
            parameters.push(ValuePlacement { shape, locations });
            continue;
        }
        let float_members = match shape.class {
            ValueClass::Float | ValueClass::Vector128 => Some(1),
            ValueClass::HomogeneousFloatAggregate { members } => Some(members),
            ValueClass::Integer | ValueClass::IntegerAggregate => None,
            ValueClass::BorrowedReference | ValueClass::BorrowedScalarReference => {
                unreachable!("handled above")
            }
            ValueClass::SystemVAggregate { .. } => unreachable!("handled above"),
        };
        let float_registers_needed = float_members.map(|members| {
            if policy == CallingPolicy::SystemVAMD64
                && matches!(shape.class, ValueClass::HomogeneousFloatAggregate { .. })
            {
                shape.byte_size.div_ceil(8) as u8
            } else {
                members
            }
        });
        if let Some(registers_needed) = float_registers_needed
            && float_index.saturating_add(registers_needed) <= float_register_count
        {
            if policy == CallingPolicy::SystemVAMD64
                && matches!(shape.class, ValueClass::HomogeneousFloatAggregate { .. })
            {
                locations.extend(register_fragments(
                    shape,
                    8,
                    float_index,
                    MachineRegister::X86Xmm,
                ));
            } else {
                let members = float_members.expect("float register count came from members");
                locations.extend(register_fragments(
                    shape,
                    shape.byte_size / u32::from(members),
                    float_index,
                    float_register,
                ));
            }
            float_index += registers_needed;
        } else if float_members.is_none() && shape.byte_size > 16 {
            if matches!(large_arguments, LargeArguments::IndirectCopy) {
                let pointer =
                    indirect_pointer(integer_registers, &mut integer_index, &mut stack_offset)?;
                locations.push(ValueLocation::indirect(
                    pointer,
                    None,
                    shape.byte_size,
                    shape.alignment,
                ));
            } else {
                debug_assert_eq!(policy, CallingPolicy::SystemVAMD64);
                spill_integer_fragments(shape, &mut stack_offset, &mut locations)?;
            }
        } else if float_members.is_none() && shape.byte_size > 8 {
            let register_count = shape.byte_size.div_ceil(8) as usize;
            // AAPCS64 C.10 rounds the next integer register up to even for
            // a 16-byte-aligned value. Apple arm64 explicitly permits an
            // odd starting x register, so it must not consume that gap.
            if policy == CallingPolicy::Aapcs64 && shape.alignment >= 16 {
                integer_index = integer_index.next_multiple_of(2);
            }
            if integer_index + register_count <= integer_registers.len() {
                locations.extend(register_fragments(shape, 8, integer_index as u8, |index| {
                    integer_registers[usize::from(index)]
                }));
                integer_index += register_count;
            } else {
                if policy.is_aapcs64() {
                    integer_index = integer_registers.len();
                }
                spill_integer_fragments(shape, &mut stack_offset, &mut locations)?;
            }
        } else if float_members.is_some() && policy == CallingPolicy::SystemVAMD64 {
            spill_integer_fragments(shape, &mut stack_offset, &mut locations)?;
        } else if float_members.is_none() && integer_index < integer_registers.len() {
            locations.push(register_location(integer_registers[integer_index], shape));
            integer_index += 1;
        } else {
            // AAPCS64 C.3: once a float value misses the vector registers,
            // no later float may use them, so close the bank. Apple arm64
            // keeps that rule.
            if float_members.is_some() {
                float_index = float_register_count;
            }
            if policy == CallingPolicy::DarwinAapcs64
                && !matches!(
                    shape.class,
                    ValueClass::IntegerAggregate | ValueClass::Vector128
                )
            {
                // Apple arm64 packs a stack scalar or float record at its
                // natural alignment with no 8-byte minimum slot.
                stack_offset = align_up(stack_offset, u32::from(shape.alignment))?;
                locations.push(stack_location(stack_offset, shape));
                stack_offset = stack_end(stack_offset, shape.byte_size)?;
            } else {
                // AAPCS64 C.4 and C.6 place it at an 8-byte-aligned slot whose
                // size is rounded up to whole 8-byte units (a three-`f32`
                // record takes 16 bytes).
                stack_offset = align_up(stack_offset, u32::from(shape.alignment).max(8))?;
                locations.push(stack_location(stack_offset, shape));
                stack_offset = stack_end(stack_offset, align_up(shape.byte_size, 8)?)?;
            }
        }
        parameters.push(ValuePlacement { shape, locations });
    }
    reserve_indirect_copies(
        &mut parameters,
        stack_offset,
        |alignment| u32::from(alignment.clamp(8, 16)),
        stack_alignment,
    )?;
    Ok(CallPlan {
        policy,
        parameters,
        result: result_placement(signature.result, integer_results, float_register)?,
        callback_materializations: Vec::new(),
        ordinary_clobbers: policy.ordinary_clobbers(),
        stack_alignment,
        shadow_bytes: 0,
        entry_control: EntryControl::CallReturn,
    })
}

fn register_fragments(
    shape: ValueShape,
    fragment_bytes: u32,
    first_index: u8,
    register: impl Fn(u8) -> MachineRegister,
) -> Vec<ValueLocation> {
    (0..shape.byte_size.div_ceil(fragment_bytes))
        .map(|fragment| {
            let value_byte_offset = fragment * fragment_bytes;
            ValueLocation::register(
                register(first_index + fragment as u8),
                value_byte_offset,
                (shape.byte_size - value_byte_offset).min(fragment_bytes),
            )
        })
        .collect()
}

fn spill_integer_fragments(
    shape: ValueShape,
    stack_offset: &mut u32,
    locations: &mut Vec<ValueLocation>,
) -> Result<(), PlanDiagnostic> {
    let first = align_up(*stack_offset, u32::from(shape.alignment.clamp(8, 16)))?;
    let end = stack_end(first, align_up(shape.byte_size, 8)?)?;
    let fragment_count = shape.byte_size.div_ceil(8) as usize;
    locations.reserve(fragment_count);
    locations.extend((0..fragment_count).map(|fragment| {
        let value_byte_offset = fragment * 8;
        ValueLocation::stack(
            first + value_byte_offset as u32,
            value_byte_offset as u32,
            ((shape.byte_size as usize) - value_byte_offset).min(8) as u32,
            8,
        )
    }));
    *stack_offset = end;
    Ok(())
}

fn indirect_pointer(
    integer_registers: &[MachineRegister],
    integer_index: &mut usize,
    stack_offset: &mut u32,
) -> Result<IndirectPointerLocation, PlanDiagnostic> {
    if let Some(register) = integer_registers.get(*integer_index) {
        *integer_index += 1;
        return Ok(IndirectPointerLocation::Register(*register));
    }
    *stack_offset = align_up(*stack_offset, 8)?;
    let pointer = IndirectPointerLocation::Stack {
        stack_byte_offset: *stack_offset,
        alignment: 8,
    };
    *stack_offset = stack_end(*stack_offset, 8)?;
    Ok(pointer)
}

fn reserve_indirect_copies(
    parameters: &mut [ValuePlacement],
    mut stack_offset: u32,
    copy_alignment: impl Fn(u16) -> u32,
    stack_alignment: u16,
) -> Result<(), PlanDiagnostic> {
    for placement in parameters {
        if let [
            ValueLocation::Indirect {
                copy_stack_byte_offset,
                byte_size,
                alignment,
                ..
            },
        ] = placement.locations.as_mut_slice()
        {
            stack_offset = align_up(stack_offset, copy_alignment(*alignment))?;
            if !borrowed_class(placement.shape.class) {
                *copy_stack_byte_offset = Some(stack_offset);
                stack_offset = stack_end(stack_offset, align_up(*byte_size, 8)?)?;
                stack_offset = stack_end(
                    stack_offset,
                    u32::from(alignment.saturating_sub(stack_alignment)),
                )?;
            }
        }
    }
    Ok(())
}

/// Both the process entry and the syscall contract use a7 to select the
/// service. Only the Linux loader supplies a stack word instead of arguments.
fn validate_riscv_registers(plan: &CallPlan) -> Result<(), PlanDiagnostic> {
    let process_entry = matches!(
        plan.entry_control,
        EntryControl::SupervisorCall {
            number_register: MachineRegister::RiscvX(17),
            immediate: 94
        }
    );
    let indirect_result = plan.result.as_ref().is_some_and(|result| {
        matches!(
            result.locations.as_slice(),
            [ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(MachineRegister::RiscvX(10)),
                ..
            }]
        )
    });
    let mut int_arguments = match (plan.policy, plan.entry_control) {
        (CallingPolicy::RiscvLp64d, EntryControl::CallReturn) => {
            if indirect_result {
                11..18
            } else {
                crate::RISCV_ARGUMENT_REGISTERS
            }
        }
        (CallingPolicy::RiscvLp64d, _) if process_entry => 10..10,
        (
            CallingPolicy::LinuxSyscallRiscv64,
            EntryControl::SupervisorCall {
                number_register: MachineRegister::RiscvX(17),
                immediate: 0,
            },
        ) => 10..16,
        _ => return Err(PlanDiagnostic("invalid RISC-V entry control".into())),
    };
    let mut float_arguments = if plan.policy == CallingPolicy::RiscvLp64d
        && plan.entry_control == EntryControl::CallReturn
    {
        crate::RISCV_FLOAT_ARGUMENT_REGISTERS
    } else {
        10..10
    };
    if plan.stack_alignment != 16 || plan.shadow_bytes != 0 {
        return Err(PlanDiagnostic(
            "LP64D requires a 16-byte aligned stack without shadow space".into(),
        ));
    }
    let mut stack_offset = 0;
    for placement in &plan.parameters {
        if placement.shape.alignment >= 16
            && placement.shape.byte_size > 8
            && !borrowed_class(placement.shape.class)
            && placement.shape.byte_size <= 16
            && int_arguments.start < int_arguments.end
            && int_arguments.start % 2 == 1
        {
            int_arguments.next();
        }
        for (fragment_index, location) in placement.locations.iter().enumerate() {
            let valid = match *location {
                ValueLocation::Register {
                    register: MachineRegister::RiscvF(number),
                    byte_size: 4 | 8,
                    ..
                } => float_arguments.next() == Some(number),
                ValueLocation::Register {
                    register: MachineRegister::RiscvX(number),
                    byte_size: 1..=8,
                    ..
                } => int_arguments.next() == Some(number),
                ValueLocation::Register { .. } => false,
                ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Register(MachineRegister::RiscvX(number)),
                    ..
                } => int_arguments.next() == Some(number),
                ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Register(_),
                    ..
                } => false,
                ValueLocation::Stack {
                    stack_byte_offset,
                    byte_size: 1..=8,
                    ..
                }
                | ValueLocation::Indirect {
                    pointer:
                        IndirectPointerLocation::Stack {
                            stack_byte_offset, ..
                        },
                    ..
                } => {
                    if fragment_index == 0
                        && placement.shape.alignment >= 16
                        && !borrowed_class(placement.shape.class)
                        && placement.shape.byte_size <= 16
                    {
                        stack_offset = align_up(stack_offset, 16)?;
                    }
                    let slot = stack_offset;
                    stack_offset = stack_end(slot, 8)?;
                    int_arguments.is_empty()
                        && stack_byte_offset == slot
                        && plan.policy != CallingPolicy::LinuxSyscallRiscv64
                }
                ValueLocation::Stack { .. } => false,
            };
            if !valid {
                return Err(PlanDiagnostic(
                    "RISC-V argument uses the wrong location".into(),
                ));
            }
        }
    }
    if let Some(result) = &plan.result {
        if indirect_result {
            if plan.policy != CallingPolicy::RiscvLp64d
                || plan.entry_control != EntryControl::CallReturn
                || result.shape.byte_size <= 16
            {
                return Err(PlanDiagnostic(
                    "RISC-V indirect result requires LP64D aggregate larger than 16 bytes".into(),
                ));
            }
        } else {
            let uses_float = result.locations.first().is_some_and(|location| {
                matches!(
                    location,
                    ValueLocation::Register {
                        register: MachineRegister::RiscvF(_),
                        ..
                    }
                )
            });
            let mut results = if plan.entry_control == EntryControl::CallReturn {
                10..12
            } else {
                10..11
            };
            for location in &result.locations {
                let valid = if uses_float {
                    plan.policy == CallingPolicy::RiscvLp64d
                        && matches!(
                            location,
                            ValueLocation::Register {
                                register: MachineRegister::RiscvF(number),
                                byte_size: 4 | 8,
                                ..
                            } if Some(*number) == results.next()
                        )
                } else {
                    matches!(
                        location,
                        ValueLocation::Register {
                            register: MachineRegister::RiscvX(number),
                            byte_size: 1..=8,
                            ..
                        } if Some(*number) == results.next()
                    )
                };
                if !valid {
                    return Err(PlanDiagnostic(
                        "RISC-V result uses the wrong location".into(),
                    ));
                }
            }
        }
    }
    for register in plan.ordinary_clobbers.as_slice() {
        let valid = match *register {
            MachineRegister::RiscvX(number) => crate::riscv_caller_saved(number),
            MachineRegister::RiscvF(number) => {
                plan.policy == CallingPolicy::RiscvLp64d && crate::riscv_float_caller_saved(number)
            }
            MachineRegister::X86Rax
            | MachineRegister::X86Rcx
            | MachineRegister::X86Rdx
            | MachineRegister::X86Rbx
            | MachineRegister::X86Rsp
            | MachineRegister::X86Rbp
            | MachineRegister::X86Rsi
            | MachineRegister::X86Rdi
            | MachineRegister::X86R8
            | MachineRegister::X86R9
            | MachineRegister::X86R10
            | MachineRegister::X86R11
            | MachineRegister::X86R12
            | MachineRegister::X86R13
            | MachineRegister::X86R14
            | MachineRegister::X86R15
            | MachineRegister::X86Xmm(_)
            | MachineRegister::Aarch64X(_)
            | MachineRegister::Aarch64V(_)
            | MachineRegister::Alpha(_) => false,
        };
        if !valid {
            return Err(PlanDiagnostic(
                "RISC-V call clobbers a fixed or callee-saved register".into(),
            ));
        }
    }
    Ok(())
}

/// LP64D calling convention: float scalars and 1–2 member HFAs use fa0–fa7
/// (and fa0–fa1 for results), integers and <=16-byte aggregates use a0–a7
/// followed by XLEN-sized stack slots, and >16-byte aggregates pass/return
/// indirectly (with indirect return pointer in a0).
fn evaluate_riscv_scalar_call(signature: &CallSignature) -> Result<CallPlan, PlanDiagnostic> {
    let indirect_result = signature
        .result
        .is_some_and(|shape| !borrowed_class(shape.class) && shape.byte_size > 16);
    let mut int_registers = if indirect_result {
        11..18
    } else {
        crate::RISCV_ARGUMENT_REGISTERS
    };
    let mut float_registers = crate::RISCV_FLOAT_ARGUMENT_REGISTERS;
    let mut stack_offset = 0u32;
    let mut parameters = Vec::with_capacity(signature.parameters.len());
    for shape in signature.parameters.iter().copied() {
        let borrowed = borrowed_class(shape.class);
        let locations = if borrowed || shape.byte_size > 16 {
            let slot = if let Some(number) = int_registers.next() {
                IndirectPointerLocation::Register(MachineRegister::RiscvX(number))
            } else {
                let stack_byte_offset = stack_offset;
                stack_offset = stack_end(stack_offset, 8)?;
                IndirectPointerLocation::Stack {
                    stack_byte_offset,
                    alignment: 8,
                }
            };
            vec![ValueLocation::indirect(
                slot,
                None,
                shape.byte_size,
                shape.alignment,
            )]
        } else if shape.class == ValueClass::Float {
            let location = if let Some(number) = float_registers.next() {
                ValueLocation::register(MachineRegister::RiscvF(number), 0, shape.byte_size)
            } else if let Some(number) = int_registers.next() {
                ValueLocation::register(MachineRegister::RiscvX(number), 0, shape.byte_size)
            } else {
                let stack_byte_offset = stack_offset;
                stack_offset = stack_end(stack_offset, 8)?;
                ValueLocation::stack(stack_byte_offset, 0, shape.byte_size, 8)
            };
            vec![location]
        } else if let ValueClass::HomogeneousFloatAggregate { members } = shape.class
            && members <= 2
            && float_registers.len() >= usize::from(members)
        {
            let first = float_registers.start;
            for _ in 0..members {
                float_registers.next();
            }
            register_fragments(
                shape,
                shape.byte_size / u32::from(members),
                first,
                MachineRegister::RiscvF,
            )
        } else if shape.byte_size > 0 {
            if shape.alignment >= 16
                && shape.byte_size > 8
                && int_registers.start < int_registers.end
                && int_registers.start % 2 == 1
            {
                int_registers.next();
            }
            let mut locations = Vec::with_capacity(shape.byte_size.div_ceil(8) as usize);
            for (fragment_index, offset) in (0..shape.byte_size).step_by(8).enumerate() {
                let size = (shape.byte_size - offset).min(8);
                if let Some(number) = int_registers.next() {
                    locations.push(ValueLocation::register(
                        MachineRegister::RiscvX(number),
                        offset,
                        size,
                    ));
                } else {
                    if fragment_index == 0 && shape.alignment >= 16 {
                        stack_offset = align_up(stack_offset, 16)?;
                    }
                    let stack_byte_offset = stack_offset;
                    stack_offset = stack_end(stack_offset, 8)?;
                    locations.push(ValueLocation::stack(stack_byte_offset, offset, size, 8));
                }
            }
            locations
        } else {
            Vec::new()
        };
        parameters.push(ValuePlacement { shape, locations });
    }
    reserve_indirect_copies(
        &mut parameters,
        stack_offset,
        |alignment| u32::from(alignment.clamp(8, 16)),
        16,
    )?;
    let result = signature.result.map(|shape| {
        let locations = if shape.byte_size > 16 {
            vec![ValueLocation::indirect(
                IndirectPointerLocation::Register(MachineRegister::RiscvX(10)),
                None,
                shape.byte_size,
                shape.alignment,
            )]
        } else if shape.class == ValueClass::Float {
            vec![ValueLocation::register(
                MachineRegister::RiscvF(10),
                0,
                shape.byte_size,
            )]
        } else if let ValueClass::HomogeneousFloatAggregate { members } = shape.class
            && members <= 2
        {
            register_fragments(
                shape,
                shape.byte_size / u32::from(members),
                10,
                MachineRegister::RiscvF,
            )
        } else {
            register_fragments(shape, 8, 10, MachineRegister::RiscvX)
        };
        ValuePlacement { shape, locations }
    });
    let policy = CallingPolicy::RiscvLp64d;
    Ok(CallPlan {
        policy,
        parameters,
        result,
        callback_materializations: Vec::new(),
        ordinary_clobbers: policy.ordinary_clobbers(),
        stack_alignment: 16,
        shadow_bytes: 0,
        entry_control: EntryControl::CallReturn,
    })
}

fn evaluate_alpha_call(signature: &CallSignature) -> Result<CallPlan, PlanDiagnostic> {
    fn value_location(shape: ValueShape, number: u8) -> Result<ValuePlacement, PlanDiagnostic> {
        if !matches!(shape.class, ValueClass::Integer | ValueClass::Float) {
            return Err(PlanDiagnostic(
                "Alpha calls require integer, float, aggregate, or borrowed-reference values"
                    .into(),
            ));
        }
        let location = if shape.byte_size > 8 {
            ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(number)),
                copy_stack_byte_offset: None,
                byte_size: shape.byte_size,
                alignment: shape.alignment,
            }
        } else {
            ValueLocation::register(MachineRegister::Alpha(number), 0, shape.byte_size)
        };
        Ok(ValuePlacement {
            shape,
            locations: vec![location],
        })
    }

    fn argument(
        shape: ValueShape,
        register: Option<u8>,
        stack_offset: &mut u32,
    ) -> Result<ValuePlacement, PlanDiagnostic> {
        let is_borrowed = borrowed_class(shape.class);
        if !is_borrowed && !matches!(shape.class, ValueClass::Integer | ValueClass::Float) {
            return Err(PlanDiagnostic(
                "Alpha calls require integer, float, aggregate, or borrowed-reference values"
                    .into(),
            ));
        }
        let location = if let Some(number) = register {
            if is_borrowed || shape.byte_size > 8 {
                ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(number)),
                    copy_stack_byte_offset: None,
                    byte_size: shape.byte_size,
                    alignment: shape.alignment,
                }
            } else {
                ValueLocation::register(MachineRegister::Alpha(number), 0, shape.byte_size)
            }
        } else {
            let slot_offset = align_up(*stack_offset, 8)?;
            *stack_offset = stack_end(slot_offset, 8)?;
            if is_borrowed || shape.byte_size > 8 {
                ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Stack {
                        stack_byte_offset: slot_offset,
                        alignment: 8,
                    },
                    copy_stack_byte_offset: None,
                    byte_size: shape.byte_size,
                    alignment: shape.alignment,
                }
            } else {
                ValueLocation::stack(slot_offset, 0, shape.byte_size, 8)
            }
        };
        Ok(ValuePlacement {
            shape,
            locations: vec![location],
        })
    }

    let mut registers = crate::ALPHA_ARGUMENT_REGISTERS;
    let mut stack_offset = 0u32;
    let mut parameters = signature
        .parameters
        .iter()
        .copied()
        .map(|shape| argument(shape, registers.next(), &mut stack_offset))
        .collect::<Result<Vec<_>, _>>()?;
    reserve_indirect_copies(
        &mut parameters,
        stack_offset,
        |alignment| u32::from(alignment.clamp(8, 16)),
        16,
    )?;
    Ok(CallPlan {
        policy: CallingPolicy::Alpha,
        parameters,
        result: signature
            .result
            .map(|shape| value_location(shape, 0))
            .transpose()?,
        callback_materializations: Vec::new(),
        ordinary_clobbers: CallingPolicy::Alpha.ordinary_clobbers(),
        stack_alignment: 16,
        shadow_bytes: 0,
        entry_control: EntryControl::CallReturn,
    })
}

pub const CANONICAL_ABI_MAX_FLAT_PARAMS: usize = 16;
pub const CANONICAL_ABI_MAX_FLAT_RESULTS: usize = 1;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WasmCanonicalAbiEntryPlan {
    pub call_plan: CallPlan,
    pub indirect_params: bool,
    pub indirect_result: bool,
    pub needs_memory: bool,
    pub flat_param_count: usize,
    pub flat_result_count: usize,
}

/// Evaluates and validates a Component Model Canonical ABI entry plan from
/// `CallingPolicy::WasmCanonicalAbi` so downstream Wasm component emitters never
/// hardcode flat-param/result thresholds or bypass `validate_call_plan`.
pub fn evaluate_wasm_canonical_abi_entry(
    signature: &CallSignature,
    flat_param_counts: &[usize],
    flat_result_count: usize,
    has_memory_bearing_parameter: bool,
    has_memory_bearing_result: bool,
) -> Result<WasmCanonicalAbiEntryPlan, PlanDiagnostic> {
    if flat_param_counts.len() != signature.parameters.len() {
        return Err(PlanDiagnostic(
            "canonical ABI flat parameter counts must match signature parameter count".into(),
        ));
    }
    let call_plan = evaluate_call_plan(CallingPolicy::WasmCanonicalAbi, signature)?;
    validate_call_plan(&call_plan, signature)?;
    let mut flat_param_count = 0usize;
    for &count in flat_param_counts {
        flat_param_count = flat_param_count
            .checked_add(count)
            .ok_or_else(|| PlanDiagnostic("canonical ABI flat parameter count overflow".into()))?;
    }
    let indirect_params = flat_param_count > CANONICAL_ABI_MAX_FLAT_PARAMS;
    let indirect_result = flat_result_count > CANONICAL_ABI_MAX_FLAT_RESULTS;
    let needs_memory = indirect_params
        || indirect_result
        || has_memory_bearing_parameter
        || has_memory_bearing_result;
    Ok(WasmCanonicalAbiEntryPlan {
        call_plan,
        indirect_params,
        indirect_result,
        needs_memory,
        flat_param_count,
        flat_result_count,
    })
}

fn evaluate_wasm_canonical_abi_call(signature: &CallSignature) -> Result<CallPlan, PlanDiagnostic> {
    evaluate_wasm_call(CallingPolicy::WasmCanonicalAbi, signature)
}

fn evaluate_wasm_call(
    policy: CallingPolicy,
    signature: &CallSignature,
) -> Result<CallPlan, PlanDiagnostic> {
    let pointer_bytes: u32 = match policy {
        CallingPolicy::Wasm32Core | CallingPolicy::WasmCanonicalAbi => 4,
        CallingPolicy::Wasm64Core
        | CallingPolicy::MicrosoftX64
        | CallingPolicy::SystemVAMD64
        | CallingPolicy::Aapcs64
        | CallingPolicy::LinuxSyscallX86_64
        | CallingPolicy::LinuxSyscallAarch64
        | CallingPolicy::DarwinAapcs64
        | CallingPolicy::Alpha
        | CallingPolicy::RiscvLp64d
        | CallingPolicy::LinuxSyscallRiscv64 => 8,
    };
    let pointer_alignment: u16 = pointer_bytes as u16;
    let mut stack_offset = 0u32;
    let mut parameters = Vec::with_capacity(signature.parameters.len());
    for shape in signature.parameters.iter().copied() {
        let mut locations = Vec::new();
        if borrowed_class(shape.class) {
            stack_offset = align_up(stack_offset, pointer_bytes)?;
            locations.push(ValueLocation::indirect(
                IndirectPointerLocation::Stack {
                    stack_byte_offset: stack_offset,
                    alignment: pointer_alignment,
                },
                None,
                shape.byte_size,
                shape.alignment,
            ));
            stack_offset = stack_end(stack_offset, pointer_bytes)?;
        } else {
            stack_offset = align_up(stack_offset, u32::from(shape.alignment))?;
            locations.push(stack_location(stack_offset, shape));
            stack_offset = stack_end(stack_offset, shape.byte_size)?;
        }
        parameters.push(ValuePlacement { shape, locations });
    }
    let result = signature.result.map(|shape| ValuePlacement {
        shape,
        locations: vec![stack_location(0, shape)],
    });
    Ok(CallPlan {
        policy,
        parameters,
        result,
        callback_materializations: Vec::new(),
        ordinary_clobbers: RegisterSet::default(),
        stack_alignment: 16,
        shadow_bytes: 0,
        entry_control: EntryControl::CallReturn,
    })
}

fn evaluate_linux_syscall_x86_64(signature: &CallSignature) -> Result<CallPlan, PlanDiagnostic> {
    let registers = [
        MachineRegister::X86Rdi,
        MachineRegister::X86Rsi,
        MachineRegister::X86Rdx,
        MachineRegister::X86R10,
        MachineRegister::X86R8,
        MachineRegister::X86R9,
    ];
    evaluate_syscall(
        CallingPolicy::LinuxSyscallX86_64,
        signature,
        &registers,
        MachineRegister::X86Rax,
        MachineRegister::X86Rax,
        CallingPolicy::LinuxSyscallX86_64.ordinary_clobbers(),
    )
}

fn evaluate_linux_syscall_aarch64(signature: &CallSignature) -> Result<CallPlan, PlanDiagnostic> {
    evaluate_syscall(
        CallingPolicy::LinuxSyscallAarch64,
        signature,
        &AARCH64_INTEGER_INPUTS[..6],
        MachineRegister::Aarch64X(8),
        MachineRegister::Aarch64X(0),
        CallingPolicy::LinuxSyscallAarch64.ordinary_clobbers(),
    )
}

fn evaluate_syscall(
    policy: CallingPolicy,
    signature: &CallSignature,
    registers: &[MachineRegister],
    number_register: MachineRegister,
    result_register: MachineRegister,
    ordinary_clobbers: RegisterSet,
) -> Result<CallPlan, PlanDiagnostic> {
    let mut used_words = 0;
    let mut parameters = Vec::with_capacity(signature.parameters.len());
    for (parameter_position, shape) in signature.parameters.iter().copied().enumerate() {
        if shape.class != ValueClass::Integer {
            return Err(PlanDiagnostic(
                format!(
                    "{policy:?} parameter {parameter_position} requires an integer/pointer carrier"
                )
                .into(),
            ));
        }
        let word_count = shape.byte_size.div_ceil(8) as usize;
        if word_count > registers.len() - used_words {
            return Err(PlanDiagnostic(
                format!(
                    "{policy:?} admits at most {} physical argument words; parameter {parameter_position} exceeds the remaining capacity",
                    registers.len()
                )
                .into(),
            ));
        }
        let locations = registers[used_words..used_words + word_count]
            .iter()
            .copied()
            .zip((0..shape.byte_size).step_by(8))
            .map(|(register, value_byte_offset)| {
                ValueLocation::register(
                    register,
                    value_byte_offset,
                    (shape.byte_size - value_byte_offset).min(8),
                )
            })
            .collect();
        parameters.push(ValuePlacement { shape, locations });
        used_words += word_count;
    }
    let result = match signature.result {
        Some(shape) if matches!(shape.class, ValueClass::Integer) && shape.byte_size <= 8 => {
            Some(ValuePlacement {
                shape,
                locations: vec![register_location(result_register, shape)],
            })
        }
        Some(_) => {
            return Err(PlanDiagnostic(
                "the normalized Linux syscall result must be an integer/pointer value up to 8 bytes"
                    .into(),
            ));
        }
        None => None,
    };
    Ok(CallPlan {
        policy,
        parameters,
        result,
        callback_materializations: Vec::new(),
        ordinary_clobbers,
        stack_alignment: 16,
        shadow_bytes: 0,
        entry_control: EntryControl::SupervisorCall {
            number_register,
            immediate: 0,
        },
    })
}

fn result_placement(
    result: Option<ValueShape>,
    integer_registers: &[MachineRegister],
    float_register: impl Fn(u8) -> MachineRegister,
) -> Result<Option<ValuePlacement>, PlanDiagnostic> {
    let Some(shape) = result else {
        return Ok(None);
    };
    let locations = match shape.class {
        ValueClass::Integer | ValueClass::IntegerAggregate => vec![register_location(
            *integer_registers.first().ok_or_else(|| {
                PlanDiagnostic("calling policy has no integer result register".into())
            })?,
            shape,
        )],
        ValueClass::Float | ValueClass::Vector128 => {
            vec![register_location(float_register(0), shape)]
        }
        ValueClass::BorrowedReference | ValueClass::BorrowedScalarReference => {
            return Err(PlanDiagnostic(
                "borrowed references cannot be call results".into(),
            ));
        }
        ValueClass::HomogeneousFloatAggregate { members } => register_fragments(
            shape,
            shape.byte_size / u32::from(members),
            0,
            float_register,
        ),
        ValueClass::SystemVAggregate { first, second } => {
            let classes = [first, second];
            let mut integer_index = 0usize;
            let mut float_index = 0u8;
            classes
                .into_iter()
                .enumerate()
                .map(|(fragment, class)| {
                    let register = match class {
                        SystemVEightbyteClass::Integer => {
                            let register =
                                *integer_registers.get(integer_index).ok_or_else(|| {
                                    PlanDiagnostic(
                                    "calling policy has too few integer aggregate result registers"
                                        .into(),
                                )
                                })?;
                            integer_index += 1;
                            register
                        }
                        SystemVEightbyteClass::Sse => {
                            let register = float_register(float_index);
                            float_index += 1;
                            register
                        }
                    };
                    let value_byte_offset = fragment as u32 * 8;
                    Ok(ValueLocation::register(
                        register,
                        value_byte_offset,
                        (shape.byte_size - value_byte_offset).min(8),
                    ))
                })
                .collect::<Result<Vec<_>, PlanDiagnostic>>()?
        }
    };
    Ok(Some(ValuePlacement { shape, locations }))
}

fn register_location(register: MachineRegister, shape: ValueShape) -> ValueLocation {
    ValueLocation::register(register, 0, shape.byte_size)
}

fn stack_location(stack_byte_offset: u32, shape: ValueShape) -> ValueLocation {
    ValueLocation::stack(
        stack_byte_offset,
        0,
        shape.byte_size,
        shape.alignment.min(16),
    )
}

fn align_up(value: u32, alignment: u32) -> Result<u32, PlanDiagnostic> {
    value
        .checked_next_multiple_of(alignment)
        .ok_or_else(|| PlanDiagnostic("call-plan stack extent exceeds 32-bit storage".into()))
}

fn stack_end(offset: u32, byte_size: u32) -> Result<u32, PlanDiagnostic> {
    offset
        .checked_add(byte_size)
        .ok_or_else(|| PlanDiagnostic("call-plan stack extent exceeds 32-bit storage".into()))
}

#[cfg(test)]
mod stack_placement_tests {
    use super::*;

    #[test]
    fn private_system_v_calls_copy_large_records_without_fragmenting_them() {
        let large = ValueShape::integer(1 << 20, 16);
        let signature = CallSignature {
            parameters: vec![
                ValueShape::integer(0, 1),
                large,
                ValueShape::borrowed_reference(large.byte_size, large.alignment),
                ValueShape::integer(16, 8),
            ],
            result: Some(large),
        };
        let policy = CallingPolicy::SystemVAMD64;
        let direct = evaluate_direct_only_call_plan(policy, &signature).unwrap();
        let external = evaluate_call_plan(policy, &signature).unwrap();
        assert!(direct.uses_direct_only_inputs());
        assert!(!external.uses_direct_only_inputs());
        assert_eq!(direct.result, external.result);
        assert!(direct.parameters[0].locations.is_empty());
        // The hidden result occupies RDI. The owned copy and the borrowed
        // parameter each get their own pointer, and only one reserves space.
        assert_eq!(
            direct.parameters[1].locations,
            [ValueLocation::indirect(
                IndirectPointerLocation::Register(MachineRegister::X86Rsi),
                Some(0),
                large.byte_size,
                large.alignment,
            )]
        );
        assert_eq!(
            direct.parameters[2].locations,
            [ValueLocation::indirect(
                IndirectPointerLocation::Register(MachineRegister::X86Rdx),
                None,
                large.byte_size,
                large.alignment,
            )]
        );
        assert_eq!(direct.parameters[3].locations.len(), 2);
        assert_eq!(external.parameters[1].locations.len(), 1 << 17);
        assert!(
            external.parameters[1]
                .locations
                .iter()
                .all(|location| matches!(location, ValueLocation::Stack { byte_size: 8, .. }))
        );
    }

    #[test]
    fn private_system_v_stack_pointers_precede_aligned_copies() {
        let mut parameters = vec![ValueShape::integer(8, 8); 9];
        parameters.extend([ValueShape::integer(17, 1), ValueShape::integer(32, 16)]);
        let signature = CallSignature {
            parameters,
            result: None,
        };
        let plan = evaluate_direct_only_call_plan(CallingPolicy::SystemVAMD64, &signature).unwrap();
        for (index, pointer_offset, copy_offset) in [(9, 0, 16), (10, 8, 48)] {
            let placement = &plan.parameters[index];
            assert_eq!(
                placement.locations,
                [ValueLocation::indirect(
                    IndirectPointerLocation::Stack {
                        stack_byte_offset: pointer_offset,
                        alignment: 8,
                    },
                    Some(copy_offset),
                    placement.shape.byte_size,
                    placement.shape.alignment,
                )]
            );
        }
    }

    #[test]
    fn large_system_v_spill_rejects_a_late_alias_of_the_first_slot() {
        let size = 1 << 20;
        let signature = CallSignature {
            parameters: vec![ValueShape::integer(size, 8)],
            result: None,
        };
        let mut plan = evaluate_call_plan(CallingPolicy::SystemVAMD64, &signature).unwrap();
        let fragments = &mut plan.parameters[0].locations;
        assert_eq!(fragments.len(), size as usize / 8);
        *fragments.last_mut().unwrap() = ValueLocation::stack(0, size - 8, 8, 8);
        let error = validate_call_plan(&plan, &signature).unwrap_err();
        assert!(
            error
                .0
                .contains("overlaps another parameter's stack placement")
        );
    }

    #[test]
    fn disjoint_out_of_order_fragments_may_fill_but_not_cross_a_gap() {
        let signature = CallSignature {
            parameters: vec![ValueShape::integer(24, 8)],
            result: None,
        };
        let mut plan = evaluate_call_plan(CallingPolicy::SystemVAMD64, &signature).unwrap();
        plan.parameters[0].locations.swap(1, 2);
        validate_call_plan(&plan, &signature).unwrap();

        for offset in [4, 12] {
            plan.parameters[0].locations[2] = ValueLocation::stack(offset, 8, 8, 4);
            assert!(validate_call_plan(&plan, &signature).is_err());
        }
    }

    #[test]
    fn indirect_pointer_and_copy_share_the_stack_with_direct_arguments() {
        let signature = CallSignature {
            parameters: vec![ValueShape::integer(8, 8); 6],
            result: None,
        };
        let mut plan = evaluate_call_plan(CallingPolicy::MicrosoftX64, &signature).unwrap();
        // The fifth argument occupies [32, 40). Place the last pointer and
        // copy immediately above it, then collide each with that argument.
        for (pointer, copy, valid) in [
            (48, 40, true),
            (32, 40, false),
            (48, 32, false),
            (48, 48, false),
        ] {
            plan.parameters[5].locations[0] = ValueLocation::indirect(
                IndirectPointerLocation::Stack {
                    stack_byte_offset: pointer,
                    alignment: 8,
                },
                Some(copy),
                8,
                8,
            );
            assert_eq!(validate_call_plan(&plan, &signature).is_ok(), valid);
        }
    }
}

#[cfg(test)]
mod vector128_tests {
    use super::*;

    #[test]
    fn vector128_args_and_result_use_v0_to_v7_and_spill_ninth_on_aapcs64() {
        let signature = CallSignature {
            parameters: vec![ValueShape::vector128(16); 9],
            result: Some(ValueShape::vector128(16)),
        };
        for policy in [CallingPolicy::Aapcs64, CallingPolicy::DarwinAapcs64] {
            let plan = evaluate_call_plan(policy, &signature).expect("valid vector128 plan");
            assert_eq!(plan.parameters.len(), 9);
            for register_index in 0..8u8 {
                assert_eq!(
                    plan.parameters[usize::from(register_index)].locations,
                    vec![ValueLocation::register(
                        MachineRegister::Aarch64V(register_index),
                        0,
                        16
                    )]
                );
            }
            assert_eq!(
                plan.parameters[8].locations,
                vec![ValueLocation::stack(0, 0, 16, 16)]
            );
            assert_eq!(
                plan.result.as_ref().expect("result").locations,
                vec![ValueLocation::register(MachineRegister::Aarch64V(0), 0, 16)]
            );
        }
    }

    #[test]
    fn vector128_args_and_result_use_xmm0_to_xmm7_and_spill_ninth_on_system_v() {
        let signature = CallSignature {
            parameters: vec![ValueShape::vector128(16); 9],
            result: Some(ValueShape::vector128(16)),
        };
        let plan = evaluate_call_plan(CallingPolicy::SystemVAMD64, &signature)
            .expect("valid system-v vector128 plan");
        assert_eq!(plan.parameters.len(), 9);
        for register_index in 0..8u8 {
            assert_eq!(
                plan.parameters[usize::from(register_index)].locations,
                vec![ValueLocation::register(
                    MachineRegister::X86Xmm(register_index),
                    0,
                    16
                )]
            );
        }
        assert_eq!(
            plan.parameters[8].locations,
            vec![
                ValueLocation::stack(0, 0, 8, 8),
                ValueLocation::stack(8, 8, 8, 8),
            ]
        );
        assert_eq!(
            plan.result.as_ref().expect("result").locations,
            vec![ValueLocation::register(MachineRegister::X86Xmm(0), 0, 16)]
        );
    }

    #[test]
    fn vector128_shares_simd_register_bank_with_scalar_floats() {
        let signature = CallSignature {
            parameters: vec![
                ValueShape::integer(8, 8),
                ValueShape::float(4),
                ValueShape::vector128(16),
                ValueShape::float(8),
            ],
            result: Some(ValueShape::vector128(16)),
        };
        let plan = evaluate_call_plan(CallingPolicy::DarwinAapcs64, &signature)
            .expect("mixed gpr/float/vector128 plan");
        assert_eq!(
            plan.parameters[0].locations,
            vec![ValueLocation::register(MachineRegister::Aarch64X(0), 0, 8)]
        );
        assert_eq!(
            plan.parameters[1].locations,
            vec![ValueLocation::register(MachineRegister::Aarch64V(0), 0, 4)]
        );
        assert_eq!(
            plan.parameters[2].locations,
            vec![ValueLocation::register(MachineRegister::Aarch64V(1), 0, 16)]
        );
        assert_eq!(
            plan.parameters[3].locations,
            vec![ValueLocation::register(MachineRegister::Aarch64V(2), 0, 8)]
        );
    }

    #[test]
    fn vector128_rejected_on_microsoft_x64() {
        let signature = CallSignature {
            parameters: vec![ValueShape::vector128(16)],
            result: None,
        };
        assert!(evaluate_call_plan(CallingPolicy::MicrosoftX64, &signature).is_err());
    }
}

#[cfg(test)]
mod riscv64_tests {
    use super::*;

    #[test]
    fn riscv_lp64d_places_scalars_hfa_aligned_i128_and_indirect_return() {
        let hfa2 = ValueShape {
            byte_size: 16,
            alignment: 8,
            class: ValueClass::HomogeneousFloatAggregate { members: 2 },
        };
        let big = ValueShape::integer(24, 8);
        let signature = CallSignature {
            parameters: vec![
                ValueShape::integer(8, 8),
                ValueShape::integer(16, 16),
                ValueShape::float(8),
                hfa2,
                big,
            ],
            result: Some(big),
        };
        let plan = evaluate_call_plan(CallingPolicy::RiscvLp64d, &signature)
            .expect("valid LP64D call plan");
        assert_eq!(plan.ordinary_clobbers.as_slice().len(), 36);
        assert_eq!(plan.stack_alignment, 16);
        assert_eq!(plan.shadow_bytes, 0);
        // Indirect result takes a0, so first integer arg uses a1; 16B-aligned arg skips a2? No: a2 is even!
        assert_eq!(
            plan.parameters[0].locations,
            vec![ValueLocation::register(MachineRegister::RiscvX(11), 0, 8)]
        );
        assert_eq!(
            plan.parameters[1].locations,
            vec![
                ValueLocation::register(MachineRegister::RiscvX(12), 0, 8),
                ValueLocation::register(MachineRegister::RiscvX(13), 8, 8),
            ]
        );
        assert_eq!(
            plan.parameters[2].locations,
            vec![ValueLocation::register(MachineRegister::RiscvF(10), 0, 8)]
        );
        assert_eq!(
            plan.parameters[3].locations,
            vec![
                ValueLocation::register(MachineRegister::RiscvF(11), 0, 8),
                ValueLocation::register(MachineRegister::RiscvF(12), 8, 8),
            ]
        );
        assert_eq!(
            plan.parameters[4].locations,
            vec![ValueLocation::indirect(
                IndirectPointerLocation::Register(MachineRegister::RiscvX(14)),
                Some(0),
                24,
                8,
            )]
        );
        assert_eq!(
            plan.result.as_ref().expect("result").locations,
            vec![ValueLocation::indirect(
                IndirectPointerLocation::Register(MachineRegister::RiscvX(10)),
                None,
                24,
                8,
            )]
        );
    }

    #[test]
    fn riscv_lp64d_aligns_16b_integer_to_even_register_and_spills_ninth_float_to_gpr() {
        let mut parameters = vec![ValueShape::float(8); 9];
        parameters.push(ValueShape::integer(16, 16));
        let signature = CallSignature {
            parameters,
            result: Some(ValueShape {
                byte_size: 8,
                alignment: 4,
                class: ValueClass::HomogeneousFloatAggregate { members: 2 },
            }),
        };
        let plan = evaluate_call_plan(CallingPolicy::RiscvLp64d, &signature)
            .expect("valid float-overflow LP64D plan");
        // First 8 floats in fa0..fa7, 9th float in a0, then 16B-aligned integer skips odd a1 -> a2, a3.
        assert_eq!(
            plan.parameters[8].locations,
            vec![ValueLocation::register(MachineRegister::RiscvX(10), 0, 8)]
        );
        assert_eq!(
            plan.parameters[9].locations,
            vec![
                ValueLocation::register(MachineRegister::RiscvX(12), 0, 8),
                ValueLocation::register(MachineRegister::RiscvX(13), 8, 8),
            ]
        );
        assert_eq!(
            plan.result.as_ref().expect("result").locations,
            vec![
                ValueLocation::register(MachineRegister::RiscvF(10), 0, 4),
                ValueLocation::register(MachineRegister::RiscvF(11), 4, 4),
            ]
        );
    }

    #[test]
    fn riscv_lp64d_rejects_three_member_hfa() {
        let signature = CallSignature {
            parameters: vec![ValueShape {
                byte_size: 12,
                alignment: 4,
                class: ValueClass::HomogeneousFloatAggregate { members: 3 },
            }],
            result: None,
        };
        assert!(evaluate_call_plan(CallingPolicy::RiscvLp64d, &signature).is_err());
    }

    #[test]
    fn linux_syscall_riscv64_uses_a0_to_a5_a7_and_a0_result() {
        let signature = CallSignature {
            parameters: vec![ValueShape::integer(8, 8); 6],
            result: Some(ValueShape::integer(8, 8)),
        };
        let plan = evaluate_call_plan(CallingPolicy::LinuxSyscallRiscv64, &signature)
            .expect("valid riscv64 syscall plan");
        for parameter_index in 0..6u8 {
            assert_eq!(
                plan.parameters[usize::from(parameter_index)].locations,
                vec![ValueLocation::register(
                    MachineRegister::RiscvX(10 + parameter_index),
                    0,
                    8
                )]
            );
        }
        assert_eq!(
            plan.entry_control,
            EntryControl::SupervisorCall {
                number_register: MachineRegister::RiscvX(17),
                immediate: 0,
            }
        );
        assert_eq!(
            plan.result.as_ref().expect("result").locations,
            vec![ValueLocation::register(MachineRegister::RiscvX(10), 0, 8)]
        );
        assert_eq!(plan.ordinary_clobbers.as_slice().len(), 7);
    }
}
