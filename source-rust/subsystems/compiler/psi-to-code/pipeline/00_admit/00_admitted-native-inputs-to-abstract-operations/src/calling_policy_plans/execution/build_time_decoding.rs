// Support module for `calling_policy_plans`: decodes `BuildTimeValue` results from calling-policy evaluation into normalized `calling_conventions` plans while enforcing fixed counted-array capacities.

use build_model::values::BuildTimeValue;
use calling_conventions::{
    BoundaryEntryPlan, BoundaryPlanResult, CallPlan, CallbackMaterialization, CallingPolicy,
    CallingPolicyRejection, EntryControl, EntryStack, IndirectPointerLocation, LayoutPlanId,
    LayoutSlotId, MachineRegime, MachineRegister, MachineState, MachineStateSet, NativeParameterId,
    NativePlace, Preemption, RegisterSet, StatePlan, StaticMachineBinderId, SystemVEightbyteClass,
    ValueClass, ValueLocation, ValuePlacement, ValueShape,
};

pub(crate) use application_identity::callback_declarations::BOUNDARY_NATIVE_PARAMETER_CAPACITY as PARAMETER_CAPACITY;

pub(crate) use native_binding_admission::layout::{
    BOUNDARY_VALUE_FIELD_CAPACITY as VALUE_FIELD_CAPACITY,
    BOUNDARY_VALUE_SHAPE_CAPACITY as VALUE_SHAPE_CAPACITY,
};

const LOCATION_CAPACITY: usize = 16;

const REGISTER_CAPACITY: usize = 64;

pub(crate) use application_identity::callback_declarations::BOUNDARY_CALLBACK_CAPACITY as CALLBACK_MATERIALIZATION_CAPACITY;

pub(crate) const CALLBACK_FIELD_PATH_CAPACITY: usize = 16;

pub fn decode_boundary_plan_result(
    value: &BuildTimeValue,
    target: target::NativeTarget,
) -> Result<(BoundaryPlanResult, Option<NativeParameterId>), String> {
    let (variant, payload) = case_parts(value, "BoundaryPlanResult")?;
    match variant {
        "Accepted" => {
            let plan = field(payload, "plan", "Accepted")?;
            let fields = struct_parts(plan, "BoundaryEntryPlan")?;
            let (role, argument) = case_parts(
                field(fields, "table_arguments", "BoundaryEntryPlan")?,
                "TableArguments",
            )?;
            let dispatch = match role {
                "PassAll" => None,
                "DispatchOnly" => Some(
                    NativeParameterId::new(uint(
                        field(argument, "parameter", role)?,
                        "dispatch parameter",
                    )?)
                    .ok_or("DispatchOnly requires a nonzero native parameter identity")?,
                ),
                other => return Err(format!("unknown table argument role `{other}`")),
            };
            Ok((
                BoundaryPlanResult::Accepted(decode_boundary_entry_plan(plan, target)?),
                dispatch,
            ))
        }
        "Rejected" => {
            let reason = struct_parts(field(payload, "reason", "Rejected")?, "rejection")?;
            let bytes = text(field(reason, "reason", "CallingPolicyRejection")?, "reason")?;
            let reason = String::from_utf8(bytes.to_vec())
                .map_err(|_| "CallingPolicyRejection.reason is not valid UTF-8".to_owned())?;
            Ok((
                BoundaryPlanResult::Rejected(CallingPolicyRejection::new(reason)),
                None,
            ))
        }
        other => Err(format!(
            "BoundaryPlanResult case `{other}` is outside the compiler-owned vocabulary"
        )),
    }
}

fn decode_boundary_entry_plan(
    value: &BuildTimeValue,
    target: target::NativeTarget,
) -> Result<BoundaryEntryPlan, String> {
    let fields = struct_parts(value, "BoundaryEntryPlan")?;
    Ok(BoundaryEntryPlan {
        call: decode_call_plan(field(fields, "call", "BoundaryEntryPlan")?, target)?,
        state: decode_state_plan(field(fields, "state", "BoundaryEntryPlan")?)?,
    })
}

fn decode_call_plan(
    value: &BuildTimeValue,
    target: target::NativeTarget,
) -> Result<CallPlan, String> {
    let fields = struct_parts(value, "CallPlan")?;
    let parameters = decode_counted_array(
        field(fields, "parameters", "CallPlan")?,
        uint(
            field(fields, "parameter_count", "CallPlan")?,
            "parameter_count",
        )?,
        PARAMETER_CAPACITY,
        "CallPlan.parameters",
        decode_value_placement,
    )?;
    let has_result = bool_value(field(fields, "has_result", "CallPlan")?, "has_result")?;
    let callback_materializations = decode_counted_array(
        field(fields, "callback_materializations", "CallPlan")?,
        uint(
            field(fields, "callback_materialization_count", "CallPlan")?,
            "callback_materialization_count",
        )?,
        CALLBACK_MATERIALIZATION_CAPACITY,
        "CallPlan.callback_materializations",
        decode_callback_materialization,
    )?;
    let entry_control = decode_entry_control(field(fields, "entry_control", "CallPlan")?)?;
    // Build-time `CallPlan` carries no foreign ABI tag; infer the calling policy from `entry_control` and target (only `immediate == 0` selects the target's native syscall convention).
    let policy = match entry_control {
        EntryControl::SupervisorCall { immediate: 0, .. } => {
            CallingPolicy::native_syscall_for_target(target)
                .unwrap_or_else(|| CallingPolicy::native_for_target(target))
        }
        EntryControl::SupervisorCall { .. }
        | EntryControl::CallReturn
        | EntryControl::InterruptReturn => CallingPolicy::native_for_target(target),
    };
    Ok(CallPlan {
        policy,
        parameters,
        result: has_result
            .then(|| decode_value_placement(field(fields, "result", "CallPlan")?))
            .transpose()?,
        callback_materializations,
        ordinary_clobbers: decode_register_set(field(fields, "ordinary_clobbers", "CallPlan")?)?,
        stack_alignment: u16_value(
            field(fields, "stack_alignment", "CallPlan")?,
            "stack_alignment",
        )?,
        shadow_bytes: u16_value(field(fields, "shadow_bytes", "CallPlan")?, "shadow_bytes")?,
        entry_control,
    })
}

fn decode_callback_materialization(
    value: &BuildTimeValue,
) -> Result<CallbackMaterialization, String> {
    let fields = struct_parts(value, "CallbackMaterialization")?;
    let binder = uint(
        field(fields, "binder", "CallbackMaterialization")?,
        "CallbackMaterialization.binder",
    )?;
    Ok(CallbackMaterialization {
        binder: StaticMachineBinderId::new(binder).ok_or_else(|| {
            "CallbackMaterialization.binder must be a nonzero compiler-issued identity".to_owned()
        })?,
        destination: decode_native_place(field(fields, "destination", "CallbackMaterialization")?)?,
    })
}

pub(crate) fn decode_native_place(value: &BuildTimeValue) -> Result<NativePlace, String> {
    let (variant, payload) = case_parts(value, "NativePlace")?;
    let parameter = |payload: &[(Box<str>, BuildTimeValue)]| {
        let identity = uint(
            field(payload, "parameter", "NativePlace")?,
            "NativePlace.parameter",
        )?;
        NativeParameterId::new(identity)
            .ok_or_else(|| "NativePlace.parameter must be a nonzero nominal identity".to_owned())
    };
    match variant {
        "Parameter" => Ok(NativePlace::Parameter(parameter(payload)?)),
        "Field" => {
            let layout = uint(
                field(payload, "layout", "NativePlace::Field")?,
                "NativePlace::Field.layout",
            )?;
            let field_path = decode_counted_array(
                field(payload, "field_path", "NativePlace::Field")?,
                uint(
                    field(payload, "field_path_count", "NativePlace::Field")?,
                    "NativePlace::Field.field_path_count",
                )?,
                CALLBACK_FIELD_PATH_CAPACITY,
                "NativePlace::Field.field_path",
                |value| {
                    let identity = uint(value, "NativePlace::Field.field_path slot")?;
                    LayoutSlotId::new(identity).ok_or_else(|| {
                        "NativePlace::Field.field_path contains a zero slot identity".to_owned()
                    })
                },
            )?;
            if field_path.is_empty() {
                return Err("NativePlace::Field.field_path cannot be empty".to_owned());
            }
            Ok(NativePlace::Field {
                parameter: parameter(payload)?,
                layout: LayoutPlanId::new(layout).ok_or_else(|| {
                    "NativePlace::Field.layout must be a nonzero nominal identity".to_owned()
                })?,
                field_path,
            })
        }
        other => Err(format!(
            "NativePlace case `{other}` is outside the compiler-owned vocabulary"
        )),
    }
}

fn decode_value_placement(value: &BuildTimeValue) -> Result<ValuePlacement, String> {
    let fields = struct_parts(value, "ValuePlacement")?;
    Ok(ValuePlacement {
        shape: decode_value_shape(field(fields, "shape", "ValuePlacement")?)?,
        locations: decode_counted_array(
            field(fields, "locations", "ValuePlacement")?,
            uint(
                field(fields, "location_count", "ValuePlacement")?,
                "location_count",
            )?,
            LOCATION_CAPACITY,
            "ValuePlacement.locations",
            decode_value_location,
        )?,
    })
}

fn decode_value_shape(value: &BuildTimeValue) -> Result<ValueShape, String> {
    let fields = struct_parts(value, "AbiValueShape")?;
    let (variant, payload) = case_parts(field(fields, "class", "AbiValueShape")?, "AbiValueClass")?;
    let class = match variant {
        "Integer" => ValueClass::Integer,
        "IntegerAggregate" => ValueClass::IntegerAggregate,
        "Float" => ValueClass::Float,
        "HomogeneousFloatAggregate" => ValueClass::HomogeneousFloatAggregate {
            members: u8_value(
                field(payload, "members", "HomogeneousFloatAggregate")?,
                "members",
            )?,
        },
        "SystemVAggregate" => ValueClass::SystemVAggregate {
            first: decode_eightbyte_class(field(payload, "first", "SystemVAggregate")?)?,
            second: decode_eightbyte_class(field(payload, "second", "SystemVAggregate")?)?,
        },
        other => {
            return Err(format!(
                "AbiValueClass case `{other}` is outside the compiler-owned vocabulary"
            ));
        }
    };
    Ok(ValueShape {
        class,
        byte_size: u32_value(field(fields, "byte_size", "AbiValueShape")?, "byte_size")?,
        alignment: u16_value(field(fields, "alignment", "AbiValueShape")?, "alignment")?,
    })
}

fn decode_eightbyte_class(value: &BuildTimeValue) -> Result<SystemVEightbyteClass, String> {
    match case_parts(value, "SystemVEightbyteClass")?.0 {
        "Integer" => Ok(SystemVEightbyteClass::Integer),
        "Sse" => Ok(SystemVEightbyteClass::Sse),
        other => Err(format!(
            "SystemVEightbyteClass case `{other}` is outside the compiler-owned vocabulary"
        )),
    }
}

fn decode_value_location(value: &BuildTimeValue) -> Result<ValueLocation, String> {
    let (variant, payload) = case_parts(value, "ValueLocation")?;
    match variant {
        "Register" => Ok(ValueLocation::Register {
            register: decode_register(field(payload, "register", "Register location")?)?,
            value_byte_offset: u32_value(
                field(payload, "value_byte_offset", "Register location")?,
                "value_byte_offset",
            )?,
            byte_size: u32_value(
                field(payload, "byte_size", "Register location")?,
                "byte_size",
            )?,
        }),
        "Stack" => Ok(ValueLocation::Stack {
            stack_byte_offset: u32_value(
                field(payload, "stack_byte_offset", "Stack location")?,
                "stack_byte_offset",
            )?,
            value_byte_offset: u32_value(
                field(payload, "value_byte_offset", "Stack location")?,
                "value_byte_offset",
            )?,
            byte_size: u32_value(field(payload, "byte_size", "Stack location")?, "byte_size")?,
            alignment: u16_value(field(payload, "alignment", "Stack location")?, "alignment")?,
        }),
        "Indirect" => {
            let has_copy =
                bool_value(field(payload, "has_copy", "Indirect location")?, "has_copy")?;
            Ok(ValueLocation::Indirect {
                pointer: decode_indirect_pointer(field(payload, "pointer", "Indirect location")?)?,
                copy_stack_byte_offset: has_copy
                    .then(|| {
                        u32_value(
                            field(payload, "copy_stack_byte_offset", "Indirect location")?,
                            "copy_stack_byte_offset",
                        )
                    })
                    .transpose()?,
                byte_size: u32_value(
                    field(payload, "byte_size", "Indirect location")?,
                    "byte_size",
                )?,
                alignment: u16_value(
                    field(payload, "alignment", "Indirect location")?,
                    "alignment",
                )?,
            })
        }
        other => Err(format!(
            "ValueLocation case `{other}` is outside the compiler-owned vocabulary"
        )),
    }
}

fn decode_indirect_pointer(value: &BuildTimeValue) -> Result<IndirectPointerLocation, String> {
    let (variant, payload) = case_parts(value, "IndirectPointerLocation")?;
    match variant {
        "Register" => Ok(IndirectPointerLocation::Register(decode_register(field(
            payload,
            "register",
            "indirect register pointer",
        )?)?)),
        "Stack" => Ok(IndirectPointerLocation::Stack {
            stack_byte_offset: u32_value(
                field(payload, "stack_byte_offset", "indirect stack pointer")?,
                "stack_byte_offset",
            )?,
            alignment: u16_value(
                field(payload, "alignment", "indirect stack pointer")?,
                "alignment",
            )?,
        }),
        other => Err(format!(
            "IndirectPointerLocation case `{other}` is outside the compiler-owned vocabulary"
        )),
    }
}

fn decode_register_set(value: &BuildTimeValue) -> Result<RegisterSet, String> {
    let fields = struct_parts(value, "RegisterSet")?;
    Ok(RegisterSet::new(decode_counted_array(
        field(fields, "registers", "RegisterSet")?,
        uint(
            field(fields, "register_count", "RegisterSet")?,
            "register_count",
        )?,
        REGISTER_CAPACITY,
        "RegisterSet.registers",
        decode_register,
    )?))
}

fn decode_register(value: &BuildTimeValue) -> Result<MachineRegister, String> {
    let (variant, payload) = case_parts(value, "MachineRegister")?;
    let indexed = |name: &str| u8_value(field(payload, "index", name)?, "register index");
    match variant {
        "X86Rax" => Ok(MachineRegister::X86Rax),
        "X86Rcx" => Ok(MachineRegister::X86Rcx),
        "X86Rdx" => Ok(MachineRegister::X86Rdx),
        "X86Rbx" => Ok(MachineRegister::X86Rbx),
        "X86Rsp" => Ok(MachineRegister::X86Rsp),
        "X86Rbp" => Ok(MachineRegister::X86Rbp),
        "X86Rsi" => Ok(MachineRegister::X86Rsi),
        "X86Rdi" => Ok(MachineRegister::X86Rdi),
        "X86R8" => Ok(MachineRegister::X86R8),
        "X86R9" => Ok(MachineRegister::X86R9),
        "X86R10" => Ok(MachineRegister::X86R10),
        "X86R11" => Ok(MachineRegister::X86R11),
        "X86R12" => Ok(MachineRegister::X86R12),
        "X86R13" => Ok(MachineRegister::X86R13),
        "X86R14" => Ok(MachineRegister::X86R14),
        "X86R15" => Ok(MachineRegister::X86R15),
        "X86Xmm" => Ok(MachineRegister::X86Xmm(indexed("X86Xmm")?)),
        "Aarch64X" => Ok(MachineRegister::Aarch64X(indexed("Aarch64X")?)),
        "Aarch64V" => Ok(MachineRegister::Aarch64V(indexed("Aarch64V")?)),
        "Alpha" => Ok(MachineRegister::Alpha(indexed("Alpha")?)),
        "RiscvX" => match indexed("RiscvX")? {
            number @ 0..=31 => Ok(MachineRegister::RiscvX(number)),
            _ => Err("RISC-V register index must be in 0..32".into()),
        },
        "RiscvF" => match indexed("RiscvF")? {
            number @ 0..=31 => Ok(MachineRegister::RiscvF(number)),
            _ => Err("RISC-V float register index must be in 0..32".into()),
        },
        other => Err(format!(
            "MachineRegister case `{other}` is outside the compiler-owned vocabulary"
        )),
    }
}

fn decode_entry_control(value: &BuildTimeValue) -> Result<EntryControl, String> {
    let (variant, payload) = case_parts(value, "EntryControl")?;
    match variant {
        "CallReturn" => Ok(EntryControl::CallReturn),
        "SupervisorCall" => Ok(EntryControl::SupervisorCall {
            number_register: decode_register(field(payload, "number_register", "SupervisorCall")?)?,
            immediate: u16_value(field(payload, "immediate", "SupervisorCall")?, "immediate")?,
        }),
        "InterruptReturn" => Ok(EntryControl::InterruptReturn),
        other => Err(format!(
            "EntryControl case `{other}` is outside the compiler-owned vocabulary"
        )),
    }
}

fn decode_state_plan(value: &BuildTimeValue) -> Result<StatePlan, String> {
    let fields = struct_parts(value, "StatePlan")?;
    Ok(StatePlan {
        initial_regime: decode_machine_regime(field(fields, "initial_regime", "StatePlan")?)?,
        interrupted_state: decode_machine_state_set(field(
            fields,
            "interrupted_state",
            "StatePlan",
        )?)?,
        saved_state: decode_machine_state_set(field(fields, "saved_state", "StatePlan")?)?,
        restored_state: decode_machine_state_set(field(fields, "restored_state", "StatePlan")?)?,
        permitted_transitive_use: decode_machine_state_set(field(
            fields,
            "permitted_transitive_use",
            "StatePlan",
        )?)?,
        stack: decode_entry_stack(field(fields, "stack", "StatePlan")?)?,
        preemption: decode_preemption(field(fields, "preemption", "StatePlan")?)?,
    })
}

fn decode_machine_regime(value: &BuildTimeValue) -> Result<MachineRegime, String> {
    let (variant, payload) = case_parts(value, "MachineRegime")?;
    match variant {
        "X86Long64" => Ok(MachineRegime::X86Long64),
        "Aarch64A64" => Ok(MachineRegime::Aarch64A64 {
            exception_level: u8_value(
                field(payload, "exception_level", "Aarch64A64")?,
                "exception_level",
            )?,
        }),
        "Wasm32Linear" => Ok(MachineRegime::Wasm32Linear),
        "Wasm64Linear" => Ok(MachineRegime::Wasm64Linear),
        "Alpha" => Ok(MachineRegime::Alpha),
        "Riscv64" => Ok(MachineRegime::Riscv64),
        other => Err(format!(
            "MachineRegime case `{other}` is outside the compiler-owned vocabulary"
        )),
    }
}

fn decode_machine_state_set(value: &BuildTimeValue) -> Result<MachineStateSet, String> {
    let fields = struct_parts(value, "MachineStateSet")?;
    const CANDIDATES: [(&str, MachineState); 9] = [
        ("general_registers", MachineState::GeneralRegisters),
        ("vector_registers", MachineState::VectorRegisters),
        ("flags", MachineState::Flags),
        ("instruction_pointer", MachineState::InstructionPointer),
        ("stack_pointer", MachineState::StackPointer),
        ("segment_state", MachineState::SegmentState),
        ("control_state", MachineState::ControlState),
        ("debug_state", MachineState::DebugState),
        ("extended_state", MachineState::ExtendedState),
    ];
    let mut states = MachineStateSet::empty();
    for (name, state) in CANDIDATES {
        if bool_value(field(fields, name, "MachineStateSet")?, name)? {
            states = states.union(MachineStateSet::new([state]));
        }
    }
    Ok(states)
}

fn decode_entry_stack(value: &BuildTimeValue) -> Result<EntryStack, String> {
    let (variant, payload) = case_parts(value, "EntryStack")?;
    match variant {
        "Interrupted" => Ok(EntryStack::Interrupted),
        "Dedicated" => Ok(EntryStack::Dedicated {
            class: u16_value(field(payload, "class", "Dedicated")?, "class")?,
        }),
        "ProviderSelected" => Ok(EntryStack::ProviderSelected),
        other => Err(format!(
            "EntryStack case `{other}` is outside the compiler-owned vocabulary"
        )),
    }
}

fn decode_preemption(value: &BuildTimeValue) -> Result<Preemption, String> {
    let (variant, payload) = case_parts(value, "Preemption")?;
    match variant {
        "NotApplicable" => Ok(Preemption::NotApplicable),
        "Masked" => Ok(Preemption::Masked),
        "Nestable" => Ok(Preemption::Nestable {
            maximum_depth: u16_value(
                field(payload, "maximum_depth", "Nestable")?,
                "maximum_depth",
            )?,
        }),
        "ProviderDefined" => Ok(Preemption::ProviderDefined),
        other => Err(format!(
            "Preemption case `{other}` is outside the compiler-owned vocabulary"
        )),
    }
}

fn decode_counted_array<T>(
    value: &BuildTimeValue,
    count: u64,
    capacity: usize,
    context: &str,
    decode: impl Fn(&BuildTimeValue) -> Result<T, String>,
) -> Result<Vec<T>, String> {
    if count > capacity as u64 {
        return Err(format!("{context} count {count} is outside 0..={capacity}"));
    }
    let count = count as usize;
    let BuildTimeValue::Array(values) = value else {
        return Err(format!("{context} is not an array"));
    };
    if count > values.len() {
        return Err(format!(
            "{context} count is {count}, but the value carries only {} cells",
            values.len()
        ));
    }
    // Decode only the active `..count` prefix; trailing cells in fixed-capacity build-time arrays are unused padding.
    values[..count].iter().map(decode).collect()
}

pub(crate) fn struct_parts<'a>(
    value: &'a BuildTimeValue,
    context: &str,
) -> Result<&'a [(Box<str>, BuildTimeValue)], String> {
    match value {
        BuildTimeValue::Struct { fields, .. } => Ok(fields),
        other @ BuildTimeValue::Unit
        | other @ BuildTimeValue::LayoutTarget(_)
        | other @ BuildTimeValue::Int(_)
        | other @ BuildTimeValue::Bool(_)
        | other @ BuildTimeValue::Float(_)
        | other @ BuildTimeValue::UndeterminedNaN(_)
        | other @ BuildTimeValue::Text(_)
        | other @ BuildTimeValue::Case { .. }
        | other @ BuildTimeValue::Array(_)
        | other @ BuildTimeValue::StaticCallable { .. } => {
            Err(format!("{context} is not a struct: {other:?}"))
        }
    }
}

fn case_parts<'a>(
    value: &'a BuildTimeValue,
    context: &str,
) -> Result<(&'a str, &'a [(Box<str>, BuildTimeValue)]), String> {
    match value {
        BuildTimeValue::Case { variant, payload } => Ok((variant.as_ref(), payload.as_slice())),
        other @ BuildTimeValue::Unit
        | other @ BuildTimeValue::LayoutTarget(_)
        | other @ BuildTimeValue::Int(_)
        | other @ BuildTimeValue::Bool(_)
        | other @ BuildTimeValue::Float(_)
        | other @ BuildTimeValue::UndeterminedNaN(_)
        | other @ BuildTimeValue::Text(_)
        | other @ BuildTimeValue::Struct { .. }
        | other @ BuildTimeValue::Array(_)
        | other @ BuildTimeValue::StaticCallable { .. } => {
            Err(format!("{context} is not a case value: {other:?}"))
        }
    }
}

pub(crate) fn field<'a>(
    fields: &'a [(Box<str>, BuildTimeValue)],
    name: &str,
    context: &str,
) -> Result<&'a BuildTimeValue, String> {
    fields
        .iter()
        .find(|(candidate, _)| candidate.as_ref() == name)
        .map(|(_, value)| value)
        .ok_or_else(|| format!("{context} carries no `{name}` field"))
}

// Reinterprets `BuildTimeValue::Int` as exact `u64` bits (IDs and masks may use the high bit).
pub(crate) fn uint(value: &BuildTimeValue, context: &str) -> Result<u64, String> {
    match value {
        BuildTimeValue::Int(value) => Ok(*value as u64),
        other @ BuildTimeValue::Unit
        | other @ BuildTimeValue::LayoutTarget(_)
        | other @ BuildTimeValue::Bool(_)
        | other @ BuildTimeValue::Float(_)
        | other @ BuildTimeValue::UndeterminedNaN(_)
        | other @ BuildTimeValue::Text(_)
        | other @ BuildTimeValue::Struct { .. }
        | other @ BuildTimeValue::Case { .. }
        | other @ BuildTimeValue::Array(_)
        | other @ BuildTimeValue::StaticCallable { .. } => {
            Err(format!("{context} is not an integer: {other:?}"))
        }
    }
}

fn bool_value(value: &BuildTimeValue, context: &str) -> Result<bool, String> {
    match value {
        BuildTimeValue::Bool(value) => Ok(*value),
        other @ BuildTimeValue::Unit
        | other @ BuildTimeValue::LayoutTarget(_)
        | other @ BuildTimeValue::Int(_)
        | other @ BuildTimeValue::Float(_)
        | other @ BuildTimeValue::UndeterminedNaN(_)
        | other @ BuildTimeValue::Text(_)
        | other @ BuildTimeValue::Struct { .. }
        | other @ BuildTimeValue::Case { .. }
        | other @ BuildTimeValue::Array(_)
        | other @ BuildTimeValue::StaticCallable { .. } => {
            Err(format!("{context} is not a bool: {other:?}"))
        }
    }
}

fn text<'a>(value: &'a BuildTimeValue, context: &str) -> Result<&'a [u8], String> {
    match value {
        BuildTimeValue::Text(value) => Ok(value),
        other @ BuildTimeValue::Unit
        | other @ BuildTimeValue::LayoutTarget(_)
        | other @ BuildTimeValue::Int(_)
        | other @ BuildTimeValue::Bool(_)
        | other @ BuildTimeValue::Float(_)
        | other @ BuildTimeValue::UndeterminedNaN(_)
        | other @ BuildTimeValue::Struct { .. }
        | other @ BuildTimeValue::Case { .. }
        | other @ BuildTimeValue::Array(_)
        | other @ BuildTimeValue::StaticCallable { .. } => {
            Err(format!("{context} is not text: {other:?}"))
        }
    }
}

fn u8_value(value: &BuildTimeValue, context: &str) -> Result<u8, String> {
    let value = uint(value, context)?;
    u8::try_from(value).map_err(|_| format!("{context} {value} is outside u8 range"))
}

fn u16_value(value: &BuildTimeValue, context: &str) -> Result<u16, String> {
    let value = uint(value, context)?;
    u16::try_from(value).map_err(|_| format!("{context} {value} is outside u16 range"))
}

fn u32_value(value: &BuildTimeValue, context: &str) -> Result<u32, String> {
    let value = uint(value, context)?;
    u32::try_from(value).map_err(|_| format!("{context} {value} is outside u32 range"))
}

pub(crate) fn case(variant: &str, payload: Vec<(Box<str>, BuildTimeValue)>) -> BuildTimeValue {
    BuildTimeValue::Case {
        variant: Box::from(variant),
        payload,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn authored_darwin_integer_aggregate_shape_keeps_its_class_and_geometry() {
        let value = |class| BuildTimeValue::Struct {
            type_name: "AbiValueShape".into(),
            fields: vec![
                ("class".into(), case(class, vec![])),
                ("byte_size".into(), BuildTimeValue::Int(4)),
                ("alignment".into(), BuildTimeValue::Int(2)),
            ],
        };
        assert_eq!(
            decode_value_shape(&value("IntegerAggregate")).unwrap(),
            ValueShape::integer_aggregate(4, 2)
        );
        assert_eq!(
            decode_value_shape(&value("Integer")).unwrap(),
            ValueShape::integer(4, 2)
        );
        assert!(decode_value_shape(&value("UnrecognizedComposite")).is_err());
    }

    #[test]
    fn call_plan_decodes_without_foreign_abi_tag() {
        let empty_state = || BuildTimeValue::Struct {
            type_name: "MachineStateSet".into(),
            fields: vec![
                ("general_registers".into(), BuildTimeValue::Bool(true)),
                ("vector_registers".into(), BuildTimeValue::Bool(false)),
                ("flags".into(), BuildTimeValue::Bool(true)),
                ("instruction_pointer".into(), BuildTimeValue::Bool(false)),
                ("stack_pointer".into(), BuildTimeValue::Bool(false)),
                ("segment_state".into(), BuildTimeValue::Bool(false)),
                ("control_state".into(), BuildTimeValue::Bool(false)),
                ("debug_state".into(), BuildTimeValue::Bool(false)),
                ("extended_state".into(), BuildTimeValue::Bool(false)),
            ],
        };
        let make_result = |entry_control: BuildTimeValue| {
            let call = BuildTimeValue::Struct {
                type_name: "CallPlan".into(),
                fields: vec![
                    ("parameters".into(), BuildTimeValue::Array(vec![])),
                    ("parameter_count".into(), BuildTimeValue::Int(0)),
                    ("has_result".into(), BuildTimeValue::Bool(false)),
                    (
                        "result".into(),
                        BuildTimeValue::Struct {
                            type_name: "ValuePlacement".into(),
                            fields: vec![],
                        },
                    ),
                    (
                        "callback_materializations".into(),
                        BuildTimeValue::Array(vec![]),
                    ),
                    (
                        "callback_materialization_count".into(),
                        BuildTimeValue::Int(0),
                    ),
                    (
                        "ordinary_clobbers".into(),
                        BuildTimeValue::Struct {
                            type_name: "RegisterSet".into(),
                            fields: vec![
                                ("registers".into(), BuildTimeValue::Array(vec![])),
                                ("register_count".into(), BuildTimeValue::Int(0)),
                            ],
                        },
                    ),
                    ("stack_alignment".into(), BuildTimeValue::Int(16)),
                    ("shadow_bytes".into(), BuildTimeValue::Int(0)),
                    ("entry_control".into(), entry_control),
                ],
            };
            let state = BuildTimeValue::Struct {
                type_name: "StatePlan".into(),
                fields: vec![
                    ("initial_regime".into(), case("X86Long64", vec![])),
                    ("interrupted_state".into(), empty_state()),
                    ("saved_state".into(), empty_state()),
                    ("restored_state".into(), empty_state()),
                    ("permitted_transitive_use".into(), empty_state()),
                    ("stack".into(), case("ProviderSelected", vec![])),
                    ("preemption".into(), case("NotApplicable", vec![])),
                ],
            };
            case(
                "Accepted",
                vec![(
                    "plan".into(),
                    BuildTimeValue::Struct {
                        type_name: "BoundaryEntryPlan".into(),
                        fields: vec![
                            ("table_arguments".into(), case("PassAll", vec![])),
                            ("call".into(), call),
                            ("state".into(), state),
                        ],
                    },
                )],
            )
        };

        let (call_return, dispatch) = decode_boundary_plan_result(
            &make_result(case("CallReturn", vec![])),
            target::NativeTarget::linux_x64(),
        )
        .expect("CallReturn without convention tag decodes");
        assert!(dispatch.is_none());
        let BoundaryPlanResult::Accepted(plan) = call_return else {
            panic!("expected accepted plan");
        };
        assert_eq!(plan.call.policy, CallingPolicy::SystemVAMD64);
        assert_eq!(plan.call.entry_control, EntryControl::CallReturn);

        let (syscall, _) = decode_boundary_plan_result(
            &make_result(case(
                "SupervisorCall",
                vec![
                    ("number_register".into(), case("X86Rax", vec![])),
                    ("immediate".into(), BuildTimeValue::Int(0)),
                ],
            )),
            target::NativeTarget::linux_x64(),
        )
        .expect("SupervisorCall without convention tag decodes");
        let BoundaryPlanResult::Accepted(plan) = syscall else {
            panic!("expected accepted syscall plan");
        };
        assert_eq!(plan.call.policy, CallingPolicy::LinuxSyscallX86_64);
        assert_eq!(
            plan.call.entry_control,
            EntryControl::SupervisorCall {
                number_register: MachineRegister::X86Rax,
                immediate: 0,
            }
        );
    }

    #[test]
    fn decode_register_and_regime_handle_riscv64_bounds_and_state_sets() {
        let case = |variant: &str, fields: Vec<(&str, BuildTimeValue)>| BuildTimeValue::Case {
            variant: variant.into(),
            payload: fields
                .into_iter()
                .map(|(field_name, field_value)| (Box::from(field_name), field_value))
                .collect(),
        };
        assert_eq!(
            decode_register(&case("RiscvX", vec![("index", BuildTimeValue::Int(17))])),
            Ok(MachineRegister::RiscvX(17))
        );
        assert_eq!(
            decode_register(&case("RiscvF", vec![("index", BuildTimeValue::Int(31))])),
            Ok(MachineRegister::RiscvF(31))
        );
        assert!(
            decode_register(&case("RiscvX", vec![("index", BuildTimeValue::Int(32))])).is_err()
        );
        assert!(
            decode_register(&case("RiscvF", vec![("index", BuildTimeValue::Int(32))])).is_err()
        );
        assert_eq!(
            decode_machine_regime(&case("Riscv64", vec![])),
            Ok(MachineRegime::Riscv64)
        );
        let state_val = BuildTimeValue::Struct {
            type_name: "MachineStateSet".into(),
            fields: vec![
                ("general_registers".into(), BuildTimeValue::Bool(true)),
                ("vector_registers".into(), BuildTimeValue::Bool(false)),
                ("flags".into(), BuildTimeValue::Bool(true)),
                ("instruction_pointer".into(), BuildTimeValue::Bool(false)),
                ("stack_pointer".into(), BuildTimeValue::Bool(false)),
                ("segment_state".into(), BuildTimeValue::Bool(false)),
                ("control_state".into(), BuildTimeValue::Bool(false)),
                ("debug_state".into(), BuildTimeValue::Bool(false)),
                ("extended_state".into(), BuildTimeValue::Bool(false)),
            ],
        };
        assert_eq!(
            decode_machine_state_set(&state_val),
            Ok(MachineStateSet::new([
                MachineState::GeneralRegisters,
                MachineState::Flags,
            ]))
        );
    }
}
