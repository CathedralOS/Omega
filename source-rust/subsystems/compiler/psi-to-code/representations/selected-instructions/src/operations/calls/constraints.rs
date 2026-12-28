// Instantiation of physical `RegisterInstructionConstraint` rows from evaluated normalized foreign call placements.

use calling_conventions::{
    CallSignature, IndirectPointerLocation, MachineRegister, NativePlace, ValueClass,
    ValueLocation, ValueShape,
};
use register_model::{
    RegisterConstraintFamily, RegisterInstructionConstraint, RegisterOperandAccess,
    RegisterOperandConstraint, RegisterView, RegisterViewId, ValidatedPhysicalRegisterModel,
};
use target_vocabulary::LegalizedNormalizedForeignCall;
use target_vocabulary::NormalizedForeignCallMechanism;

use calling_conventions::validate_boundary_entry_plan_with_callback_materializations;

pub fn foreign_argument_registers(
    call: &LegalizedNormalizedForeignCall,
) -> Vec<(usize, MachineRegister)> {
    let operands = call.binding.operand_placements();
    let is_callback_param = |position: usize| {
        call.callbacks.iter().any(|callback| {
            usize::try_from(callback.application.native_ordinal)
                .ok()
                .map(|ordinal| call.binding.operand_for_native_ordinal(ordinal))
                == Some(position)
                && matches!(callback.destination, NativePlace::Parameter(_))
        })
    };
    let mut registers = Vec::with_capacity(operands.len());
    // Emit integer/pointer register arguments before float register arguments
    // so operand numbering matches the ABI order expected by
    // `table_pointer_register_operand` and encoded memory effects.
    for want_float in [false, true] {
        for (position, placement) in operands.iter().enumerate() {
            if (placement.shape.class == ValueClass::Float) != want_float
                || is_callback_param(position)
            {
                continue;
            }
            for location in &placement.locations {
                if let Some(register) = location.direct_register() {
                    registers.push((position, register));
                }
            }
        }
    }
    registers
}

/// The encoded memory effect indexes register operands after ABI ordering.
pub fn table_pointer_register_operand(call: &LegalizedNormalizedForeignCall) -> Option<u16> {
    let table = call.binding.table_operand_index()?;
    let position = foreign_argument_registers(call)
        .iter()
        .position(|(operand, _)| *operand == table)?;
    u16::try_from(position).ok()
}

/// Validates target-neutral table-dispatch preconditions (no callbacks, optional
/// offset ceiling, no ABI location colliding with target scratch registers, and
/// a single 8-byte register base operand) and returns its register and byte offset.
pub fn table_call_base_register(
    record: &crate::SelectedNormalizedForeignCall,
    max_byte_offset: Option<u32>,
    is_scratch: impl Fn(&ValueLocation, bool) -> bool,
) -> Option<(MachineRegister, u32)> {
    let (byte_offset, dispatch_only) = record.call.binding.table_dispatch()?;
    if !record.call.callbacks.is_empty() || max_byte_offset.is_some_and(|limit| byte_offset > limit)
    {
        return None;
    }
    let plan = &record.call.binding.boundary_entry_plan.call;
    if plan
        .parameters
        .iter()
        .flat_map(|parameter| &parameter.locations)
        .any(|location| is_scratch(location, dispatch_only))
        || plan
            .result
            .iter()
            .flat_map(|result| &result.locations)
            .any(|location| {
                matches!(location, ValueLocation::Indirect { .. })
                    && is_scratch(location, dispatch_only)
            })
    {
        return None;
    }
    let operands = record.call.binding.operand_placements();
    let parameter = operands.get(record.call.binding.table_operand_index()?)?;
    let [
        ValueLocation::Register {
            register,
            byte_size: 8,
            value_byte_offset: 0,
        },
    ] = parameter.locations.as_slice()
    else {
        return None;
    };
    Some((*register, byte_offset))
}

/// Verifies operand views/accesses against the instantiated foreign-call row and
/// returns the sole alternative's encoded effects when it matches `alternative`.
pub fn verified_foreign_call_alternative_effects(
    row: &RegisterInstructionConstraint,
    views: &[RegisterViewId],
    accesses: &[RegisterOperandAccess],
    declaration: &crate::MachineEffectDeclaration,
    alternative: crate::MachineAlternativeKey,
) -> Option<crate::MachineEncodedEffects> {
    if views.len() != row.operands.len()
        || accesses.len() != row.operands.len()
        || row
            .operands
            .iter()
            .zip(views.iter().zip(accesses))
            .any(|(operand, (view, access))| {
                operand.fixed_view != Some(*view) || operand.access != *access
            })
    {
        return None;
    }
    let [form] = &*declaration.alternatives else {
        return None;
    };
    (form.key == alternative).then(|| form.encoded.clone())
}

pub fn instantiate_foreign_call_constraint(
    call: &LegalizedNormalizedForeignCall,
    base: &RegisterInstructionConstraint,
    physical: &ValidatedPhysicalRegisterModel,
    fixed_register_view: impl Fn(MachineRegister) -> Option<RegisterViewId>,
) -> Option<RegisterInstructionConstraint> {
    let target = call.binding.native_target()?;
    let expected_family = match call.binding.mechanism {
        NormalizedForeignCallMechanism::FixedActivation(_)
        | NormalizedForeignCallMechanism::Import { .. }
        | NormalizedForeignCallMechanism::CompilerImport { .. }
        | NormalizedForeignCallMechanism::BuildImport { .. }
        | NormalizedForeignCallMechanism::Component { .. }
        | NormalizedForeignCallMechanism::Table { .. } => RegisterConstraintFamily::Call,
        NormalizedForeignCallMechanism::SystemCall(_) => RegisterConstraintFamily::SystemCall,
    };
    if !base.operands.is_empty()
        || base.key.family != expected_family
        || physical.model().architecture != target.architecture
        || !call.binding.has_valid_entry_mechanism()
    {
        return None;
    }
    let plan = &call.binding.boundary_entry_plan;
    let signature = CallSignature::of_placements(&plan.call.parameters, plan.call.result.as_ref());
    let validated = match call.callbacks.first() {
        Some(callback) => validate_boundary_entry_plan_with_callback_materializations(
            plan.clone(),
            &signature,
            &callback.registrar_context,
        ),
        None => calling_conventions::validate_boundary_entry_plan(plan.clone(), &signature),
    }
    .ok()?;
    if validated.plan() != plan || call.callbacks.len() != plan.call.callback_materializations.len()
    {
        return None;
    }

    let mut row = base.clone();
    let mut private_parameters = Vec::new();
    let mut memory_destination = false;
    let pointer_shape = ValueShape::integer(
        u32::try_from(target.pointer_size).ok()?,
        u16::try_from(target.pointer_alignment).ok()?,
    );
    for (callback_index, callback) in call.callbacks.iter().enumerate() {
        let parameter = usize::try_from(callback.application.native_ordinal).ok()?;
        if callback.registrar_boundary_entry_plan != *plan
            || callback.registrar_context != call.callbacks.first()?.registrar_context
            || callback.application.shape != pointer_shape
            || callback.application.placement.shape != callback.application.shape
            || plan.call.parameters.get(parameter) != Some(&callback.application.placement)
            || !plan
                .call
                .callback_materializations
                .iter()
                .any(|materialization| materialization.destination == callback.destination)
            || call.callbacks[..callback_index].iter().any(|previous| {
                previous.destination == callback.destination
                    || previous.placement_index == callback.placement_index
            })
        {
            return None;
        }
        match callback.destination {
            NativePlace::Parameter(identity) => {
                if identity != callback.application.parameter
                    || callback.field_placements.is_some()
                    || private_parameters.contains(&parameter)
                {
                    return None;
                }
                private_parameters.push(parameter);
                match callback.application.placement.locations.as_slice() {
                    [ValueLocation::Register { register, .. }] => {
                        // Callback pointer materialization writes the ABI
                        // parameter register right before the call; it does
                        // not read any incoming value from before the call.
                        row.clobbers.extend(
                            register_view(physical, *register, &fixed_register_view)?
                                .write_units
                                .iter()
                                .copied(),
                        );
                    }
                    [ValueLocation::Stack { .. }] => memory_destination = true,
                    _ => return None,
                }
            }
            NativePlace::Field {
                parameter: identity,
                ..
            } => {
                if identity != callback.application.parameter
                    || callback.field_placements.is_none()
                    || !matches!(
                        callback.application.placement.locations.as_slice(),
                        [ValueLocation::Register { .. }]
                    )
                {
                    return None;
                }
                memory_destination = true;
            }
        }
    }
    if memory_destination {
        let address_scratch = [plan.call.policy.callback_field_scratch()];
        let scratch_registers = if call
            .callbacks
            .iter()
            .any(|callback| callback.field_placements.is_some())
        {
            plan.call.policy.callback_fragment_scratch()
        } else {
            &address_scratch
        };
        for &scratch in scratch_registers {
            if plan.call.parameters.iter().any(|parameter| {
                parameter
                    .locations
                    .iter()
                    .any(|location| location.direct_register() == Some(scratch))
            }) || plan.call.result.as_ref().is_some_and(|result| {
                result.locations.iter().any(|location| {
                    matches!(location,
                ValueLocation::Indirect { pointer: IndirectPointerLocation::Register(register), .. }
                    if *register == scratch)
                })
            }) {
                return None;
            }
            row.clobbers.extend(
                register_view(physical, scratch, &fixed_register_view)?
                    .write_units
                    .iter()
                    .copied(),
            );
        }
    }
    row.clobbers.sort_unstable();
    row.clobbers.dedup();

    for (_, register) in foreign_argument_registers(call) {
        append_operand(
            &mut row,
            register_view(physical, register, &fixed_register_view)?,
            RegisterOperandAccess::Use,
        )?;
    }
    if let Some(result) = &plan.call.result {
        for location in &result.locations {
            let (register, access) = match location {
                ValueLocation::Register { register, .. } => (*register, RegisterOperandAccess::Def),
                ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Register(register),
                    ..
                } => (*register, RegisterOperandAccess::Use),
                ValueLocation::Stack { .. } | ValueLocation::Indirect { .. } => return None,
            };
            append_operand(
                &mut row,
                register_view(physical, register, &fixed_register_view)?,
                access,
            )?;
        }
    }
    Some(row)
}

fn register_view<'physical>(
    physical: &'physical ValidatedPhysicalRegisterModel,
    register: MachineRegister,
    fixed_register_view: &impl Fn(MachineRegister) -> Option<RegisterViewId>,
) -> Option<&'physical RegisterView> {
    let identity = fixed_register_view(register)?;
    physical.model().view(identity)
}

fn append_operand(
    row: &mut RegisterInstructionConstraint,
    view: &RegisterView,
    access: RegisterOperandAccess,
) -> Option<()> {
    row.operands.push(RegisterOperandConstraint {
        operand: u16::try_from(row.operands.len()).ok()?,
        access,
        class: view.class,
        fixed_view: Some(view.id),
        tied_to: None,
        early_clobber: false,
    });
    if access == RegisterOperandAccess::Def {
        // A physical register explicitly written as a `Def` operand is tracked
        // by that operand rather than as an implicit clobber.
        row.clobbers.retain(|unit| !view.write_units.contains(unit));
    }
    Some(())
}
