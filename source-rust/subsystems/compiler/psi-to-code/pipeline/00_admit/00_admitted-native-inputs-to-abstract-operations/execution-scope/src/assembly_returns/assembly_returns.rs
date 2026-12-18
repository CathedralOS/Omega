//! Check the source register containing each scalar assembly result against its calling plan.

// Mechanism (Notes Last Updated: 2026-12-18)
//
// We validate and bind two forms of checked inline-assembly machine exits
// discovered during `execution_scope` reachability:
//   - `bind` (`AssemblyExitConstraint::ScalarReturn`): verifies every exit path
//     agrees on one scalar result register view, evaluates the target's native
//     `CallPlan`, checks that the authored register view matches the exact bit
//     width and write-unit footprint of the plan's direct result register
//     (accounting for sub-register zero-extension on writes like `eax`/`w0`),
//     and delegates edge-by-edge register version binding to `versions::derive`.
//   - `bind_hardware_entry` (`AssemblyExitConstraint::HardwareEntryExit`):
//     enforces x86-64-only applicability, Unit result, no ordinary returns or
//     provider-candidate selection, and exact hardware arrival parameter shapes
//     for 5-qword/6-qword IDT frames (with optional linear opaque ack) and
//     SYSCALL entries (`()` or `(user_rip, user_rflags, user_rsp)`).

// Scope Boundary
//
// We check ABI and hardware-arrival contracts on Psi machines carrying
// `assembly_exit` annotations and emit target-bound plans. Instruction
// selection and register encoding of those plans happen downstream.

mod versions;

use calling_conventions::{
    CallSignature, CallingPolicy, EntryControl, ValueLocation, ValueShape, evaluate_call_plan,
};
use semantic_vocabulary::{IntegerSign, ScalarType};
use terminal_psi::{
    ArrayExtent, AssemblyExitConstraint, AssemblyHardwareEntry, RegisterTargetApplicability,
    StructuralAccess, StructuralMultiplicity, StructuralTypeShape, TerminalMachine,
    TerminalMachineResult, TerminalModule, Terminator,
};

pub(super) fn bind(
    profile: target::TargetProfile,
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<Option<target_bound_program::AssemblyCallingPlan>, String> {
    let mut returns = machine
        .blocks
        .iter()
        .filter_map(|block| match block.assembly_exit {
            Some(AssemblyExitConstraint::ScalarReturn(view)) => Some(view),
            _ => None,
        });
    let Some(view) = returns.next() else {
        return Ok(None);
    };
    if returns.any(|other| other != view) {
        return Err("return paths disagree on the scalar result register".into());
    }
    if module
        .interfaces
        .provider_candidates
        .iter()
        .any(|row| row.candidate == machine.id)
    {
        return Err(
            "an assembly provider return needs the boundary's selected calling plan".into(),
        );
    }
    if !machine.structural_parameters.is_empty() || !machine.entry_claims.is_empty() {
        return Err("this assembly return requires a fixed scalar internal calling plan".into());
    }
    let TerminalMachineResult::Scalar(result) = &machine.result else {
        return Err("assembly register return requires a scalar result".into());
    };
    let parameters = machine
        .parameters
        .iter()
        .map(|param| ValueShape::for_scalar(param.scalar_type))
        .collect::<Option<Vec<_>>>()
        .ok_or("assembly return has a non-scalar native parameter")?;
    let shape =
        ValueShape::for_scalar(result.scalar_type).ok_or("missing assembly result shape")?;
    let target = profile.native_target();
    let plan = evaluate_call_plan(
        CallingPolicy::native_for_target(target),
        &CallSignature {
            parameters,
            result: Some(shape),
        },
    )
    .map_err(|error| format!("cannot evaluate the scalar entry plan: {error:?}"))?;
    let placement = plan.result.as_ref().ok_or("calling plan has no result")?;
    let [
        ValueLocation::Register {
            register,
            value_byte_offset: 0,
            byte_size,
        },
    ] = placement.locations.as_slice()
    else {
        return Err("scalar assembly return needs one direct result register".into());
    };
    if plan.entry_control != EntryControl::CallReturn
        || !plan.ordinary_clobbers.contains(*register)
        || *byte_size != shape.byte_size
        || placement.shape != shape
    {
        return Err("calling plan does not admit writing this entire scalar result".into());
    }
    let env = register_environment::baseline_target_register_environment(target)
        .map_err(|error| format!("invalid register environment: {error:?}"))?;
    let physical = env.physical().model();
    let result_home = env
        .fixed_register_view(*register)
        .and_then(|id| physical.view(id))
        .ok_or("calling plan has no physical result view")?;
    let authored = physical
        .view_named(view.name())
        .ok_or("assembly return has no view on this target")?;
    // A write to eax or w0 also zeroes the high bits of its full register.
    // The entire write must stay in the result register that the plan lets the callee change.
    if u32::from(authored.bits) != shape.byte_size * 8
        || authored.write_units != result_home.units
        || !result_home.units.starts_with(&authored.units)
    {
        return Err(format!(
            "return value is in {}, but the calling plan requires {} ({} bytes)",
            view.name(),
            result_home.name,
            byte_size
        ));
    }
    Ok(Some(target_bound_program::AssemblyCallingPlan {
        machine: machine.id,
        result: view,
        assembly_register_versions: versions::derive(machine, view)?,
        call: plan,
    }))
}

pub(super) fn bind_hardware_entry(
    profile: target::TargetProfile,
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<Option<target_bound_program::AssemblyHardwareEntryPlan>, String> {
    let mut entries = machine
        .blocks
        .iter()
        .filter_map(|block| match block.assembly_exit {
            Some(AssemblyExitConstraint::HardwareEntryExit(entry)) => Some(entry),
            _ => None,
        });
    let Some(entry) = entries.next() else {
        return Ok(None);
    };
    if entries.any(|other| other != entry) {
        return Err("exit paths disagree on the hardware-entry arrival contract".into());
    }
    if profile.native_target().architecture != target::Architecture::X86_64
        || machine.assembly_target_requirement != RegisterTargetApplicability::X86_64
    {
        return Err("exact-control hardware-entry assembly requires an x86-64 target".into());
    }
    if module
        .interfaces
        .provider_candidates
        .iter()
        .any(|row| row.candidate == machine.id)
    {
        return Err(
            "exact-control hardware-entry assembly cannot be selected as an ordinary provider"
                .into(),
        );
    }
    if !machine.entry_claims.is_empty() {
        return Err(
            "exact-control hardware-entry assembly cannot require ordinary entry claims".into(),
        );
    }
    if !matches!(machine.result, TerminalMachineResult::Unit) {
        return Err("exact-control hardware-entry assembly requires a unit result".into());
    }
    for block in &machine.blocks {
        if matches!(
            block.assembly_exit,
            Some(AssemblyExitConstraint::ScalarReturn(_))
        ) {
            return Err(
                "exact-control hardware-entry assembly cannot mix scalar register returns with privilege exits"
                    .into(),
            );
        }
        if matches!(
            block.terminator,
            Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
        ) {
            return Err(
                "exact-control hardware-entry assembly cannot mix ordinary returns with privilege exits"
                    .into(),
            );
        }
        if matches!(block.terminator, Terminator::PrivilegeExit { .. })
            && block.assembly_exit != Some(AssemblyExitConstraint::HardwareEntryExit(entry))
        {
            return Err(
                "every privilege exit in an exact-control hardware-entry machine must carry its arrival contract"
                    .into(),
            );
        }
        if matches!(
            block.assembly_exit,
            Some(AssemblyExitConstraint::HardwareEntryExit(_))
        ) && !matches!(block.terminator, Terminator::PrivilegeExit { .. })
        {
            return Err(
                "exact-control hardware-entry exit requires a privilege-exit terminator".into(),
            );
        }
    }
    let is_u64 = |ty: ScalarType| {
        matches!(
            ty,
            ScalarType::Integer(integer)
                if !integer.is_address()
                    && integer.sign() == IntegerSign::Unsigned
                    && integer.bits() == Some(64)
        )
    };
    let is_u64_fixed_array = |ty: semantic_vocabulary::StructuralTypeId, expected_len: u64| {
        let Some(decl) = module.structural_type(ty) else {
            return false;
        };
        let StructuralTypeShape::FixedArray {
            element,
            length: ArrayExtent::Literal(len),
        } = decl.shape
        else {
            return false;
        };
        len == expected_len
            && module.structural_type(element).is_some_and(|elem| {
                matches!(elem.shape, StructuralTypeShape::PrimitiveScalar(scalar) if is_u64(scalar))
            })
    };
    let is_linear_opaque = |param: &terminal_psi::StructuralParameterDeclaration| {
        param.access == StructuralAccess::Owned
            && param.multiplicity == StructuralMultiplicity::Linear
            && module
                .structural_type(param.structural_type)
                .is_some_and(|decl| matches!(decl.shape, StructuralTypeShape::Opaque))
    };
    match entry {
        AssemblyHardwareEntry::IdtNoErrorCode | AssemblyHardwareEntry::IdtErrorCode => {
            if !machine.parameters.is_empty() {
                return Err(
                    "IDT exact-control hardware-entry assembly cannot take scalar register parameters"
                        .into(),
                );
            }
            let expected_words = entry.idt_frame_words().expect("IDT entry has frame words");
            let mut saw_frame = false;
            let mut saw_ack = false;
            for param in &machine.structural_parameters {
                let is_frame = matches!(
                    param.access,
                    StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                ) && is_u64_fixed_array(param.structural_type, expected_words);
                if is_frame && !saw_frame && !saw_ack {
                    saw_frame = true;
                } else if is_linear_opaque(param) && !saw_ack {
                    saw_ack = true;
                } else {
                    return Err(
                        "IDT exact-control hardware-entry parameter disagrees with its hardware arrival frame"
                            .into(),
                    );
                }
            }
            if entry == AssemblyHardwareEntry::IdtErrorCode && !saw_frame {
                return Err(
                    "6-qword IDT exact-control hardware-entry requires a borrowed `[u64; 6]` arrival frame parameter"
                        .into(),
                );
            }
        }
        AssemblyHardwareEntry::Syscall => {
            if !(machine.parameters.is_empty()
                || (machine.parameters.len() == 3
                    && machine
                        .parameters
                        .iter()
                        .all(|param| is_u64(param.scalar_type))))
            {
                return Err(
                    "SYSCALL exact-control hardware-entry takes either no scalar parameters or `(user_rip: u64, user_rflags: u64, user_rsp: u64)`"
                        .into(),
                );
            }
            if machine.structural_parameters.len() > 1
                || !machine.structural_parameters.iter().all(is_linear_opaque)
            {
                return Err(
                    "SYSCALL exact-control hardware-entry cannot take unmodeled structural parameters"
                        .into(),
                );
            }
        }
    }
    Ok(Some(target_bound_program::AssemblyHardwareEntryPlan {
        machine: machine.id,
        entry,
    }))
}
