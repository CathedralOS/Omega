//! Register versions that a checked assembly block must deliver at its exit.

// Support codec and structural validator for `AssemblyExitConstraint` (adjacent
// register handoffs, scalar register returns, and x86-64 hardware entry exits).

use crate::codec_error::{CodecError, malformed};
use crate::wire::{Reader, Writer};
use crate::wire_fields::{Field, Id, List, wire_enum};
use semantic_vocabulary::{IntegerSign, ScalarType, ValueId};
use terminal_psi::{
    ArrayExtent, AsmRegisterView, AssemblyExitConstraint, AssemblyHardwareEntry, Block,
    RegisterTargetApplicability, StructuralAccess, StructuralMultiplicity, StructuralTypeShape,
    TerminalMachine, TerminalMachineResult, TerminalModule, Terminator,
};
use terminal_semantics::MachineScalarIndex;

struct RegisterView;
impl Field<terminal_psi::AsmRegisterView> for RegisterView {
    fn write(writer: &mut Writer, view: &terminal_psi::AsmRegisterView) -> Result<(), CodecError> {
        writer.u8(view.slot());
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<terminal_psi::AsmRegisterView, CodecError> {
        let slot = reader.u8()?;
        terminal_psi::AsmRegisterView::from_scratch_slot(usize::from(slot))
            .ok_or(CodecError::InvalidTag("AsmRegisterView", slot))
    }
}

struct HardwareEntry;
impl Field<AssemblyHardwareEntry> for HardwareEntry {
    fn write(writer: &mut Writer, entry: &AssemblyHardwareEntry) -> Result<(), CodecError> {
        writer.u8(entry.wire_tag());
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<AssemblyHardwareEntry, CodecError> {
        let tag = reader.u8()?;
        AssemblyHardwareEntry::from_wire_tag(tag)
            .ok_or(CodecError::InvalidTag("AssemblyHardwareEntry", tag))
    }
}

wire_enum! {
    AssemblyExit: AssemblyExitConstraint, "AssemblyExitConstraint" {
        1 => Adjacent { target: Id, registers: List<RegisterView> },
        2 => ScalarReturn(view: RegisterView),
        3 => HardwareEntryExit(entry: HardwareEntry),
    }
}

pub(crate) fn validate(
    module: &TerminalModule,
    machine: &TerminalMachine,
    block: &Block,
    scalars: &MachineScalarIndex<'_>,
) -> Result<(), CodecError> {
    let Some(constraint) = &block.assembly_exit else {
        return Ok(());
    };
    match constraint {
        AssemblyExitConstraint::ScalarReturn(view) => {
            let Terminator::Return {
                value,
                cleanup_actions,
                ..
            } = &block.terminator
            else {
                return malformed("assembly register return requires a scalar return terminator");
            };
            if !cleanup_actions.is_empty() {
                return malformed("assembly register return has cleanup actions");
            }
            register_value(machine, block, scalars, *view, *value).map(|_| ())
        }
        AssemblyExitConstraint::Adjacent { target, registers } => {
            let (next, arguments, cleanup) = match &block.terminator {
                Terminator::Jump {
                    target,
                    arguments,
                    cleanup_actions,
                    ..
                } => (*target, arguments, cleanup_actions),
                Terminator::Conditional { when_false, .. } => (
                    when_false.target,
                    &when_false.arguments,
                    &when_false.cleanup_actions,
                ),
                Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. } => {
                    return malformed(
                        "assembly adjacency requires a jump or conditional terminator",
                    );
                }
            };
            if next != *target || next == block.id || !cleanup.is_empty() {
                return malformed(
                    "assembly adjacency does not describe a distinct successor without cleanup",
                );
            }
            let successor =
                machine
                    .block(target)
                    .ok_or(CodecError::MalformedStructuralFoundation(
                        "assembly adjacency names an unknown successor",
                    ))?;
            if registers.len() != arguments.len() || registers.len() != successor.parameters.len() {
                return malformed(
                    "assembly register count differs from the edge arguments or successor parameters",
                );
            }
            if registers.is_empty() {
                return Ok(());
            }
            // The catalog currently models one non-overlapping 32-bit view per GPR.
            let mut seen = [false; language_core::inline_assembly::ASM_SCRATCH_SLOT_COUNT];
            for ((&view, &argument), parameter) in
                registers.iter().zip(arguments).zip(&successor.parameters)
            {
                if std::mem::replace(&mut seen[usize::from(view.slot())], true) {
                    return malformed("assembly edge binds a register more than once");
                }
                if register_value(machine, block, scalars, view, argument)? != parameter.scalar_type
                {
                    return malformed(
                        "assembly register value differs from its successor parameter type",
                    );
                }
            }
            Ok(())
        }
        AssemblyExitConstraint::HardwareEntryExit(entry) => {
            validate_hardware_entry(module, machine, block, *entry)
        }
    }
}

fn is_u64_fixed_array(
    module: &TerminalModule,
    structural_type: semantic_vocabulary::StructuralTypeId,
    expected_len: u64,
) -> bool {
    let Some(decl) = module.structural_type(structural_type) else {
        return false;
    };
    let StructuralTypeShape::FixedArray {
        element,
        length: ArrayExtent::Literal(len),
    } = decl.shape
    else {
        return false;
    };
    if len != expected_len {
        return false;
    }
    module.structural_type(element).is_some_and(|elem| {
        matches!(
            elem.shape,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
                if !integer.is_address()
                    && integer.sign() == IntegerSign::Unsigned
                    && integer.bits() == Some(64)
        )
    })
}

// Enforces that hardware-entry blocks use `PrivilegeExit`, target x86-64,
// return unit, never mix ordinary returns in the same machine, and declare only
// the arrival-frame/linear-opaque parameters matching the IDT or SYSCALL ABI.
fn validate_hardware_entry(
    module: &TerminalModule,
    machine: &TerminalMachine,
    block: &Block,
    entry: AssemblyHardwareEntry,
) -> Result<(), CodecError> {
    if !matches!(block.terminator, Terminator::PrivilegeExit { .. }) {
        return malformed("exact-control hardware-entry exit requires a privilege-exit terminator");
    }
    if machine.assembly_target_requirement != RegisterTargetApplicability::X86_64 {
        return malformed("exact-control hardware-entry assembly requires the x86-64 target");
    }
    if !matches!(machine.result, TerminalMachineResult::Unit) {
        return malformed("exact-control hardware-entry assembly requires a unit result");
    }
    for other in &machine.blocks {
        if matches!(
            other.terminator,
            Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
        ) {
            return malformed(
                "exact-control hardware-entry assembly cannot mix ordinary returns with privilege exits",
            );
        }
        if let Some(AssemblyExitConstraint::HardwareEntryExit(other_entry)) = other.assembly_exit
            && other_entry != entry
        {
            return malformed(
                "exact-control hardware-entry exits disagree on the hardware arrival frame",
            );
        }
    }
    let is_u64_scalar = |ty: ScalarType| {
        matches!(
            ty,
            ScalarType::Integer(integer)
                if !integer.is_address()
                    && integer.sign() == IntegerSign::Unsigned
                    && integer.bits() == Some(64)
        )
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
                return malformed(
                    "IDT exact-control hardware-entry assembly cannot take scalar register parameters",
                );
            }
            if machine.structural_parameters.len() > 2 {
                return malformed(
                    "IDT exact-control hardware-entry parameter disagrees with its hardware arrival frame",
                );
            }
            let expected_words = entry.idt_frame_words().expect("IDT entry has frame words");
            let mut saw_frame = false;
            let mut saw_ack = false;
            for param in &machine.structural_parameters {
                if !saw_frame
                    && !saw_ack
                    && matches!(
                        param.access,
                        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                    )
                    && is_u64_fixed_array(module, param.structural_type, expected_words)
                {
                    saw_frame = true;
                } else if !saw_ack && is_linear_opaque(param) {
                    saw_ack = true;
                } else {
                    return malformed(
                        "IDT exact-control hardware-entry parameter disagrees with its hardware arrival frame",
                    );
                }
            }
            if entry == AssemblyHardwareEntry::IdtErrorCode && !saw_frame {
                return malformed(
                    "6-qword IDT exact-control hardware-entry requires a borrowed `[u64; 6]` arrival frame parameter",
                );
            }
        }
        AssemblyHardwareEntry::Syscall => {
            if !(machine.parameters.is_empty()
                || (machine.parameters.len() == 3
                    && machine
                        .parameters
                        .iter()
                        .all(|param| is_u64_scalar(param.scalar_type))))
            {
                return malformed(
                    "SYSCALL exact-control hardware-entry takes either no scalar parameters or `(user_rip: u64, user_rflags: u64, user_rsp: u64)`",
                );
            }
            if machine.structural_parameters.len() > 1
                || !machine.structural_parameters.iter().all(is_linear_opaque)
            {
                return malformed(
                    "SYSCALL exact-control hardware-entry cannot take unmodeled structural parameters",
                );
            }
        }
    }
    Ok(())
}

fn register_value(
    machine: &TerminalMachine,
    block: &Block,
    scalars: &MachineScalarIndex<'_>,
    view: AsmRegisterView,
    value: ValueId,
) -> Result<ScalarType, CodecError> {
    if machine.assembly_target_requirement != view.target() {
        return malformed(
            "assembly register does not belong to the machine's required architecture",
        );
    }
    match scalars.scalar_type_at_block_end(value, block.id) {
        Some(ty @ ScalarType::Integer(integer))
            if !integer.is_address() && integer.bits() == Some(32) =>
        {
            Ok(ty)
        }
        _ => malformed("assembly register requires a live 32-bit integer value at the block exit"),
    }
}

#[cfg(test)]
mod tests;
