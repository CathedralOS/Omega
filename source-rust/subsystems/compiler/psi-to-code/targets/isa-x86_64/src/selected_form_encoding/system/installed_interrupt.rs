// Encodes and validates fixed-register installed-interrupt CPU state checks,
// task-register commits, and IDT publication selected forms.

use super::super::{
    MachineAlternativeKey, RegisterViewId, SelectedInstructionKind as Kind,
    ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint,
};
pub(crate) use target_x86_64::form_effects::installed_interrupt::{Form, effects};

impl From<crate::X86InstalledTableEncodingError> for Error {
    fn from(error: crate::X86InstalledTableEncodingError) -> Self {
        Self::InstalledTable(std::sync::Arc::new(error))
    }
}

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Form, Error> {
    let form = Form::from_kind(kind).ok_or(Error::AlternativeMismatch)?;
    super::super::request_validation::validate_request(physical, kind, alternative, operands)?;
    // Enforce the exact fixed hardware register assignment because the
    // descriptor-stream emitters hardwire those GPRs directly.
    let expected = form.registers();
    if operands.len() != expected.len() {
        return Err(Error::EncodedFormMismatch);
    }
    for (&id, &want) in operands.iter().zip(expected) {
        let code = super::super::request_validation::resolve_gpr64_code(physical, id)?;
        if code != want {
            return Err(Error::EncodedFormMismatch);
        }
    }
    Ok(form)
}

pub(crate) fn footprint(form: Form, operands: &[RegisterViewId]) -> X86_64SelectedFormFootprint {
    X86_64SelectedFormFootprint {
        register_reads: operands[..form.input_count()].to_vec(),
        register_writes: if form == Form::CpuCheck {
            vec![operands[3]]
        } else {
            Vec::new()
        },
        writes_rflags: form != Form::TablePublication,
        encoded: effects(form),
    }
}

pub(crate) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let form = request(physical, kind, alternative, operands)?;
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let bytes = match kind {
        Kind::InstalledInterruptCpuCheck { gdt_bytes } => {
            crate::encode_x86_64_installed_cpu_state_check(
                crate::X86InstalledCpuStateRegisters::FIXED,
                crate::X86InstalledCpuStateGeometry { gdt_bytes },
            )?
        }
        Kind::InstalledInterruptTaskCommit { gdt_bytes } => {
            crate::encode_x86_64_installed_task_commit(
                crate::X86InstalledTaskCommitRegisters::FIXED,
                crate::X86InstalledCpuStateGeometry { gdt_bytes },
            )?
        }
        Kind::InstalledInterruptTablePublication { table_bytes } => {
            crate::encode_x86_64_installed_table_publication(
                crate::X86InstalledTablePublicationRegisters::FIXED,
                table_bytes,
            )?
        }
        _ => return Err(Error::AlternativeMismatch),
    };
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: footprint(form, operands),
    })
}

pub(crate) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let expected = encode(physical, kind, alternative, operands)?;
    if bytes != expected.bytes() {
        return Err(Error::InstalledTable(std::sync::Arc::new(
            crate::X86InstalledTableEncodingError::ReplayMismatch,
        )));
    }
    Ok(expected)
}
