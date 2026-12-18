// Validates immediate x86-64 I/O port-write encodings against
// `encode_immediate_port_write` and re-exports their effect metadata.

use super::super::{
    MachineAlternativeKey, RegisterViewId, SelectedInstructionKind, ValidatedPhysicalRegisterModel,
    ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError as Error,
};
pub(crate) use target_x86_64::form_effects::port_write::effects;

pub(in crate::selected_form_encoding) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let SelectedInstructionKind::PortWrite { port, value, .. } = kind else {
        return Err(Error::AlternativeMismatch);
    };
    super::super::request_validation::validate_request(physical, kind, alternative, operands)?;
    if bytes != crate::x86_64_encoding::encode_immediate_port_write(port, value) {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: bytes.to_vec(),
        footprint: super::super::scalar_forms::footprint(kind, alternative, operands),
    })
}
