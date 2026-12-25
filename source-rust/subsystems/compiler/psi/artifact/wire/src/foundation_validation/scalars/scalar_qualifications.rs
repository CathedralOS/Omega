// Adapts `terminal_semantics::scalar_qualifications::validate` errors into `CodecError`
// variants for receiving wire validation.

pub(crate) fn validate(module: &terminal_psi::TerminalModule) -> Result<(), crate::CodecError> {
    use terminal_semantics::scalar_qualifications::ScalarQualificationError as Error;
    terminal_semantics::scalar_qualifications::validate(module).map_err(|error| match error {
        Error::DeniedEstablishment(_) => crate::CodecError::MalformedStructuralFoundation(
            "a scalar cast lacks both retained membership and an authorized issuer",
        ),
        Error::MalformedStructuralFoundation(detail)
        | Error::MalformedMachine { detail, .. }
        | Error::UnmetInputMembership { detail, .. }
        | Error::NormalResultMembership { detail, .. }
        | Error::UnmetResultMembership { detail, .. } => {
            crate::CodecError::MalformedStructuralFoundation(detail)
        }
        Error::MalformedProposition(error) => crate::CodecError::MalformedProposition(error),
        Error::MalformedScalarReturnFoundation {
            machine,
            domain,
            edge,
            source,
            result,
            reason,
        } => crate::CodecError::MalformedScalarReturnFoundation {
            machine: machine.into(),
            domain: domain.into(),
            edge,
            source,
            result,
            reason: reason.into(),
        },
    })
}
