//! Capability proving that stage 00 bound a provider demand to an authorized Psi artifact.
#![forbid(unsafe_code)]

#[derive(Clone, Copy, Debug)]
pub struct AdmittedInputsIssuer(());

pub const ADMITTER: AdmittedInputsIssuer = AdmittedInputsIssuer(());
