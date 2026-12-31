//! External admission gate for untrusted Chi modules.
//!
//! Validates builder output and decoded wire modules against the receiving
//! compilation's [`ReceivingEnvironment`] and mints sealed [`chi::AdmittedChi`]
//! only after every structural, identity, typing, secrecy, mutability, SIMD,
//! reach, crash, and ranking rule succeeds.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub mod environment;
pub mod error;
mod validate;

pub use environment::{
    HostMachineDecl, HostMachineSpec, HostNominalDecl, HostParameter, HostRecordField,
    HostRecordSpec, HostSumCase, HostSumSpec, HostType, HostTypeId, ReceivingEnvironment,
};
pub use error::{ChiAdmissionError, ChiAdmissionRule};

use chi::{AdmittedChi, ChiModuleView};

/// Validate an untrusted Chi module against `environment` and mint a sealed,
/// immutable [`AdmittedChi`] if and only if every admission check passes.
pub fn admit_external_chi(
    view: ChiModuleView<'_>,
    environment: &ReceivingEnvironment,
) -> Result<AdmittedChi, ChiAdmissionError> {
    validate::run_admission(view, environment)
}
