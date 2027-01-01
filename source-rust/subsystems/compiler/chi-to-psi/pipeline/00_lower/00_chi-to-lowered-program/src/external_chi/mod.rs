#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

//! External `AdmittedChi` lowering into `chi_internal` and canonical unsealed
//! Terminal Psi (`Elaboration`) with cold `ChiOrigin` diagnostic attribution.

mod bodies;
mod contracts;
pub mod mixed;
pub mod origins;
mod types;

pub use mixed::{
    HOST_PACKAGE_NAME, HostCallee, HostEnvironmentBindings, MixedChiStubBinding,
    SplicedChiMachines, build_receiving_environment_from_extracted,
    splice_admitted_chi_into_extracted,
};
pub use origins::{CHI_ORIGIN_SOURCE_ID, ChiOriginEntry, ChiOriginTable};

use chi::AdmittedChi;
use chi_admission::ReceivingEnvironment;
use semantic_vocabulary::MachineId;
use source_text::SourceSpan;
use terminal_check_tables::Refusal;

use crate::Elaboration;

/// Lowering failure with optional attributed external `ChiOrigin`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternalChiLowerError {
    pub message: Box<str>,
    pub origin: Option<ChiOriginEntry>,
}

impl ExternalChiLowerError {
    pub(crate) fn new(message: impl Into<String>, origin: Option<ChiOriginEntry>) -> Self {
        Self {
            message: message.into().into_boxed_str(),
            origin,
        }
    }

    pub(crate) fn with_span(
        message: impl Into<String>,
        span: Option<SourceSpan>,
        origins: &ChiOriginTable,
    ) -> Self {
        Self {
            message: message.into().into_boxed_str(),
            origin: origins.resolve_optional_span(span).cloned(),
        }
    }

    pub(crate) fn from_refusal(refusal: Refusal, origins: &ChiOriginTable) -> Self {
        Self {
            message: refusal.detail,
            origin: origins.resolve_optional_span(refusal.source_span).cloned(),
        }
    }
}

/// Canonical unsealed `Elaboration` produced from an external `AdmittedChi`,
/// paired with its cold `ChiOriginTable` for Stage 06 diagnostic attribution.
pub struct LoweredExternalChi {
    pub elaboration: Elaboration,
    pub origin_table: ChiOriginTable,
    pub entry: MachineId,
    pub machine_names: Box<[(Box<str>, MachineId)]>,
    pub public_machines: Box<[MachineId]>,
}

/// Lower a sealed external [`AdmittedChi`] against its matching
/// [`ReceivingEnvironment`] through the exact shared `chi-to-lowered-program`
/// elaboration and storage convergence pipeline.
pub fn lower_admitted_chi(
    admitted: &AdmittedChi,
    environment: &ReceivingEnvironment,
) -> Result<LoweredExternalChi, ExternalChiLowerError> {
    bodies::lower_module(admitted, environment)
}
