//! Provider demand bound by stage 00 to the exact authorized Psi artifact.
#![forbid(unsafe_code)]

use admitted_native_inputs_issuer::AdmittedInputsIssuer;
use provider_demand::{IssuedProviderDemand, ProviderDemandInputs};
use psi_authorization::AdmittedTerminalArtifact;

/// Stage 01 consumes the demand together with the artifact authorization checked in stage 00.
///
/// Outside stage 00, callers cannot forge an admitted demand without the issuer capability:
/// ```compile_fail,E0308
/// fn forge(
///     demand: provider_demand::IssuedProviderDemand<()>,
///     authorization: psi_authorization::AdmittedTerminalArtifact,
/// ) -> admitted_native_inputs::AdmittedProviderDemand<()> {
///     admitted_native_inputs::AdmittedProviderDemand::from_admitted((), demand, authorization)
/// }
/// ```
pub struct AdmittedProviderDemand<Publisher> {
    demand: IssuedProviderDemand<Publisher>,
    authorization: AdmittedTerminalArtifact,
}

impl<Publisher> AdmittedProviderDemand<Publisher> {
    pub fn from_admitted(
        _issuer: AdmittedInputsIssuer,
        demand: IssuedProviderDemand<Publisher>,
        authorization: AdmittedTerminalArtifact,
    ) -> Self {
        Self {
            demand,
            authorization,
        }
    }

    pub fn inputs(&self) -> &ProviderDemandInputs {
        self.demand.inputs()
    }

    pub fn into_parts(self) -> (IssuedProviderDemand<Publisher>, AdmittedTerminalArtifact) {
        (self.demand, self.authorization)
    }
}
