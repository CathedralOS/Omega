// Mechanism:
// This module owns canonical calling signatures, validated ABI plans, and compiler-run Terminal
// calling-policy execution. `CanonicalCallingSignature::materialize` (`terminal_signature`)
// projects a Terminal declaration, target storage geometry, inline callback layouts
// (`callback_layouts`), and opaque occurrences (`opaque_representations`, `boundary_signatures`)
// into a `CallingPolicySignature`. `policy_signature` encodes that signature into fixed-capacity
// `BuildTimeValue` arrays and validates returned plans. `CallingProgram` (`calling_program`) and
// `execution` evaluate authored Terminal policies in `terminal_interpreter` under a 100,000-unit
// work budget, closing scalar dependencies via `scalar_completion::complete_calling_scalar_inputs`
// and decoding results with `build_time_decoding`. Declarations with no custom policy fall through
// `plan_computation` to the target's default ABI. `selected_policies` and `selected_application`
// cache per-signature evaluations and join settled plans to native bindings and component/callback
// boundaries.
//
// Scope boundary:
// We operate only on canonical Terminal declarations and admitted policies. The old source
// request/review preparation and its checked-owner correspondence have been removed; these data
// contracts do not supply a replacement source-plan producer, and a missing or failed selected
// custom policy never silently falls back to a default ABI.

#[path = "signatures/boundary_signatures.rs"]
mod boundary_signatures;
#[path = "execution/build_time_decoding.rs"]
mod build_time_decoding;
#[path = "signatures/callback_layouts.rs"]
mod callback_layouts;
#[path = "selection/calling_program.rs"]
mod calling_program;
#[path = "execution/execution.rs"]
mod execution;
#[path = "selection/opaque_representations.rs"]
mod opaque_representations;
#[path = "execution/plan_computation.rs"]
mod plan_computation;
#[path = "signatures/policy_signature.rs"]
mod policy_signature;
#[path = "selection/selected_application.rs"]
mod selected_application;
#[path = "selection/selected_policies.rs"]
mod selected_policies;
pub(crate) use selected_policies::{SelectedPolicies, refuse_at_calling_declaration};
#[path = "signatures/terminal_signature.rs"]
mod terminal_signature;
#[path = "values/values.rs"]
mod values;

pub use build_time_decoding::decode_boundary_plan_result;
pub use calling_program::CallingProgram;
pub use policy_signature::CallingPolicySignature;
pub use policy_signature::{encode_calling_policy_signature, validate_calling_policy_result};
pub use scalar_completion::{CallingScalarScope, complete_calling_scalar_inputs};
pub(crate) use selected_application::{
    NativeCallingResults, callback_inbound_calling_application, component_calling_application,
    native_calling_results,
};
pub use terminal_signature::CanonicalCallingSignature;

use build_model::accounting::EvaluationInvocationAccount;
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::TargetMachineCallable;

pub type TerminalCallingPolicyAdmission = build_model::admission::AdmittedCompilerEvaluation;

pub struct TerminalCallingPolicyInvocation<'input> {
    pub artifact: &'input CanonicalTerminalArtifact,
    /// The artifact's callable projection for the admission's providers,
    /// shared by every policy evaluated under them.
    pub analysis: &'input terminal_interpreter::TerminalCallableAnalysis<'input, 'input>,
    pub entry: TargetMachineCallable,
    pub target: target::TargetProfile,
    pub signature: &'input CallingPolicySignature,
    pub account: EvaluationInvocationAccount,
    pub admission: TerminalCallingPolicyAdmission,
}

pub(super) mod scalar_completion {
    use build_model::work::EvaluationWorkMeter;
    use psi_provider_selections::AdmittedProviderSelections;
    use psi_scalar_applications::CallingAbiStorageDemand;
    use psi_scalar_applications::{
        AdmittedScalarApplications, ScalarApplicationClosure, ScalarApplicationObservations,
    };
    use semantic_vocabulary::ScalarAddressModel;
    use semantic_vocabulary::ScalarApplicationId;
    use terminal_codec::CanonicalTerminalArtifact;

    pub enum CallingScalarScope<'request> {
        Invocation {
            declaration: terminal_psi::ProofDeclarationId,
            applications: &'request [ScalarApplicationId],
        },
        AbiStorage(&'request CallingAbiStorageDemand),
    }

    pub fn complete_calling_scalar_inputs(
        artifact: &CanonicalTerminalArtifact,
        primary: target::TargetProfile,
        request: CallingScalarScope<'_>,
        providers: &AdmittedProviderSelections,
        meter: &mut EvaluationWorkMeter,
    ) -> Result<AdmittedScalarApplications, String> {
        let (mut closure, requested) = match &request {
            CallingScalarScope::Invocation {
                declaration,
                applications,
            } => (
                ScalarApplicationClosure::for_invocation(
                    artifact.view(),
                    primary.target_name(),
                    &[*declaration],
                ),
                *applications,
            ),
            CallingScalarScope::AbiStorage(demand) => (
                ScalarApplicationClosure::for_abi_storage(artifact.view(), demand)?,
                demand.applications(),
            ),
        };
        let scopes = closure
            .scopes()
            .map(|scope| {
                scope
                    .map(str::to_owned)
                    .ok_or("calling scalar scope has no deployment selection")
            })
            .collect::<Result<Vec<_>, _>>()?;
        for scope in scopes {
            let profile = target::TargetProfile::from_canonical_target_name(&scope)
                .map_err(|error| error.message)?;
            let selected = psi_target_layouts::terminal_target_context(artifact.view(), &scope);
            let facts = profile
                .layout_target_facts()
                .ok_or("calling scalar target has no immutable layout catalogue")?;
            let observations =
                ScalarApplicationObservations::new(artifact.view(), &selected, providers, &facts)?
                    .with_target_carriers(
                        profile
                            .native_realization()
                            .map(runtime_abi::target_carrier_layout),
                    )?;
            let mut observations = match &request {
                CallingScalarScope::Invocation { declaration, .. } => {
                    observations.with_invocation_roots(&[*declaration])?
                }
                CallingScalarScope::AbiStorage(demand) => observations.with_abi_storage(demand)?,
            };
            let demand = if scope == primary.target_name() {
                requested
            } else {
                &[]
            };
            let address_model =
                target::TargetSemantics::close_address_model(profile).map(|model| {
                    ScalarAddressModel {
                        target: std::sync::Arc::from(scope.as_str()),
                        carrier: model.carrier(),
                        semantics_version: model.semantics_version(),
                        commitment: model.commitment(),
                    }
                });
            let conditions = build_time_evaluation::scalars::evaluate_scalar_applications(
                &mut observations,
                primary.target_name(),
                demand,
                address_model.as_ref(),
                meter,
            )
            .map_err(|error| format!("calling scalar conditions: {error}"))?;
            closure.close_scope(observations, conditions, Ok(address_model))?;
        }
        closure.finish()
    }
}
