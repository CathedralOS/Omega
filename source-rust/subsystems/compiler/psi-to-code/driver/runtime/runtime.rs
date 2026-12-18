//! Capture the admitted host and callable provisions for the Terminal interpreter.
//! Foreign ABI adapters use the target calling contract recorded with each admission.

// Mechanism (Notes Last Updated: 2026-12-18)
//
// Both the Psi interpreter (`driver::admit_runtime`) and native image emission
// need host/runtime provisions for admitted foreign calls:
//   1. `plan_host_provisions` and `plan_root_provisions` admit the host and
//      entry runtime metadata from `published_runtime_input`, then map each
//      `AdmittedRuntimeForeignCall` into a `NativeForeignAdapterRequest`
//      carrying the target calling contract, normalized locator, and
//      application commitment.
//   2. `foreign_adapters` later compiles each request through entry planning,
//      binding, encoding, and publication into a `ForeignAdapterObject`.
//
// Splitting request capture from adapter compilation lets contained Psi
// programs and non-adapter targets (Alpha, RISC-V 64) map adapter slots to
// boundary-local errors without running native codegen.

// Scope Boundary
//
// We capture and compile auxiliary runtime provisions and foreign ABI adapters
// for admitted calls. We never authorize foreign bindings or execute adapters.

pub(crate) mod foreign_adapters;

use published_runtime_input::AdmittedRuntimeInput;
use published_runtime_input::runtime_provisions::AdmittedRuntimeForeignCall;
pub use published_runtime_input::runtime_provisions::{
    NativeBindingRuntimeInputs, NativeRuntimePlan, TerminalCallableRuntimeProvisions,
    TerminalRuntimeHostProvision, TerminalRuntimeHostProvisions,
};
use target_bound_proposal::NativeProgramEntrySettlement;

/// An admitted auxiliary native root. Capturing runtime metadata records this
/// request; the native compiler plans and encodes it before publishing provisions.
#[derive(Debug, Clone)]
pub struct NativeForeignAdapterRequest {
    bridge: calling_conventions::NativeForeignBridgeRequest, // Target ABI and scalar parameter layout for the bridge thunk.
    locator: target::NormalizedForeignLocator,
    application: [u8; 32], // 32-byte commitment tying the adapter to its admitted call application.
}

impl NativeForeignAdapterRequest {
    #[cfg(feature = "test-support")]
    pub(crate) fn for_test(
        bridge: calling_conventions::NativeForeignBridgeRequest,
        locator: target::NormalizedForeignLocator,
        application: [u8; 32],
    ) -> Self {
        Self {
            bridge,
            locator,
            application,
        }
    }

    pub fn into_parts(
        self,
    ) -> (
        calling_conventions::NativeForeignBridgeRequest,
        target::NormalizedForeignLocator,
        [u8; 32],
    ) {
        (self.bridge, self.locator, self.application)
    }
}

fn plan_adapter(call: AdmittedRuntimeForeignCall) -> Result<NativeForeignAdapterRequest, String> {
    let (formal_count, formals, application, locator) = call.into_parts();
    let scalar_parameters = application.foreign_scalar_parameters(formal_count, &formals)?;
    Ok(NativeForeignAdapterRequest {
        bridge: calling_conventions::NativeForeignBridgeRequest {
            target: application.target,
            foreign: application.plan,
            scalar_parameters,
        },
        locator,
        application: application.commitment,
    })
}

pub fn plan_host_provisions(
    installation: Option<&psi_provider_selections::AdmittedProviderSelections>,
    host: Vec<TerminalRuntimeHostProvision>,
    input: AdmittedRuntimeInput<'_>,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    external_bindings: &[calling_conventions::ExternalBindingRow],
    native: NativeBindingRuntimeInputs<'_>,
) -> Result<TerminalRuntimeHostProvisions<NativeForeignAdapterRequest>, String> {
    let admitted = TerminalRuntimeHostProvisions::admit(
        installation,
        host,
        input,
        selected,
        external_bindings,
        native,
    )?;
    Ok(admitted.map_adapters(plan_adapter))
}

pub fn plan_root_provisions(
    program_entry: NativeProgramEntrySettlement<'_>,
    input: AdmittedRuntimeInput<'_>,
    installation: Option<&psi_provider_selections::AdmittedProviderSelections>,
    host: Vec<TerminalRuntimeHostProvision>,
    execution: &target_bound_program::PreparedNativeExecution,
    native: NativeBindingRuntimeInputs<'_>,
) -> Result<NativeRuntimePlan<NativeForeignAdapterRequest>, String> {
    let admitted = NativeRuntimePlan::admit(
        program_entry,
        input,
        installation,
        host,
        execution.checked_providers(),
        execution.external_bindings(),
        native,
    )?;
    Ok(admitted.map_adapters(plan_adapter))
}
