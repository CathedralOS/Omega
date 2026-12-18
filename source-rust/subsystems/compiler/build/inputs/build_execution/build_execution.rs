// We coordinate a single admitted Build activation's execution inputs, initial
// `BuildPlan` value, filesystem scope, runtime effects, and post-execution
// observation settlement.
//
// During execution, an admitted Build keeps its filesystem observations
// (`BuildFilesystemEffects`) and log bytes inside `CapturedBuildObservations`,
// separate from the published source graph. When `settle` runs at the end of
// the activation, we reject any filesystem access on a machine that had no
// filesystem reachability, reconcile required-output obligations against their
// completion receipts and staged files, extract any declared Product source
// directory from private staging, and return an immutable
// `BuildObservationSummary`.

// Provenance:
// - Entry machine selection: `build_admission.rs`.
// - `BuildPlan` admission, initial value, and setting extraction: `build_value/build_value.rs`.
// - Completed output sets and reuse verification: `completed_outputs/completed_outputs.rs`.
// - Pre-execution inputs and contract projection: `execution_inputs.rs`.
// - Filesystem grants, staging fence, and runtime host: `filesystem_scope/filesystem_scope.rs`.

mod programs;
pub use programs::{
    BuildProgramBinding, BuildProgramInvocation, DEFAULT_PROGRAM_TIMEOUT_MS, ForwardedProgramFiles,
    MAX_PROGRAM_TIMEOUT_MS, ProgramGrant, ProgramLaunchTable, ProgramOutputBacking,
    ProgramOutputSink, ProgramPathPool, remap_logical_program_path,
    validate_logical_directory_path, validate_logical_program_path,
};

mod build_admission;
#[path = "build_value/build_value.rs"]
pub mod build_value;
#[path = "completed_outputs/completed_outputs.rs"]
mod completed_outputs;
mod execution_inputs;
#[path = "filesystem_scope/filesystem_scope.rs"]
mod filesystem_scope;
mod observation_identity;
mod observations;
mod output_custody;
mod restricted_requests;
mod snapshot_request;

pub use build_admission::{
    SelectedBuildMachine, select_build_machine_from_entries,
    select_build_machine_from_side_table_interval,
};
pub use completed_outputs::RetainedBuildOutputs;
pub use execution_inputs::{BuildExecutionContract, BuildExecutionInputs, BuildNetworkInvocation};
pub use filesystem_scope::delegated::{DelegatedFilesystem, MemoryFilesystemTree};
pub use filesystem_scope::preparation::prepare_filesystem_scope;
pub use filesystem_scope::runtime::{
    BuildFileError, BuildFilesystemEffects, BuildFilesystemRuntime,
};
pub use filesystem_scope::runtime_directory::{BuildDirectory, BuildDirectoryMappings};
pub use filesystem_scope::successor_directory::SuccessorDirectory;
pub use filesystem_scope::{
    BUILD_OUTPUT_ROOT_IDENTITY, BUILD_SOURCE_ROOT_IDENTITY, BuildMachineExecutionMode,
    BuildMachineFilesystemAccess, BuildMachineFilesystemScope,
};
pub use observation_identity::BuildObservationIdentity;
pub use observations::*;
pub use platform_custody::directory_mappings::DirectoryAccess;
pub use restricted_requests::{
    BuildNetworkPeer, DatagramAccess, RestrictedBuildBounds, RestrictedBuildGrant,
    RestrictedBuildGrantRoot, RestrictedBuildGrants, RestrictedBuildOperation,
    RestrictedBuildRequest, RestrictedBuildSite, RestrictedBuildSubject, RestrictedProgramLaunch,
};
pub use snapshot_request::{BuildSnapshotCapture, BuildSnapshotRequest};

use build_consent::filesystem_authority::{BuildOutputObligation, BuildOutputReceipt};
use diagnostics::Diagnostic;

fn message<T, E: std::fmt::Display>(result: Result<T, E>) -> Result<T, String> {
    result.map_err(|error| error.to_string())
}

pub struct CapturedBuildObservations<'scope> {
    scope: &'scope BuildMachineFilesystemScope, // Admitted scope; retained effects must match this exact scope.
    filesystem_host_observed: bool,
    filesystem_operation_schema_version: u32,
    filesystem_operation_attempts: Vec<BuildFilesystemOperationAttempt>,
    output_obligations: Vec<BuildOutputObligation>,
    output_receipts: Vec<BuildOutputReceipt>,
    build_log: Vec<u8>, // Recorded at most once per activation.
    filesystem_storage: Vec<build_model::accounting::EvaluationStorageLease>,
    filesystem_effects_retained: bool, // Guards against double-recording runtime effects.
}

impl<'scope> CapturedBuildObservations<'scope> {
    pub fn retain_filesystem_effects(
        &mut self,
        effects: BuildFilesystemEffects,
    ) -> Result<(), Vec<Diagnostic>> {
        if effects.scope != *self.scope {
            return Err(vec![
                Diagnostic::error(
                    "internal compiler error: Build filesystem effects belong to a different scope",
                )
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildExecutionInvalid),
            ]);
        }
        if self.filesystem_effects_retained {
            return Err(vec![
                Diagnostic::error("internal compiler error: Build filesystem effects were recorded more than once")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildExecutionInvalid),
            ]);
        }
        self.filesystem_host_observed = !effects.attempts.is_empty();
        self.filesystem_operation_attempts = effects.attempts;
        self.output_obligations = effects.obligations;
        self.output_receipts = effects.receipts;
        self.filesystem_storage = effects.storage;
        self.filesystem_effects_retained = true;
        Ok(())
    }

    pub fn new(scope: &'scope BuildMachineFilesystemScope) -> Self {
        Self {
            scope,
            filesystem_host_observed: false,
            filesystem_operation_schema_version:
                build_consent::filesystem_authority::FILESYSTEM_OPERATION_ATTEMPT_SCHEMA_VERSION,
            filesystem_operation_attempts: Vec::new(),
            output_obligations: Vec::new(),
            output_receipts: Vec::new(),
            build_log: Vec::new(),
            filesystem_storage: Vec::new(),
            filesystem_effects_retained: false,
        }
    }

    pub fn retain_build_log(&mut self, log: Vec<u8>) -> Result<(), Vec<Diagnostic>> {
        if !self.build_log.is_empty() {
            return Err(vec![
                Diagnostic::error("internal compiler error: Build log was recorded more than once")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildExecutionInvalid),
            ]);
        }
        self.build_log = log;
        Ok(())
    }

    pub fn settle(
        self,
        filesystem_reachable: bool,
        machine_name: &str,
    ) -> Result<BuildObservationSummary, Vec<Diagnostic>> {
        let scope = self.scope;
        let staged_output_tree = scope.staged_output_tree(filesystem_reachable)?;
        if self.filesystem_host_observed && !filesystem_reachable {
            return Err(vec![Diagnostic::error(format!(
                "build-time evaluation of `{machine_name}` accessed the filesystem without permission"
            )).with_refusal_kind(diagnostics::BuildRefusalKind::BuildExecutionInvalid)]);
        }
        let required_output_settlements = output_custody::settle_build_output_obligations(
            &self.output_obligations,
            &self.output_receipts,
            staged_output_tree.as_ref(),
            machine_name,
        )?;
        scope.verify_required_outputs(&required_output_settlements, machine_name)?;
        let product_source_tree = match scope.product_source_directory.as_deref() {
            Some(directory) => {
                let staging = staged_output_tree.as_ref().ok_or_else(|| {
                    vec![Diagnostic::error(
                        "a selected Product source directory requires private activation staging",
                    ).with_refusal_kind(diagnostics::BuildRefusalKind::BuildExecutionInvalid)]
                })?;
                Some(staging.select_directory(directory)?)
            }
            None => None,
        };
        let generated_sources = product_source_tree
            .as_ref()
            .map(|tree| tree.source_files())
            .transpose()?
            .unwrap_or_default();
        Ok(BuildObservationSummary {
            filesystem_host_observed: self.filesystem_host_observed,
            filesystem_operation_schema_version: self.filesystem_operation_schema_version,
            filesystem_operation_attempts: self.filesystem_operation_attempts,
            canonical_source_metadata_identity: scope.canonical_source_metadata_identity(),
            activation: scope.activation(),
            captured_source_inventory: scope.captured_source_inventory(),
            product_source_tree,
            generated_sources,
            required_output_settlements,
            staged_output_tree,
            build_log: self.build_log,
        })
    }
}
