use super::{linear_pipeline, native_stages};
pub(super) const NATIVE_ROOT: &str = native_stages::DRIVER;
pub(super) const PROVIDER_SELECTION_ROOT: &str =
    "source-rust/subsystems/compiler/psi-to-code/verification/provider-correspondence";
pub(super) const RUNTIME_ROOT: &str = "source-rust/subsystems/interpreter/host";
pub(super) const NATIVE_PROVIDER_RUNTIME_ROOT: &str =
    "source-rust/subsystems/interpreter/host/native-worker";

pub(super) const PROVIDER_ADMISSION: &str =
    "source-rust/subsystems/compiler/psi-to-code/verification/provider-admission";
pub(super) const PROVIDER_COHORTS: &str =
    "source-rust/subsystems/compiler/psi-to-code/verification/provider-admission/cohorts";
pub(super) const PROGRAM_ENTRY_CONTRACTS: &str =
    "source-rust/subsystems/compiler/psi-to-code/representations/program-entry-contracts";
pub(super) const TARGET_BOUND_PROGRAM: &str =
    "source-rust/subsystems/compiler/psi-to-code/representations/target-bound-program";
pub(super) const VERIFIED_OPTIMIZATION_INPUT: &str = "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations/verified-optimization-input";
pub(super) const PUBLISHED_RUNTIME_INPUT: &str =
    "source-rust/subsystems/compiler/psi-to-code/verification/runtime-publication";
// Stage 09 binds each framed body after the driver measures every retained handler.
pub(super) const INSTALLATION_BINDING: &str = "source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/entry-planning";

pub(super) const PSI_RECORDS: &str = "source-rust/subsystems/compiler/psi";
pub(super) const PSI_ARTIFACT: &str = "source-rust/subsystems/compiler/psi/artifact";
pub(super) const PSI_EXECUTION_INPUTS: &str =
    "source-rust/subsystems/compiler/psi/execution-inputs";
pub(super) const PSI_SEMANTICS: &str = "source-rust/subsystems/compiler/psi/semantics";
pub(super) const NUMERICS: &str = "source-rust/subsystems/compiler/foundation/numerics";
pub(super) const INTERPRETER: &str = "source-rust/subsystems/interpreter";
// Each of these owners is available to both pipelines. None may call either compiler.
pub(super) const SHARED_PSI: &[&str] = &[PSI_RECORDS, NUMERICS];
pub(super) const PSI_CONSUMERS: &[&str] = &[
    PSI_ARTIFACT,
    PSI_EXECUTION_INPUTS,
    PSI_SEMANTICS,
    INTERPRETER,
];

// The native driver's own package is admitted separately. Runtime consumers
// may read the declared native contracts without gaining the driver entrance.
pub(super) const PERMITTED_OWNERS: &[&str] = &[
    NATIVE_ROOT,
    "source-rust/subsystems/compiler/psi-to-code/pipeline",
    "source-rust/subsystems/compiler/psi-to-code/verification",
    "source-rust/subsystems/compiler/psi-to-code/targets",
    "source-rust/subsystems/compiler/psi-to-code/representations",
    PSI_RECORDS,
    "source-rust/subsystems/compiler/foundation",
    "source-rust/foundation",
    "source-rust/subsystems/compiler/build/model",
    "source-rust/subsystems/compiler/build/build-time",
    "source-rust/subsystems/compiler/build/evaluation/authority",
    "source-rust/subsystems/compiler/build/providers",
    INTERPRETER,
];

pub(super) const SOURCE_COMPILER: &str = "source-rust/subsystems/compiler/source-to-psi";
pub(super) const PACKAGE_MANAGER: &str = "source-rust/subsystems/package-manager";
pub(super) const PRODUCT_COORDINATOR: &str = "source-rust/subsystems/compiler";
#[cfg(test)]
pub(super) const BUILD_COORDINATOR: &str = "source-rust/subsystems/compiler/build";
pub(super) const SOURCE_OPERATIONS: &str = "source-rust/subsystems/source";
pub(super) const CLI_APPLICATION: &str = "source-rust/application";
pub(super) const REVIEW_EVIDENCE: &str = "source-rust/subsystems/package-manager/review/evidence";
#[cfg(test)]
pub(super) const PSI_FACADE: &str = linear_pipeline::SOURCE_DRIVER;
pub(super) const SOURCE_PROVIDER_PUBLICATION: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/published-target-providers";
pub(super) const NATIVE_PROVIDER_DEMAND: &str = "source-rust/subsystems/compiler/psi-to-code/representations/admitted-native-inputs/provider-demand";
pub(super) const FRONTEND_OPERATIONS: &[&str] =
    &[linear_pipeline::FRONTEND[0], linear_pipeline::FRONTEND[1]];
