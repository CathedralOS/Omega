//! Stage 15 native artifact handoff: fragment object publication, executable
//! image assembly, physical evidence derivation, and publication receipts.
//!
//! Boundary execution records are imported directly from `machine-code` rather
//! than re-exported through `native-artifact`:
//!
//! ```compile_fail,E0432
//! use native_artifact::BoundaryExecutionRecord;
//! ```
// We own the source-free native artifact handoff from canonical Terminal Psi
// through fragment object publication, executable receiver admission, Direct,
// Dynamic-ELF, Wasm, RISC-V 64, and Alpha image construction, independent
// physical evidence derivation, and self-verifying executable/package
// publication receipts. Our carriers (`NativeArtifact`,
// `DynamicElfNativeArtifact`, `WasmNativeArtifact`, `NativeComponentProduct`,
// `PublishedFragmentObject`, `TerminalRuntimeProvisions`, and
// `ExecutablePublicationReceipt`) bind canonical Terminal bytes to target
// objects, executable images, selected provider plans, and domain-separated
// digest commitments.
//
// `emit_fragment_object` and `publish_fragment_object` prepare independently
// issued `PublishedFunctionObject`s for image composition via `image_emission`,
// verifying hosted receiver or UEFI physical entry bindings before returning a
// `PublishedFragmentObject`. `ProgramImageInput::emit` assembles the image
// from that publication. `NativeImageArchive::publish` binds the emitted image
// to its retained receiver authority. Independent physical evidence checks
// consume the admitted operations and the emitted code.

// We deliberately exclude source syntax, AST handles, and source-derived
// provider-plan arenas from this crate so artifact validation, physical
// evidence replay, and installation receipt checks operate purely on canonical
// Terminal bytes and target emission outputs. Keeping `NativeArtifact`
// separate from `DynamicElfNativeArtifact` (and `PreparedExecutablePublication`
// separate from `PreparedDynamicElfPublication`) prevents dynamically linked
// ELF bytes or unverified emission parts from impersonating self-contained
// installable native artifacts.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub(crate) use ::wire::codec_bytes;
pub(crate) use ::wire::digest_encoder;
mod component_description;
mod component_product;
mod fragment_object_publication;
#[path = "native_artifact/native_artifact.rs"]
mod native_artifact;
mod runtime_image;
pub use runtime_image::RuntimeCodeLayout;
mod package_publication;
#[path = "physical/physical.rs"]
mod physical;
mod publication;
mod runtime_provisions;
pub use component_product::{NativeComponentProduct, NativeComponentPublicationReceipt};

pub use fragment_object_publication::{
    CohortFragmentObject, FragmentObjectProjection, FragmentObjectPublicationRequest,
    PublishedFragmentObject, emit_fragment_object, emit_streamed_fragment_object,
    publish_cohort_fragment_object, publish_fragment_object,
};
pub use image::in_image_directory;
pub use image_emission::NativeForeignAdapterImage;
pub use native_artifact::{
    AlphaTape, AlphaTapeIdentity, CohortImageInput, DynamicElfNativeArtifact,
    DynamicElfNativeArtifactIdentity, EmittedProgramImage, FinishedNativeImage, NativeArtifact,
    NativeArtifactIdentity, NativeArtifactValidationError, NativeImageArchive,
    NativeImageProviders, NativePhysicalEvidenceDerivation, ProgramImageInput,
    RequestedNativeArtifact, RetainedDynamicElfArtifact, RetainedNativeArtifact,
    RetainedNativeArtifactDropRemainder, RetainedWasmArtifact, Riscv64Executable,
    Riscv64ExecutableIdentity, WasmArtifactInput, WasmNativeArtifact, WasmNativeArtifactIdentity,
};
pub(crate) use native_artifact::{
    NativePhysicalEvidenceScope, NativeProviderExecution, NativeSelectedProviderPlan,
    NativeSelectedProviderPlanDigest,
};
pub use package_publication::{
    NativePackagePublicationReceipt, PackagePublicationComponent, apple_executable_leaf,
    publish_apple_application_package, publish_macos_application_package,
};
pub use runtime_provisions::{
    AdmittedRuntimeProgram, TerminalCallableRuntimeProvisions, TerminalRuntimeHostProvision,
    TerminalRuntimeHostProvisions, TerminalRuntimeProvisions, emit_runtime_adapter,
};

pub(crate) use physical::{
    BoundaryInternalCallCustody, BoundaryTraitSettlementRole, CompilerBuiltinResult,
    CompilerBuiltinScalarArgument, NativeByteSpan, NativeCompilerBuiltinCatalogIdentity,
    NativeOptimizationProjection, NativePhysicalChild, NativePhysicalChildParts,
    NativePhysicalEvidence, NativePhysicalOccurrence, NormalizedForeignCallbackRelocation,
    NormalizedForeignCallbackRelocations, OptimizedBoundaryOccurrence, PhysicalChildParent,
    PhysicalRelocationDisposition,
};
pub use publication::{
    DynamicElfPublicationReceipt, ExecutableContainerDigest, ExecutableInstallationEvidenceDigest,
    ExecutablePublicationReceipt, NativePackageEvidenceDigest, NativePublicationEvidenceDigest,
    NativePublicationInputsDigest, PackageComponentDigest, PreparedDynamicElfPublication,
    PreparedExecutablePublication, PreparedWasmPublication, WasmPublicationReceipt,
    executable_container_digest, executable_installation_evidence_digest,
};

pub(crate) fn native_artifact_error(
    context: &str,
    error: impl std::fmt::Display,
) -> Vec<diagnostics::Diagnostic> {
    vec![
        diagnostics::Diagnostic::error(format!("native artifact {context} failed: {error}"))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ObjectPublicationFailed),
    ]
}
