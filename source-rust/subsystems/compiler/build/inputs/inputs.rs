// `build/inputs` is the single acquisition and custody boundary for
// package-aware compilation. We prepare one canonical set of sources and
// commitments here so Build evaluation, Product compilation, and package
// review all see the same inputs:
// - `package/` validates the package graph, source-root disjointness, and
//   dependency Build handoffs.
// - `source/` captures local trees, assembles selected source units, and
//   commits the exact bytes the compiler consumed.
// - `build_execution/` settles Build filesystem observations, generated
//   sources, and required-output custody.
// - `declarations/` owns the Build return vocabulary and installed prelude.

// Scope boundary: this crate validates, commits, and stores inputs and
// observations, but it does not run the Build interpreter, plan native
// targets, or publish artifacts — those live in the downstream evaluation,
// planning, and publication crates.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "declarations/declarations.rs"]
pub mod build_declarations;
#[path = "../settings/normalized/settings.rs"]
pub mod normalized_build_settings;
#[path = "../settings/optimizations/requests.rs"]
pub mod optimization_requests;

pub use build_consent::source_acquisition::local::resolution_observations::CapturedLocalSource;
pub use source::anonymous_owner::{AnonymousSourceCapture, CompletedAnonymousSource};
#[path = "build_execution/build_execution.rs"]
pub mod build_execution;
use wire::codec_bytes;
mod source;
pub(crate) use ::wire::digest_encoder;
pub use build_execution::*;
pub use source::assembly as source_assembly;
pub use source::assembly::BuildSourceSelection;
pub use source::diagnostic_locations::attribute_diagnostics;
pub use source::source_imports;
pub use source::stdlib_bundle;
pub use source::toolchain_library;
pub use source_compiler::InterpretedProviderSelections;
#[path = "package/package.rs"]
mod package;

pub use crate::build_declarations::BuildDeclarationKind;
pub use build_providers::acceptance::{AcceptedSemanticBinding, AcceptedSemanticBindingRole};
#[doc(hidden)]
pub use package::bundled_record;
pub use package::{
    IndependentComponentDescription, PackageBuildEntries, PackageBuildHandoff,
    PackageCompilationInputError, PackageCompilationInputs, PackageCompilationSourceInputs,
    PackageCompilationTargetInputs, PackageDependencyAcquisition, PackageDependencyBinding,
    PackageDependencyClosure, PackageSourceBinding,
};
pub use source::source_consumption::{
    BuildSourceCustody, CheckedSourceCustody, ConsumedSourceUnit, ConsumedSourceUnitKind,
    PackageCompilationSubject, PackageSourceConsumptionCommitment,
    derive_package_compilation_subject, derive_package_compilation_subject_from_map,
    derive_source_consumption_commitment, toolchain_source_identities,
    toolchain_source_identity_digest,
};
pub(crate) use source::source_snapshot::capture_scoped_source_input;
pub use source::source_snapshot::{
    BuildSourceCaptureObligation, BuildSourceCaptureRequest, capture_package_source_input,
};

pub fn capture_anonymous_compilation_source(
    root_path: &std::path::Path,
) -> Result<CapturedLocalSource, Vec<diagnostics::Diagnostic>> {
    capture_selected_anonymous_compilation_source(
        root_path,
        &BuildSourceCaptureRequest::entire_tree(),
    )
}

pub fn capture_selected_anonymous_compilation_source(
    root_path: &std::path::Path,
    selected: &BuildSourceCaptureRequest,
) -> Result<CapturedLocalSource, Vec<diagnostics::Diagnostic>> {
    let root = if root_path.is_dir() {
        root_path
    } else {
        root_path
            .parent()
            .filter(|path| !path.as_os_str().is_empty())
            .unwrap_or_else(|| std::path::Path::new("."))
    };
    let captured =
        build_consent::source_acquisition::local::operations::capture_selected_local_source_input(
            root,
            build_consent::source_acquisition::LocalSourceLimits::default(),
            selected,
        )
        .map_err(|reason| {
            vec![
                diagnostics::Diagnostic::error(format!(
                    "cannot capture anonymous source: {reason}"
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
            ]
        })?;
    // When the caller passes a single file instead of a directory, capture its
    // parent directory and then verify the entry file actually survived the
    // caller's `selected` inventory filter so nothing is silently omitted.
    if root != root_path
        && !root_path
            .file_name()
            .is_some_and(|entry| captured.tree().is_file(std::path::Path::new(entry)))
    {
        return Err(vec![
            diagnostics::Diagnostic::error(
                "required compilation source is absent from the caller-selected inventory",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
        ]);
    }
    Ok(captured)
}
pub use package::NativeBindingProducer;

/// Release process-level Build source-input and nested-capture memoization tables
/// once Build opening finishes and compilation crosses into Psi.
pub fn clear_build_input_caches() {
    source::source_snapshot::clear_retained_source_input_cache();
    package::clear_compatible_nested_cache();
}
