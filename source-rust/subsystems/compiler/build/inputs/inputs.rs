//! Package-aware compilation uses one set of acquired sources for Build evaluation,
//! Product compilation and package review. `package/package.rs` validates the graph and
//! the products supplied by dependencies. `source/assembly` loads the selected
//! files and `source/source_consumption/source_consumption.rs` records the bytes the compiler read.
//! `build_execution` settles the Build's filesystem work, generated source and
//! outputs. `reuse` identifies equivalent inputs within the running compiler.

#![forbid(unsafe_code)]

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
mod core_artifact_store;
use wire::codec_bytes;
mod source;
pub(crate) use ::wire::digest_encoder;
pub use build_execution::*;
pub use source::assembly as source_assembly;
pub use source::assembly::BuildSourceSelection;
pub use source::diagnostic_locations::attribute_diagnostics;
pub use source::source_imports;
pub use source::toolchain_library;
pub use source_compiler::{InterpretedProviderSelections, flush_pending_core_store_writes};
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
