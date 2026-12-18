// We stage an automatic `build.omg` dependency replacement into a private
// candidate snapshot without mutating the live project checkout.

use std::path::Path;
use std::sync::OnceLock;

use crate::declarations::dependencies::edit::BuildFileReplacement;
use build_consent::source_acquisition::local::staging::{
    StagedLocalSnapshot, stage_selected_local_source_replacement_in_lane,
};
use build_consent::source_acquisition::{
    LocalSourceLimits, SourceRelativePath, SourceResolveError, SourceResolver,
};

pub fn stage_build_dependency_edit(
    replacement: &BuildFileReplacement,
    storage: &SourceResolver,
    limits: LocalSourceLimits,
    selected: Option<&build_consent::source_acquisition::SourceCaptureRequest>,
) -> Result<StagedLocalSnapshot, SourceResolveError> {
    let root = replacement
        .build_path()
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    static BUILD_RELATIVE_PATH: OnceLock<SourceRelativePath> = OnceLock::new();
    let relative_path = BUILD_RELATIVE_PATH.get_or_init(|| {
        SourceRelativePath::parse("build.omg")
            .expect("the compiler build filename is a portable source path")
    });
    // Verify storage path identity both before and after staging so a concurrent
    // swap of the external-local storage directory cannot slip past us.
    storage.verify_path_identity()?;
    let discovered;
    let capture_request = match selected {
        Some(request) => request,
        None => {
            discovered = super::discover_package_command_source_request(
                root,
                Path::new("build.omg"),
                Some(replacement.replacement_source()),
            );
            &discovered
        }
    };
    let result = stage_selected_local_source_replacement_in_lane(
        root,
        relative_path,
        replacement.expected_sha256(),
        replacement.replacement_source().as_bytes(),
        storage.external_local_sources(),
        limits,
        capture_request,
    );
    // Verify storage path identity both before and after staging so a concurrent
    // swap of the external-local storage directory cannot slip past us.
    storage.verify_path_identity()?;
    result
}
