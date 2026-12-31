// Resolves the bundled `{omega}`, `core`, `build`, and `compiler` toolchain library roots from `toolchain_library`.

use diagnostics::Diagnostic;
use std::path::PathBuf;

pub(crate) fn bundled_omega_root() -> Result<PathBuf, Vec<Diagnostic>> {
    crate::source::toolchain_library::root().map_err(|error| {
        vec![
            Diagnostic::error(error)
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]
    })
}

pub fn bundled_core_root() -> Result<PathBuf, Vec<Diagnostic>> {
    Ok(bundled_omega_root()?.join("core"))
}

pub fn bundled_core_root_canonical() -> Result<PathBuf, Vec<Diagnostic>> {
    crate::source::toolchain_library::core_root().map_err(|error| {
        vec![
            Diagnostic::error(error)
                .with_refusal_kind(diagnostics::BuildRefusalKind::PackageConstructionInvalid),
        ]
    })
}

pub(super) fn bundled_build_root() -> Result<PathBuf, Vec<Diagnostic>> {
    Ok(bundled_omega_root()?.join("build"))
}

pub fn bundled_compiler_root() -> Result<PathBuf, Vec<Diagnostic>> {
    Ok(bundled_omega_root()?.join("compiler"))
}
