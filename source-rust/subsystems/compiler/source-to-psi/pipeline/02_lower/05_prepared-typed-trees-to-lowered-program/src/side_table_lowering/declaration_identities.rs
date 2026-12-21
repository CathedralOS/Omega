//! Shared declaration coordinates for Product descriptions and lowered storage.
use application_identity::type_identity::package_declaration_identity;
use language_core::bundled_files::BundledFile;
use source_admission::{SourceFile, SourceOrigin};
use source_symbol_table::source_inputs::SourceMap;
use source_text::SourceSpan;

pub fn source_path<'map>(
    files: &'map SourceMap,
    declared_at: SourceSpan,
    local: &str,
) -> Result<(&'map SourceFile, String), String> {
    let source = files
        .file_at(declared_at)
        .filter(|source| files.source_is_selected(source.source_id))
        .ok_or("member identity lost its selected declaration file")?;
    let path = match source_symbol_table::source_symbols::recognize_bundled_core_file(source) {
        Some(BundledFile::CoreX86_64) => format!("x86_64::{local}"),
        Some(BundledFile::CoreAarch64) => format!("aarch64::{local}"),
        _ if matches!(
            source.origin,
            SourceOrigin::Toolchain | SourceOrigin::ToolchainContract
        ) =>
        {
            local.to_owned()
        }
        _ => {
            let name = files
                .logical_filename(source.source_id)
                .ok_or("member identity lost its logical filename")??;
            format!("{name}::{local}")
        }
    };
    Ok((source, path))
}

pub fn declaration_identity(source: &SourceFile, path: &str) -> Result<String, String> {
    if let Some(package) = source.package_identity {
        return Ok(package_declaration_identity(package, path));
    }
    let prefix = match source.origin {
        SourceOrigin::Toolchain => "toolchain",
        SourceOrigin::ToolchainContract => "toolchain-contract",
        SourceOrigin::ToolchainLibrary => "toolchain-library",
        SourceOrigin::User => return Err("selected declaration has no package identity".into()),
    };
    Ok(format!("{prefix}::{path}"))
}
