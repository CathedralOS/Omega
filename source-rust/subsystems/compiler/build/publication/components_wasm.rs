// Publishes Wasm Component (`.wasm`) artifacts alongside their derived `.wit`
// world files and any linked native components.

use std::path::Path;
use std::sync::Arc;

use native_artifact::{
    NativeComponentProduct, NativeComponentPublicationReceipt, PreparedWasmPublication,
    RetainedWasmArtifact, WasmPublicationReceipt,
};
use platform_custody::file_publication::{install_staged_files, stage_exact_bytes};

fn publish_flat_native_files<'file>(
    output_path: &Path,
    output: &[u8],
    target: target::NativeTarget,
    companions: impl IntoIterator<Item = (&'file str, &'file [u8])>,
    components: &'file [Arc<NativeComponentProduct>],
) -> Result<Vec<NativeComponentPublicationReceipt>, String> {
    let receipts = crate::publish_flat_companions(output_path, target, companions, components)?;
    install_staged_files(&[stage_exact_bytes(output_path, output, false)?])?;
    Ok(receipts)
}

pub fn companion_wit_file_name(wasm_file_name: &str) -> String {
    let stem = wasm_file_name
        .strip_suffix(".wasm")
        .unwrap_or(wasm_file_name);
    let mut out = String::with_capacity(stem.len() + 4);
    out.push_str(stem);
    out.push_str(".wit");
    out
}

pub fn companion_wit_entry(artifact: &RetainedWasmArtifact) -> Option<(String, &[u8])> {
    artifact.wit_text().map(|wit| {
        (
            companion_wit_file_name(artifact.file_name()),
            wit.as_bytes(),
        )
    })
}

pub fn publish_wasm_with_companions(
    artifact: &RetainedWasmArtifact,
    components: &[Arc<NativeComponentProduct>],
    build_dir: &Path,
) -> Result<
    (
        WasmPublicationReceipt,
        Vec<NativeComponentPublicationReceipt>,
    ),
    String,
> {
    let publication = PreparedWasmPublication::new(artifact)?;
    std::fs::create_dir_all(build_dir).map_err(|error| {
        format!(
            "failed to create output directory {}: {error}",
            build_dir.display()
        )
    })?;
    let output_path = build_dir.join(artifact.file_name());
    let wit_companion = companion_wit_entry(artifact);
    // Skip `publish_flat_native_files` when there are no linked components or `.wit`
    // text so a standalone `.wasm` output does not emit an empty `omega-components.tsv`.
    let receipts = if components.is_empty() && wit_companion.is_none() {
        let staged = [stage_exact_bytes(
            &output_path,
            artifact.wasm_bytes(),
            false,
        )?];
        install_staged_files(&staged)?;
        Vec::new()
    } else {
        let root_companions = wit_companion
            .as_ref()
            .map(|(wit_name, wit_bytes)| (wit_name.as_str(), *wit_bytes));
        publish_flat_native_files(
            &output_path,
            artifact.wasm_bytes(),
            *artifact.target(),
            root_companions,
            components,
        )?
    };
    let receipt = publication.into_receipt(output_path);
    Ok((receipt, receipts))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn flat_wasm_publication_installs_wasm_binary() {
        let directory = TemporaryDirectory::create("wasm-flat-publication", false).unwrap();
        let output = directory.path().join("program.wasm");
        let wasm_bytes = b"\0asm\x01\0\0\0";
        let target = target::TargetProfile::Wasm32Freestanding.native_target();

        let receipts = publish_flat_native_files(&output, wasm_bytes, target, [], &[]).unwrap();
        assert!(receipts.is_empty());
        assert_eq!(std::fs::read(&output).unwrap(), wasm_bytes);
    }

    use platform_custody::temporary_directory::TemporaryDirectory;

    #[test]
    fn companion_wit_name_replaces_wasm_suffix() {
        assert_eq!(companion_wit_file_name("math.wasm"), "math.wit");
        assert_eq!(companion_wit_file_name("custom_out"), "custom_out.wit");
    }

    #[test]
    fn publishes_component_wasm_and_companion_wit_side_by_side() {
        let dir = TemporaryDirectory::create("wit-companion-pub", false).unwrap();
        let output = dir.path().join("math.wasm");
        let component_bytes = b"\0asm\x0d\x00\x01\x00";
        let wit_bytes =
            b"package omega:math@0.1.0;\n\nworld math {\n  export add: func(p0: s32, p1: s32) -> s32;\n}\n";
        let wit_name = companion_wit_file_name("math.wasm");
        let receipts = publish_flat_native_files(
            &output,
            component_bytes,
            target::TargetProfile::Wasm32WasiP2.native_target(),
            [(wit_name.as_str(), wit_bytes.as_slice())],
            &[],
        )
        .unwrap();
        assert!(receipts.is_empty());
        assert_eq!(std::fs::read(&output).unwrap(), component_bytes);
        assert_eq!(
            std::fs::read(dir.path().join("math.wit")).unwrap(),
            wit_bytes
        );
    }
}
