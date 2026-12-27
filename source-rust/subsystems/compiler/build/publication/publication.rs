// File publication installs finished Psi, native executable, dynamic ELF, Alpha
// tape, Wasm, and linked component files into a build directory and returns
// receipts bound to the exact installed bytes.
//
// For flat native outputs (`publish_flat_native_files`), we verify each linked
// component's bytes against its product record, deduplicate shared component
// locators so two receivers referencing the same export write one file while
// keeping separate receipts, generate `omega-components.tsv` and
// `omega-symbols.tsv`, and check all
// root and component companion images for filename collisions or byte
// disagreements. Every file is staged first (`stage_exact_bytes`) and installed
// together (`install_staged_files`) so a conflict or I/O error leaves prior
// installed files intact. Receipts are issued only after installation succeeds.
// macOS GUI executables take the `.app` package route (`publish_macos_application_package`)
// instead of flat file layout.

// Scope boundary: this module does not acquire build-directory locks (see
// `output_directory.rs`) or re-run build-stage admission; callers own the
// retained product and directory occupancy. macOS `.app` v1 bundles refuse
// linked companion components rather than inventing an ad-hoc bundle layout.

// Provenance: unit tests for flat companion deduplication, conflict
// preservation, and spilled Psi reload live at the bottom of this file;
// `.app` package consistency tests live in `output/package_path_tests.rs`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod alpha;
use alpha::publish_alpha_tape;
mod components_wasm;
mod output;
pub mod output_directory;

pub use native_artifact::{
    AdmittedRuntimeProgram, ExecutableContainerDigest, ExecutableInstallationEvidenceDigest,
    ExecutablePublicationReceipt, FinishedNativeImage, NativeForeignAdapterImage,
    NativePackagePublicationReceipt, NativePublicationEvidenceDigest,
    NativePublicationInputsDigest, PackagePublicationComponent, RetainedDynamicElfArtifact,
    RetainedNativeArtifact, RetainedWasmArtifact, TerminalRuntimeHostProvision,
    TerminalRuntimeProvisions, executable_installation_evidence_digest,
};
use native_artifact::{
    DynamicElfPublicationReceipt, NativeComponentProduct, NativeComponentPublicationReceipt,
    PreparedDynamicElfPublication, PreparedExecutablePublication, WasmPublicationReceipt,
    publish_apple_application_package,
};
pub use output::{
    CompileOutputKind, CompletedProduct, LoadedPsiProgram, RetainedNativeProgram,
    RetainedNativeProgramIdentity, RetainedPsiProgram, SpilledPsiProgram,
};
use platform_custody::file_publication::{
    install_staged_files, publish_exact_file_sections, stage_exact_bytes,
};
use std::path::Path;
use std::sync::Arc;

fn publish_psi(
    root: &Path,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    build_dir: &Path,
) -> Result<(), String> {
    let stem = root
        .file_stem()
        .and_then(|stem| stem.to_str())
        .filter(|stem| !stem.is_empty())
        .ok_or_else(|| "terminal publication requires a named root file".to_owned())?;
    std::fs::create_dir_all(build_dir).map_err(|error| {
        format!(
            "failed to create output directory {}: {error}",
            build_dir.display()
        )
    })?;
    artifact
        .closed_module()
        .try_semantic_bytes()
        .map_err(|error| format!("cannot encode Psi for publication: {error}"))?;
    let psi_path = build_dir.join(format!("{stem}.psi"));
    artifact
        .with_encoded_sections(|sections| publish_exact_file_sections(&psi_path, sections, false))
}

struct ExecutableProduct<'a> {
    artifact: &'a RetainedNativeArtifact, // Retained executable image and its target metadata.
    components: &'a [Arc<NativeComponentProduct>], // Linked native components to publish beside a flat executable.
    intent: Option<target::HostedApplicationIntent>, // Selects `.app` bundle layout on macOS when `Gui`.
    name: Option<&'a str>, // Authored application name; required for macOS GUI `.app` packages.
    identifier: Option<&'a target::ApplicationIdentifier>, // Authored bundle identifier; required for macOS GUI `.app` packages.
}

struct PublishedExecutable {
    receipt: ExecutablePublicationReceipt, // Receipt bound to the installed primary executable bytes.
    package: Option<NativePackagePublicationReceipt>, // Present only for macOS `.app` package publications.
    components: Vec<NativeComponentPublicationReceipt>, // Per-receiver receipts for linked components installed alongside flat outputs.
}

fn publish_executable(
    product: ExecutableProduct<'_>,
    build_dir: &Path,
) -> Result<PublishedExecutable, String> {
    let ExecutableProduct {
        artifact,
        components,
        intent,
        name,
        identifier,
    } = product;
    let publication = PreparedExecutablePublication::new(artifact)?;
    let output = artifact.image().output();

    std::fs::create_dir_all(build_dir).map_err(|error| {
        format!(
            "failed to create output directory {}: {error}",
            build_dir.display()
        )
    })?;

    let macho_platform = artifact
        .object()
        .profile()
        .and_then(target::TargetProfile::macho_platform);
    let package_platform = match macho_platform {
        Some(target::MachoPlatform::Macos)
            if matches!(intent, Some(target::HostedApplicationIntent::Gui)) =>
        {
            Some(target::MachoPlatform::Macos)
        }
        Some(platform @ (target::MachoPlatform::Ios | target::MachoPlatform::IosSimulator))
            if intent.is_some() && output.format.as_ref() != "macho-dylib" =>
        {
            Some(platform)
        }
        _ => None,
    };
    let container_digest = publication.container_digest();
    if package_platform.is_some() && !components.is_empty() {
        return Err("Apple app v1 output only allows its executable and plist; companion components require a separate package".into());
    }
    let mut component_receipts = Vec::new();
    let mut package_publication = None;
    let symbol_map = artifact.machine_symbol_map_tsv();
    let output_path = if let Some(package_platform) = package_platform {
        let application_name = name.ok_or_else(|| {
            "Apple application package publication requires the retained authored application name"
                .to_owned()
        })?;
        let application_identifier = identifier.ok_or_else(|| {
            "Apple application package publication requires the retained authored application identifier"
                .to_owned()
        })?;
        let receipt = publish_apple_application_package(
            package_platform,
            build_dir,
            application_name,
            application_identifier,
            &output.bytes,
            container_digest,
        )?;
        let output_path = receipt.inner_executable_path().ok_or_else(|| {
            "Apple package publication produced no inner executable component".to_owned()
        })?;
        // Keep the `.app` bundle strictly limited to its executable and plist;
        // write the profiling symbol map beside the bundle in `build_dir`.
        let staged_symbol_map = stage_exact_bytes(
            &build_dir.join("omega-symbols.tsv"),
            symbol_map.as_bytes(),
            false,
        )?;
        install_staged_files(&[staged_symbol_map])?;
        package_publication = Some(receipt);
        output_path
    } else {
        let output_path = build_dir.join(output.file_name.as_ref());
        component_receipts = publish_flat_native_files(
            &output_path,
            &output.bytes,
            artifact.target(),
            artifact
                .image()
                .companion_images()
                .iter()
                .map(|file| (file.filename(), file.contents()))
                .chain(std::iter::once((
                    "omega-symbols.tsv",
                    symbol_map.as_bytes(),
                ))),
            components,
        )?;
        output_path
    };

    let receipt = publication.into_receipt(output_path)?;
    Ok(PublishedExecutable {
        receipt,
        package: package_publication,
        components: component_receipts,
    })
}

fn publish_riscv64(
    artifact: &native_artifact::Riscv64Executable,
    build_dir: &Path,
) -> Result<std::path::PathBuf, String> {
    artifact.validate().map_err(|error| error.message)?;
    std::fs::create_dir_all(build_dir).map_err(|error| {
        format!(
            "failed to create output directory {}: {error}",
            build_dir.display()
        )
    })?;
    let path = build_dir.join(artifact.file_name());
    publish_flat_native_files(
        &path,
        artifact.bytes(),
        target::NativeTarget::linux_riscv64(),
        [],
        &[],
    )?;
    Ok(path)
}

fn publish_dynamic_elf(
    artifact: &RetainedDynamicElfArtifact,
    components: &[Arc<NativeComponentProduct>],
    build_dir: &Path,
) -> Result<
    (
        DynamicElfPublicationReceipt,
        Vec<NativeComponentPublicationReceipt>,
    ),
    String,
> {
    let publication = PreparedDynamicElfPublication::new(artifact)?;
    let output = artifact.image().output();
    std::fs::create_dir_all(build_dir).map_err(|error| {
        format!(
            "failed to create output directory {}: {error}",
            build_dir.display()
        )
    })?;
    let output_path = build_dir.join(output.file_name.as_ref());
    let symbol_map = artifact.machine_symbol_map_tsv();
    let receipts = publish_flat_native_files(
        &output_path,
        &output.bytes,
        artifact.target(),
        std::iter::once(("omega-symbols.tsv", symbol_map.as_bytes())),
        components,
    )?;
    let receipt = publication.into_receipt(output_path);
    Ok((receipt, receipts))
}

fn publish_wasm(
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
    components_wasm::publish_wasm_with_companions(artifact, components, build_dir)
}

fn publish_flat_native_files<'file>(
    output_path: &Path,
    output: &[u8],
    target: target::NativeTarget,
    root_companions: impl IntoIterator<Item = (&'file str, &'file [u8])>,
    components: &'file [Arc<NativeComponentProduct>],
) -> Result<Vec<native_artifact::NativeComponentPublicationReceipt>, String> {
    let directory = output_path
        .parent()
        .ok_or("native process root has no directory")?;
    let mut staged = Vec::with_capacity(components.len() + 2);
    let mut paths = Vec::with_capacity(components.len());
    const EXPORT_INDEX_HEADER: &str = "omega-native-components-v1\n";
    let mut export_index = String::with_capacity(EXPORT_INDEX_HEADER.len() + components.len() * 64);
    export_index.push_str(EXPORT_INDEX_HEADER);
    for (index, component) in components.iter().enumerate() {
        if component.locator().target().native_target() != target {
            return Err("component file target differs from its selected process root".into());
        }
        let path = directory.join(component.locator().image_filename());
        component
            .verify_contents(component.image().image().contents())
            .map_err(str::to_owned)?;
        // Two receivers can bind the same export. Each retains its own receipt for one file.
        if let Some(previous) = components[..index]
            .iter()
            .find(|other| other.locator() == component.locator())
        {
            if previous.description() != component.description() {
                return Err("receivers disagree on a shared component publication".into());
            }
            paths.push(path);
            continue;
        }
        staged.push(stage_exact_bytes(
            &path,
            component.image().image().contents(),
            false,
        )?);
        paths.push(path);
        let requirement = &component.application().requirement_identity;
        if requirement.contains(['\t', '\r', '\n']) {
            return Err("component requirement cannot be represented in the export index".into());
        }
        use std::fmt::Write;
        writeln!(
            &mut export_index,
            "{}\t{}\t{}",
            requirement,
            component.locator().image_filename(),
            component.locator().export_symbol(),
        )
        .expect("writing to String");
    }
    staged.push(stage_exact_bytes(
        &directory.join("omega-components.tsv"),
        export_index.as_bytes(),
        false,
    )?);
    staged.push(stage_exact_bytes(output_path, output, true)?);
    let component_files = components
        .iter()
        .flat_map(|component| component.image().companion_images())
        .map(|file| (file.filename(), file.contents()));
    let output_file_name = output_path.file_name();
    let mut companions = Vec::new();
    for (filename, contents) in root_companions.into_iter().chain(component_files) {
        if components
            .iter()
            .any(|component| component.locator().image_filename() == filename)
            || output_file_name.is_some_and(|name| name == filename)
        {
            return Err("a native product already uses a compiler companion filename".into());
        }
        if let Some((_, previous)) = companions.iter().find(|(name, _)| *name == filename) {
            if *previous != contents {
                return Err("native products disagree on a compiler companion image".into());
            }
        } else {
            companions.push((filename, contents));
        }
    }
    for (filename, contents) in companions {
        staged.push(stage_exact_bytes(
            &directory.join(filename),
            contents,
            false,
        )?);
    }
    install_staged_files(&staged)?;
    components
        .iter()
        .cloned()
        .zip(paths)
        .map(|(component, path)| {
            native_artifact::NativeComponentPublicationReceipt::verify(component, path)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::publish_flat_native_files;
    use platform_custody::temporary_directory::TemporaryDirectory;

    #[test]
    fn flat_publication_installs_matching_companions_once_and_preserves_prior_files_on_conflict() {
        let directory = TemporaryDirectory::create("companion-publication", false).unwrap();
        let output = directory.path().join("program.exe");
        let companion = ("omega_host.dll", b"issued companion".as_slice());
        let target = target::TargetProfile::WindowsX64.native_target();

        publish_flat_native_files(&output, b"first", target, [companion, companion], &[]).unwrap();
        for (files, reason) in [
            (
                [companion, (companion.0, b"substituted".as_slice())],
                "disagree",
            ),
            (
                [companion, ("program.exe", b"collision".as_slice())],
                "already uses",
            ),
        ] {
            let error =
                publish_flat_native_files(&output, b"second", target, files, &[]).unwrap_err();
            assert!(error.contains(reason), "{error}");
        }
        assert_eq!(std::fs::read(output).unwrap(), b"first");
        assert_eq!(
            std::fs::read(directory.path().join(companion.0)).unwrap(),
            companion.1
        );
    }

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

    #[test]
    fn unreviewed_cohort_is_decodable_but_cannot_be_authorized_or_spilled() {
        let bytes = include_bytes!(
            "../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let decoded = terminal_codec::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let mut module = decoded.semantic_module().clone();
        module.machines.last_mut().unwrap().declared_must_block = true;
        let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
        let identity = closed.identity();
        let optimization = terminal_codec::PsiOptimizationExecutionRecord::new(
            Default::default(),
            identity,
            identity,
        )
        .unwrap();
        let artifact = terminal_codec::CanonicalTerminalArtifact::from_closed_parts(
            closed,
            optimization,
            None,
        )
        .unwrap();
        let decoded = std::sync::Arc::new(
            terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes()).unwrap(),
        );
        let retained =
            || super::RetainedPsiProgram::from_cohort_parts(std::sync::Arc::clone(&decoded), None);
        let refusal = retained().into_loaded().unwrap_err();
        assert!(refusal.contains("tag 121"), "{refusal}");
        let refusal = retained().spill().err().expect("unreviewed cohort spilled");
        assert!(refusal.contains("tag 121"), "{refusal}");
    }

    #[test]
    fn spilled_psi_program_reloads_exact_identity_and_cleans_up_temp_dir() {
        let bytes = include_bytes!(
            "../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let decoded = terminal_codec::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let expected_manifest = decoded.manifest().identity();
        let expected_semantic = decoded.view().identity();
        let product =
            super::CompletedProduct::from_published_psi(std::sync::Arc::new(decoded)).unwrap();
        let retained = product.into_retained_psi_program().unwrap();
        let spilled = retained.spill().unwrap();
        let spilled_path = spilled.psi_path().to_path_buf();
        assert!(spilled_path.exists());

        let reloaded = spilled.reload().unwrap();
        assert_eq!(
            reloaded.psi_artifact().manifest().identity(),
            expected_manifest
        );
        assert_eq!(reloaded.psi_artifact().view().identity(), expected_semantic);
        assert!(!reloaded.psi_artifact().requires_host_trust());
        drop(reloaded);

        // Substituting a differently published Psi on disk fails the manifest identity check.
        let altered = terminal_codec::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let debug = terminal_codec::TerminalDebugMap {
            semantic: altered.view().identity(),
            files: Vec::new(),
            sites: Vec::new(),
        };
        let altered = terminal_codec::CanonicalTerminalArtifact::from_closed_parts(
            altered.view().closed_module().clone(),
            altered.optimization().clone(),
            altered.debug_bytes().is_none().then_some(&debug),
        )
        .unwrap();
        assert_ne!(altered.manifest().identity(), expected_manifest);
        std::fs::write(&spilled_path, altered.to_bytes()).unwrap();
        let mismatch = spilled.reload().unwrap_err();
        assert!(mismatch.contains("manifest differs"), "{mismatch}");

        drop(spilled);
        assert!(!spilled_path.exists());
    }
}
