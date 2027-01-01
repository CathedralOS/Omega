// File publication installs finished Psi, native executable, dynamic ELF, Alpha
// tape, Wasm, and linked component files into a build directory and returns
// receipts bound to the exact installed bytes.
//
// For flat native outputs (`publish_flat_companions`), we verify each linked
// component's bytes against its product record, deduplicate shared component
// locators so two receivers referencing the same export write one file while
// keeping separate receipts, generate `omega-components.tsv` and
// `omega-symbols.tsv`, and check all
// root and component companion images for filename collisions or byte
// disagreements. Validate the whole inventory before staging any file.
// Wasm joins the staged companions in one installation. Native executables
// are installed by renaming the mapped file once all readers have retired.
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
pub use native_artifact::in_image_directory;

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
    apple_executable_leaf,
};
pub use output::{
    CompileOutputKind, CompletedProduct, LoadedPsiProgram, RetainedNativeProgram,
    RetainedNativeProgramIdentity, RetainedPsiProgram, SpilledPsiProgram,
};
use platform_custody::file_publication::{
    install_staged_files, publish_exact_file_sections, stage_exact_bytes,
};
use std::borrow::Cow;
use std::path::Path;
use std::sync::Arc;

/// Canonical filename for the directional wire compatibility report
/// (`wiki/spec/build/configuration.md#directional-wire-compatibility`).
pub const WIRE_PROTOCOLS_REPORT_FILENAME: &str = "04_wire_protocols.txt";

/// Atomically stages and installs `<build_dir>/04_wire_protocols.txt` via
/// `platform_custody::file_publication`. Called before unmet wire-compatibility
/// demands fail the build so operators always receive every directional fact
/// and explanation on disk.
pub fn publish_wire_protocol_report(
    build_dir: &Path,
    report_text: &str,
) -> Result<std::path::PathBuf, String> {
    std::fs::create_dir_all(build_dir).map_err(|error| {
        format!(
            "failed to create output directory {}: {error}",
            build_dir.display()
        )
    })?;
    let report_path = build_dir.join(WIRE_PROTOCOLS_REPORT_FILENAME);
    let staged = stage_exact_bytes(&report_path, report_text.as_bytes(), false)?;
    install_staged_files(&[staged])?;
    Ok(report_path)
}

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
    name: Option<&'a str>, // Application only; libraries already have a target-specific filename.
}

struct PublishedExecutable {
    receipt: ExecutablePublicationReceipt, // Receipt bound to the installed primary executable bytes.
    package: Option<target::MachoPlatform>, // Present only for macOS `.app` package publications.
    components: Vec<NativeComponentPublicationReceipt>, // Per-receiver receipts for linked components installed alongside flat outputs.
}

// A retained image has a default filename, not a destination. Choose the
// installed leaf before staging companions and binding the publication receipt.
fn executable_leaf<'a>(
    name: Option<&'a str>,
    fallback: &'a str,
    suffix: &str,
) -> Result<Cow<'a, str>, String> {
    let Some(name) = name else {
        return Ok(Cow::Borrowed(fallback));
    };
    if name.is_empty()
        || !name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-'))
    {
        return Err("application name must be a single portable filename component".to_owned());
    }
    if cfg!(windows) || suffix == ".exe" {
        let lower = name.to_ascii_lowercase();
        if matches!(lower.as_str(), "aux" | "con" | "nul" | "prn")
            || matches!(
                lower.as_bytes(),
                [b'c', b'o', b'm', b'1'..=b'9'] | [b'l', b'p', b't', b'1'..=b'9']
            )
        {
            return Err(format!(
                "application name `{name}` is a reserved device name"
            ));
        }
    }
    Ok(if suffix.is_empty() {
        Cow::Borrowed(name)
    } else {
        Cow::Owned(format!("{name}{suffix}"))
    })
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
    } = product;
    let (publication_result, (dir_result, symbol_map)) = worker_budget::join(
        || PreparedExecutablePublication::new(artifact),
        || {
            let dir_result = std::fs::create_dir_all(build_dir).map_err(|error| {
                format!(
                    "failed to create output directory {}: {error}",
                    build_dir.display()
                )
            });
            let symbol_map = artifact.machine_symbol_map_tsv();
            (dir_result, symbol_map)
        },
    );
    let publication = publication_result?;
    let output = artifact.image().output();
    dir_result?;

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
    if package_platform.is_some() && !components.is_empty() {
        return Err("Apple app v1 output only allows its executable and plist; companion components require a separate package".into());
    }
    let mut component_receipts = Vec::new();
    let output_path = if let Some(package_platform) = package_platform {
        let application_name = name.ok_or_else(|| {
            "Apple application package publication requires the retained authored application name"
                .to_owned()
        })?;
        let output_path = build_dir
            .join(format!("{application_name}.app"))
            .join(apple_executable_leaf(package_platform, application_name));
        // Keep the `.app` bundle strictly limited to its executable and plist;
        // write the profiling symbol map beside the bundle in `build_dir`.
        let staged_symbol_map = stage_exact_bytes(
            &build_dir.join("omega-symbols.tsv"),
            symbol_map.as_bytes(),
            false,
        )?;
        install_staged_files(&[staged_symbol_map])?;
        output_path
    } else {
        let suffix = if artifact.target().object_format == target::ObjectFormat::Coff {
            ".exe"
        } else {
            ""
        };
        let leaf = executable_leaf(name, &output.file_name, suffix)?;
        let output_path = build_dir.join(leaf.as_ref());
        component_receipts = publish_flat_companions(
            &output_path,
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
        package: package_platform,
        components: component_receipts,
    })
}

fn publish_riscv64(
    artifact: &native_artifact::Riscv64Executable,
    name: Option<&str>,
    build_dir: &Path,
) -> Result<std::path::PathBuf, String> {
    artifact.validate().map_err(|error| error.message)?;
    std::fs::create_dir_all(build_dir).map_err(|error| {
        format!(
            "failed to create output directory {}: {error}",
            build_dir.display()
        )
    })?;
    let leaf = executable_leaf(name, artifact.file_name(), "")?;
    let path = build_dir.join(leaf.as_ref());
    publish_flat_companions(&path, target::NativeTarget::linux_riscv64(), [], &[])?;
    Ok(path)
}

fn publish_dynamic_elf(
    artifact: &RetainedDynamicElfArtifact,
    name: Option<&str>,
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
    let leaf = executable_leaf(name, &output.file_name, "")?;
    let output_path = build_dir.join(leaf.as_ref());
    let symbol_map = artifact.machine_symbol_map_tsv();
    let receipts = publish_flat_companions(
        &output_path,
        artifact.target(),
        std::iter::once(("omega-symbols.tsv", symbol_map.as_bytes())),
        components,
    )?;
    let receipt = publication.into_receipt(output_path);
    Ok((receipt, receipts))
}

fn publish_wasm(
    artifact: &RetainedWasmArtifact,
    name: Option<&str>,
    components: &[Arc<NativeComponentProduct>],
    build_dir: &Path,
) -> Result<
    (
        WasmPublicationReceipt,
        Vec<NativeComponentPublicationReceipt>,
    ),
    String,
> {
    let leaf = executable_leaf(name, artifact.file_name(), ".wasm")?;
    components_wasm::publish_wasm_with_companions(artifact, &leaf, components, build_dir)
}

fn publish_flat_companions<'file>(
    output_path: &Path,
    target: target::NativeTarget,
    root_companions: impl IntoIterator<Item = (&'file str, &'file [u8])>,
    components: &'file [Arc<NativeComponentProduct>],
) -> Result<Vec<native_artifact::NativeComponentPublicationReceipt>, String> {
    prepare_flat_companions(output_path, target, root_companions, components)?.install()
}

struct FlatCompanions<'file> {
    components: &'file [Arc<NativeComponentProduct>],
    paths: Vec<std::path::PathBuf>,
    staged: Vec<platform_custody::file_publication::StagedFile>,
}

impl FlatCompanions<'_> {
    fn install(self) -> Result<Vec<native_artifact::NativeComponentPublicationReceipt>, String> {
        install_staged_files(&self.staged)?;
        self.components
            .iter()
            .cloned()
            .zip(self.paths)
            .map(|(component, path)| {
                native_artifact::NativeComponentPublicationReceipt::verify(component, path)
            })
            .collect()
    }
}

fn prepare_flat_companions<'file>(
    output_path: &Path,
    target: target::NativeTarget,
    root_companions: impl IntoIterator<Item = (&'file str, &'file [u8])>,
    components: &'file [Arc<NativeComponentProduct>],
) -> Result<FlatCompanions<'file>, String> {
    let directory = output_path
        .parent()
        .ok_or("native process root has no directory")?;
    let mut files = Vec::with_capacity(components.len() + 2);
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
        files.push((path.clone(), component.image().image().contents()));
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
    files.push((
        directory.join("omega-components.tsv"),
        export_index.as_bytes(),
    ));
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
    files.extend(
        companions
            .into_iter()
            .map(|(filename, contents)| (directory.join(filename), contents)),
    );
    let staged = files
        .into_iter()
        .map(|(path, contents)| stage_exact_bytes(&path, contents, false))
        .collect::<Result<_, _>>()?;
    Ok(FlatCompanions {
        components,
        paths,
        staged,
    })
}

#[cfg(test)]
mod tests {
    use super::publish_flat_companions;

    #[test]
    fn application_filename_rejects_paths_and_windows_devices() {
        for name in [
            "", ".", "..", "/abs", "../other", "a\\b", "C:other", "CON", "com1", "LPT9",
        ] {
            assert!(
                super::executable_leaf(Some(name), "omega-program.exe", ".exe").is_err(),
                "{name}"
            );
        }
        assert_eq!(
            super::executable_leaf(Some("example"), "program.wasm", ".wasm").unwrap(),
            "example.wasm"
        );
    }
    use platform_custody::temporary_directory::TemporaryDirectory;

    #[test]
    fn flat_publication_installs_matching_companions_once_and_preserves_prior_files_on_conflict() {
        let directory = TemporaryDirectory::create("companion-publication", false).unwrap();
        let output = directory.path().join("program.exe");
        let companion = ("omega_host.dll", b"issued companion".as_slice());
        let target = target::TargetProfile::WindowsX64.native_target();

        std::fs::write(&output, b"first").unwrap();
        publish_flat_companions(&output, target, [companion, companion], &[]).unwrap();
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
            let error = publish_flat_companions(&output, target, files, &[]).unwrap_err();
            assert!(error.contains(reason), "{error}");
        }
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 3);
        assert_eq!(std::fs::read(output).unwrap(), b"first");
        assert_eq!(
            std::fs::read(directory.path().join(companion.0)).unwrap(),
            companion.1
        );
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

    #[test]
    fn wire_protocol_report_publishes_exact_bytes_atomically() {
        let directory = TemporaryDirectory::create("wire-protocol-report-pub", false).unwrap();
        let report_text = "# 04_wire_protocols.txt\ndemands: 1\n";
        let path = super::publish_wire_protocol_report(directory.path(), report_text).unwrap();
        assert_eq!(path, directory.path().join("04_wire_protocols.txt"));
        assert_eq!(std::fs::read_to_string(&path).unwrap(), report_text);
    }
}
