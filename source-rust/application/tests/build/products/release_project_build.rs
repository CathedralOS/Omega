// End-to-end checks that a release caller orchestrating independent `omega::build::build_project` builds packs committed executables and aborts before packing when any producer fails.

use compiler::CompilerRequestOutcome;
use omega::build::{
    BuiltProject, CommittedProductKind, ProjectBuildFailure, ProjectBuildRequest, build_project,
};
use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::{Path, PathBuf};
use target::TargetProfile;

struct ReleaseError {
    producer: &'static str, // Names which independent project build failed ("kernel" or "bootloader").
    failure: ProjectBuildFailure, // Diagnostics and outcome returned by `build_project`.
}

struct PackedRelease {
    kernel: BuiltProject, // Committed kernel build result with its published ELF executable.
    bootloader: BuiltProject, // Committed bootloader build result with its published ELF executable.
    packed_image: PathBuf, // Path to the concatenated release image written only after both producers commit.
}

fn write_project(directory: &Path, name: &str, main_source: &str) -> PathBuf {
    std::fs::create_dir_all(directory).expect("create project directory");
    let build_source = format!(
        "use main.omg as app;\n\
         machine build(builder: @mutable BuildPlan) {{\n\
             builder.product = BuildProduct::Application {{ name: \"{name}\" }};\n\
             Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
         }}\n"
    );
    let build_path = directory.join("build.omg");
    std::fs::write(&build_path, build_source).expect("write build.omg");
    std::fs::write(directory.join("main.omg"), main_source).expect("write main.omg");
    build_path
}

fn pack_release(
    kernel_build: &Path,
    kernel_output: &Path,
    bootloader_build: &Path,
    bootloader_output: &Path,
    packed_image: &Path,
    packer_called: &mut bool,
) -> Result<PackedRelease, ReleaseError> {
    let kernel = build_project(
        &ProjectBuildRequest::new(kernel_build)
            .staged_build(true)
            .target(TargetProfile::LinuxX64)
            .build_dir(kernel_output),
    )
    .map_err(|failure| ReleaseError {
        producer: "kernel",
        failure,
    })?;

    let bootloader = build_project(
        &ProjectBuildRequest::new(bootloader_build)
            .staged_build(true)
            .target(TargetProfile::LinuxX64)
            .build_dir(bootloader_output),
    )
    .map_err(|failure| ReleaseError {
        producer: "bootloader",
        failure,
    })?;

    let kernel_executable = kernel
        .single_target()
        .and_then(|target| target.executable_path.as_deref())
        .expect("committed kernel executable");
    let bootloader_executable = bootloader
        .single_target()
        .and_then(|target| target.executable_path.as_deref())
        .expect("committed bootloader executable");

    *packer_called = true;
    let mut image = Vec::new();
    image.extend_from_slice(b"OMEGA-RELEASE\0");
    image.extend_from_slice(&std::fs::read(kernel_executable).expect("read committed kernel"));
    image.extend_from_slice(
        &std::fs::read(bootloader_executable).expect("read committed bootloader"),
    );
    std::fs::write(packed_image, &image).expect("write packed release image");

    Ok(PackedRelease {
        kernel,
        bootloader,
        packed_image: packed_image.to_path_buf(),
    })
}

#[test]
fn release_caller_packs_two_committed_artifacts_from_independent_producers() {
    let scratch = TemporaryDirectory::create("release-project-build-ok", false).unwrap();
    let kernel_build = write_project(
        &scratch.path().join("kernel"),
        "kernel",
        "machine main() { }\n",
    );
    let bootloader_build = write_project(
        &scratch.path().join("bootloader"),
        "bootloader",
        "machine main() { let stage: i32 = 1; }\n",
    );
    let kernel_output = scratch.path().join("out/kernel");
    let bootloader_output = scratch.path().join("out/bootloader");
    let packed_image = scratch.path().join("release.img");
    let mut packer_called = false;

    let packed = pack_release(
        &kernel_build,
        &kernel_output,
        &bootloader_build,
        &bootloader_output,
        &packed_image,
        &mut packer_called,
    )
    .unwrap_or_else(|error| panic!("producer `{}` failed: {}", error.producer, error.failure));

    assert!(packer_called, "packer must run after both producers commit");
    let kernel_target = packed.kernel.single_target().expect("single kernel target");
    let bootloader_target = packed
        .bootloader
        .single_target()
        .expect("single bootloader target");
    assert_eq!(kernel_target.profile, TargetProfile::LinuxX64);
    assert_eq!(bootloader_target.profile, TargetProfile::LinuxX64);
    assert_eq!(kernel_target.kind, CommittedProductKind::NativeExecutable);
    assert_eq!(
        bootloader_target.kind,
        CommittedProductKind::NativeExecutable
    );
    assert!(kernel_target.wrote_output);
    assert!(bootloader_target.wrote_output);

    let kernel_executable = kernel_target
        .executable_path
        .as_deref()
        .expect("kernel executable path");
    let bootloader_executable = bootloader_target
        .executable_path
        .as_deref()
        .expect("bootloader executable path");
    assert!(kernel_executable.starts_with(std::fs::canonicalize(&kernel_output).unwrap()));
    assert!(bootloader_executable.starts_with(std::fs::canonicalize(&bootloader_output).unwrap()));
    assert!(kernel_executable.is_file());
    assert!(bootloader_executable.is_file());
    assert_ne!(kernel_executable, bootloader_executable);

    let kernel_bytes = std::fs::read(kernel_executable).unwrap();
    let bootloader_bytes = std::fs::read(bootloader_executable).unwrap();
    assert!(kernel_bytes.starts_with(b"\x7fELF"));
    assert!(bootloader_bytes.starts_with(b"\x7fELF"));

    let image_bytes = std::fs::read(&packed.packed_image).unwrap();
    assert_eq!(
        image_bytes.len(),
        b"OMEGA-RELEASE\0".len() + kernel_bytes.len() + bootloader_bytes.len()
    );
}

#[test]
fn release_caller_reports_failed_producer_before_packing() {
    let scratch = TemporaryDirectory::create("release-project-build-fail", false).unwrap();
    let kernel_build = write_project(
        &scratch.path().join("kernel"),
        "kernel",
        "machine main() { }\n",
    );
    let bootloader_build = write_project(
        &scratch.path().join("bootloader"),
        "bootloader",
        "machine main() { let stage: i32 = missing_entry_value; }\n",
    );
    let kernel_output = scratch.path().join("out/kernel");
    let bootloader_output = scratch.path().join("out/bootloader");
    let packed_image = scratch.path().join("release.img");
    let mut packer_called = false;

    let error = pack_release(
        &kernel_build,
        &kernel_output,
        &bootloader_build,
        &bootloader_output,
        &packed_image,
        &mut packer_called,
    )
    .err()
    .expect("broken bootloader producer must fail");

    assert_eq!(error.producer, "bootloader");
    assert_eq!(error.failure.outcome, CompilerRequestOutcome::Reject);
    assert!(!packer_called, "packer must not run when a producer fails");
    assert!(
        !packed_image.exists(),
        "release image must not be written when a producer fails"
    );
    let diagnostics = error.failure.format_diagnostics();
    let normalized = diagnostics.replace('\\', "/");
    assert!(
        normalized.contains("no visible value declaration")
            && normalized.contains("in package `bootloader`")
            && normalized.contains("bootloader/main.omg:1:35"),
        "failure must report the broken producer's diagnostic: {diagnostics}"
    );
    assert!(
        !bootloader_output.join("bootloader").exists(),
        "failed producer must not publish an executable"
    );
}
