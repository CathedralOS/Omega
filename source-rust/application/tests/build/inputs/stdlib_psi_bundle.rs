//! End-to-end integration tests for Tier 5 zero-copy `mmap` Format 332 shipped
//! bundled `omega::` stdlib `.psi` artifacts (`wiki/spec/build/compiler_storage.md`).
//!
//! Verifies:
//! 1. Explicit emission (`emit_stdlib_bundle`) produces verified Format 332 Build
//!    and Product `.psi` artifacts that pass zero-copy `MappedPsiFile` decoding.
//! 2. `omega build` with `OMEGA_STDLIB_PSI_DIR` hits both Path A (skips compiling
//!    bundled `system/build.omg`) and Path B (kernel-verifies stdlib proof
//!    certificates in Stage 06), producing a byte-for-byte identical native
//!    executable and identical runtime stdout without writing any cache files.
//! 3. `omega check` works cleanly with shipped stdlib `.psi` and writes nothing.
//! 4. Tampering any byte in shipped Build or Product `.psi` fails closed cleanly
//!    to normal cold compilation with `reused=0` and byte-identical output.
//! 5. Missing or relative `OMEGA_STDLIB_PSI_DIR` fails closed cleanly to cold build.
//! 6. Editing live `source/library` invalidates `source_digest` and fails closed
//!    to normal cold compilation (`reused=0`, `compile_time_judgments=2`).
//! 7. `--verify` and `--floor-only` never consult shipped stdlib `.psi`.

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use target::TargetProfile;
use terminal_codec::{CanonicalTerminalArtifact, MappedPsiFile};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonical workspace root")
}

fn copy_directory_tree(source: &Path, destination: &Path) {
    fs::create_dir_all(destination).unwrap();
    for entry in fs::read_dir(source).unwrap() {
        let entry = entry.unwrap();
        let file_type = entry.file_type().unwrap();
        let target_path = destination.join(entry.file_name());
        if file_type.is_dir() {
            copy_directory_tree(&entry.path(), &target_path);
        } else if file_type.is_file() {
            fs::copy(entry.path(), &target_path).unwrap();
        }
    }
}

fn collect_relative_files(root: &Path) -> Vec<(String, u64)> {
    fn walk(base: &Path, current: &Path, out: &mut Vec<(String, u64)>) {
        if !current.is_dir() {
            return;
        }
        for entry in fs::read_dir(current).unwrap() {
            let entry = entry.unwrap();
            let path = entry.path();
            if path.is_dir() {
                walk(base, &path, out);
            } else if path.is_file() {
                let relative = path
                    .strip_prefix(base)
                    .unwrap()
                    .to_string_lossy()
                    .replace('\\', "/");
                out.push((relative, entry.metadata().unwrap().len()));
            }
        }
    }
    let mut entries = Vec::new();
    walk(root, root, &mut entries);
    entries.sort();
    entries
}

fn parse_metric(line: &str, key: &str) -> usize {
    let prefix = format!("{key}=");
    line.split_whitespace()
        .find_map(|token| token.strip_prefix(&prefix))
        .unwrap_or_else(|| panic!("missing `{prefix}` in line: {line}"))
        .parse::<usize>()
        .unwrap_or_else(|error| panic!("invalid `{prefix}` integer in `{line}`: {error}"))
}

fn find_tier6a_pass(stderr: &str, pass: u8) -> &str {
    let marker = format!("pass={pass}");
    stderr
        .lines()
        .rev()
        .find(|line| line.contains("[tier6a]") && line.contains(&marker))
        .unwrap_or_else(|| panic!("missing [tier6a] {marker} line in stderr:\n{stderr}"))
}

fn sum_tier6a_pass_metric(stderr: &str, pass: u8, key: &str) -> usize {
    let marker = format!("pass={pass}");
    let mut found_any = false;
    let mut total = 0usize;
    for line in stderr
        .lines()
        .filter(|line| line.contains("[tier6a]") && line.contains(&marker))
    {
        found_any = true;
        total += parse_metric(line, key);
    }
    assert!(
        found_any,
        "missing [tier6a] {marker} line in stderr:\n{stderr}"
    );
    total
}

fn find_product_prepared_bodies(stderr: &str) -> u64 {
    let line = stderr
        .lines()
        .find(|line| line.contains("Product (") && line.contains("/ Psi 04:"))
        .unwrap_or_else(|| {
            panic!(
                "missing Product Psi 04 timing line in stderr:
{stderr}"
            )
        });
    let after_arrow = line
        .rsplit("-> ")
        .next()
        .unwrap_or_else(|| panic!("missing `-> ` count in Psi 04 line: {line}"));
    after_arrow
        .split_whitespace()
        .next()
        .unwrap_or_else(|| panic!("missing prepared_bodies number in Psi 04 line: {line}"))
        .parse()
        .unwrap_or_else(|err| panic!("invalid prepared_bodies count in `{line}`: {err}"))
}

fn find_work_counters(stderr: &str) -> &str {
    stderr
        .lines()
        .rev()
        .find(|line| line.starts_with("Work counters:"))
        .unwrap_or_else(|| panic!("missing Work counters line in stderr:\n{stderr}"))
}

struct BuildObservation {
    executable_bytes: Vec<u8>,
    program_stdout: String,
    stderr: String,
}

fn run_bubble_sort_build(
    build_dir: &Path,
    temp_dir: &Path,
    stdlib_dir_env: &str,
    library_root_override: Option<&Path>,
) -> BuildObservation {
    let root = workspace_root();
    let sample_build = root.join("samples/programs/algorithms/bubble_sort/build.omg");
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .current_dir(&root)
        .env("OMEGA_STDLIB_PSI_DIR", stdlib_dir_env)
        .env("TEMP", temp_dir)
        .env("TMP", temp_dir)
        .env("TMPDIR", temp_dir)
        .arg("build")
        .arg("--timings")
        .arg("--build-dir")
        .arg(build_dir)
        .arg(&sample_build)
        .stdin(Stdio::null());
    if let Some(library_root) = library_root_override {
        command.env("OMEGA_LIBRARY_ROOT", library_root);
    }
    let output = command.output().expect("omega build runs");
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(
        output.status.success(),
        "omega build failed (stdlib_dir={stdlib_dir_env}):\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let executable_name = if cfg!(windows) {
        "bubble_sort.exe"
    } else {
        "bubble_sort"
    };
    let executable_path = build_dir.join(executable_name);
    let executable_bytes = fs::read(&executable_path).unwrap_or_else(|error| {
        panic!(
            "cannot read built executable {}: {error}",
            executable_path.display()
        )
    });
    let execution = Command::new(&executable_path)
        .stdin(Stdio::null())
        .output()
        .expect("built bubble_sort runs");
    assert_eq!(
        execution.status.code(),
        Some(10),
        "built bubble_sort exited with {:?} (expected sorted minimum exit code 10)",
        execution.status
    );
    let program_stdout = String::from_utf8(execution.stdout)
        .expect("bubble_sort stdout is UTF-8")
        .replace("\r\n", "\n");
    BuildObservation {
        executable_bytes,
        program_stdout,
        stderr,
    }
}

#[test]
fn shipped_format_332_stdlib_psi_verifies_accelerates_and_fails_closed() {
    let target = TargetProfile::host();
    let target_name = target.target_name();
    let root = workspace_root();
    let scratch = TemporaryDirectory::create("stdlib-psi-bundle-e2e", false).unwrap();
    let stdlib_dir = scratch.path().join("shipped-stdlib");
    let temp_dir = scratch.path().join("empty-temp");
    fs::create_dir_all(&temp_dir).unwrap();

    // 1. Emit shipped Format 332 Build + Product `.psi` bundle and verify zero-copy mmap.
    let emitted = omega::stdlib_bundle::emit_stdlib_bundle(&stdlib_dir, &[target])
        .expect("emit_stdlib_bundle succeeds");
    assert!(
        emitted
            .build_artifacts
            .iter()
            .any(|(name, _, _)| name == "system"),
        "expected build/system.psi in emitted bundle"
    );
    assert!(
        emitted
            .product_artifacts
            .iter()
            .any(|(t, name, _, _)| t == target_name && name == "system"),
        "expected product/{target_name}/system.psi in emitted bundle"
    );
    assert!(
        emitted
            .product_artifacts
            .iter()
            .any(|(partition, name, _, _)| partition == target_name && name == "system.buffers")
    );
    let stdlib_snapshot_before = collect_relative_files(&stdlib_dir);

    let system_product_psi = package_compilation::stdlib_bundle::stdlib_product_psi_path(
        &stdlib_dir,
        target_name,
        "system",
    );
    let mapped_product = MappedPsiFile::open(&system_product_psi).unwrap();
    let library_root = root.join("source/library");
    let sys_cap = package_compilation::toolchain_library::capture_member(
        &library_root,
        "system",
        Default::default(),
    )
    .unwrap();
    let core_cap = package_compilation::toolchain_library::capture_member(
        &library_root,
        "core",
        Default::default(),
    )
    .unwrap();
    let expected_product_digest = package_compilation::stdlib_bundle::bundled_product_source_digest(
        "system",
        target_name,
        sys_cap.tree(),
        core_cap.tree(),
    );
    let verified_ledger = CanonicalTerminalArtifact::open_verified_proof_ledger(
        std::sync::Arc::new(mapped_product),
        compiler_identity::compiler_identity(),
        Some(expected_product_digest),
    )
    .expect("zero-copy mmap product ledger verifies");
    assert!(
        verified_ledger
            .machines()
            .iter()
            .any(|span| span.seal_count > 0),
        "verified system product ledger must carry candidate proof seals"
    );

    // 2. Cold build (shipped stdlib explicitly disabled) vs shipped mmap stdlib build.
    let cold_dir = scratch.path().join("out-cold");
    let cold = run_bubble_sort_build(&cold_dir, &temp_dir, "off", None);
    let cold_pass1 = find_tier6a_pass(&cold.stderr, 1);
    assert_eq!(parse_metric(cold_pass1, "reused"), 0, "{cold_pass1}");
    assert_eq!(parse_metric(cold_pass1, "certificates"), 0, "{cold_pass1}");
    let cold_counters = find_work_counters(&cold.stderr);
    assert!(
        cold_counters.contains("compile_time_judgments=2 "),
        "cold build should compile both root and system Build: {cold_counters}"
    );

    let warm_dir = scratch.path().join("out-mmap");
    let warm = run_bubble_sort_build(&warm_dir, &temp_dir, stdlib_dir.to_str().unwrap(), None);
    assert_eq!(
        warm.executable_bytes, cold.executable_bytes,
        "shipped mmap stdlib build must produce a byte-for-byte identical native executable"
    );
    assert_eq!(warm.program_stdout, cold.program_stdout);

    // Path A: system/build.omg was loaded via verified mmap Build `.psi` (1 judgment instead of 2).
    let warm_counters = find_work_counters(&warm.stderr);
    assert!(
        warm_counters.contains("compile_time_judgments=1 "),
        "shipped Build .psi should skip compiling system/build.omg: {warm_counters}"
    );

    // Tier 5 frontend reuse: verified shipped stdlib skips resolving/typing/preparing
    // unreferenced bundled stdlib bodies while preserving bit-identical output.
    let cold_prepared_bodies = find_product_prepared_bodies(&cold.stderr);
    let warm_prepared_bodies = find_product_prepared_bodies(&warm.stderr);
    assert!(
        warm_prepared_bodies * 2 < cold_prepared_bodies,
        "expected verified stdlib bundle to eliminate >50% of unused prepared bodies (cold={cold_prepared_bodies}, warm={warm_prepared_bodies})"
    );

    // Path B: Stage 06 Pass 1 kernel-verified shipped stdlib proof certificates.
    let warm_pass1 = find_tier6a_pass(&warm.stderr, 1);
    let warm_pass1_reused = parse_metric(warm_pass1, "reused");
    let warm_pass1_certs = parse_metric(warm_pass1, "certificates");
    assert!(
        warm_pass1_reused > 0 && warm_pass1_certs > 0,
        "expected Path B stdlib proof reuse in Pass 1: {warm_pass1}"
    );
    // Regression check: Pass 2 counters must never double-count or underflow.
    let warm_pass2 = find_tier6a_pass(&warm.stderr, 2);
    let warm_pass2_reused = parse_metric(warm_pass2, "reused");
    let warm_pass2_rechecked = parse_metric(warm_pass2, "rechecked");
    let warm_pass2_total = parse_metric(warm_pass2, "total");
    assert_eq!(
        warm_pass2_reused + warm_pass2_rechecked,
        warm_pass2_total,
        "Pass 2 reused + rechecked must equal total: {warm_pass2}"
    );

    // Use two absent destinations. An existing --emit-psi output would supply
    // a same-program prior and hide failures in the shipped bundle path.
    let emit = |source: &str, label: &str, bundle: &std::ffi::OsStr| {
        let path = scratch.path().join(format!("{label}.psi"));
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(&root)
            .env("OMEGA_STDLIB_PSI_DIR", bundle)
            .args(["--timings", "--emit-psi"])
            .arg(&path)
            .arg(root.join(source))
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{report}");
        let pass = find_tier6a_pass(&report, 1);
        if label.ends_with("-bundled") {
            let metrics = report
                .lines()
                .rev()
                .find(|row| row.contains("[stdlib] pass=1 "))
                .unwrap_or_else(|| panic!("{report}"));
            assert_eq!(
                parse_metric(metrics, "required_search"),
                0,
                "{label}: {metrics}"
            );
            assert_eq!(
                parse_metric(metrics, "with_verified_certificates"),
                parse_metric(pass, "reused"),
                "{label}: {metrics}"
            );
        }
        let bytes = fs::read(path).unwrap();
        assert!(CanonicalTerminalArtifact::decode_proof_ledger(&bytes).is_some());
        (bytes, parse_metric(pass, "reused"))
    };
    let core_only = "source-rust/application/tests/fixtures/stdlib_bundle/run/core_only/build.omg";
    for (name, source) in [
        (
            "bubble",
            "samples/programs/algorithms/bubble_sort/build.omg",
        ),
        ("standalone", core_only),
        (
            "records",
            "source-rust/application/tests/fixtures/stdlib_bundle/run/records/build.omg",
        ),
    ] {
        let (cold_bytes, cold_reused) =
            emit(source, &format!("{name}-cold"), std::ffi::OsStr::new("off"));
        let (bundled_bytes, bundled_reused) =
            emit(source, &format!("{name}-bundled"), stdlib_dir.as_os_str());
        assert_eq!(cold_reused, 0);
        assert!(bundled_reused > 0, "{name} did not reuse any proofs");
        assert!(
            cold_bytes == bundled_bytes,
            "bundled proof selection changed the published Psi bytes for {name}"
        );
    }

    // The core-only consumer uses no catalog package. Its only available
    // proofs must come from the target's core ledger.
    let broken_core = scratch.path().join("broken-core");
    let core_path = package_compilation::stdlib_bundle::stdlib_product_psi_path(
        &stdlib_dir,
        target_name,
        "core",
    );
    let copy = package_compilation::stdlib_bundle::stdlib_product_psi_path(
        &broken_core,
        target_name,
        "core",
    );
    fs::create_dir_all(copy.parent().unwrap()).unwrap();
    let mut bytes = fs::read(&core_path).unwrap();
    let middle = bytes.len() / 2;
    bytes[middle] ^= 1;
    fs::write(copy, bytes).unwrap();
    let (after_tamper, reused) = emit(core_only, "broken", broken_core.as_os_str());
    assert_eq!(reused, 0);
    assert!(after_tamper == fs::read(scratch.path().join("standalone-cold.psi")).unwrap());

    // Zero implicit caches: TEMP stays empty and shipped stdlib dir is untouched.
    assert!(
        collect_relative_files(&temp_dir).is_empty(),
        "omega build must leave TEMP empty"
    );
    assert_eq!(
        collect_relative_files(&stdlib_dir),
        stdlib_snapshot_before,
        "omega build must never write into the shipped stdlib directory"
    );

    // 3. `omega --check` with shipped stdlib `.psi` succeeds and writes nothing.
    let sample_build = root.join("samples/programs/algorithms/bubble_sort/build.omg");
    let check_out = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(&root)
        .env("OMEGA_STDLIB_PSI_DIR", &stdlib_dir)
        .env("TEMP", &temp_dir)
        .env("TMP", &temp_dir)
        .env("TMPDIR", &temp_dir)
        .args(["--check", "--timings"])
        .arg(&sample_build)
        .stdin(Stdio::null())
        .output()
        .expect("omega --check runs");
    let check_stderr = String::from_utf8_lossy(&check_out.stderr);
    assert!(
        check_out.status.success(),
        "omega --check failed:\n{check_stderr}"
    );
    let check_reused = sum_tier6a_pass_metric(&check_stderr, 1, "reused");
    let check_certs = sum_tier6a_pass_metric(&check_stderr, 1, "certificates");
    assert!(
        check_reused > 0 && check_certs > 0,
        "omega --check should reuse verified stdlib proofs on host partition:\n{check_stderr}"
    );
    assert!(
        find_work_counters(&check_stderr).contains("compile_time_judgments=1 "),
        "omega --check should load shipped Build .psi for system"
    );
    assert_eq!(collect_relative_files(&stdlib_dir), stdlib_snapshot_before);

    // The supplemental ledger is independently bound to its name, target
    // and owner's source tree. Substituting the whole package's valid ledger
    // must reject the entire selected Product set, including pristine core.
    let substituted = scratch.path().join("substituted-inventory");
    copy_directory_tree(&stdlib_dir, &substituted);
    let inventory_path = package_compilation::stdlib_bundle::stdlib_product_psi_path(
        &substituted,
        target_name,
        "system.buffers",
    );
    fs::copy(&system_product_psi, &inventory_path).unwrap();
    let (after_substitution, reused) = emit(
        "source-rust/application/tests/fixtures/stdlib_bundle/run/records/build.omg",
        "wrong-inventory",
        substituted.as_os_str(),
    );
    assert_eq!(reused, 0);
    assert!(after_substitution == fs::read(scratch.path().join("records-cold.psi")).unwrap());

    // 4. Tampering shipped Build `.psi` and Product `.psi` fails closed to cold compilation.
    let tampered_dir = scratch.path().join("tampered-stdlib");
    copy_directory_tree(&stdlib_dir, &tampered_dir);
    for path in [
        package_compilation::stdlib_bundle::stdlib_build_psi_path(&tampered_dir, "system"),
        package_compilation::stdlib_bundle::stdlib_product_psi_path(
            &tampered_dir,
            target_name,
            "system",
        ),
    ] {
        let mut bytes = fs::read(&path).unwrap();
        let midpoint = bytes.len() / 2;
        bytes[midpoint] ^= 0x01;
        fs::write(&path, bytes).unwrap();
    }
    let tampered_out_dir = scratch.path().join("out-tampered");
    let tampered = run_bubble_sort_build(
        &tampered_out_dir,
        &temp_dir,
        tampered_dir.to_str().unwrap(),
        None,
    );
    assert_eq!(tampered.executable_bytes, cold.executable_bytes);
    let tampered_pass1 = find_tier6a_pass(&tampered.stderr, 1);
    assert_eq!(
        parse_metric(tampered_pass1, "reused"),
        0,
        "tampered Product .psi must fail closed: {tampered_pass1}"
    );
    assert!(
        find_work_counters(&tampered.stderr).contains("compile_time_judgments=2 "),
        "tampered Build .psi must fail closed to cold compile"
    );
    assert_eq!(
        find_product_prepared_bodies(&tampered.stderr),
        cold_prepared_bodies,
        "tampered stdlib .psi must fail closed to full cold frontend preparation"
    );

    // 5. Missing and relative OMEGA_STDLIB_PSI_DIR fail closed cleanly to cold compilation.
    let missing_dir = scratch.path().join("does-not-exist");
    for env_value in [missing_dir.to_str().unwrap(), "relative/stdlib/path"] {
        let out_dir = scratch
            .path()
            .join(format!("out-fallback-{}", env_value.len()));
        let fallback = run_bubble_sort_build(&out_dir, &temp_dir, env_value, None);
        assert_eq!(fallback.executable_bytes, cold.executable_bytes);
        assert_eq!(
            parse_metric(find_tier6a_pass(&fallback.stderr, 1), "reused"),
            0
        );
        assert_eq!(
            find_product_prepared_bodies(&fallback.stderr),
            cold_prepared_bodies,
            "missing/relative OMEGA_STDLIB_PSI_DIR must fail closed to full cold preparation"
        );
    }

    // 6. Live source/library edit invalidates source_digest and fails closed cleanly.
    let edited_library = scratch.path().join("edited-library");
    fs::create_dir_all(&edited_library).unwrap();
    fs::copy(
        library_root.join("packages.tsv"),
        edited_library.join("packages.tsv"),
    )
    .unwrap();
    for subdir in ["build", "compiler", "core", "system"] {
        copy_directory_tree(&library_root.join(subdir), &edited_library.join(subdir));
    }
    let edited_build_omg = edited_library.join("system/build.omg");
    let mut build_text = fs::read_to_string(&edited_build_omg).unwrap();
    build_text.push_str("\n// live edit invalidating stdlib source_digest\n");
    fs::write(&edited_build_omg, build_text).unwrap();

    let edited_out_dir = scratch.path().join("out-edited-lib");
    let edited = run_bubble_sort_build(
        &edited_out_dir,
        &temp_dir,
        stdlib_dir.to_str().unwrap(),
        Some(&edited_library),
    );
    assert_eq!(
        parse_metric(find_tier6a_pass(&edited.stderr, 1), "reused"),
        0,
        "live source/library edit must invalidate shipped Product .psi: {}",
        find_tier6a_pass(&edited.stderr, 1)
    );
    assert!(
        find_work_counters(&edited.stderr).contains("compile_time_judgments=2 "),
        "live source/library edit must invalidate shipped Build .psi"
    );

    // Restore system before changing only a core runtime module. Both
    // products and Build artifacts commit to that core capture.
    fs::copy(library_root.join("system/build.omg"), &edited_build_omg).unwrap();
    let edited_core = edited_library.join("core/collections/slice.omg");
    let mut core_text = fs::read_to_string(&edited_core).unwrap();
    core_text.push_str("\n// invalidate only core\n");
    fs::write(&edited_core, core_text).unwrap();
    let core_edit = run_bubble_sort_build(
        &scratch.path().join("out-edited-core"),
        &temp_dir,
        stdlib_dir.to_str().unwrap(),
        Some(&edited_library),
    );
    assert_eq!(
        parse_metric(find_tier6a_pass(&core_edit.stderr, 1), "reused"),
        0
    );
    assert!(find_work_counters(&core_edit.stderr).contains("compile_time_judgments=2 "));
    assert_eq!(
        find_product_prepared_bodies(&core_edit.stderr),
        cold_prepared_bodies,
        "live source/library/core edit must fail closed to full cold preparation"
    );

    // 7. `--verify` and `--floor-only` never consult shipped stdlib `.psi`.
    for (mode_flag, expect_success) in [("--verify", true), ("--floor-only", false)] {
        let mode_out = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(&root)
            .env("OMEGA_STDLIB_PSI_DIR", &stdlib_dir)
            .env("TEMP", &temp_dir)
            .env("TMP", &temp_dir)
            .env("TMPDIR", &temp_dir)
            .args(["--check", mode_flag, "--timings"])
            .arg(&sample_build)
            .stdin(Stdio::null())
            .output()
            .expect("omega --check mode runs");
        let mode_stderr = String::from_utf8_lossy(&mode_out.stderr);
        if expect_success {
            assert!(
                mode_out.status.success(),
                "omega --check {mode_flag} failed:\n{mode_stderr}"
            );
        } else {
            // `--floor-only` must never let shipped beyond-floor stdlib certificates
            // smuggle past the required automatic discharge floor.
            assert!(
                !mode_out.status.success()
                    && mode_stderr.contains("beyond the required automatic discharge floor"),
                "expected --floor-only to reject beyond-floor obligations cleanly:\n{mode_stderr}"
            );
        }
        assert_eq!(
            sum_tier6a_pass_metric(&mode_stderr, 1, "reused"),
            0,
            "{mode_flag} must never consult shipped Product .psi:\n{mode_stderr}"
        );
        assert!(
            find_work_counters(&mode_stderr).contains("compile_time_judgments=2 "),
            "{mode_flag} must never consult shipped Build .psi"
        );
        if expect_success {
            // `omega --check --verify` checks every target partition (summed across `[n=K]`),
            // and every partition must run full cold preparation with zero stdlib deferral.
            let verify_prepared_bodies = find_product_prepared_bodies(&mode_stderr);
            assert!(
                verify_prepared_bodies >= cold_prepared_bodies
                    && verify_prepared_bodies.is_multiple_of(cold_prepared_bodies),
                "{mode_flag} must never defer stdlib bodies (verify={verify_prepared_bodies}, cold_per_target={cold_prepared_bodies})"
            );
        }
    }
}
