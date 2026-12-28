//! Maximum-pain `.psi` wire round-trip and build determinism torture suite.
//!
//! Verifies across 44+ diverse complex programs (structs, sums, generics,
//! slices, floats, providers, multi-package builds, native bindings, and all 6
//! hosted targets):
//! 1. Byte-for-byte determinism: compiling the same program twice in fresh
//!    distinct temporary directories produces identical SHA-256 `.psi` bytes
//!    and identical SHA-256 native executable bytes.
//! 2. Full `.psi` round-trip equivalence: `omega --emit-psi out.psi` ->
//!    `omega psi inspect --artifact out.psi` -> `omega run out.psi` ->
//!    `omega --trusted-artifact <manifest> out.psi` succeeds and matches
//!    direct `omega run` and `omega build` 100% bit-for-bit.

#[path = "../../support/project.rs"]
mod project;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod packed_interop;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

// ============================================================================
// Pure-Rust FIPS 180-4 SHA-256 (zero external crate dependencies)
// ============================================================================

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_hex(input: &[u8]) -> String {
    let mut state: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_length = (input.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(input.len() + 72);
    padded.extend_from_slice(input);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_length.to_be_bytes());

    let (blocks, _) = padded.as_chunks::<64>();
    for block in blocks {
        let mut schedule = [0u32; 64];
        for (word_index, slot) in schedule.iter_mut().enumerate().take(16) {
            let offset = word_index * 4;
            *slot = u32::from_be_bytes([
                block[offset],
                block[offset + 1],
                block[offset + 2],
                block[offset + 3],
            ]);
        }
        for word_index in 16..64 {
            let previous_15 = schedule[word_index - 15];
            let previous_2 = schedule[word_index - 2];
            let sigma0 =
                previous_15.rotate_right(7) ^ previous_15.rotate_right(18) ^ (previous_15 >> 3);
            let sigma1 =
                previous_2.rotate_right(17) ^ previous_2.rotate_right(19) ^ (previous_2 >> 10);
            schedule[word_index] = schedule[word_index - 16]
                .wrapping_add(sigma0)
                .wrapping_add(schedule[word_index - 7])
                .wrapping_add(sigma1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = state;
        for round in 0..64 {
            let sum1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let choice = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(sum1)
                .wrapping_add(choice)
                .wrapping_add(SHA256_K[round])
                .wrapping_add(schedule[round]);
            let sum0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let majority = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = sum0.wrapping_add(majority);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        state[5] = state[5].wrapping_add(f);
        state[6] = state[6].wrapping_add(g);
        state[7] = state[7].wrapping_add(h);
    }

    let mut hex = String::with_capacity(64);
    for word in state {
        use std::fmt::Write;
        let _ = write!(&mut hex, "{word:08x}");
    }
    hex
}

fn first_diff_offset(left: &[u8], right: &[u8]) -> Option<usize> {
    let common = left.len().min(right.len());
    for offset in 0..common {
        if left[offset] != right[offset] {
            return Some(offset);
        }
    }
    if left.len() != right.len() {
        Some(common)
    } else {
        None
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("resolve repository root")
}

fn copy_source_tree(source: &Path, destination: &Path) {
    fs::create_dir_all(destination).expect("create destination directory");
    for entry in fs::read_dir(source).expect("read source directory") {
        let entry = entry.expect("read directory entry");
        let name = entry.file_name();
        let name_text = name.to_string_lossy();
        if name_text.starts_with('.') || name_text == "target" || name_text == "build" {
            continue;
        }
        let from = entry.path();
        let to = destination.join(&name);
        if from.is_dir() {
            copy_source_tree(&from, &to);
        } else if from.is_file() {
            fs::copy(&from, &to).expect("copy source file");
        }
    }
}

fn stage_inline_files(destination: &Path, files: &[(&str, &str)]) {
    fs::create_dir_all(destination).expect("create inline destination");
    project::write(destination, files);
}

fn parse_manifest(output: &Output, label: &str) -> String {
    let stdout = String::from_utf8_lossy(&output.stdout);
    stdout
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .unwrap_or_else(|| {
            panic!(
                "{label}: missing `Psi manifest ` line\nstdout:\n{stdout}\nstderr:\n{}",
                String::from_utf8_lossy(&output.stderr)
            )
        })
        .to_owned()
}

fn parse_published_executable(report: &str, prefix: &str, label: &str) -> PathBuf {
    report
        .lines()
        .find_map(|line| line.strip_prefix(prefix))
        .map(PathBuf::from)
        .unwrap_or_else(|| panic!("{label}: missing `{prefix}` line in report:\n{report}"))
}

fn omega_with_environment(
    directory: &Path,
    arguments: &[&str],
    environment_variables: &[(&str, &str)],
) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .args(arguments)
        .current_dir(directory)
        .stdin(Stdio::null());
    for &(key, value) in environment_variables {
        command.env(key, value);
    }
    command.output().expect("omega runs")
}

#[derive(Debug, PartialEq, Eq)]
struct GuestOutcome {
    exit_code: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

fn run_omega_observed(
    working_directory: &Path,
    _outputs_directory: &Path,
    arguments: &[&str],
    environment_variables: &[(&str, &str)],
    label: &str,
) -> Result<GuestOutcome, String> {
    let mut full_arguments = vec!["run"];
    full_arguments.extend_from_slice(arguments);
    let output = omega_with_environment(working_directory, &full_arguments, environment_variables);
    let exit_code = output.status.code().ok_or_else(|| {
        format!(
            "{label}: `omega {}` terminated by signal",
            full_arguments.join(" ")
        )
    })?;
    if matches!(exit_code, 200 | 202 | 203) {
        return Err(format!(
            "{label}: `omega {}` failed (exit {exit_code}):\nstdout:\n{}\nstderr:\n{}",
            full_arguments.join(" "),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(GuestOutcome {
        exit_code,
        stdout: output.stdout,
        stderr: output.stderr,
    })
}

fn run_binary_observed(
    executable: &Path,
    working_directory: &Path,
) -> Result<GuestOutcome, String> {
    let output = Command::new(executable)
        .current_dir(working_directory)
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("failed to execute {}: {error}", executable.display()))?;
    let exit_code = output
        .status
        .code()
        .ok_or_else(|| format!("{} terminated by signal", executable.display()))?;
    Ok(GuestOutcome {
        exit_code,
        stdout: output.stdout,
        stderr: output.stderr,
    })
}

fn check_outcomes_match(
    label: &str,
    expected_name: &str,
    expected: &GuestOutcome,
    actual_name: &str,
    actual: &GuestOutcome,
) -> Result<(), String> {
    if expected.exit_code != actual.exit_code {
        return Err(format!(
            "{label}: exit code mismatch ({expected_name}={} vs {actual_name}={})\n{expected_name} stdout: {:?}\n{actual_name} stdout: {:?}\n{expected_name} stderr: {:?}\n{actual_name} stderr: {:?}",
            expected.exit_code,
            actual.exit_code,
            String::from_utf8_lossy(&expected.stdout),
            String::from_utf8_lossy(&actual.stdout),
            String::from_utf8_lossy(&expected.stderr),
            String::from_utf8_lossy(&actual.stderr),
        ));
    }
    if expected.stdout != actual.stdout {
        return Err(format!(
            "{label}: stdout mismatch ({expected_name} vs {actual_name})\n{expected_name}: {:?}\n{actual_name}: {:?}",
            String::from_utf8_lossy(&expected.stdout),
            String::from_utf8_lossy(&actual.stdout),
        ));
    }
    if expected.stderr != actual.stderr {
        return Err(format!(
            "{label}: stderr mismatch ({expected_name} vs {actual_name})\n{expected_name}: {:?}\n{actual_name}: {:?}",
            String::from_utf8_lossy(&expected.stderr),
            String::from_utf8_lossy(&actual.stderr),
        ));
    }
    Ok(())
}

enum ProgramSource<'a> {
    Sample(&'a str),
    Inline(&'a [(&'a str, &'a str)]),
}

struct TortureCase<'a> {
    name: &'a str,
    source: ProgramSource<'a>,
    test_contained_untrusted_run: bool,
}

fn generate_host_lock(
    source_root: &Path,
    lock_destination: &Path,
    host_target: &str,
    label: &str,
) -> Result<(String, String), String> {
    let review = project::omega(
        source_root,
        &[
            "packages",
            "update",
            "--project",
            ".",
            "--offline",
            "--target",
            host_target,
            "--dangerously-accept-all",
        ],
    );
    if !review.status.success() {
        return Err(format!(
            "{label}: `omega packages update` failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&review.stdout),
            String::from_utf8_lossy(&review.stderr)
        ));
    }
    let lock_source = source_root.join("omega.lock");
    let lock_bytes = fs::read(&lock_source)
        .map_err(|error| format!("{label}: failed to read generated omega.lock: {error}"))?;
    fs::write(lock_destination, &lock_bytes)
        .map_err(|error| format!("{label}: failed to write approved lock: {error}"))?;
    let _ = fs::remove_file(&lock_source);
    let digest = wire::crypto::blake3::hash(&lock_bytes).to_hex().to_string();
    Ok((lock_destination.to_string_lossy().into_owned(), digest))
}

fn verify_case_roundtrip_and_determinism(
    case: &TortureCase<'_>,
    host_target: &str,
) -> Result<(), String> {
    let label = case.name;
    let source_directory =
        TemporaryDirectory::create(&format!("psi-det-src-{label}"), false).unwrap();
    let temporary_a = TemporaryDirectory::create(&format!("psi-det-alpha-{label}"), false).unwrap();
    let temporary_b = TemporaryDirectory::create(&format!("psi-det-beta-{label}"), false).unwrap();
    let consumer = TemporaryDirectory::create(&format!("psi-det-consumer-{label}"), false).unwrap();

    let source_root = source_directory.path().join("project");
    match case.source {
        ProgramSource::Sample(relative) => {
            let sample_directory = repo_root().join(relative);
            copy_source_tree(&sample_directory, &source_root);
        }
        ProgramSource::Inline(files) => {
            stage_inline_files(&source_root, files);
        }
    }

    // 1. Emit .psi twice into two fresh, differently-named output temp
    //    directories and verify identical SHA-256 bytes and manifest identity.
    let psi_path_a = temporary_a.path().join("out_a.psi");
    let psi_path_b = temporary_b.path().join("out_b_longer_name.psi");

    let emit_a = project::omega(
        &source_root,
        &[
            "--emit-psi",
            psi_path_a.to_str().unwrap(),
            "--target",
            host_target,
            "build.omg",
        ],
    );
    if !emit_a.status.success() {
        return Err(format!(
            "{label}: emit-psi (A) failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&emit_a.stdout),
            String::from_utf8_lossy(&emit_a.stderr)
        ));
    }
    let manifest_a = parse_manifest(&emit_a, &format!("{label} emit-psi A"));

    let emit_b = project::omega(
        &source_root,
        &[
            "--emit-psi",
            psi_path_b.to_str().unwrap(),
            "--target",
            host_target,
            "build.omg",
        ],
    );
    if !emit_b.status.success() {
        return Err(format!(
            "{label}: emit-psi (B) failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&emit_b.stdout),
            String::from_utf8_lossy(&emit_b.stderr)
        ));
    }
    let manifest_b = parse_manifest(&emit_b, &format!("{label} emit-psi B"));

    let psi_bytes_a = fs::read(&psi_path_a).expect("read out_a.psi");
    let psi_bytes_b = fs::read(&psi_path_b).expect("read out_b.psi");
    let psi_hash_a = sha256_hex(&psi_bytes_a);
    let psi_hash_b = sha256_hex(&psi_bytes_b);
    if manifest_a != manifest_b {
        return Err(format!(
            "{label}: Psi manifest non-determinism ({manifest_a} vs {manifest_b})"
        ));
    }
    if psi_hash_a != psi_hash_b || psi_bytes_a != psi_bytes_b {
        return Err(format!(
            "{label}: .psi SHA-256 non-determinism ({psi_hash_a} vs {psi_hash_b}, len A={}, len B={}, first diff={:?})",
            psi_bytes_a.len(),
            psi_bytes_b.len(),
            first_diff_offset(&psi_bytes_a, &psi_bytes_b)
        ));
    }

    // 2. Move .psi into a completely source-free consumer directory and verify
    //    `omega psi inspect --artifact`.
    let consumer_psi = consumer.path().join("product.psi");
    fs::write(&consumer_psi, &psi_bytes_a).expect("write consumer product.psi");

    let inspected = project::omega(
        consumer.path(),
        &["psi", "inspect", "--artifact", "product.psi"],
    );
    if !inspected.status.success() {
        return Err(format!(
            "{label}: `omega psi inspect --artifact` failed:\nstderr:\n{}",
            String::from_utf8_lossy(&inspected.stderr)
        ));
    }
    let inspect_stdout = String::from_utf8_lossy(&inspected.stdout);
    if !inspect_stdout.contains("psi program_fingerprint=") {
        return Err(format!(
            "{label}: inspect output missing program_fingerprint:\n{inspect_stdout}"
        ));
    }

    // When a program uses reviewed native bindings (e.g. bundled `system` console I/O),
    // the receiving host authorizes them via `OMEGA_HOST_PACKAGE_LOCK` + `_BLAKE3`.
    let lock_pair = if !case.test_contained_untrusted_run {
        let lock_destination = consumer.path().join("approved_host.lock");
        Some(generate_host_lock(
            &source_root,
            &lock_destination,
            host_target,
            label,
        )?)
    } else {
        None
    };
    let host_environment: Vec<(&str, &str)> = match &lock_pair {
        Some((path, digest)) => vec![
            ("OMEGA_HOST_PACKAGE_LOCK", path.as_str()),
            ("OMEGA_HOST_PACKAGE_LOCK_BLAKE3", digest.as_str()),
        ],
        None => Vec::new(),
    };

    // 3. Direct `omega run build.omg` vs saved `.psi` `omega run` (trusted and,
    //    when applicable, contained untrusted).
    let direct_run = run_omega_observed(
        &source_root,
        &temporary_a.path().join("obs_direct_run"),
        &["--target", host_target, "build.omg"],
        &[],
        &format!("{label} direct omega run"),
    )?;

    let trusted_psi_run = run_omega_observed(
        consumer.path(),
        &consumer.path().join("obs_trusted_psi_run"),
        &[
            "--trusted-artifact",
            &manifest_a,
            "--target",
            host_target,
            "product.psi",
        ],
        &host_environment,
        &format!("{label} trusted psi run"),
    )?;
    check_outcomes_match(
        label,
        "direct omega run",
        &direct_run,
        "omega run --trusted-artifact product.psi",
        &trusted_psi_run,
    )?;

    if case.test_contained_untrusted_run {
        let untrusted_psi_run = run_omega_observed(
            consumer.path(),
            &consumer.path().join("obs_contained_psi_run"),
            &["--target", host_target, "product.psi"],
            &[],
            &format!("{label} contained psi run"),
        )?;
        check_outcomes_match(
            label,
            "direct omega run",
            &direct_run,
            "omega run product.psi (contained)",
            &untrusted_psi_run,
        )?;
    }

    // 4. Direct `omega build` twice into fresh output temp dirs -> identical
    //    SHA-256 native executable bytes.
    let build_directory_a = temporary_a.path().join("out_direct_a");
    let report_path_a = temporary_a.path().join("report_a.txt");
    let build_a = project::omega(
        &source_root,
        &[
            "build",
            "--target",
            host_target,
            "--build-dir",
            build_directory_a.to_str().unwrap(),
            "--report-file",
            report_path_a.to_str().unwrap(),
            "build.omg",
        ],
    );
    if !build_a.status.success() {
        return Err(format!(
            "{label}: direct `omega build` (A) failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&build_a.stdout),
            String::from_utf8_lossy(&build_a.stderr)
        ));
    }
    let report_a = fs::read_to_string(&report_path_a).expect("read report_a.txt");
    let executable_path_a = parse_published_executable(
        &report_a,
        "published native output to ",
        &format!("{label} direct build A"),
    );

    let build_directory_b = temporary_b.path().join("out_direct_b");
    let report_path_b = temporary_b.path().join("report_b.txt");
    let build_b = project::omega(
        &source_root,
        &[
            "build",
            "--target",
            host_target,
            "--build-dir",
            build_directory_b.to_str().unwrap(),
            "--report-file",
            report_path_b.to_str().unwrap(),
            "build.omg",
        ],
    );
    if !build_b.status.success() {
        return Err(format!(
            "{label}: direct `omega build` (B) failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&build_b.stdout),
            String::from_utf8_lossy(&build_b.stderr)
        ));
    }
    let report_b = fs::read_to_string(&report_path_b).expect("read report_b.txt");
    let executable_path_b = parse_published_executable(
        &report_b,
        "published native output to ",
        &format!("{label} direct build B"),
    );

    let executable_bytes_a = fs::read(&executable_path_a).expect("read direct executable A");
    let executable_bytes_b = fs::read(&executable_path_b).expect("read direct executable B");
    let executable_hash_a = sha256_hex(&executable_bytes_a);
    let executable_hash_b = sha256_hex(&executable_bytes_b);
    if executable_hash_a != executable_hash_b || executable_bytes_a != executable_bytes_b {
        return Err(format!(
            "{label}: direct native executable SHA-256 non-determinism ({executable_hash_a} vs {executable_hash_b}, len A={}, len B={}, first diff={:?})",
            executable_bytes_a.len(),
            executable_bytes_b.len(),
            first_diff_offset(&executable_bytes_a, &executable_bytes_b)
        ));
    }

    // 5. Build native executable from saved `.psi` via `--trusted-artifact` and
    //    assert 100% bit-for-bit identical native executable bytes to direct build.
    let build_directory_psi = consumer.path().join("out_from_psi");
    let build_from_psi = omega_with_environment(
        consumer.path(),
        &[
            "--trusted-artifact",
            &manifest_a,
            "--target",
            host_target,
            "--build-dir",
            build_directory_psi.to_str().unwrap(),
            "product.psi",
        ],
        &host_environment,
    );
    if !build_from_psi.status.success() {
        return Err(format!(
            "{label}: `omega --trusted-artifact` build from .psi failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&build_from_psi.stdout),
            String::from_utf8_lossy(&build_from_psi.stderr)
        ));
    }
    let psi_build_stdout = String::from_utf8_lossy(&build_from_psi.stdout);
    let executable_path_psi = parse_published_executable(
        &psi_build_stdout,
        "executable ",
        &format!("{label} trusted-artifact build"),
    );
    let executable_bytes_psi =
        fs::read(&executable_path_psi).expect("read executable built from .psi");
    let executable_hash_psi = sha256_hex(&executable_bytes_psi);
    if executable_hash_a != executable_hash_psi || executable_bytes_a != executable_bytes_psi {
        return Err(format!(
            "{label}: native executable from .psi differs from direct `omega build` ({executable_hash_a} vs {executable_hash_psi}, direct len={}, psi len={}, first diff={:?})",
            executable_bytes_a.len(),
            executable_bytes_psi.len(),
            first_diff_offset(&executable_bytes_a, &executable_bytes_psi)
        ));
    }

    // 6. Execute both native binaries and assert 100% bit-for-bit agreement with
    //    direct `omega run` and saved `.psi` `omega run`.
    let run_directory_direct = temporary_a.path().join("run_direct");
    let run_directory_psi = consumer.path().join("run_psi");
    fs::create_dir_all(&run_directory_direct).unwrap();
    fs::create_dir_all(&run_directory_psi).unwrap();

    let native_direct_output = run_binary_observed(&executable_path_a, &run_directory_direct)?;
    let native_psi_output = run_binary_observed(&executable_path_psi, &run_directory_psi)?;

    check_outcomes_match(
        label,
        "direct omega run",
        &direct_run,
        "native executable (direct build)",
        &native_direct_output,
    )?;
    check_outcomes_match(
        label,
        "native executable (direct build)",
        &native_direct_output,
        "native executable (from .psi)",
        &native_psi_output,
    )?;
    Ok(())
}

// ============================================================================
// Curated 38 diverse complex sample programs across every domain
// ============================================================================

const SAMPLE_PROGRAMS: &[(&str, &str)] = &[
    // Algorithms & generics
    (
        "dijkstra_binary_heap",
        "samples/programs/algorithms/dijkstra_binary_heap",
    ),
    ("horner_eval", "samples/programs/algorithms/horner_eval"),
    (
        "insertion_sort",
        "samples/programs/algorithms/insertion_sort",
    ),
    ("longest_run", "samples/programs/algorithms/longest_run"),
    ("maze_flood", "samples/programs/algorithms/maze_flood"),
    (
        "record_range_search",
        "samples/programs/algorithms/record_range_search",
    ),
    (
        "topological_order",
        "samples/programs/algorithms/topological_order",
    ),
    // Arithmetic, floats & bignums
    ("bit_shift", "samples/programs/arithmetic/bit_shift"),
    (
        "collatz_sequence",
        "samples/programs/arithmetic/collatz_sequence",
    ),
    ("digital_root", "samples/programs/arithmetic/digital_root"),
    ("dot_product", "samples/programs/arithmetic/dot_product"),
    ("dual_float", "samples/programs/arithmetic/dual_float"),
    ("euclid_gcd", "samples/programs/arithmetic/euclid_gcd"),
    (
        "fibonacci_golden",
        "samples/programs/arithmetic/fibonacci_golden",
    ),
    (
        "fixed_limb_bignum",
        "samples/programs/arithmetic/fixed_limb_bignum",
    ),
    ("prime_sieve", "samples/programs/arithmetic/prime_sieve"),
    ("stats_compute", "samples/programs/arithmetic/stats_compute"),
    ("xorshift_prng", "samples/programs/arithmetic/xorshift_prng"),
    // Generics & collections & slices
    (
        "generic_counters",
        "samples/programs/basics/generic_counters",
    ),
    ("bitset_sieve", "samples/programs/collections/bitset_sieve"),
    (
        "disjoint_union_find",
        "samples/programs/collections/disjoint_union_find",
    ),
    (
        "generic_ring_buffer",
        "samples/programs/collections/generic_ring_buffer",
    ),
    ("heat_grid", "samples/programs/collections/heat_grid"),
    (
        "matrix_multiply",
        "samples/programs/collections/matrix_multiply",
    ),
    (
        "open_address_map",
        "samples/programs/collections/open_address_map",
    ),
    (
        "run_length_encode",
        "samples/programs/collections/run_length_encode",
    ),
    (
        "segmented_packet_checksum",
        "samples/programs/collections/segmented_packet_checksum",
    ),
    ("subslice_sum", "samples/programs/collections/subslice_sum"),
    // Interpreters & sums
    (
        "calculator_rpn",
        "samples/programs/interpreters/calculator_rpn",
    ),
    (
        "expression_parser",
        "samples/programs/interpreters/expression_parser",
    ),
    ("stack_vm", "samples/programs/interpreters/stack_vm"),
    (
        "token_interpreter",
        "samples/programs/interpreters/token_interpreter",
    ),
    // Scientific (heavy floats + structs)
    (
        "quantum_wavepacket_evolution",
        "samples/programs/scientific/quantum_wavepacket_evolution",
    ),
    (
        "variant_record_normalization",
        "samples/programs/scientific/variant_record_normalization",
    ),
    // Simulation & systems (providers, atomics, wire protocols)
    ("enigma", "samples/programs/simulation/enigma"),
    ("game_of_life", "samples/programs/simulation/game_of_life"),
    ("account_ledger", "samples/programs/systems/account_ledger"),
    ("atomics_cross", "samples/programs/systems/atomics_cross"),
    ("bank_ledger", "samples/programs/systems/bank_ledger"),
    (
        "round_robin_jobs",
        "samples/programs/systems/round_robin_jobs",
    ),
    // Text codecs & verification proofs
    (
        "fletcher_checksum",
        "samples/programs/text/fletcher_checksum",
    ),
    ("huffman_codec", "samples/programs/text/huffman_codec"),
    ("shapes_area", "samples/programs/verification/shapes_area"),
    (
        "verified_sorted_insert",
        "samples/programs/verification/verified_sorted_insert",
    ),
];

const MULTI_HOST_BUILD: &str = r#"use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "psi_torture_app" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#;

const SYNTHETIC_NESTED_SUMS_GENERICS: &str = r#"data Pair<A [copy], B [copy]> [copy] {
    first: A;
    second: B;
}

data Expr [copy] {
    case Lit(value: i64);
    case Add(left: i64, right: i64);
    case Mul(left: i64, right: i64);
}

machine eval(expr: Expr) -> i64 {
    let outcome: i64 = match expr {
        Expr::Lit { value } -> value,
        Expr::Add { left, right } -> {
            match left >= -1000 && left <= 1000 && right >= -1000 && right <= 1000 {
                true -> left + right,
                false -> 0,
            }
        },
        Expr::Mul { left, right } -> {
            match left >= -1000 && left <= 1000 && right >= -1000 && right <= 1000 {
                true -> left * right,
                false -> 0,
            }
        },
    };
    outcome
}

machine swap_pair<A [copy], B [copy]>(pair: Pair<A, B>) -> Pair<B, A> {
    Pair::<B, A> { first: pair.second, second: pair.first }
}

machine main() crashes? Trap {
    let e1: Expr = Expr::Add { left: 17, right: 25 };
    let e2: Expr = Expr::Mul { left: 6, right: 7 };
    let p: Pair<i64, i64> = Pair::<i64, i64> { first: eval(e1), second: eval(e2) };
    let q: Pair<i64, i64> = swap_pair::<i64, i64>(p);
    transition q.first == 42 && q.second == 42 {
        true -> ok(),
        false -> bad(),
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

const SYNTHETIC_FLOAT_AND_SLICE_CODEC: &str = r#"data Sample [copy] {
    weight: f64;
    scale: f32;
    tag: u8;
}

machine accumulate(items: @[Sample]) -> f64 {
    transition { _ -> step(items, 0.0, 0) }
    machine step(items: @[Sample], total: f64, index: u64) -> f64
        requires index <= items.length
        terminates by items.length - index
    {
        transition index < items.length {
            true -> add_one(items, total, index),
            false -> total,
        }
    }
    machine add_one(items: @[Sample], total: f64, index: u64) -> f64
        requires index < items.length
        terminates by items.length - index
    {
        let item: Sample = items[index];
        transition { _ -> step(items, total + item.weight, index + 1) }
    }
}

machine main() crashes? Trap {
    let items: [Sample; 4] = [
        Sample { weight: 1.5, scale: 2.0f32, tag: 1u8 },
        Sample { weight: 2.25, scale: 3.0f32, tag: 2u8 },
        Sample { weight: 3.75, scale: 4.0f32, tag: 3u8 },
        Sample { weight: 4.5, scale: 5.0f32, tag: 4u8 }
    ];
    let sum: f64 = accumulate(@items[..]);
    transition sum == 12.0 {
        true -> ok(),
        false -> bad(),
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

const SYNTHETIC_MULTI_PACKAGE_BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "multi_pkg_torture" };
    mutable kit_dep: DependencyDescription = |dependency|::from_source(Source::Path { location: "kit" });
    |dependency|::with_alias(@mutable kit_dep, "kit");
    _ = Build::dependency(builder, kit_dep);
    mutable math_dep: DependencyDescription = |dependency|::from_source(Source::Path { location: "mathlib" });
    |dependency|::with_alias(@mutable math_dep, "mathlib");
    _ = Build::dependency(builder, math_dep);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#;

const SYNTHETIC_MULTI_PACKAGE_MAIN: &str = r#"use {kit}/main.omg as kit;
use {mathlib}/main.omg as mathlib;
use helper.omg as helper;

machine main() crashes? Trap {
    let box_val: |kit|::Boxed<i64> = |kit|::wrap::<i64>(10);
    let inner: i64 = box_val.inner;
    transition inner >= -1000 && inner <= 1000 {
        true -> step_affine(inner),
        false -> bad(),
    }
    machine step_affine(inner: i64) crashes? Trap
        requires inner >= -1000 && inner <= 1000
    {
        let boosted: i64 = |mathlib|::affine(inner, 3, 12);
        transition boosted >= -1000000 && boosted <= 1000000 {
            true -> step_even(boosted),
            false -> bad(),
        }
    }
    machine step_even(boosted: i64) crashes? Trap
        requires boosted >= -1000000 && boosted <= 1000000
    {
        let final_val: i64 = |helper|::verify_even(boosted);
        transition final_val == 42 {
            true -> ok(),
            false -> bad(),
        }
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

const SYNTHETIC_MULTI_PACKAGE_HELPER: &str = r#"public machine verify_even(value: i64) -> i64
    requires value >= -1000000 && value <= 1000000
{
    transition (value % 2) == 0 {
        true -> value,
        false -> value + 1,
    }
}
"#;

const SYNTHETIC_KIT_BUILD: &str = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "kit_pkg" };
}
"#;

const SYNTHETIC_KIT_MAIN: &str = r#"public data Boxed<T [copy]> [copy] {
    inner: T;
}

public machine wrap<T [copy]>(value: T) -> Boxed<T> {
    Boxed::<T> { inner: value }
}
"#;

const SYNTHETIC_MATHLIB_BUILD: &str = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "mathlib_pkg" };
}
"#;

const SYNTHETIC_MATHLIB_MAIN: &str = r#"public machine affine(x: i64, slope: i64, bias: i64) -> i64
    requires x >= -1000 && x <= 1000
    requires slope >= -1000 && slope <= 1000
    requires bias >= -1000 && bias <= 1000
{
    x * slope + bias
}
"#;

fn run_sample_batch(batch_name: &str, samples: &[(&str, &str)]) {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host.target_name();

    let mut failures = Vec::new();
    let mut passed = 0usize;
    for &(name, relative_path) in samples {
        let case = TortureCase {
            name,
            source: ProgramSource::Sample(relative_path),
            test_contained_untrusted_run: false,
        };
        match verify_case_roundtrip_and_determinism(&case, host_target) {
            Ok(()) => passed += 1,
            Err(error) => failures.push(error),
        }
    }
    eprintln!(
        "{batch_name}: {passed}/{} passed, {} failed",
        samples.len(),
        failures.len()
    );
    assert!(
        failures.is_empty(),
        "{batch_name}: {} sample program(s) failed:\n\n{}",
        failures.len(),
        failures.join("\n\n---\n\n")
    );
}

#[test]
fn sample_batch_01_algorithms() {
    assert!(SAMPLE_PROGRAMS.len() >= 40);
    run_sample_batch("batch_01_algorithms", &SAMPLE_PROGRAMS[0..7]);
}

#[test]
fn sample_batch_02_arithmetic_part1() {
    run_sample_batch("batch_02_arithmetic_part1", &SAMPLE_PROGRAMS[7..13]);
}

#[test]
fn sample_batch_03_arithmetic_part2() {
    run_sample_batch("batch_03_arithmetic_part2", &SAMPLE_PROGRAMS[13..18]);
}

#[test]
fn sample_batch_04_collections_part1() {
    run_sample_batch("batch_04_collections_part1", &SAMPLE_PROGRAMS[18..24]);
}

#[test]
fn sample_batch_05_collections_part2() {
    run_sample_batch("batch_05_collections_part2", &SAMPLE_PROGRAMS[24..28]);
}

#[test]
fn sample_batch_06_interpreters_and_scientific() {
    run_sample_batch(
        "batch_06_interpreters_and_scientific",
        &SAMPLE_PROGRAMS[28..34],
    );
}

#[test]
fn sample_batch_07_simulation_systems_and_verification() {
    run_sample_batch(
        "batch_07_simulation_systems_and_verification",
        &SAMPLE_PROGRAMS[34..],
    );
}

#[test]
fn synthetic_generics_floats_and_multipackage_psi_roundtrip_and_determinism() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host.target_name();

    let cases = [
        TortureCase {
            name: "synthetic_nested_sums_generics",
            source: ProgramSource::Inline(&[
                ("build.omg", MULTI_HOST_BUILD),
                ("main.omg", SYNTHETIC_NESTED_SUMS_GENERICS),
            ]),
            test_contained_untrusted_run: true,
        },
        TortureCase {
            name: "synthetic_float_and_slice_codec",
            source: ProgramSource::Inline(&[
                ("build.omg", MULTI_HOST_BUILD),
                ("main.omg", SYNTHETIC_FLOAT_AND_SLICE_CODEC),
            ]),
            test_contained_untrusted_run: true,
        },
        TortureCase {
            name: "synthetic_multi_package_build",
            source: ProgramSource::Inline(&[
                ("build.omg", SYNTHETIC_MULTI_PACKAGE_BUILD),
                ("main.omg", SYNTHETIC_MULTI_PACKAGE_MAIN),
                ("helper.omg", SYNTHETIC_MULTI_PACKAGE_HELPER),
                ("kit/build.omg", SYNTHETIC_KIT_BUILD),
                ("kit/main.omg", SYNTHETIC_KIT_MAIN),
                ("mathlib/build.omg", SYNTHETIC_MATHLIB_BUILD),
                ("mathlib/main.omg", SYNTHETIC_MATHLIB_MAIN),
            ]),
            test_contained_untrusted_run: true,
        },
    ];

    let mut failures = Vec::new();
    for case in &cases {
        if let Err(error) = verify_case_roundtrip_and_determinism(case, host_target) {
            failures.push(error);
        }
    }
    assert!(
        failures.is_empty(),
        "{} synthetic case(s) failed:\n\n{}",
        failures.len(),
        failures.join("\n\n---\n\n")
    );
}

#[test]
fn all_six_hosted_targets_psi_and_native_determinism() {
    let all_targets = [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
        "windows_arm64",
    ];

    let source_directory = TemporaryDirectory::create("psi-det-6host-src", false).unwrap();
    let temporary_a = TemporaryDirectory::create("psi-det-6host-alpha", false).unwrap();
    let temporary_b = TemporaryDirectory::create("psi-det-6host-beta", false).unwrap();
    let consumer = TemporaryDirectory::create("psi-det-6host-consumer", false).unwrap();

    let source_root = source_directory.path().join("project");
    let files = &[
        ("build.omg", MULTI_HOST_BUILD),
        ("main.omg", SYNTHETIC_NESTED_SUMS_GENERICS),
    ];
    stage_inline_files(&source_root, files);

    let psi_a = temporary_a.path().join("all6_a.psi");
    let psi_b = temporary_b.path().join("all6_b_longer.psi");

    let mut emit_arguments_a = vec!["--emit-psi", psi_a.to_str().unwrap()];
    let mut emit_arguments_b = vec!["--emit-psi", psi_b.to_str().unwrap()];
    for target_name in all_targets {
        emit_arguments_a.extend(["--target", target_name]);
        emit_arguments_b.extend(["--target", target_name]);
    }
    emit_arguments_a.push("build.omg");
    emit_arguments_b.push("build.omg");

    let output_a = project::omega(&source_root, &emit_arguments_a);
    assert!(
        output_a.status.success(),
        "6-target emit-psi (A) failed: {}",
        String::from_utf8_lossy(&output_a.stderr)
    );
    let manifest_a = parse_manifest(&output_a, "6-target emit A");

    let output_b = project::omega(&source_root, &emit_arguments_b);
    assert!(
        output_b.status.success(),
        "6-target emit-psi (B) failed: {}",
        String::from_utf8_lossy(&output_b.stderr)
    );
    let manifest_b = parse_manifest(&output_b, "6-target emit B");

    let bytes_a = fs::read(&psi_a).unwrap();
    let bytes_b = fs::read(&psi_b).unwrap();
    assert_eq!(manifest_a, manifest_b, "6-target manifest non-determinism");
    assert_eq!(
        sha256_hex(&bytes_a),
        sha256_hex(&bytes_b),
        "6-target .psi SHA-256 non-determinism (first diff={:?})",
        first_diff_offset(&bytes_a, &bytes_b)
    );
    assert_eq!(bytes_a, bytes_b);

    let consumer_psi = consumer.path().join("all6.psi");
    fs::write(&consumer_psi, &bytes_a).unwrap();

    // Build all 6 targets twice from saved .psi into two fresh build dirs and
    // verify byte-for-byte SHA-256 determinism on every single target binary.
    let first_build_directory = consumer.path().join("out_1");
    let second_build_directory = consumer.path().join("out_2");
    let mut first_build_arguments = vec![
        "--trusted-artifact",
        &manifest_a,
        "--build-dir",
        first_build_directory.to_str().unwrap(),
    ];
    let mut second_build_arguments = vec![
        "--trusted-artifact",
        &manifest_a,
        "--build-dir",
        second_build_directory.to_str().unwrap(),
    ];
    for target_name in all_targets {
        first_build_arguments.extend(["--target", target_name]);
        second_build_arguments.extend(["--target", target_name]);
    }
    first_build_arguments.push("all6.psi");
    second_build_arguments.push("all6.psi");

    let first_build = project::omega(consumer.path(), &first_build_arguments);
    assert!(
        first_build.status.success(),
        "6-target build 1 failed: {}",
        String::from_utf8_lossy(&first_build.stderr)
    );
    let second_build = project::omega(consumer.path(), &second_build_arguments);
    assert!(
        second_build.status.success(),
        "6-target build 2 failed: {}",
        String::from_utf8_lossy(&second_build.stderr)
    );

    let first_executable_paths: Vec<PathBuf> = String::from_utf8_lossy(&first_build.stdout)
        .lines()
        .filter_map(|line| line.strip_prefix("executable "))
        .map(PathBuf::from)
        .collect();
    let second_executable_paths: Vec<PathBuf> = String::from_utf8_lossy(&second_build.stdout)
        .lines()
        .filter_map(|line| line.strip_prefix("executable "))
        .map(PathBuf::from)
        .collect();
    assert_eq!(first_executable_paths.len(), all_targets.len());
    assert_eq!(second_executable_paths.len(), all_targets.len());

    for (first_executable_path, second_executable_path) in first_executable_paths
        .iter()
        .zip(second_executable_paths.iter())
    {
        let first_executable_bytes = fs::read(first_executable_path).unwrap();
        let second_executable_bytes = fs::read(second_executable_path).unwrap();
        assert_eq!(
            sha256_hex(&first_executable_bytes),
            sha256_hex(&second_executable_bytes),
            "6-target native executable non-determinism for {} vs {} (first diff={:?})",
            first_executable_path.display(),
            second_executable_path.display(),
            first_diff_offset(&first_executable_bytes, &second_executable_bytes)
        );
        assert_eq!(first_executable_bytes, second_executable_bytes);
    }
}
