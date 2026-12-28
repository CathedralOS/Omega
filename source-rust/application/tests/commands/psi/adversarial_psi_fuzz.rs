// Deterministic adversarial zero-panic / zero-ICE / zero-OOM fuzzer for:
// 1. CLI `omega --check` on malformed `.omg` inputs (invalid UTF-8, null bytes, 200-deep
//    nesting, huge literals, truncated generics) — asserting clean exit-1 diagnostics.
// 2. `terminal-codec` / `terminal-wire` (`CanonicalTerminalArtifact::from_bytes`) and
//    `omega psi inspect --artifact` on 360+ deterministic bit-flipped, truncated,
//    length-overflowed, and synthetic corrupted `.psi` wire artifacts — asserting
//    zero panics, zero OOMs, and clean fail-closed errors on every corrupted artifact.

use platform_custody::temporary_directory::TemporaryDirectory;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::process::{Command, Stdio};
use terminal_codec::CanonicalTerminalArtifact;

struct DeterministicRng {
    state: u64,
}

impl DeterministicRng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        let mut value = self.state;
        value ^= value << 13;
        value ^= value >> 7;
        value ^= value << 17;
        self.state = value;
        value
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }
}

fn omega(project: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command.current_dir(project).stdin(Stdio::null());
    command
}

fn assert_clean_exit_one(label: &str, output: &std::process::Output) {
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let combined = format!("{stdout}{stderr}");
    let lower = combined.to_ascii_lowercase();
    assert_eq!(
        output.status.code(),
        Some(1),
        "{label}: expected clean exit code 1, got {:?}:\n{combined}",
        output.status
    );
    assert!(
        !lower.contains("panicked at")
            && !lower.contains("internal compiler error")
            && !lower.contains("thread '")
            && !lower.contains("memory allocation of"),
        "{label}: panic/ICE/OOM detected:\n{combined}"
    );
}

#[test]
fn cli_check_rejects_invalid_utf8_and_adversarial_source_cleanly() {
    let scratch = TemporaryDirectory::create("omega-cli-fuzz", false).unwrap();

    let raw_byte_cases: Vec<(&str, Vec<u8>)> = vec![
        ("invalid-utf8-ff-fe", vec![0xFF, 0xFE, 0xFD, 0x80, 0x81]),
        (
            "invalid-utf8-inside-machine",
            b"machine main() { let x = \"\xFF\xFE\xC0\xAF\"; }".to_vec(),
        ),
        (
            "invalid-utf8-truncated-multibyte",
            b"machine main() { // \xE2\x82".to_vec(),
        ),
        (
            "invalid-utf8-overlong-nul",
            b"machine main() { \xC0\x80 }".to_vec(),
        ),
        (
            "invalid-utf8-surrogate-half",
            b"machine main() { \xED\xA0\x80 }".to_vec(),
        ),
        (
            "binary-elf-header-as-omg",
            b"\x7FELF\x02\x01\x01\x00\x00\x00\x00\x00\x00\x00\x00\x00".to_vec(),
        ),
        (
            "null-bytes-only",
            vec![0u8; 128],
        ),
        (
            "unclosed-nested-parens-200",
            format!("machine main() {{ let _x: u32 = {}1u32; }}", "(".repeat(200)).into_bytes(),
        ),
        (
            "unclosed-nested-braces-200",
            format!("machine main() {} let _x: u32 = 1u32;", "{ ".repeat(200)).into_bytes(),
        ),
        (
            "unclosed-nested-generic-types-200",
            format!("data W<T> {{ v: T; }}\nmachine main(x: {}u32) {{}}", "W<".repeat(200))
                .into_bytes(),
        ),
        (
            "huge-literal-u64",
            format!("machine main() {{ let _x: u64 = {}u64; }}", "9".repeat(500)).into_bytes(),
        ),
        (
            "truncated-generic-header",
            b"data Pair<A, const N: u64> { items: [A; N +".to_vec(),
        ),
        (
            "unterminated-string-and-comment",
            b"machine main() { /* unclosed \"str".to_vec(),
        ),
        (
            "bad-const-div-zero",
            b"data Z<const N: u64> { a: [u8; N / 0u64]; }\nmachine use_z(z: Z<1u64>) {}\nmachine main() { use_z(Z::<1u64> { a: [0u8; 1] }); }".to_vec(),
        ),
        (
            "self-recursive-type-alias",
            b"data Loop = Loop;\nmachine main(x: Loop) {}".to_vec(),
        ),
    ];

    for (label, bytes) in &raw_byte_cases {
        let file = scratch.path().join(format!("{label}.omg"));
        std::fs::write(&file, bytes).unwrap();
        let output = omega(scratch.path())
            .args(["--check", file.file_name().unwrap().to_str().unwrap()])
            .output()
            .expect("run omega --check");
        assert_clean_exit_one(label, &output);
    }
}

fn emit_valid_psi_seed(scratch: &Path, name: &str, source: &str, entry: &str) -> Vec<u8> {
    let directory = scratch.join(name);
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(
        directory.join("build.omg"),
        format!(
            r#"machine build(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Package {{ name: "{name}" }}; }}"#
        ),
    )
    .unwrap();
    std::fs::write(directory.join("main.omg"), source).unwrap();
    let artifact = directory.join("seed.psi");
    let output = omega(&directory)
        .args(["psi", "inspect", "--machine", entry, "--output"])
        .arg(&artifact)
        .arg("main.omg")
        .output()
        .expect("emit valid seed psi");
    assert!(
        output.status.success(),
        "seed `{name}` failed to emit psi:\n{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let bytes = std::fs::read(&artifact).unwrap();
    // Sanity-check that the uncorrupted seed decodes cleanly.
    let _ = CanonicalTerminalArtifact::from_bytes(&bytes).expect("seed psi must decode");
    bytes
}

/// Returns the byte range of the opaque 32-byte `input_semantic.program_fingerprint`
/// inside `PSIOEXE\0` when pre-terminal optimization selections are non-empty (so
/// `input_semantic != output_semantic` is valid on the wire and `PSIART\0\0` has no outer
/// checksum over it).
fn opaque_input_semantic_fingerprint_range(bytes: &[u8]) -> Option<std::ops::Range<usize>> {
    if bytes.len() < 35 || &bytes[0..8] != b"PSIART\0\0" {
        return None;
    }
    let semantic_length =
        usize::try_from(u64::from_le_bytes(bytes[10..18].try_into().ok()?)).ok()?;
    let optimization_section_length =
        usize::try_from(u64::from_le_bytes(bytes[18..26].try_into().ok()?)).ok()?;
    let optimization_start = match bytes[26] {
        0 => 35usize,
        1 => 43usize,
        _ => return None,
    }
    .checked_add(semantic_length)?;
    let optimization_end = optimization_start.checked_add(optimization_section_length)?;
    let optimization_section = bytes.get(optimization_start..optimization_end)?;
    if optimization_section.len() < 18 || &optimization_section[0..8] != b"PSIOEXE\0" {
        return None;
    }
    let selection_length = usize::try_from(u64::from_le_bytes(
        optimization_section[10..18].try_into().ok()?,
    ))
    .ok()?;
    let decoded = CanonicalTerminalArtifact::from_bytes(bytes).ok()?;
    if decoded.optimization().selections().is_empty() {
        return None;
    }
    let fingerprint_start = optimization_start
        .checked_add(18)?
        .checked_add(selection_length)?
        .checked_add(2)?;
    let fingerprint_end = fingerprint_start.checked_add(32)?;
    (fingerprint_end <= optimization_end).then_some(fingerprint_start..fingerprint_end)
}

fn assert_wire_decode_fails_closed(label: &str, bytes: &[u8]) {
    assert_wire_decode_fails_closed_or_manifest_changes(label, bytes, None, None);
}

fn assert_wire_decode_fails_closed_or_manifest_changes(
    label: &str,
    bytes: &[u8],
    original: Option<&CanonicalTerminalArtifact>,
    mutated_in_opaque_input_fingerprint: Option<bool>,
) {
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        CanonicalTerminalArtifact::from_bytes(bytes)
    }));
    match outcome {
        Ok(Err(_)) => {}
        Ok(Ok(decoded)) => {
            if mutated_in_opaque_input_fingerprint == Some(true)
                && let Some(original_artifact) = original
            {
                assert_ne!(
                    decoded.manifest(),
                    original_artifact.manifest(),
                    "{label}: mutation inside input_semantic fingerprint left manifest unchanged"
                );
                return;
            }
            panic!(
                "{label}: corrupted .psi artifact unexpectedly decoded as valid (len={})",
                bytes.len()
            );
        }
        Err(payload) => {
            let panic_message = payload
                .downcast_ref::<&str>()
                .copied()
                .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                .unwrap_or("<non-string panic>");
            panic!(
                "{label}: terminal-wire decoder panicked with `{panic_message}` (len={})",
                bytes.len()
            );
        }
    }
}

#[test]
fn corrupted_psi_wire_artifacts_never_panic_or_oom() {
    let scratch = TemporaryDirectory::create("omega-psi-wire-fuzz", false).unwrap();

    let seed_a = emit_valid_psi_seed(
        scratch.path(),
        "seed_a",
        r#"
data Pair<A, B> { first: A; second: B; }
machine compute(x: u32, y: u64) -> u64 {
    let p: Pair<u32, u64> = Pair::<u32, u64> { first: x, second: y };
    (p.first as u64) +% p.second
}
"#,
        "compute",
    );

    let seed_b = emit_valid_psi_seed(
        scratch.path(),
        "seed_b",
        r#"
machine branchy(flag: bool8, n: u32) -> u32 crashes? Trap {
    transition flag {
        true -> ok(n +% 1u32),
        false -> fail(),
    }
    machine ok(v: u32) -> u32 { v }
    machine fail() crashes Trap { crash Trap; }
}
"#,
        "branchy",
    );

    let seeds = [("seed_a", seed_a.as_slice()), ("seed_b", seed_b.as_slice())];
    let seed_metadata: Vec<_> = seeds
        .iter()
        .map(|(_, bytes)| {
            (
                CanonicalTerminalArtifact::from_bytes(bytes).expect("seed psi must decode"),
                opaque_input_semantic_fingerprint_range(bytes),
            )
        })
        .collect();
    let mut total_cases = 0usize;
    let mut cli_samples: Vec<(String, Vec<u8>)> = Vec::new();

    // 1. Truncations: every prefix 0..48 + 32 evenly spaced prefixes up to len - 1 per seed (~160 cases).
    for (seed_name, seed) in &seeds {
        for cut in 0..48usize.min(seed.len()) {
            let label = format!("{seed_name}-trunc-head-{cut}");
            assert_wire_decode_fails_closed(&label, &seed[..cut]);
            if cut == 0 || cut == 8 || cut == 24 {
                cli_samples.push((label, seed[..cut].to_vec()));
            }
            total_cases += 1;
        }
        for step in 1..=32usize {
            let cut = (seed.len() * step) / 33;
            if cut < seed.len() {
                let label = format!("{seed_name}-trunc-mid-{step}");
                assert_wire_decode_fails_closed(&label, &seed[..cut]);
                if step == 16 || step == 32 {
                    cli_samples.push((label, seed[..cut].to_vec()));
                }
                total_cases += 1;
            }
        }
    }

    // 2. Deterministic single-bit and multi-byte flips (160 cases).
    let mut generator = DeterministicRng::new(0xFA22_0011_BEEF_CAFE);
    for iteration in 0..160usize {
        let (seed_name, seed) = seeds[iteration % seeds.len()];
        let mut mutated = seed.to_vec();
        let flips = 1 + generator.next_usize(4);
        for _ in 0..flips {
            let offset = generator.next_usize(mutated.len());
            let bit = 1u8 << generator.next_usize(8);
            mutated[offset] ^= bit;
        }
        // Only assert fail-closed when mutated actually differs from the valid seed.
        if mutated.as_slice() != seed {
            let label = format!("{seed_name}-bitflip-{iteration}");
            assert_wire_decode_fails_closed(&label, &mutated);
            if iteration < 10 {
                cli_samples.push((label, mutated));
            }
            total_cases += 1;
        }
    }

    // 3. Length-overflow / OOM bombs (60 cases): overwrite 4-byte or 8-byte spans with
    // huge u32/u64/varint counts across the artifact + synthetic PSITERM\0 headers.
    let overflow_patterns: &[&[u8]] = &[
        &[0xFF, 0xFF, 0xFF, 0xFF],
        &[0xFF, 0xFF, 0xFF, 0x7F],
        &[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF],
        &[0xFF, 0xFF, 0xFF, 0xFF, 0x0F],
        &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01],
    ];
    for iteration in 0..50usize {
        let seed_index = iteration % seeds.len();
        let (seed_name, seed) = seeds[seed_index];
        let (ref original_artifact, ref opaque_fingerprint_range) = seed_metadata[seed_index];
        let mut mutated = seed.to_vec();
        let pattern = overflow_patterns[iteration % overflow_patterns.len()];
        if mutated.len() > pattern.len() + 8 {
            let offset = 8 + generator.next_usize(mutated.len() - pattern.len() - 8);
            mutated[offset..offset + pattern.len()].copy_from_slice(pattern);
            let only_in_opaque_fingerprint = opaque_fingerprint_range
                .as_ref()
                .is_some_and(|range| offset >= range.start && offset + pattern.len() <= range.end);
            let label = format!("{seed_name}-len-overflow-{iteration}");
            assert_wire_decode_fails_closed_or_manifest_changes(
                &label,
                &mutated,
                Some(original_artifact),
                Some(only_in_opaque_fingerprint),
            );
            if iteration < 8 && !only_in_opaque_fingerprint {
                cli_samples.push((label, mutated));
            }
            total_cases += 1;
        }
    }

    // Synthetic PSITERM\0 headers with huge section/record counts.
    for synthetic_index in 0..10usize {
        let mut bomb = b"PSITERM\0".to_vec();
        let fill_byte = if synthetic_index % 2 == 0 { 0xFF } else { 0x7F };
        bomb.extend(std::iter::repeat_n(fill_byte, 16 + synthetic_index * 8));
        let label = format!("synthetic-oom-bomb-{synthetic_index}");
        assert_wire_decode_fails_closed(&label, &bomb);
        if synthetic_index < 3 {
            cli_samples.push((label, bomb));
        }
        total_cases += 1;
    }

    // 4. Trailing garbage & pure random byte blobs (30 cases).
    for iteration in 0..15usize {
        let (seed_name, seed) = seeds[iteration % seeds.len()];
        let mut mutated = seed.to_vec();
        let extra = 1 + generator.next_usize(32);
        for _ in 0..extra {
            mutated.push((generator.next_u64() & 0xFF) as u8);
        }
        let label = format!("{seed_name}-trailing-garbage-{iteration}");
        assert_wire_decode_fails_closed(&label, &mutated);
        if iteration < 2 {
            cli_samples.push((label, mutated));
        }
        total_cases += 1;
    }
    for iteration in 0..15usize {
        let length = 1 + generator.next_usize(128);
        let mut blob = Vec::with_capacity(length);
        for _ in 0..length {
            blob.push((generator.next_u64() & 0xFF) as u8);
        }
        let label = format!("random-blob-{iteration}");
        assert_wire_decode_fails_closed(&label, &blob);
        if iteration < 2 {
            cli_samples.push((label, blob));
        }
        total_cases += 1;
    }

    assert!(
        total_cases >= 360,
        "expected >= 360 corrupted .psi cases, ran {total_cases}"
    );

    // 5. Verify representative corrupted artifacts through `omega psi inspect --artifact`.
    let inspect_directory = scratch.path().join("inspect-cli");
    std::fs::create_dir_all(&inspect_directory).unwrap();
    for (label, bytes) in &cli_samples {
        let artifact = inspect_directory.join(format!("{label}.psi"));
        std::fs::write(&artifact, bytes).unwrap();
        let output = omega(&inspect_directory)
            .args([
                "psi",
                "inspect",
                "--artifact",
                artifact.file_name().unwrap().to_str().unwrap(),
            ])
            .output()
            .expect("run omega psi inspect --artifact");
        assert_clean_exit_one(&format!("cli-inspect-{label}"), &output);
    }
}
