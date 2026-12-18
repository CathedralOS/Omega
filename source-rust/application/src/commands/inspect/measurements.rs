// Support submodule for `commands::inspect`: validates external ABBA complexity measurement TSVs and screens cases individually as advisory evidence.
use std::{fmt::Write, io::Read, path::Path};

pub(super) const FORMAT_VERSION: &str = "omega-complexity-measurements-v2";
const MAX_MEASUREMENT_BYTES: u64 = 4 * 1024 * 1024;
const MAX_BINARY_BYTES: u64 = 512 * 1024 * 1024;
const MAX_METADATA_BYTES: usize = 512;
const COLUMNS: &str =
    "case\tn\ta1_ns\tb1_ns\tb2_ns\ta2_ns\ta_cycles\tb_cycles\ta_ref_ns\tb_ref_ns\taa1_ns\taa2_ns";

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct MeasurementIdentity {
    pub target_name: String,
    pub compiler_digest_hex: String, // 64-char BLAKE3 hex of `compiler_identity()`.
    pub compiler_version: String,    // `OMEGA_VERSION` baked at build time.
    pub compiler_commit: String,     // `OMEGA_COMMIT` baked at build time.
    pub selection_kind: &'static str, // `"entry"` or `"helper"`.
    pub baseline_selection: String,
    pub candidate_selection: String,
    pub baseline_psi_fingerprint: String,
    pub candidate_psi_fingerprint: String,
    pub baseline_optimizations_hex: String, // 64-char BLAKE3 hex of effective baseline optimizations.
    pub candidate_optimizations_hex: String, // 64-char BLAKE3 hex of effective candidate optimizations.
}

impl MeasurementIdentity {
    pub(super) fn format_line(&self) -> String {
        format!("format\t{FORMAT_VERSION}")
    }

    pub(super) fn target_line(&self) -> String {
        format!("target\t{}", self.target_name)
    }

    pub(super) fn compiler_line(&self) -> String {
        format!(
            "compiler\t{}\t{}\t{}",
            self.compiler_digest_hex, self.compiler_version, self.compiler_commit
        )
    }

    pub(super) fn selection_line(&self) -> String {
        format!(
            "selection\t{}\t{}\t{}",
            self.selection_kind, self.baseline_selection, self.candidate_selection
        )
    }

    pub(super) fn psi_line(&self) -> String {
        format!(
            "psi\t{}\t{}",
            self.baseline_psi_fingerprint, self.candidate_psi_fingerprint
        )
    }

    pub(super) fn optimizations_line(&self) -> String {
        format!(
            "optimizations\t{}\t{}",
            self.baseline_optimizations_hex, self.candidate_optimizations_hex
        )
    }

    pub(super) fn render_header(&self) -> String {
        format!(
            "{}\n{}\n{}\n{}\n{}\n{}",
            self.format_line(),
            self.target_line(),
            self.compiler_line(),
            self.selection_line(),
            self.psi_line(),
            self.optimizations_line(),
        )
    }
}

pub(super) fn read(
    path: &Path,
    expected: &MeasurementIdentity,
    binary_files: Option<(&Path, &Path)>,
) -> Result<(String, bool), String> {
    let file = std::fs::File::open(path).map_err(|error| error.to_string())?;
    let mut text = String::new();
    file.take(MAX_MEASUREMENT_BYTES + 1)
        .read_to_string(&mut text)
        .map_err(|error| error.to_string())?;
    if text.len() as u64 > MAX_MEASUREMENT_BYTES {
        return Err("measurement file exceeds 4 MiB".into());
    }
    compare_with_binaries(&text, expected, binary_files)
}

fn hash_binary_file(path: &Path, side: &str) -> Result<String, String> {
    let file = std::fs::File::open(path).map_err(|error| {
        format!(
            "cannot open {side} native binary {}: {error}",
            path.display()
        )
    })?;
    let metadata = file.metadata().map_err(|error| {
        format!(
            "cannot inspect {side} native binary {}: {error}",
            path.display()
        )
    })?;
    if !metadata.is_file() {
        return Err(format!(
            "{side} native binary {} is not a regular file",
            path.display()
        ));
    }
    if metadata.len() > MAX_BINARY_BYTES {
        return Err(format!(
            "{side} native binary {} exceeds 512 MiB",
            path.display()
        ));
    }
    let mut reader = file.take(MAX_BINARY_BYTES + 1);
    let mut hasher = wire::crypto::blake3::Hasher::new();
    let mut buffer = [0u8; 64 * 1024];
    let mut total_bytes = 0u64;
    loop {
        let read_count = reader.read(&mut buffer).map_err(|error| {
            format!(
                "cannot read {side} native binary {}: {error}",
                path.display()
            )
        })?;
        if read_count == 0 {
            break;
        }
        total_bytes = total_bytes.saturating_add(read_count as u64);
        if total_bytes > MAX_BINARY_BYTES {
            return Err(format!(
                "{side} native binary {} exceeds 512 MiB",
                path.display()
            ));
        }
        hasher.update(&buffer[..read_count]);
    }
    Ok(hasher.finalize().to_hex().as_str().to_owned())
}

fn validate_non_zero_hex_digest(digest: &str, side: &str) -> Result<(), String> {
    if digest.len() != 64
        || !digest
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(format!(
            "{side} native binary digest must be 64 lowercase hex characters"
        ));
    }
    if digest.bytes().all(|byte| byte == b'0') {
        return Err(format!("{side} native binary digest must be non-zero"));
    }
    Ok(())
}

fn parse_binaries_line(line: Option<&str>) -> Result<(&str, &str), String> {
    let Some(raw_line) = line else {
        return Err("missing binaries header line".into());
    };
    let mut fields = raw_line.split('\t');
    let Some("binaries") = fields.next() else {
        return Err("expected binaries header line".into());
    };
    let Some(baseline_digest) = fields.next() else {
        return Err("missing baseline native binary digest".into());
    };
    let Some(candidate_digest) = fields.next() else {
        return Err("missing candidate native binary digest".into());
    };
    if fields.next().is_some() {
        return Err("unexpected extra field on binaries header line".into());
    }
    validate_non_zero_hex_digest(baseline_digest, "baseline")?;
    validate_non_zero_hex_digest(candidate_digest, "candidate")?;
    Ok((baseline_digest, candidate_digest))
}

fn parse_declared_metadata<'a>(line: Option<&'a str>, field_name: &str) -> Result<&'a str, String> {
    let Some(raw_line) = line else {
        return Err(format!("missing {field_name} header line"));
    };
    let Some((prefix, value)) = raw_line.split_once('\t') else {
        return Err(format!("expected {field_name} header line"));
    };
    if prefix != field_name {
        return Err(format!("expected {field_name} header line"));
    }
    if value.trim().is_empty() {
        return Err(format!("{field_name} metadata must be non-empty"));
    }
    if value.len() > MAX_METADATA_BYTES {
        return Err(format!(
            "{field_name} metadata exceeds {MAX_METADATA_BYTES} bytes"
        ));
    }
    if value.chars().any(char::is_control) {
        return Err(format!(
            "{field_name} metadata must not contain control characters"
        ));
    }
    Ok(value)
}

fn compare_with_binaries(
    text: &str,
    expected: &MeasurementIdentity,
    binary_files: Option<(&Path, &Path)>,
) -> Result<(String, bool), String> {
    let mut lines = text.lines();
    match lines.next() {
        None => {
            return Err(format!(
                "missing measurement header; expected {}",
                expected.format_line()
            ));
        }
        Some(line) if line.starts_with("pair\t") => {
            return Err(format!(
                "legacy pair header is unsupported; use {} identity headers",
                expected.format_line()
            ));
        }
        Some(line) if line != expected.format_line() => {
            return Err(format!(
                "unsupported measurement format header; expected {}",
                expected.format_line()
            ));
        }
        Some(_) => {}
    }
    if lines.next() != Some(expected.target_line().as_str()) {
        return Err("target identity differs".into());
    }
    if lines.next() != Some(expected.compiler_line().as_str()) {
        return Err("compiler identity differs".into());
    }
    if lines.next() != Some(expected.selection_line().as_str()) {
        return Err("selected entry or helper identity differs".into());
    }
    if lines.next() != Some(expected.psi_line().as_str()) {
        return Err("Psi program fingerprints differ".into());
    }
    if lines.next() != Some(expected.optimizations_line().as_str()) {
        return Err("effective optimization configuration differs".into());
    }
    let (declared_baseline_digest, declared_candidate_digest) = parse_binaries_line(lines.next())?;
    let binary_status = if let Some((baseline_path, candidate_path)) = binary_files {
        let actual_baseline_digest = hash_binary_file(baseline_path, "baseline")?;
        if actual_baseline_digest != declared_baseline_digest {
            return Err("baseline native binary BLAKE3 digest differs".into());
        }
        let actual_candidate_digest = hash_binary_file(candidate_path, "candidate")?;
        if actual_candidate_digest != declared_candidate_digest {
            return Err("candidate native binary BLAKE3 digest differs".into());
        }
        "Native binaries: verified (BLAKE3 matched supplied files)"
    } else {
        "Native binaries: producer-declared (unverified; pass --baseline-binary and --candidate-binary to verify)"
    };
    let declared_hardware = parse_declared_metadata(lines.next(), "declared_hardware")?;
    let declared_environment = parse_declared_metadata(lines.next(), "declared_environment")?;
    if lines.next() != Some(COLUMNS) {
        return Err(format!("expected columns {COLUMNS}"));
    }

    let mut report = String::from("External measurements · percent change · positive is slower\n");
    let _ = writeln!(report, "  {binary_status}");
    let _ = writeln!(
        report,
        "  Producer-declared metadata (unverified by Omega):"
    );
    let _ = writeln!(report, "    hardware: {declared_hardware}");
    let _ = writeln!(report, "    environment: {declared_environment}");

    let mut cases = Vec::new();
    let mut review = false;
    let mut inconclusive = false;
    for (row_index, line) in lines.enumerate() {
        let invalid = || format!("invalid measurement on line {}", row_index + 11);
        let mut fields = line.split('\t');
        let case_name = fields
            .next()
            .filter(|field| !field.is_empty() && !field.contains(char::is_control))
            .ok_or_else(invalid)?;
        let sample_count = fields
            .next()
            .and_then(|field| field.parse::<u64>().ok())
            .filter(|count| *count >= 2 && count.is_multiple_of(2))
            .ok_or_else(invalid)?;
        let mut values = [0.0; 10];
        for slot in &mut values {
            *slot = fields
                .next()
                .and_then(|field| field.parse::<f64>().ok())
                .filter(|number| number.is_finite() && *number >= 0.0)
                .ok_or_else(invalid)?;
        }
        if fields.next().is_some() {
            return Err(invalid());
        }
        cases.push(case_name);
        if values.contains(&0.0) {
            inconclusive = true;
            let _ = writeln!(
                report,
                "  {case_name} n={sample_count} unresolved (zero measurement)"
            );
            continue;
        }
        // Columns follow an ABBA interleaved layout (`a1, b1, b2, a2`) plus
        // cycle counts, reference timings, and a same-binary control (`aa1, aa2`).
        let [
            baseline_pass_one,
            candidate_pass_one,
            candidate_pass_two,
            baseline_pass_two,
            baseline_cycles,
            candidate_cycles,
            baseline_reference,
            candidate_reference,
            control_pass_one,
            control_pass_two,
        ] = values;
        let baseline_mean = baseline_pass_one.midpoint(baseline_pass_two);
        let elapsed_ratio = candidate_pass_one.midpoint(candidate_pass_two) / baseline_mean;
        let [
            wall_percent,
            cycles_percent,
            relative_percent,
            noise_percent,
        ] = [
            elapsed_ratio,
            candidate_cycles / baseline_cycles,
            elapsed_ratio * (baseline_reference / candidate_reference),
            control_pass_two / control_pass_one,
        ]
        .map(|ratio| (ratio - 1.0) * 100.0);
        if ![
            wall_percent,
            cycles_percent,
            relative_percent,
            noise_percent,
        ]
        .iter()
        .all(|percent| percent.is_finite())
        {
            return Err(invalid());
        }
        // Require >= 10 us baseline/control floor, < 5% control drift, and >= 5%
        // change across wall, cycles, and reference-normalized time with both
        // interleaved passes agreeing in direction before calling a regression
        // or improvement.
        let verdict = if baseline_mean < 10_000.0 || control_pass_one < 10_000.0 {
            inconclusive = true;
            "below floor"
        } else if noise_percent.abs() >= 5.0 {
            inconclusive = true;
            "noisy control"
        } else if wall_percent >= 5.0
            && cycles_percent >= 5.0
            && relative_percent >= 5.0
            && candidate_pass_one > baseline_pass_one
            && candidate_pass_two > baseline_pass_two
        {
            review = true;
            "regression"
        } else if wall_percent <= -5.0
            && cycles_percent <= -5.0
            && relative_percent <= -5.0
            && candidate_pass_one < baseline_pass_one
            && candidate_pass_two < baseline_pass_two
        {
            "improvement"
        } else {
            inconclusive = true;
            "unresolved"
        };
        let _ = writeln!(
            report,
            "  {case_name} n={sample_count} wall={wall_percent:+.2}% cycles={cycles_percent:+.2}% relative={relative_percent:+.2}% same_binary={noise_percent:+.2}% {verdict}"
        );
    }
    cases.sort_unstable();
    if cases.is_empty() || cases.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err("expected distinct nonempty case names".into());
    }
    if inconclusive && !review {
        let _ = writeln!(
            report,
            "  Note: one or more measurement cases were inconclusive"
        );
    }
    Ok((report, review))
}

#[cfg(test)]
mod tests {
    use super::*;
    use platform_custody::temporary_directory::TemporaryDirectory;

    fn sample_identity() -> MeasurementIdentity {
        MeasurementIdentity {
            target_name: "linux_x86_64".to_owned(),
            compiler_digest_hex: "1".repeat(64),
            compiler_version: "0.1.0-dev".to_owned(),
            compiler_commit: "unrecorded".to_owned(),
            selection_kind: "entry",
            baseline_selection: "app::main[m1]".to_owned(),
            candidate_selection: "app::main[m1]".to_owned(),
            baseline_psi_fingerprint: "2".repeat(64),
            candidate_psi_fingerprint: "3".repeat(64),
            baseline_optimizations_hex: "4".repeat(64),
            candidate_optimizations_hex: "5".repeat(64),
        }
    }

    fn sample_document(
        identity: &MeasurementIdentity,
        baseline_binary_hex: &str,
        candidate_binary_hex: &str,
        hardware: &str,
        environment: &str,
        rows: &str,
    ) -> String {
        format!(
            "{}\nbinaries\t{baseline_binary_hex}\t{candidate_binary_hex}\ndeclared_hardware\t{hardware}\ndeclared_environment\t{environment}\n{COLUMNS}\n{rows}",
            identity.render_header(),
        )
    }

    #[test]
    fn sibling_and_control_remain_visible() {
        let identity = sample_identity();
        let baseline_digest = "a".repeat(64);
        let candidate_digest = "b".repeat(64);
        let rows = "ramp\t32\t20000\t17000\t18000\t20000\t90\t70\t50\t50\t20000\t20100\nnoise\t32\t20000\t24000\t22000\t20000\t70\t90\t50\t50\t20000\t20100";
        let document = sample_document(
            &identity,
            &baseline_digest,
            &candidate_digest,
            "x86_64 8-core 32GiB",
            "linux 6.8 performance governor",
            rows,
        );
        let (text, review) = compare_with_binaries(&document, &identity, None).unwrap();
        assert!(review && text.contains("improvement") && text.contains("regression"));
        assert!(text.contains("Native binaries: producer-declared (unverified"));
        assert!(text.contains("Producer-declared metadata (unverified by Omega):"));
        assert!(text.contains("hardware: x86_64 8-core 32GiB"));
        assert!(text.contains("environment: linux 6.8 performance governor"));

        let (noisy_text, noisy_review) =
            compare_with_binaries(&document.replace("20100", "23000"), &identity, None).unwrap();
        assert!(!noisy_review && noisy_text.contains("noisy control"));
        assert!(noisy_text.contains("inconclusive"));

        assert!(compare_with_binaries(&document.replace("24000", "NaN"), &identity, None).is_err());
        assert!(
            compare_with_binaries(&document.replace("ramp", "noise"), &identity, None).is_err()
        );
    }

    #[test]
    fn rejects_legacy_header_and_every_enforceable_identity_mismatch() {
        let identity = sample_identity();
        let baseline_digest = "a".repeat(64);
        let candidate_digest = "b".repeat(64);
        let row = "ramp\t32\t20000\t20000\t20000\t20000\t90\t90\t50\t50\t20000\t20000";

        let legacy = format!(
            "pair\tlinux_x86_64\t{}\t{}\n{COLUMNS}\n{row}",
            "2".repeat(64),
            "3".repeat(64)
        );
        let legacy_error = compare_with_binaries(&legacy, &identity, None).unwrap_err();
        assert!(
            legacy_error.contains("legacy pair header")
                && legacy_error.contains("omega-complexity-measurements-v2"),
            "{legacy_error}"
        );

        let document = sample_document(
            &identity,
            &baseline_digest,
            &candidate_digest,
            "cpu",
            "env",
            row,
        );

        let mut wrong_target = identity.clone();
        wrong_target.target_name = "linux_arm64".to_owned();
        assert!(
            compare_with_binaries(&document, &wrong_target, None)
                .unwrap_err()
                .contains("target")
        );

        let mut wrong_compiler = identity.clone();
        wrong_compiler.compiler_digest_hex = "9".repeat(64);
        assert!(
            compare_with_binaries(&document, &wrong_compiler, None)
                .unwrap_err()
                .contains("compiler")
        );

        let mut wrong_selection_kind = identity.clone();
        wrong_selection_kind.selection_kind = "helper";
        assert!(
            compare_with_binaries(&document, &wrong_selection_kind, None)
                .unwrap_err()
                .contains("entry or helper")
        );

        let mut wrong_selection_name = identity.clone();
        wrong_selection_name.candidate_selection = "app::other[m2]".to_owned();
        assert!(
            compare_with_binaries(&document, &wrong_selection_name, None)
                .unwrap_err()
                .contains("entry or helper")
        );

        let mut wrong_psi = identity.clone();
        wrong_psi.candidate_psi_fingerprint = "f".repeat(64);
        assert!(
            compare_with_binaries(&document, &wrong_psi, None)
                .unwrap_err()
                .contains("Psi")
        );

        let mut wrong_optimizations = identity.clone();
        wrong_optimizations.candidate_optimizations_hex = "e".repeat(64);
        assert!(
            compare_with_binaries(&document, &wrong_optimizations, None)
                .unwrap_err()
                .contains("optimization")
        );
    }

    #[test]
    fn validates_binary_digests_and_declared_metadata_and_verifies_real_files() {
        let identity = sample_identity();
        let row = "ramp\t32\t20000\t20000\t20000\t20000\t90\t90\t50\t50\t20000\t20000";
        let valid_a = "a".repeat(64);
        let valid_b = "b".repeat(64);
        let zero = "0".repeat(64);

        for bad_document in [
            sample_document(&identity, &zero, &valid_b, "cpu", "env", row),
            sample_document(&identity, &valid_a, &zero, "cpu", "env", row),
            sample_document(&identity, "short", &valid_b, "cpu", "env", row),
            sample_document(&identity, &"A".repeat(64), &valid_b, "cpu", "env", row),
            sample_document(&identity, &valid_a, &valid_b, "", "env", row),
            sample_document(&identity, &valid_a, &valid_b, "   ", "env", row),
            sample_document(&identity, &valid_a, &valid_b, "cpu", "", row),
            sample_document(&identity, &valid_a, &valid_b, "cpu\textra", "env", row),
            sample_document(&identity, &valid_a, &valid_b, "cpu", "env\x07bell", row),
            sample_document(&identity, &valid_a, &valid_b, &"x".repeat(513), "env", row),
        ] {
            assert!(
                compare_with_binaries(&bad_document, &identity, None).is_err(),
                "expected rejection for:\n{bad_document}"
            );
        }

        let scratch = TemporaryDirectory::create("measurement-binaries", false).unwrap();
        let baseline_path = scratch.path().join("baseline.bin");
        let candidate_path = scratch.path().join("candidate.bin");
        let wrong_path = scratch.path().join("wrong.bin");
        let tsv_path = scratch.path().join("cases.tsv");
        std::fs::write(&baseline_path, b"baseline-native-image").unwrap();
        std::fs::write(&candidate_path, b"candidate-native-image").unwrap();
        std::fs::write(&wrong_path, b"different-native-image").unwrap();
        let baseline_hash = wire::crypto::blake3::hash(b"baseline-native-image")
            .to_hex()
            .as_str()
            .to_owned();
        let candidate_hash = wire::crypto::blake3::hash(b"candidate-native-image")
            .to_hex()
            .as_str()
            .to_owned();
        let document = sample_document(
            &identity,
            &baseline_hash,
            &candidate_hash,
            "x86_64",
            "linux",
            row,
        );
        std::fs::write(&tsv_path, &document).unwrap();

        let (verified_text, verified_review) = read(
            &tsv_path,
            &identity,
            Some((baseline_path.as_path(), candidate_path.as_path())),
        )
        .unwrap();
        assert!(!verified_review);
        assert!(
            verified_text.contains("Native binaries: verified (BLAKE3 matched supplied files)"),
            "{verified_text}"
        );

        let baseline_mismatch = read(
            &tsv_path,
            &identity,
            Some((wrong_path.as_path(), candidate_path.as_path())),
        )
        .unwrap_err();
        assert!(
            baseline_mismatch.contains("baseline native binary BLAKE3 digest differs"),
            "{baseline_mismatch}"
        );

        let candidate_mismatch = read(
            &tsv_path,
            &identity,
            Some((baseline_path.as_path(), wrong_path.as_path())),
        )
        .unwrap_err();
        assert!(
            candidate_mismatch.contains("candidate native binary BLAKE3 digest differs"),
            "{candidate_mismatch}"
        );
    }
}
