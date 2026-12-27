//! Exchange complete semantic sections through the production codecs. The
//! Rust CLI still owns the envelope, including its original proof ledger.
use super::{first_diff_offset, parse_published_executable, project};
use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use terminal_codec::EncodedPsiSections;

const PAGE: usize = 1 << 20;
const FIXTURE: &str = "tests/fixtures/psi/run/packed_interop";

fn require_success(output: &Output, action: &str) {
    assert!(
        output.status.success(),
        "{action} failed ({}): {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
}

fn build_reencoder(directory: &Path) -> PathBuf {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURE);
    let report = directory.join("build.txt");
    let build = project::omega(
        &fixture,
        &[
            "build",
            "--build-dir",
            directory.join("out").to_str().unwrap(),
            "--report-file",
            report.to_str().unwrap(),
            "build.omg",
        ],
    );
    require_success(&build, "build Omega packed table fixture");
    parse_published_executable(
        &fs::read_to_string(report).unwrap(),
        "published native output to ",
        "packed tables",
    )
}

fn exchange(executable: &Path, literal_length: usize) -> usize {
    let guest = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(FIXTURE)
        .join("guest");
    let template = fs::read_to_string(guest.join("main.omg")).unwrap();
    let literal = format!("\"{}B\"", "A".repeat(literal_length - 1));
    let source = template.replace("\"AB\"", &literal);
    let plan = fs::read_to_string(guest.join("build.omg")).unwrap();
    let project = project::stage(
        "packed-guest",
        &[("build.omg", &plan), ("main.omg", &source)],
    );
    let directory = project.path();
    let emit = project::omega(directory, &["--emit-psi", "original.psi", "build.omg"]);
    require_success(&emit, "emit Rust artifact");

    let mut artifact = fs::read(directory.join("original.psi")).unwrap();
    let sections = EncodedPsiSections::parse(&artifact, Default::default()).unwrap();
    let semantic = sections.semantic();
    let start = semantic.as_ptr().addr() - artifact.as_ptr().addr();
    let input = directory.join("semantic");
    fs::write(&input, semantic).unwrap();
    let reencode = || {
        Command::new(executable)
            .current_dir(directory)
            .stdin(File::open(&input).unwrap())
            .output()
            .expect("run Omega packed table fixture")
    };
    let encoded = reencode();
    require_success(&encoded, "read Rust tables and publish Omega tables");
    let (size, rebuilt) = encoded.stdout.split_at(8);
    let operations = u64::from_le_bytes(size.try_into().unwrap()) as usize;
    assert_eq!(
        first_diff_offset(semantic, rebuilt),
        None,
        "first differing semantic byte at operations length {operations}"
    );

    // Even a missing byte in the last page must fail before publishing output.
    fs::write(&input, &semantic[..semantic.len() - 1]).unwrap();
    let truncated = reencode();
    assert_eq!(truncated.status.code(), Some(3));
    assert!(truncated.stdout.is_empty());

    artifact[start..start + rebuilt.len()].copy_from_slice(rebuilt);
    fs::write(directory.join("rebuilt.psi"), artifact).unwrap();
    let run = project::omega(directory, &["run", "rebuilt.psi"]);
    require_success(&run, "run Omega tables with Rust");
    assert!(run.stdout.is_empty() && run.stderr.is_empty());
    operations
}

#[test]
fn saved_program_crosses_packed_page_boundaries() {
    let build = TemporaryDirectory::create("packed-interop", false).unwrap();
    let executable = build_reencoder(build.path());
    assert!(exchange(&executable, 2) < PAGE);

    // Measure the surrounding operation records instead of pinning the size
    // of the generated entry. Only the payload length varies between builds.
    let overhead = exchange(&executable, PAGE) - PAGE;
    assert!(overhead < PAGE - 2);
    for length in [PAGE - 1, PAGE, PAGE + 1, 2 * PAGE + 129] {
        assert_eq!(exchange(&executable, length - overhead), length);
    }
}
