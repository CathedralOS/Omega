// Set OMEGA_HOSTED_CLI to run these same requests against the hosted command.
use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

const USAGE: &str = "usage: omega source format [--check] (--stdin | [--] <path>...)\n";

fn format(compiler: &Path, flags: &[&str], source: &[u8]) -> Output {
    let mut child = Command::new(compiler)
        .args(["source", "format"])
        .args(flags)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(source).unwrap();
    child.wait_with_output().unwrap()
}

fn expect(flags: &[&str], source: &[u8], status: i32, stdout: &str, stderr: &str) {
    let reference = format(Path::new(env!("CARGO_BIN_EXE_omega")), flags, source);
    assert_eq!(
        reference.status.code(),
        Some(status),
        "{flags:?}: {reference:?}"
    );
    assert_eq!(reference.stdout, stdout.as_bytes(), "{flags:?}");
    assert_eq!(reference.stderr, stderr.as_bytes(), "{flags:?}");
    if let Some(hosted) = std::env::var_os("OMEGA_HOSTED_CLI") {
        assert_eq!(
            format(Path::new(&hosted), flags, source),
            reference,
            "{flags:?}"
        );
    }
}

#[test]
fn stdin_prints_the_result_and_check_only_reports_changes() {
    let dirty = b"const COUNT:u32=42;\n";
    let clean = "const COUNT: u32 = 42;\n";
    expect(&["--stdin"], dirty, 0, clean, "");
    expect(&["--stdin"], clean.as_bytes(), 0, clean, "");
    expect(&["--stdin"], b"", 0, "", "");
    expect(
        &["--stdin", "--check"],
        dirty,
        1,
        "",
        "needs formatting: <stdin>\n",
    );
    expect(&["--check", "--stdin"], clean.as_bytes(), 0, "", "");
    let long_comment = format!("// {}\n{clean}", "source ".repeat(12000).trim_end());
    expect(&["--stdin"], long_comment.as_bytes(), 0, &long_comment, "");
}

#[test]
fn stdin_reports_errors_without_writing_partial_output() {
    for flags in [&["--stdin"][..], &["--check", "--stdin"]] {
        expect(
            flags,
            b"const BROKEN: u32 =;\n",
            1,
            "",
            "1:20: expected expression (bytes 19..20)\n",
        );
        expect(
            flags,
            b"\xff",
            1,
            "",
            "failed to read stdin: stream did not contain valid UTF-8\n",
        );
    }
}

#[test]
fn stdin_is_exclusive_and_usage_goes_to_the_right_stream() {
    expect(&["--help"], b"", 0, USAGE, "");
    for flags in [
        &["-h"][..],
        &["--check"],
        &["--stdin", "--stdin"],
        &["--help", "--stdin"],
        &["--stdin", "--help"],
        &["--stdin", "example.omg"],
        &["example.omg", "--stdin"],
        &["--stdin", "--", "--stdin"],
        &["--check", "--check", "--stdin"],
    ] {
        expect(flags, b"", 2, "", USAGE);
    }
}

#[test]
fn literal_stdin_path_is_only_written_after_validation() {
    let directory = TemporaryDirectory::create("source-format-literal", false).unwrap();
    let file = directory.path().join("--stdin");
    let reference = Path::new(env!("CARGO_BIN_EXE_omega"));
    let hosted = std::env::var_os("OMEGA_HOSTED_CLI")
        .map(fs::canonicalize)
        .transpose()
        .unwrap();
    for compiler in [Some(reference), hosted.as_deref()].into_iter().flatten() {
        let run = |flags: &[&str]| {
            Command::new(compiler)
                .args(["source", "format"])
                .args(flags)
                .current_dir(directory.path())
                .output()
                .unwrap()
        };
        let dirty = b"const COUNT:u32=42;\n";
        fs::write(&file, dirty).unwrap();
        let mixed = run(&["--stdin", "--", "--stdin"]);
        assert_eq!(mixed.status.code(), Some(2), "{mixed:?}");
        let check = run(&["--check", "--", "--stdin"]);
        assert_eq!(check.status.code(), Some(1), "{check:?}");
        assert_eq!(check.stderr, b"needs formatting: --stdin\n");
        assert_eq!(fs::read(&file).unwrap(), dirty);
        let applied = run(&["--", "--stdin"]);
        assert!(applied.status.success(), "{applied:?}");
        assert_eq!(fs::read(&file).unwrap(), b"const COUNT: u32 = 42;\n");
    }
}
