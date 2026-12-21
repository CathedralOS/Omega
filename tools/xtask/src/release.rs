// Bootstrap the distributable compiler before an installed omega exists.
// Only the freshly extracted compiler may run release smoke checks.
use crate::{execution, repository};
use package_compilation::toolchain_library;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub fn run(args: &[String]) -> std::result::Result<(), u8> {
    let [version] = args else {
        eprintln!("usage: xtask release-bundle <version without v>");
        return Err(2);
    };
    bundle(version).map_err(|error| {
        eprintln!("release-bundle: {error}");
        1
    })
}

fn host() -> Result<&'static str> {
    if cfg!(all(
        target_os = "linux",
        target_env = "gnu",
        target_arch = "x86_64"
    )) {
        Ok("x86_64-unknown-linux-gnu")
    } else if cfg!(all(
        target_os = "linux",
        target_env = "gnu",
        target_arch = "aarch64"
    )) {
        Ok("aarch64-unknown-linux-gnu")
    } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        Ok("x86_64-apple-darwin")
    } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        Ok("aarch64-apple-darwin")
    } else if cfg!(all(
        target_env = "msvc",
        target_os = "windows",
        target_arch = "x86_64"
    )) {
        Ok("x86_64-pc-windows-msvc")
    } else if cfg!(all(
        target_env = "msvc",
        target_os = "windows",
        target_arch = "aarch64"
    )) {
        Ok("aarch64-pc-windows-msvc")
    } else {
        Err("unsupported release host".into())
    }
}

fn clean_commit(root: &Path) -> Result<String> {
    if !repository::git(root, &["status", "--porcelain", "--untracked-files=normal"])?.is_empty() {
        return Err("release builds require a clean checkout".into());
    }
    Ok(repository::git(root, &["rev-parse", "HEAD"])?
        .trim()
        .to_owned())
}

fn invoke(
    work: &Path,
    name: &str,
    command: &mut Command,
    code: i32,
) -> Result<std::process::Output> {
    eprintln!("release-bundle: {name}");
    command
        .stdin(Stdio::null())
        .env_remove("OMEGA_LIBRARY_ROOT");
    let output = execution::output(command, work, name)?;
    if output.status.code() != Some(code) {
        return Err(format!(
            "{name} returned {}, expected {code}. See {}/{}.stderr\n{}",
            output.status,
            work.display(),
            name,
            String::from_utf8_lossy(&output.stderr)
        )
        .into());
    }
    Ok(output)
}

// Resolve target symlinks (such as mbx's target link on Windows) before invoking
// tar, because Windows bsdtar refuses to extract through a symlinked working dir.
fn resolve_directory(path: &Path) -> Result<PathBuf> {
    let canonical = fs::canonicalize(path)?;
    #[cfg(windows)]
    if let Some(stripped) = canonical
        .to_str()
        .and_then(|text| text.strip_prefix(r"\\?\"))
        .filter(|text| !text.starts_with(r"UNC\"))
    {
        return Ok(PathBuf::from(stripped));
    }
    Ok(canonical)
}

fn bundle(version: &str) -> Result<()> {
    if !version.starts_with(|character: char| character.is_ascii_digit())
        || !version
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || b".-".contains(&byte))
    {
        return Err("expected a version such as 0.1.0-alpha.7".into());
    }
    let root = repository::current()?;
    let commit = clean_commit(&root)?;
    let target = host()?;
    let stem = format!("omega-{version}-{target}");
    let target_dir = root.join("target");
    fs::create_dir_all(&target_dir)?;
    let work = resolve_directory(&target_dir)?.join(format!("bundle-{}", std::process::id()));
    fs::create_dir(&work)?;
    eprintln!("release-bundle: working in {}", work.display());
    let stage = work.join(&stem);
    let library = stage.join("lib/omega/library");
    let mut files = serde_json::Map::new();
    for relative in repository::git(
        &root,
        &[
            "ls-files",
            "-z",
            "--",
            "source/library",
            "LICENSE-MIT",
            "LICENSE-APACHE",
        ],
    )?
    .split_terminator('\0')
    {
        let source = root.join(relative);
        if !source.symlink_metadata()?.is_file() {
            return Err(format!("expected a regular file at {relative}").into());
        }
        let path = match relative.strip_prefix("source/") {
            Some(entry) => format!("lib/omega/{entry}"),
            None => format!("licenses/{relative}"),
        };
        let destination = stage.join(&path);
        fs::create_dir_all(destination.parent().unwrap())?;
        fs::copy(source, &destination)?;
        files.insert(path, execution::digest(&destination)?.into());
    }
    toolchain_library::configure(&library)?;
    let identity = toolchain_library::identity()?;
    invoke(
        &work,
        "compile",
        Command::new("mbx")
            .current_dir(&root)
            .env("OMEGA_RELEASE_LIBRARY_SHA256", identity)
            .env("OMEGA_RELEASE_VERSION", version)
            .env("OMEGA_RELEASE_COMMIT", &commit)
            .args(["build", "--locked", "--release", "-p", "omega"]),
        0,
    )?;
    if clean_commit(&root)? != commit {
        return Err("checkout changed during the release build".into());
    }
    let binary = format!("omega{}", std::env::consts::EXE_SUFFIX);
    fs::create_dir(stage.join("bin"))?;
    let installed = stage.join("bin").join(&binary);
    fs::copy(root.join("target/release").join(&binary), &installed)?;
    files.insert(
        format!("bin/{binary}"),
        execution::digest(&installed)?.into(),
    );
    let manifest = serde_json::json!({
        "schema":"omega-release-bundle/1", "version":version, "target":target,
        "commit":commit, "dirty":false, "files":files
    });
    fs::write(
        stage.join("manifest.json"),
        serde_json::to_vec_pretty(&manifest)?,
    )?;
    let (extension, flags) = if cfg!(windows) {
        ("zip", "-acf")
    } else {
        ("tar.gz", "-czf")
    };
    let archive = format!("{stem}.{extension}");
    invoke(
        &work,
        "pack",
        Command::new("tar")
            .current_dir(&work)
            .args([flags, &archive, &stem]),
        0,
    )?;
    let extracted = work.join("extracted");
    fs::create_dir(&extracted)?;
    invoke(
        &work,
        "unpack",
        Command::new("tar")
            .current_dir(&work)
            .args(["-xf", &archive, "-C", "extracted"]),
        0,
    )?;
    let installation = extracted.join(&stem);
    for (path, expected) in files {
        if expected != execution::digest(&installation.join(&path))? {
            return Err(format!("archive changed {path}").into());
        }
    }
    smoke(
        &root,
        &work,
        &installation.join("bin").join(&binary),
        &format!("omega {version} ({commit}; {target})"),
    )?;
    verify_refusal(&work, &installation, &binary)?;
    let digest = execution::digest(&work.join(&archive))?;
    fs::write(
        work.join(format!("{archive}.sha256")),
        format!("{digest}  {archive}\n"),
    )?;
    println!("Verified {}", work.join(archive).display());
    Ok(())
}

fn smoke(root: &Path, work: &Path, cli: &Path, version: &str) -> Result<()> {
    let omega = |args: &[&str]| {
        let mut command = Command::new(cli);
        command.current_dir(work).args(args);
        command
    };
    let reported = invoke(work, "version", &mut omega(&["--version"]), 0)?;
    if std::str::from_utf8(&reported.stdout)?.trim() != version {
        return Err(format!(
            "expected {version}, got {}",
            String::from_utf8_lossy(&reported.stdout)
        )
        .into());
    }
    let packages = invoke(work, "packages", &mut omega(&["packages"]), 0)?;
    if !String::from_utf8_lossy(&packages.stdout).contains("omega packages help update") {
        return Err("missing package guidance".into());
    }
    let sample = root.join("samples/programs/algorithms/bubble_sort");
    let suite =
        root.join("source-rust/application/tests/fixtures/build/run/fixed_array_slice_window");
    for (source, directory) in [(&sample, "sort"), (&suite, "windows")] {
        fs::create_dir(work.join(directory))?;
        for file in ["build.omg", "main.omg"] {
            fs::copy(source.join(file), work.join(directory).join(file))?;
        }
    }
    let expected = fs::read(sample.join("expected_stdout.txt"))?;
    let interpreted = invoke(
        work,
        "interpret",
        &mut omega(&["run", "sort/build.omg"]),
        10,
    )?;
    if interpreted.stdout != expected {
        return Err("unexpected interpreted bubble sort output".into());
    }
    invoke(
        work,
        "build",
        &mut omega(&["build", "--build-dir", "native", "sort/build.omg"]),
        0,
    )?;
    let executable = work
        .join("native")
        .join(format!("omega-program{}", std::env::consts::EXE_SUFFIX));
    let native = invoke(
        work,
        "execute",
        Command::new(executable).current_dir(work),
        10,
    )?;
    if native.stdout != expected || !native.stderr.is_empty() {
        return Err("unexpected native bubble sort output".into());
    }
    let comparison = invoke(
        work,
        "compare",
        &mut omega(&[
            "build",
            "--compare-tests",
            "--build-dir",
            "tests",
            "windows/build.omg",
        ]),
        0,
    )?;
    let report = format!(
        "{}\n{}",
        String::from_utf8_lossy(&comparison.stdout),
        String::from_utf8_lossy(&comparison.stderr)
    );
    verify_comparison(&report)
}

fn verify_comparison(report: &str) -> Result<()> {
    for test in [
        "offset_windows",
        "simd_loop",
        "mutable_window",
        "record_window",
    ] {
        let label = format!("test `{test}` in group `Checks::windows`");
        if !report.lines().any(|line| {
            line.contains(&label)
                && line.contains("passed on Psi interpreter, native")
                && line.contains("native/Psi comparison agrees")
        }) {
            return Err(format!("missing native/Psi agreement for {test}").into());
        }
    }
    Ok(())
}

// Exercise discovery again in a new process with the extracted catalog altered.
// The archive and staging tree are never modified by this negative check.
fn verify_refusal(work: &Path, installation: &Path, binary: &str) -> Result<()> {
    let catalog = installation.join("lib/omega/library/packages.tsv");
    let original = fs::read(&catalog)?;
    fs::write(&catalog, [original.as_slice(), b"\n"].concat())?;
    let result = execution::output(
        Command::new(installation.join("bin").join(binary))
            .current_dir(work)
            .stdin(Stdio::null())
            .env_remove("OMEGA_LIBRARY_ROOT")
            .args(["build", "--build-dir", "altered", "sort/build.omg"]),
        work,
        "refusal",
    );
    fs::write(catalog, original)?;
    let output = result?;
    if output.status.success()
        || !String::from_utf8_lossy(&output.stderr)
            .contains("toolchain library does not match this compiler")
    {
        return Err("expected a library identity mismatch after changing packages.tsv".into());
    }
    Ok(())
}

#[test]
fn every_registered_test_needs_its_own_comparison() {
    let report = ["offset_windows", "simd_loop", "mutable_window", "record_window"]
        .map(|name| format!("test `{name}` in group `Checks::windows` passed on Psi interpreter, native: native/Psi comparison agrees"))
        .join("\n");
    verify_comparison(&report).unwrap();
    assert!(verify_comparison("").is_err());
    assert!(verify_comparison(&report.replace("record_window", "offset_windows")).is_err());
    assert!(
        verify_comparison(&report.replacen("comparison agrees", "comparison failed", 1)).is_err()
    );
}
