#[path = "../watched_roots.rs"]
mod watched_roots;

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};
use watched_roots::{WATCHED_DIRECTORIES, WATCHED_FILES};

struct TempDirectory {
    path: PathBuf,
}

impl TempDirectory {
    fn create(prefix: &str) -> Self {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock precedes UNIX_EPOCH")
            .as_nanos();
        let path = std::env::temp_dir().join(format!("{prefix}-{}-{unique}", std::process::id()));
        fs::create_dir_all(&path).expect("failed to create temporary test directory");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirectory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn workspace_root() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .ancestors()
        .find(|candidate| {
            candidate.join("source-rust").is_dir()
                && candidate.join("rust-toolchain.toml").is_file()
        })
        .expect("compiler-identity manifest is outside the Omega workspace")
        .to_path_buf()
}

fn parse_mbx_content_entries(json_text: &str, package_name: &str) -> Vec<String> {
    let key = format!("\"{package_name}\"");
    let key_offset = json_text
        .find(&key)
        .unwrap_or_else(|| panic!("missing {key} entry in .cargo/mbx-content"));
    let after_key = &json_text[key_offset + key.len()..];
    let array_start = after_key
        .find('[')
        .expect("missing '[' for package watch list in .cargo/mbx-content");
    let array_body = &after_key[array_start + 1..];
    let array_end = array_body
        .find(']')
        .expect("missing ']' for package watch list in .cargo/mbx-content");
    let mut entries = Vec::new();
    let mut remainder = &array_body[..array_end];
    while let Some(open_quote) = remainder.find('"') {
        let after_open = &remainder[open_quote + 1..];
        let close_quote = after_open
            .find('"')
            .expect("unterminated string in .cargo/mbx-content");
        entries.push(after_open[..close_quote].to_string());
        remainder = &after_open[close_quote + 1..];
    }
    entries
}

fn run_isolated_mbx_build(project_dir: &Path, target_dir: &Path, cache_dir: &Path) {
    let mut command = Command::new("mbx");
    command
        .arg("build")
        .arg("--locked")
        .current_dir(project_dir)
        .stdin(Stdio::null());
    for (variable_name, _) in std::env::vars_os() {
        let Some(text) = variable_name.to_str() else {
            continue;
        };
        if text.starts_with("MBX_")
            || text.starts_with("CARGO_")
            || text == "RUSTC_WRAPPER"
            || text == "RUSTC_WORKSPACE_WRAPPER"
            || text == "RUSTFLAGS"
        {
            command.env_remove(&variable_name);
        }
    }
    if let Some(cargo_home) = std::env::var_os("CARGO_HOME") {
        command.env("CARGO_HOME", cargo_home);
    }
    command
        .env("CARGO_TARGET_DIR", target_dir)
        .env("MBX_CACHE_DIR", cache_dir)
        .env("MBX_GC_AUTO", "false")
        .env("MBX_INCREMENTAL", "0")
        .env("CARGO_INCREMENTAL", "0")
        .env("CARGO_TERM_COLOR", "never");
    let output = command
        .output()
        .expect("failed to execute pinned mbx binary for freshness test");
    assert!(
        output.status.success(),
        "mbx build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn mbx_content_tracks_every_compiler_identity_watched_root() {
    let root = workspace_root();
    let mbx_content_path = root.join(".cargo/mbx-content");
    let mbx_content = fs::read_to_string(&mbx_content_path)
        .unwrap_or_else(|error| panic!("failed to read {}: {error}", mbx_content_path.display()));
    let configured = parse_mbx_content_entries(&mbx_content, "compiler-identity");
    let expected: Vec<String> = WATCHED_FILES
        .iter()
        .chain(WATCHED_DIRECTORIES.iter())
        .map(|entry| (*entry).to_string())
        .collect();
    assert_eq!(
        configured, expected,
        ".cargo/mbx-content compiler-identity roots must match build.rs watched roots"
    );
}

#[test]
fn timestamp_preserving_edit_rebuilds_watched_build_script_output() {
    let scratch = TempDirectory::create("omega-compiler-identity-freshness");
    let project_dir = scratch.path().join("project");
    let assets_dir = project_dir.join("assets");
    let target_dir = scratch.path().join("target");
    let cache_dir = scratch.path().join("store");
    fs::create_dir_all(project_dir.join("src")).unwrap();
    fs::create_dir_all(project_dir.join(".cargo")).unwrap();
    fs::create_dir_all(&assets_dir).unwrap();

    fs::write(
        project_dir.join("Cargo.toml"),
        "[package]\nname = \"identity_freshness_probe\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n[workspace]\n",
    )
    .unwrap();
    fs::write(
        project_dir.join("Cargo.lock"),
        "version = 4\n\n[[package]]\nname = \"identity_freshness_probe\"\nversion = \"0.0.0\"\n",
    )
    .unwrap();
    fs::write(
        project_dir.join(".cargo/mbx-content"),
        "{\n  \"identity_freshness_probe\": [\"assets\"]\n}\n",
    )
    .unwrap();
    fs::write(
        project_dir.join("build.rs"),
        concat!(
            "use std::fs;\n",
            "use std::path::PathBuf;\n",
            "fn main() {\n",
            "    println!(\"cargo:rerun-if-changed=assets\");\n",
            "    let bytes = fs::read(\"assets/identity-rebuild-control.txt\").unwrap();\n",
            "    let out_dir = PathBuf::from(std::env::var_os(\"OUT_DIR\").unwrap());\n",
            "    fs::write(out_dir.join(\"identity.bin\"), bytes).unwrap();\n",
            "}\n",
        ),
    )
    .unwrap();
    fs::write(
        project_dir.join("src/main.rs"),
        "fn main() { print!(\"{}\", include_str!(concat!(env!(\"OUT_DIR\"), \"/identity.bin\"))); }\n",
    )
    .unwrap();

    let control_file = assets_dir.join("identity-rebuild-control.txt");
    fs::write(&control_file, b"alpha").unwrap();
    let original_metadata = fs::metadata(&control_file).unwrap();
    let original_length = original_metadata.len();
    let original_modified = original_metadata.modified().unwrap();

    run_isolated_mbx_build(&project_dir, &target_dir, &cache_dir);
    let binary_name = format!("identity_freshness_probe{}", std::env::consts::EXE_SUFFIX);
    let binary_path = target_dir.join("debug").join(binary_name);
    let first_output = Command::new(&binary_path)
        .stdin(Stdio::null())
        .output()
        .expect("failed to run first probe binary");
    assert!(first_output.status.success());
    assert_eq!(first_output.stdout, b"alpha");

    // Overwrite with equal-length bytes and restore the original modification time.
    {
        let mut handle = OpenOptions::new()
            .write(true)
            .truncate(true)
            .open(&control_file)
            .unwrap();
        handle.write_all(b"bravo").unwrap();
        handle.flush().unwrap();
        handle.set_modified(original_modified).unwrap();
    }
    let updated_metadata = fs::metadata(&control_file).unwrap();
    assert_eq!(updated_metadata.len(), original_length);
    assert_eq!(updated_metadata.modified().unwrap(), original_modified);

    run_isolated_mbx_build(&project_dir, &target_dir, &cache_dir);
    let second_output = Command::new(&binary_path)
        .stdin(Stdio::null())
        .output()
        .expect("failed to run second probe binary");
    assert!(second_output.status.success());
    assert_eq!(
        second_output.stdout, b"bravo",
        "timestamp-preserving edit to a watched build-script input must rebuild the output"
    );
}
