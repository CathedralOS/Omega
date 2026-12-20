/*
The sample verification gate (`cargo xtask sample-gate`).

We discover sample projects under `samples/` (any directory holding `build.omg`
or `sample.json`), infer each project's role (`program`, `example`, `check-only`,
`library`, `intended-invalid`, or `expected-incomplete`), and verify every
selected project against a freshly built compiler from the current checkout:

1. Locked projects (`build.omg` present unless overridden by `package_workflow`)
   first run `omega packages update --target <target>` via `settle_review`.
   When the package manager writes `build/package-manager/review-<target>.txt`,
   we auto-accept only `decision row ... pending` lines and re-run with
   `--resume`, then snapshot `omega.lock` and `omega.admissions` into the run's
   evidence directory.
2. Negative (`intended-invalid`) and `expected-incomplete` projects run
   `omega --check` and judge the exit code and diagnostics (`judge_rejection`,
   `rejection::Site`, or `IncompleteExpectation::judge`).
3. Executable projects with an oracle (`// Expected exit:`, `expected_stdout.txt`,
   `expected_stderr.txt`, `output_files`, or `input.txt`) delegate to
   `application::compare`, which runs the published native/Wasm artifact and
   Psi interpreter in isolated working directories and compares their streams,
   files, and termination. With `--saved-psi` we also emit `program.psi` once
   and replay it; with `--compare-hosted` we build the Omega-written compiler
   (`hosted::build`) and require both compilers to agree.

Samples run in place in parallel (`--jobs`), coordinated by `NestedSchedule` so
an ancestor project never captures its source tree while a nested sample writes
`omega.lock` or `build/`. Each run reserves a bounded-length evidence folder
(`sample_evidence_directory`) under `build/sample-gate-runs/` to stay under
Windows `MAX_PATH`, and `SampleGateCache` skips unchanged passing samples keyed
by SHA-256 of the compiler binary, `source/library`, target, mode, and project
tree. At the end of the run we re-verify the compiler binary, host fixtures,
and source tree identity so mid-run mutations cannot produce a passing report.
*/

/*
Scope boundary:

- We skip initialized Git submodules (`dir.join(".git").exists()`, such as
  `samples/apps/squalr`) and `library`-role projects during discovery; those
  own separate verification workflows.
- We reject `--cli` external executables so every gate verdict is tied to the
  current checkout's built producer.
- `settle_review` refuses to auto-accept non-row review decisions (such as
  `root-role` or `source-replacement`) so lockfile/trust transitions cannot be
  silently waved through.
- `normal_rejection_reasons` refuses to credit unjudged compiler refusals
  (`not supported yet`, `no product route yet`, `compiler defect:`,
  `internal compiler error:`) as negative-sample passes, even when the message
  happens to contain a pinned fragment.
*/

mod application;
#[cfg(target_os = "macos")]
mod darwin_exit;
mod file_outputs;
mod foreign_fixture;
mod hosted;
mod rejection;
pub(crate) mod summary;
mod wasm;

pub(crate) fn is_wasm_target(target: &str) -> bool {
    wasm::is_wasm_target(target)
}

pub(crate) fn discover_wasmtime() -> Result<PathBuf, String> {
    wasm::discover_wasmtime()
}

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use sha2::{Digest, Sha256};

use crate::{execution, producer, producer::host_target, repo_root};

const REJECTION_FILES: &[&str] = &[
    "expected_diagnostic.txt",
    "expected_error.txt",
    "expected.txt",
];

/// A program that must type-check and then be refused by native admission.
/// Each non-empty line is a fragment the native build's output must contain.
const NATIVE_REJECTION_FILE: &str = "expected_native_error.txt";

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
enum PackageWorkflow {
    Locked,
    Staged,
}

#[derive(Debug, Clone, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct IncompleteExpectation {
    code: u16,
    resource: String,
    obligation_contains: String,
}

impl IncompleteExpectation {
    fn judge(&self, exit: Option<i32>, diagnostics: &str) -> Result<(), String> {
        if exit != Some(2) {
            return Err(format!(
                "expected incomplete exit 2, got {exit:?}\n{}",
                diagnostics.trim()
            ));
        }
        let provision = format!(
            " [Incomplete code {} ({}): obligation ",
            self.code, self.resource
        );
        let mut matched = false;
        for error in diagnostics
            .lines()
            .filter_map(|line| line.trim_start().strip_prefix("error: "))
        {
            let Some((obligation, _)) = error
                .strip_suffix(']')
                .and_then(|body| body.rsplit_once(provision.as_str()))
                .filter(|(_, coordinate)| coordinate.parse::<u64>().is_ok())
            else {
                return Err(format!(
                    "expected {provision}<row>] at end of diagnostic: {error}"
                ));
            };
            matched |= obligation.contains(&self.obligation_contains);
        }
        if !matched {
            return Err(format!(
                "missing incomplete diagnostic for {:?} at {provision}\n{}",
                self.obligation_contains,
                diagnostics.trim()
            ));
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
enum SavedPsiInspectionMode {
    VerifyProfile,
    TamperArtifact,
    TamperProfile,
    ReplayProfile,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct SavedPsiInspection {
    mode: SavedPsiInspectionMode,
    replay_entry: Option<PathBuf>,
}

#[derive(Debug, Clone)]
pub struct SampleProject {
    pub directory: PathBuf,
    pub rel_path: String, // Forward-slash path relative to repo root; used for filters, caching, and reports.
    pub entry: Option<PathBuf>,
    pub role: String, // Normalized role: `program`, `example`, `check-only`, `library`, `intended-invalid`, or `expected-incomplete`.
    package_workflow: PackageWorkflow,
    host_fixtures: Vec<foreign_fixture::HostFixture>,
    psi_work_budget: Option<std::num::NonZeroU64>,
    pub source_inputs: Vec<String>, // Explicit caller inventory passed via `--build-input` to preparation and execution.
    pub cli_args: Vec<String>, // Validated against `CLI_FLAG_SPECS` and routed per `CliCommand`.
    saved_psi_inspection: Option<SavedPsiInspection>,
    pub(crate) output_files: file_outputs::Declarations,
    pub rejection: Vec<String>, // Every fragment must appear in the rejection diagnostics.
    pub rejection_any: Vec<String>, // When non-empty, at least one fragment must appear.
    pub rejection_casefold: bool,
    rejection_at: Option<rejection::Site>,
    incomplete: Option<IncompleteExpectation>,
    pub native_rejection: Option<Vec<String>>, // Fragments from `NATIVE_REJECTION_FILE`; `None` when absent.
}

impl SampleProject {
    pub fn expects_incomplete(&self) -> bool {
        self.incomplete.is_some()
    }
}

fn strip_comments(text: &str) -> String {
    let mut uncommented_text = String::with_capacity(text.len());
    let bytes = text.as_bytes();
    let mut byte_index = 0;
    while byte_index < bytes.len() {
        if byte_index + 1 < bytes.len()
            && bytes[byte_index] == b'/'
            && bytes[byte_index + 1] == b'/'
        {
            while byte_index < bytes.len() && bytes[byte_index] != b'\n' {
                byte_index += 1;
            }
        } else if byte_index + 1 < bytes.len()
            && bytes[byte_index] == b'/'
            && bytes[byte_index + 1] == b'*'
        {
            byte_index += 2;
            while byte_index + 1 < bytes.len()
                && !(bytes[byte_index] == b'*' && bytes[byte_index + 1] == b'/')
            {
                byte_index += 1;
            }
            byte_index = (byte_index + 2).min(bytes.len());
        } else {
            uncommented_text.push(bytes[byte_index] as char);
            byte_index += 1;
        }
    }
    uncommented_text
}

fn optional_text(path: &Path) -> Result<Option<String>, String> {
    match fs::read_to_string(path) {
        Ok(text) => Ok(Some(text)),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(format!("{}: {error}", path.display())),
    }
}

fn directory_entries(directory: &Path) -> Result<Vec<fs::DirEntry>, String> {
    fs::read_dir(directory)
        .and_then(|entries| entries.collect())
        .map_err(|error| format!("{}: {error}", directory.display()))
}

pub fn project_at(directory: &Path, repo: &Path) -> Result<SampleProject, String> {
    let rel_path = directory
        .strip_prefix(repo)
        .unwrap_or(directory)
        .to_string_lossy()
        .replace('\\', "/");
    let meta_path = directory.join("sample.json");
    let meta: serde_json::Value = if let Some(content) = optional_text(&meta_path)? {
        serde_json::from_str(&content).map_err(|e| format!("{}: {e}", meta_path.display()))?
    } else {
        serde_json::json!({})
    };

    let build_file = directory.join("build.omg");
    let build_raw = optional_text(&build_file)?;
    let build = strip_comments(build_raw.as_deref().unwrap_or_default());
    let dir_name = directory.file_name().and_then(|s| s.to_str()).unwrap_or("");
    let diag_file = REJECTION_FILES
        .iter()
        .map(|n| directory.join(n))
        .find(|p| p.is_file());
    // A program under a `fail/` folder within its fixture group pins the
    // rejection it exists to produce, as a negative twin does. A project inside
    // another project's folder is that project's path dependency, such as
    // `fail/content_projection_foreign_package/owner`, and checks on its own;
    // only its own name or rejection file makes it negative.
    let dependency = directory
        .parent()
        .is_some_and(|parent| parent.join("build.omg").is_file());
    let is_negative = matches!(dir_name, "invalid" | "intended_invalid" | "out_of_bounds")
        || dir_name.starts_with("invalid_")
        || (!dependency && rel_path.split('/').any(|p| p == "fail"))
        || (diag_file.is_some() && rel_path.split('/').any(|p| p == "controls" || p == "fail"));

    let inferred = if is_negative {
        "intended-invalid"
    } else if rel_path.starts_with("source/library") || build.contains("Build::package") {
        "library"
    } else if !build.contains("ProgramEntry") {
        "check-only"
    } else if build.contains("Build::application") {
        "program"
    } else {
        "example"
    };

    let raw_role = meta
        .get("role")
        .and_then(|v| v.as_str())
        .unwrap_or(inferred);
    let role = if raw_role == "invalid-control" {
        "intended-invalid".to_owned()
    } else {
        raw_role.to_owned()
    };

    let rejection: Vec<String> =
        if let Some(arr) = meta.get("rejection_contains").and_then(|v| v.as_array()) {
            arr.iter()
                .filter_map(|v| v.as_str().map(str::to_owned))
                .collect()
        } else if role == "intended-invalid"
            && let Some(df) = &diag_file
        {
            fragment_lines(
                &fs::read_to_string(df).map_err(|error| format!("{}: {error}", df.display()))?,
            )
        } else {
            Vec::new()
        };

    let rejection_any: Vec<String> = meta
        .get("rejection_any_contains")
        .and_then(|v| v.as_array())
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default();

    let rejection_casefold = meta
        .get("rejection_casefold")
        .and_then(|v| v.as_bool())
        .unwrap_or(false);

    let incomplete: Option<IncompleteExpectation> = meta
        .get("incomplete")
        .map(|value| serde_json::from_value(value.clone()))
        .transpose()
        .map_err(|e| format!("{}: incomplete: {e}", meta_path.display()))?;
    if (role == "expected-incomplete") != incomplete.is_some() {
        return Err(format!(
            "{}: expected-incomplete role requires its own incomplete expectation",
            meta_path.display()
        ));
    }
    if let Some(expected) = &incomplete
        && (expected.resource.trim().is_empty() || expected.obligation_contains.trim().is_empty())
    {
        return Err(format!(
            "{}: incomplete expectation needs a resource and obligation",
            meta_path.display()
        ));
    }

    let host_fixtures = match meta.get("host_fixture") {
        None => Ok(Vec::new()),
        Some(value) if value.is_array() => serde_json::from_value(value.clone()),
        Some(value) => serde_json::from_value(value.clone()).map(|fixture| vec![fixture]),
    }
    .map_err(|e| format!("{}: host_fixture: {e}", meta_path.display()))?;
    let package_workflow = meta
        .get("package_workflow")
        .map(|value| serde_json::from_value(value.clone()))
        .transpose()
        .map_err(|e| format!("{}: package_workflow: {e}", meta_path.display()))?
        // Package review starts at build.omg. A descriptor-only sample can run directly.
        .unwrap_or(if build_raw.is_some() {
            PackageWorkflow::Locked
        } else {
            PackageWorkflow::Staged
        });
    let psi_work_budget = meta
        .get("psi_work_budget")
        .map(|value| serde_json::from_value(value.clone()))
        .transpose()
        .map_err(|e| format!("{}: psi_work_budget: {e}", meta_path.display()))?;
    let entry_name: Option<String> = if let Some(s) = meta.get("entry").and_then(|v| v.as_str()) {
        Some(s.to_owned())
    } else if matches!(role.as_str(), "intended-invalid" | "expected-incomplete")
        && build_raw.is_some()
    {
        // The control's Build supplies its dependencies and target bindings.
        Some("build.omg".to_owned())
    } else if directory.join("main.omg").is_file() {
        Some("main.omg".to_owned())
    } else {
        let mut omg_files: Vec<String> = directory_entries(directory)?
            .into_iter()
            .filter_map(|e| {
                let name = e.file_name().to_string_lossy().into_owned();
                (name.ends_with(".omg") && name != "build.omg").then_some(name)
            })
            .collect();
        omg_files.sort();
        (omg_files.len() == 1).then(|| omg_files.remove(0))
    };
    let entry = entry_name.map(|n| directory.join(n));

    // A checked package may expose multiple modules without a main file.
    // The update checks the complete source inventory before we check its Build.
    let entry = entry.or_else(|| {
        (role == "check-only" && package_workflow == PackageWorkflow::Locked && build_raw.is_some())
            .then_some(build_file)
    });
    let source_inputs = match meta.get("source_inputs") {
        None => project_source_inputs(directory)?,
        Some(value) => {
            let paths = value
                .as_array()
                .filter(|paths| !paths.is_empty())
                .ok_or_else(|| {
                    format!(
                        "{}: source_inputs requires a nonempty array of relative files/subtrees",
                        meta_path.display()
                    )
                })?;
            paths
                .iter()
                .map(|value| {
                    value
                        .as_str()
                        .filter(|path| !path.is_empty())
                        .map(str::to_owned)
                        .ok_or_else(|| {
                            format!(
                                "{}: source_inputs contains a missing path",
                                meta_path.display()
                            )
                        })
                })
                .collect::<Result<Vec<_>, _>>()?
        }
    };
    let cli_args = parse_cli_args(meta.get("cli_args"), &role, &meta_path)?;
    let saved_psi_inspection =
        parse_saved_psi_inspection(meta.get("saved_psi_inspection"), &role, &meta_path)?;

    let native_rejection =
        optional_text(&directory.join(NATIVE_REJECTION_FILE))?.map(|text| fragment_lines(&text));

    Ok(SampleProject {
        directory: directory.to_path_buf(),
        rel_path,
        entry,
        role,
        package_workflow,
        host_fixtures,
        psi_work_budget,
        source_inputs,
        cli_args,
        saved_psi_inspection,
        output_files: file_outputs::declarations(meta.get("output_files"), &meta_path)?,
        rejection,
        rejection_any,
        rejection_casefold,
        rejection_at: rejection::Site::from_manifest(&meta, &meta_path)?,
        incomplete,
        native_rejection,
    })
}

/// Each discovered sample is a separate invocation. A nested sample's own
/// descriptor establishes another project boundary; capturing it as a sibling
/// source of its parent would give two unrelated programs one namespace.
/// This is caller input selection, not a compiler name-resolution exception.
fn project_source_inputs(root: &Path) -> Result<Vec<String>, String> {
    let mut inputs = Vec::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(directory) = pending.pop() {
        if directory != root && has_project_descriptor(&directory) {
            continue;
        }
        let entries = directory_entries(&directory)?;
        if entries.is_empty() && directory != root {
            inputs.push(relative_input(root, &directory)?);
        }
        for entry in entries {
            let name = entry.file_name();
            // The local-source contract excludes Git metadata at every depth
            // and the selected root's build output and acceptance state.
            if name == ".git"
                || directory == root
                    && (name == "build"
                        || name.as_encoded_bytes().eq_ignore_ascii_case(b"omega.lock"))
            {
                continue;
            }
            let kind = entry
                .file_type()
                .map_err(|error| format!("{}: {error}", entry.path().display()))?;
            if kind.is_dir() {
                pending.push(entry.path());
            } else {
                // Keep authored files and symlinks as exact inputs; capture
                // still checks link containment and immutable source custody.
                inputs.push(relative_input(root, &entry.path())?);
            }
        }
    }
    inputs.sort();
    Ok(inputs)
}

fn has_project_descriptor(directory: &Path) -> bool {
    directory.join("build.omg").is_file() || directory.join("sample.json").is_file()
}

fn relative_input(root: &Path, path: &Path) -> Result<String, String> {
    path.strip_prefix(root)
        .map_err(|error| error.to_string())?
        .components()
        .map(|component| {
            component
                .as_os_str()
                .to_str()
                .ok_or_else(|| format!("{}: sample input path is not UTF-8", path.display()))
        })
        .collect::<Result<Vec<_>, _>>()
        .map(|components| components.join("/"))
}

pub fn discover_samples(
    search_root: &Path,
    repo: &Path,
    filters: &[String],
    exact: bool,
) -> Result<Vec<SampleProject>, String> {
    let mut requested = BTreeSet::new();
    if exact {
        if filters.is_empty() {
            return Err("--exact requires at least one sample path in --filter".into());
        }
        requested.extend(filters.iter().map(String::as_str));
    }
    let mut out = Vec::new();
    let mut stack = vec![search_root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        // Skip initialized Git submodules (such as `samples/apps/squalr`) so
        // external application checkouts cannot alter the standard sample
        // inventory (`samples/README.md`, `samples/apps/README.md`).
        if dir != repo && dir.join(".git").exists() {
            continue;
        }
        let entries = directory_entries(&dir)?;
        let mut subdirs = Vec::new();
        let has_descriptor = has_project_descriptor(&dir);
        for entry in entries {
            let name = entry.file_name().to_string_lossy().into_owned();
            if entry
                .file_type()
                .map_err(|error| format!("{}: {error}", entry.path().display()))?
                .is_dir()
                && !matches!(name.as_str(), ".git" | "target")
                // A project writes its output into `build/` beside its own
                // descriptor. Elsewhere `build` is an ordinary folder of
                // samples, such as `samples/spec/build/`.
                && !(has_descriptor && name == "build")
            {
                subdirs.push(entry.path());
            }
        }
        subdirs.sort();
        for sub in subdirs.into_iter().rev() {
            stack.push(sub);
        }
        if has_descriptor {
            let rel = dir
                .strip_prefix(repo)
                .unwrap_or(&dir)
                .to_string_lossy()
                .replace('\\', "/");
            let selected = if exact {
                requested.contains(rel.as_str())
            } else {
                filters.is_empty()
                    || filters
                        .iter()
                        .any(|fragment| rel.contains(fragment.as_str()))
            };
            if !selected {
                continue;
            }
            let proj = project_at(&dir, repo)?;
            if proj.role != "library" {
                requested.remove(rel.as_str());
                out.push(proj);
            }
        }
    }
    if !requested.is_empty() {
        return Err(format!(
            "no sample project matched these exact paths: {}",
            requested.into_iter().collect::<Vec<_>>().join(", ")
        ));
    }
    out.sort_by(|a, b| a.rel_path.cmp(&b.rel_path));
    Ok(out)
}

fn pending_non_row_decisions(review_bytes: &[u8]) -> Vec<String> {
    let mut pending = Vec::new();
    for line in review_bytes.split_inclusive(|&byte| byte == b'\n') {
        let content = line.strip_suffix(b"\n").unwrap_or(line);
        let body = content.strip_suffix(b"\r").unwrap_or(content);
        if body.starts_with(b"decision ")
            && body.ends_with(b" pending")
            && !body.starts_with(b"decision row ")
        {
            pending.push(String::from_utf8_lossy(body).into_owned());
        }
    }
    pending
}

fn accept_pending_decisions(review_bytes: &[u8]) -> Option<Vec<u8>> {
    let mut changed = false;
    let mut out = Vec::with_capacity(review_bytes.len());
    for line in review_bytes.split_inclusive(|&byte| byte == b'\n') {
        let content = line.strip_suffix(b"\n").unwrap_or(line);
        let body = content.strip_suffix(b"\r").unwrap_or(content);
        if let Some(prefix) = body.strip_suffix(b" pending")
            && prefix.starts_with(b"decision row ")
        {
            out.extend_from_slice(prefix);
            out.extend_from_slice(b" accept");
            out.extend_from_slice(&line[body.len()..]);
            changed = true;
        } else {
            out.extend_from_slice(line);
        }
    }
    changed.then_some(out)
}

fn retain_accepted_inputs(sample_dir: &Path, evidence: &Path) -> Result<(), String> {
    // The selected root lock contains its accepted dependency closure.
    let directory = evidence.join("accepted-inputs");
    fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
    let mut retained = Vec::new();
    for relative in ["omega.lock", "omega.admissions"] {
        let source = sample_dir.join(relative);
        if !source.is_file() {
            continue;
        }
        let target = directory.join(relative);
        let before = execution::digest(&source)?;
        let metadata = fs::metadata(&source).map_err(|e| e.to_string())?;
        fs::copy(&source, &target).map_err(|e| format!("retain {}: {e}", source.display()))?;
        if execution::digest(&target)? != before || execution::digest(&source)? != before {
            return Err(format!("accepted input changed while retained: {relative}"));
        }
        retained.push(serde_json::json!({"source_path": source, "relative_path": relative, "sha256": before, "bytes": metadata.len(),
            "modified_unix_nanos": metadata.modified().map_err(|e| e.to_string())?.duration_since(std::time::UNIX_EPOCH).map_err(|e| e.to_string())?.as_nanos()}));
    }
    execution::write_json(
        &directory.join("manifest.json"),
        &serde_json::json!({"project": sample_dir, "inputs": retained,
        "capture_scope": "Selected project acceptance after ordinary update/resume; the root lock includes its dependency closure, and copied state grants no authority in another checkout."}),
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CliCommand {
    Check,
    Build,
    PackageUpdate,
    Run,
    RunSaved,
}

#[derive(Clone, Copy)]
struct CliFlagSpec {
    name: &'static str,
    arity: usize,
    check: bool,
    build: bool,
    package_update: bool,
    run: bool,
    requires_check_role: bool,
    forbids_check_role: bool,
}

impl CliFlagSpec {
    fn allows(self, kind: CliCommand) -> bool {
        match kind {
            CliCommand::Check => self.check,
            CliCommand::Build => self.build,
            CliCommand::PackageUpdate => self.package_update,
            CliCommand::Run => self.run,
            CliCommand::RunSaved => self.run && !self.name.starts_with("--build-"),
        }
    }
}

const fn flag(
    name: &'static str,
    arity: usize,
    check: bool,
    build: bool,
    package_update: bool,
    run: bool,
    requires_check_role: bool,
    forbids_check_role: bool,
) -> CliFlagSpec {
    CliFlagSpec {
        name,
        arity,
        check,
        build,
        package_update,
        run,
        requires_check_role,
        forbids_check_role,
    }
}

const CLI_FLAG_SPECS: &[CliFlagSpec] = &[
    // Check-only flags.
    flag("--floor-only", 0, true, false, false, false, true, false),
    flag("--verify", 0, true, false, false, false, true, false),
    // Build grants.
    flag("--allow", 1, true, true, true, false, false, false),
    flag("--program", 2, true, true, true, false, false, false),
    flag("--program-read", 1, true, true, true, false, false, false),
    flag("--program-write", 1, true, true, true, false, false, false),
    flag(
        "--program-timeout",
        1,
        true,
        true,
        true,
        false,
        false,
        false,
    ),
    flag("--network-peer", 1, true, true, true, false, false, false),
    flag(
        "--network-max-datagram",
        1,
        true,
        true,
        true,
        false,
        false,
        false,
    ),
    // Build-only flags.
    flag("--compare-tests", 0, false, true, false, false, false, true),
    flag(
        "--bootstrap-assumptions",
        1,
        false,
        true,
        false,
        false,
        false,
        true,
    ),
    flag(
        "--interrupt-delivery-assumptions",
        1,
        false,
        true,
        false,
        false,
        false,
        true,
    ),
    // Offline flag.
    flag("--offline", 0, true, true, true, false, false, false),
    // Shared compile flags.
    flag("--timings", 0, true, true, false, false, false, false),
    flag("--timings-tsv", 0, true, true, false, false, false, false),
    flag("--validator", 1, true, true, false, false, false, false),
    flag(
        "--every-validator",
        0,
        true,
        true,
        false,
        false,
        false,
        false,
    ),
    flag(
        "--disable-optimization",
        1,
        true,
        true,
        false,
        false,
        false,
        false,
    ),
    // Build directory mappings.
    flag(
        "--build-directories-readonly",
        1,
        true,
        true,
        false,
        true,
        false,
        false,
    ),
    flag(
        "--build-directories-readwrite",
        1,
        true,
        true,
        false,
        true,
        false,
        false,
    ),
    // Run-only flags.
    flag("--run-allow", 1, false, false, false, true, false, true),
    flag("--run-program", 2, false, false, false, true, false, true),
    flag(
        "--run-program-read",
        1,
        false,
        false,
        false,
        true,
        false,
        true,
    ),
    flag(
        "--run-program-write",
        1,
        false,
        false,
        false,
        true,
        false,
        true,
    ),
    flag(
        "--run-program-timeout",
        1,
        false,
        false,
        false,
        true,
        false,
        true,
    ),
    flag(
        "--run-directories-readonly",
        1,
        false,
        false,
        false,
        true,
        false,
        true,
    ),
    flag(
        "--run-directories-readwrite",
        1,
        false,
        false,
        false,
        true,
        false,
        true,
    ),
    flag("--keep", 0, false, false, false, true, false, true),
    // Global flag.
    flag("--verbose", 0, true, true, true, true, false, false),
];

const FORBIDDEN_CLI_FLAGS: &[&str] = &[
    "--entry-ram",
    "--engine",
    "--both",
    "--target",
    "--check",
    "--build-dir",
    "--report-file",
    "--outputs",
    "--inputs",
    "--input",
    "--build-input",
    "--optional-build-input",
    "--psi-work-budget",
    "--project",
    "--resume",
    "--discard-review",
    "--dangerously-accept-all",
    "--emit-psi",
    "--trusted-artifact",
    "--max-psi-input-bytes",
    "--max-psi-output-bytes",
    "--help",
    "-h",
    "--version",
    "-V",
    "--cli",
];

fn lookup_cli_flag(token: &str) -> Option<CliFlagSpec> {
    CLI_FLAG_SPECS
        .iter()
        .copied()
        .find(|spec| spec.name == token)
}

fn parse_cli_args(
    value: Option<&serde_json::Value>,
    role: &str,
    meta_path: &Path,
) -> Result<Vec<String>, String> {
    let Some(value) = value else {
        return Ok(Vec::new());
    };
    let entries = value
        .as_array()
        .filter(|items| !items.is_empty())
        .ok_or_else(|| {
            format!(
                "{}: cli_args requires a nonempty array of non-empty strings",
                meta_path.display()
            )
        })?;
    let mut tokens = Vec::with_capacity(entries.len());
    for entry in entries {
        let s = entry
            .as_str()
            .filter(|s| !s.is_empty() && !s.trim().is_empty() && !s.contains('\0'))
            .ok_or_else(|| {
                format!(
                    "{}: cli_args entries must be non-empty, non-whitespace strings without NUL",
                    meta_path.display()
                )
            })?;
        tokens.push(s.to_owned());
    }

    let is_check_role = matches!(
        role,
        "check-only" | "intended-invalid" | "expected-incomplete" | "library"
    );
    let mut argument_index = 0;
    while argument_index < tokens.len() {
        let token = tokens[argument_index].as_str();
        if token == "--" {
            return Err(format!(
                "{}: cli_args cannot contain `--`",
                meta_path.display()
            ));
        }
        if !token.starts_with('-') {
            return Err(format!(
                "{}: cli_args cannot contain bare positional token `{token}`",
                meta_path.display()
            ));
        }
        let flag_name = token.split_once('=').map_or(token, |(name, _)| name);
        if FORBIDDEN_CLI_FLAGS.contains(&flag_name) {
            return Err(format!(
                "{}: cli_args cannot pass gate-owned or forbidden flag `{flag_name}`",
                meta_path.display()
            ));
        }
        let Some(spec) = lookup_cli_flag(token) else {
            return Err(format!(
                "{}: cli_args contains unsupported flag `{token}`",
                meta_path.display()
            ));
        };
        if spec.requires_check_role && !is_check_role {
            return Err(format!(
                "{}: cli_args `{token}` requires role check-only, intended-invalid, expected-incomplete, or library (got `{role}`)",
                meta_path.display()
            ));
        }
        if spec.forbids_check_role && is_check_role {
            return Err(format!(
                "{}: cli_args `{token}` cannot be used with role `{role}`",
                meta_path.display()
            ));
        }
        if argument_index + spec.arity >= tokens.len() {
            return Err(format!(
                "{}: cli_args flag `{token}` requires {} argument(s)",
                meta_path.display(),
                spec.arity
            ));
        }
        for argument_offset in 1..=spec.arity {
            let option_argument = tokens[argument_index + argument_offset].as_str();
            if option_argument.starts_with('-') {
                return Err(format!(
                    "{}: cli_args flag `{token}` expected an argument, found option `{option_argument}`",
                    meta_path.display()
                ));
            }
        }
        argument_index += 1 + spec.arity;
    }

    Ok(tokens)
}

fn parse_saved_psi_inspection(
    value: Option<&serde_json::Value>,
    role: &str,
    meta_path: &Path,
) -> Result<Option<SavedPsiInspection>, String> {
    let Some(value) = value else {
        return Ok(None);
    };
    let inspection: SavedPsiInspection = serde_json::from_value(value.clone())
        .map_err(|error| format!("{}: saved_psi_inspection: {error}", meta_path.display()))?;
    match inspection.mode {
        SavedPsiInspectionMode::VerifyProfile => {
            if matches!(role, "intended-invalid" | "expected-incomplete") {
                return Err(format!(
                    "{}: saved_psi_inspection mode verify-profile cannot use role `{role}`",
                    meta_path.display()
                ));
            }
            if inspection.replay_entry.is_some() {
                return Err(format!(
                    "{}: saved_psi_inspection replay_entry is only valid for mode replay-profile",
                    meta_path.display()
                ));
            }
        }
        SavedPsiInspectionMode::TamperArtifact | SavedPsiInspectionMode::TamperProfile => {
            if role != "intended-invalid" {
                return Err(format!(
                    "{}: saved_psi_inspection tamper/replay modes require role intended-invalid (got `{role}`)",
                    meta_path.display()
                ));
            }
            if inspection.replay_entry.is_some() {
                return Err(format!(
                    "{}: saved_psi_inspection replay_entry is only valid for mode replay-profile",
                    meta_path.display()
                ));
            }
        }
        SavedPsiInspectionMode::ReplayProfile => {
            if role != "intended-invalid" {
                return Err(format!(
                    "{}: saved_psi_inspection tamper/replay modes require role intended-invalid (got `{role}`)",
                    meta_path.display()
                ));
            }
            let Some(replay_entry) = &inspection.replay_entry else {
                return Err(format!(
                    "{}: saved_psi_inspection mode replay-profile requires a sample-relative replay_entry",
                    meta_path.display()
                ));
            };
            if replay_entry.as_os_str().is_empty()
                || !replay_entry
                    .components()
                    .all(|component| matches!(component, std::path::Component::Normal(_)))
            {
                return Err(format!(
                    "{}: saved_psi_inspection mode replay-profile requires a sample-relative replay_entry",
                    meta_path.display()
                ));
            }
        }
    }
    Ok(Some(inspection))
}

fn mutate_saved_psi_artifact_bytes(bytes: &[u8]) -> Result<Vec<u8>, String> {
    if bytes.is_empty() {
        return Err("saved Psi artifact is empty".to_owned());
    }
    let mut mutated = bytes.to_vec();
    let target_index = mutated.len() / 2;
    mutated[target_index] ^= 0xff;
    Ok(mutated)
}

fn mutate_observation_profile_bytes(bytes: &[u8]) -> Result<Vec<u8>, String> {
    if bytes.is_empty() {
        return Err("observation profile is empty".to_owned());
    }
    let mut mutated = bytes.to_vec();
    let last_index = mutated.len() - 1;
    mutated[last_index] ^= 0xff;
    Ok(mutated)
}

fn emit_saved_psi_artifact(
    cli: SampleCompiler<'_>,
    project: &SampleProject,
    entry: &Path,
    source_inputs: &[String],
    target: &str,
    inspection_evidence: &Path,
    step_name: &str,
    artifact_name: &str,
) -> Result<PathBuf, String> {
    let scratch = inspection_evidence.join(format!("{step_name}-cwd"));
    fs::create_dir_all(&scratch).map_err(|error| format!("{}: {error}", scratch.display()))?;
    let artifact = inspection_evidence.join(artifact_name);
    let mut compiler = cli.command();
    compiler
        .args(["build", "--target", target, "--emit-psi"])
        .arg(&artifact);
    with_cli_args(&mut compiler, &project.cli_args, CliCommand::Build);
    with_source_inputs(&mut compiler, source_inputs);
    compiler
        .arg(entry)
        .current_dir(&scratch)
        .stdin(Stdio::null());
    let output = execution::output(&mut compiler, inspection_evidence, step_name)?;
    if !output.status.success() {
        return Err(format!(
            "saved Psi publication ({step_name}) {}: {}",
            output.status,
            captured_text(&output)
        ));
    }
    if !artifact.is_file() {
        return Err(format!(
            "saved Psi publication ({step_name}) did not produce {artifact_name}"
        ));
    }
    Ok(artifact)
}

fn run_psi_profile_inspect(
    cli: SampleCompiler<'_>,
    inspection_evidence: &Path,
    artifact: &Path,
    action_flag: &str,
    profile: &Path,
    step_name: &str,
) -> Result<std::process::Output, String> {
    let mut command = cli.command();
    command
        .args(["psi", "inspect", "--artifact"])
        .arg(artifact)
        .arg(action_flag)
        .arg(profile)
        .current_dir(inspection_evidence)
        .stdin(Stdio::null());
    execution::output(&mut command, inspection_evidence, step_name)
}

fn verify_saved_psi_inspection(
    cli: SampleCompiler<'_>,
    project: &SampleProject,
    product_entry: &Path,
    target: &str,
    evidence: &Path,
    inspection: &SavedPsiInspection,
) -> Result<Option<hosted::Verdict>, String> {
    let inspection_evidence = evidence.join("saved-psi-inspection");
    fs::create_dir_all(&inspection_evidence)
        .map_err(|error| format!("{}: {error}", inspection_evidence.display()))?;
    let artifact = emit_saved_psi_artifact(
        cli,
        project,
        product_entry,
        &project.source_inputs,
        target,
        &inspection_evidence,
        "emit-psi",
        "program.psi",
    )?;
    let profile = inspection_evidence.join("observer.bin");
    let emitted = run_psi_profile_inspect(
        cli,
        &inspection_evidence,
        &artifact,
        "--emit-observation-profile",
        &profile,
        "emit-observation-profile",
    )?;
    if !emitted.status.success() {
        return Err(format!(
            "emit observation profile {}: {}",
            emitted.status,
            captured_text(&emitted)
        ));
    }
    if !profile.is_file() {
        return Err("emit observation profile did not produce observer.bin".to_owned());
    }
    let emitted_stdout = String::from_utf8_lossy(&emitted.stdout);
    if !emitted_stdout.contains("psi program_fingerprint=") {
        return Err(format!(
            "emit observation profile missing program_fingerprint: {}",
            emitted_stdout.trim()
        ));
    }
    let verified = run_psi_profile_inspect(
        cli,
        &inspection_evidence,
        &artifact,
        "--verify-observation-profile",
        &profile,
        "verify-observation-profile",
    )?;
    if !verified.status.success() {
        return Err(format!(
            "verify untouched observation profile {}: {}",
            verified.status,
            captured_text(&verified)
        ));
    }
    let verified_stdout = String::from_utf8_lossy(&verified.stdout);
    if !verified_stdout.contains("psi program_fingerprint=") {
        return Err(format!(
            "verify untouched observation profile missing program_fingerprint: {}",
            verified_stdout.trim()
        ));
    }
    match inspection.mode {
        SavedPsiInspectionMode::VerifyProfile => Ok(None),
        SavedPsiInspectionMode::TamperArtifact => {
            let artifact_bytes =
                fs::read(&artifact).map_err(|error| format!("{}: {error}", artifact.display()))?;
            let tampered_bytes = mutate_saved_psi_artifact_bytes(&artifact_bytes)?;
            let tampered_artifact = inspection_evidence.join("tampered.psi");
            fs::write(&tampered_artifact, tampered_bytes)
                .map_err(|error| format!("{}: {error}", tampered_artifact.display()))?;
            let rejected = run_psi_profile_inspect(
                cli,
                &inspection_evidence,
                &tampered_artifact,
                "--verify-observation-profile",
                &profile,
                "verify-tampered-artifact",
            )?;
            let diagnostics = String::from_utf8_lossy(&rejected.stderr);
            judge_rejection(project, rejected.status.code(), &diagnostics)?;
            Ok(Some(hosted::Verdict::status("rejected")))
        }
        SavedPsiInspectionMode::TamperProfile => {
            let profile_bytes =
                fs::read(&profile).map_err(|error| format!("{}: {error}", profile.display()))?;
            let tampered_bytes = mutate_observation_profile_bytes(&profile_bytes)?;
            let tampered_profile = inspection_evidence.join("tampered-observer.bin");
            fs::write(&tampered_profile, tampered_bytes)
                .map_err(|error| format!("{}: {error}", tampered_profile.display()))?;
            let rejected = run_psi_profile_inspect(
                cli,
                &inspection_evidence,
                &artifact,
                "--verify-observation-profile",
                &tampered_profile,
                "verify-tampered-profile",
            )?;
            let diagnostics = String::from_utf8_lossy(&rejected.stderr);
            judge_rejection(project, rejected.status.code(), &diagnostics)?;
            Ok(Some(hosted::Verdict::status("rejected")))
        }
        SavedPsiInspectionMode::ReplayProfile => {
            let replay_relative = inspection
                .replay_entry
                .as_ref()
                .ok_or_else(|| "missing replay_entry for replay-profile".to_owned())?;
            let replay_entry = project.directory.join(replay_relative);
            let replay_directory = replay_entry.parent().unwrap_or(project.directory.as_path());
            let replay_inputs = if replay_directory == project.directory {
                project.source_inputs.clone()
            } else {
                project_source_inputs(replay_directory)?
            };
            let replay_artifact = emit_saved_psi_artifact(
                cli,
                project,
                &replay_entry,
                &replay_inputs,
                target,
                &inspection_evidence,
                "emit-replay-psi",
                "replay.psi",
            )?;
            let rejected = run_psi_profile_inspect(
                cli,
                &inspection_evidence,
                &replay_artifact,
                "--verify-observation-profile",
                &profile,
                "verify-replayed-profile",
            )?;
            let diagnostics = String::from_utf8_lossy(&rejected.stderr);
            judge_rejection(project, rejected.status.code(), &diagnostics)?;
            Ok(Some(hosted::Verdict::status("rejected")))
        }
    }
}

fn has_check_only_arg(args: &[String]) -> bool {
    let mut argument_index = 0;
    while argument_index < args.len() {
        let token = args[argument_index].as_str();
        if let Some(spec) = lookup_cli_flag(token) {
            if spec.requires_check_role {
                return true;
            }
            argument_index += 1 + spec.arity;
        } else {
            argument_index += 1;
        }
    }
    false
}

pub(super) fn with_cli_args<'command>(
    command: &'command mut Command,
    args: &[String],
    kind: CliCommand,
) -> &'command mut Command {
    let mut argument_index = 0;
    while argument_index < args.len() {
        let token = args[argument_index].as_str();
        if let Some(spec) = lookup_cli_flag(token) {
            let option_end_index = (argument_index + 1 + spec.arity).min(args.len());
            if spec.allows(kind) {
                command.args(&args[argument_index..option_end_index]);
            }
            argument_index = option_end_index;
        } else {
            argument_index += 1;
        }
    }
    command
}

fn with_source_inputs<'command>(
    command: &'command mut Command,
    inputs: &[String],
) -> &'command mut Command {
    for path in inputs {
        command.args(["--build-input", path]);
    }
    command
}

#[derive(Clone, Copy)]
struct SampleCompiler<'a> {
    peer: Option<&'a Path>,
    fixture: Option<&'a foreign_fixture::Fixture>,
    path: &'a Path,
    library: &'a Path,
    workers: Option<usize>,
}

impl SampleCompiler<'_> {
    fn command(self) -> Command {
        let mut command = Command::new(self.path);
        self.configure(&mut command);
        command
    }

    fn configure(self, command: &mut Command) {
        command.env("OMEGA_LIBRARY_ROOT", self.library);
        if let Some(workers) = self.workers {
            command.env("RAYON_NUM_THREADS", workers.to_string());
        }
    }
}

// Keep the complete trace on disk. Only diagnostic bytes count against the
// output bound when reporting a failed package command.
fn review_diagnostic(path: &Path) -> Result<String, String> {
    use std::io::{BufRead, BufReader, Read};

    const LIMIT: usize = 16 * 1024 * 1024;
    let at_path = |error: std::io::Error| format!("{}: {error}", path.display());
    let mut input = BufReader::new(fs::File::open(path).map_err(at_path)?);
    let mut diagnostic = Vec::new();
    let mut line = Vec::new();
    loop {
        line.clear();
        let count = input
            .by_ref()
            .take(LIMIT as u64 + 1)
            .read_until(b'\n', &mut line)
            .map_err(at_path)?;
        if count == 0 {
            break;
        }
        if line.starts_with(b"omega_review_timings ") {
            if count > LIMIT && !line.ends_with(b"\n") {
                input.skip_until(b'\n').map_err(at_path)?;
            }
        } else if count > LIMIT - diagnostic.len() {
            return Err(format!(
                "{} exceeds the diagnostic byte limit; complete output is retained",
                path.display()
            ));
        } else {
            diagnostic.extend_from_slice(&line);
        }
    }
    Ok(String::from_utf8_lossy(&diagnostic).into_owned())
}

fn settle_review(
    cli: SampleCompiler<'_>,
    sample_dir: &Path,
    target: &str,
    evidence: &Path,
    source_inputs: &[String],
    cli_args: &[String],
) -> Result<(), String> {
    // Retain the last review stage in each command's stderr even if the gate
    // stops the package manager before it can write its review.
    let package_update = || {
        let mut command = cli.command();
        command
            .env("OMEGA_REVIEW_TIMINGS", "1")
            .args(["packages", "update", "--project"])
            .arg(sample_dir)
            .stdin(Stdio::null());
        command
    };
    let mut update = package_update();
    update.args(["--target", target]);
    with_cli_args(&mut update, cli_args, CliCommand::PackageUpdate);
    with_source_inputs(&mut update, source_inputs);
    let mut command_name = "update";
    let mut status = execution::run(&mut update, evidence, command_name)?;
    let review_path = sample_dir
        .join("build/package-manager")
        .join(format!("review-{target}.txt"));
    if let Ok(bytes) = fs::read(&review_path) {
        let non_row = pending_non_row_decisions(&bytes);
        if !non_row.is_empty() {
            fs::write(evidence.join("pending-review.txt"), &bytes).map_err(|e| e.to_string())?;
            return Err(format!(
                "review {} requires non-row decision(s) that sample-gate does not auto-accept: {} (if a gitignored omega.lock is stale from an earlier library revision, remove omega.lock and build/package-manager in {} and re-run)",
                review_path.display(),
                non_row.join(", "),
                sample_dir.display(),
            ));
        }
        if let Some(accepted) = accept_pending_decisions(&bytes) {
            fs::write(evidence.join("pending-review.txt"), &bytes).map_err(|e| e.to_string())?;
            fs::write(&review_path, &accepted)
                .map_err(|e| format!("failed writing {}: {e}", review_path.display()))?;
            fs::write(evidence.join("accepted-review.txt"), &accepted)
                .map_err(|e| e.to_string())?;
            execution::write_json(
                &evidence.join("accepted-review.json"),
                &serde_json::json!({"source_path": review_path,
                "sha256": execution::digest(&review_path)?, "modified_unix_nanos": fs::metadata(&review_path).and_then(|m| m.modified()).map_err(|e| e.to_string())?
                    .duration_since(std::time::UNIX_EPOCH).map_err(|e| e.to_string())?.as_nanos()}),
            )?;
            let mut resume_cmd = package_update();
            resume_cmd.arg("--resume");
            with_cli_args(&mut resume_cmd, cli_args, CliCommand::PackageUpdate);
            command_name = "resume";
            status = execution::run(&mut resume_cmd, evidence, command_name)?;
        }
    }
    if !status.success() {
        let stdout = execution::read_bounded(&evidence.join(format!("{command_name}.stdout")))?;
        let diagnostic = review_diagnostic(&evidence.join(format!("{command_name}.stderr")))?;
        let failure = if command_name == "resume" {
            "resume-failed"
        } else {
            "update failed"
        };
        return Err(format!(
            "{failure} ({status}): {}{diagnostic}",
            String::from_utf8_lossy(&stdout),
        ));
    }
    retain_accepted_inputs(sample_dir, evidence)
}

/// The trimmed non-empty lines of a pinned-fragment file.
fn fragment_lines(text: &str) -> Vec<String> {
    text.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .map(str::to_owned)
        .collect()
}

/// A program pinned by [`NATIVE_REJECTION_FILE`] passes only when the
/// checker accepts it and native admission then refuses it with every pinned
/// fragment. A locked package's settled review has already checked the
/// candidate for `target`; a separate whole-Product check would ask for the
/// reviewed policy of every Build row, so `reviewed` skips it. An empty pin, a check failure, a native build that succeeds or a
/// missing fragment each fail the sample.
fn verify_native_rejection(
    cli: SampleCompiler<'_>,
    source_entry: &Path,
    product_entry: &Path,
    target: &str,
    fragments: &[String],
    evidence: &Path,
    source_inputs: &[String],
    cli_args: &[String],
    reviewed: bool,
) -> Result<String, String> {
    if fragments.is_empty() {
        return Err(format!("{NATIVE_REJECTION_FILE} pins no fragment"));
    }
    if !reviewed {
        verify_check_accepts(cli, source_entry, evidence, source_inputs, cli_args)?;
    }
    let mut build_cmd = cli.command();
    build_cmd.args(["build", "--target", target]);
    with_cli_args(&mut build_cmd, cli_args, CliCommand::Build);
    with_source_inputs(&mut build_cmd, source_inputs);
    build_cmd.arg(product_entry).stdin(Stdio::null());
    let build = execution::output(&mut build_cmd, evidence, "compile")?;
    if build.status.success() {
        return Err("native build succeeded; expected native admission to refuse it".to_owned());
    }
    let output = format!(
        "{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let reasons = normal_rejection_reasons(build.status.code(), &output)?;
    match fragments
        .iter()
        .find(|fragment| !reasons.contains(fragment.as_str()))
    {
        Some(missing) => Err(format!(
            "missing native rejection fragment {missing:?} in: {output}"
        )),
        None => Ok("native-rejected".to_owned()),
    }
}

fn verify_check_accepts(
    cli: SampleCompiler<'_>,
    source_entry: &Path,
    evidence: &Path,
    source_inputs: &[String],
    cli_args: &[String],
) -> Result<(), String> {
    let mut check_cmd = cli.command();
    check_cmd.arg("--check");
    with_cli_args(&mut check_cmd, cli_args, CliCommand::Check);
    with_source_inputs(&mut check_cmd, source_inputs);
    check_cmd.arg(source_entry).stdin(Stdio::null());
    let check = execution::output(&mut check_cmd, evidence, "check")?;
    if !check.status.success() {
        return Err(format!(
            "check-fail before native admission: {}{}",
            String::from_utf8_lossy(&check.stdout),
            String::from_utf8_lossy(&check.stderr)
        ));
    }
    Ok(())
}

pub fn parse_header_oracle(entry: &Path) -> Result<(Option<i32>, Option<String>), String> {
    let text =
        fs::read_to_string(entry).map_err(|error| format!("{}: {error}", entry.display()))?;
    let mut expected_exit = None;
    let mut expected_output = None;
    for line in text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("//") {
            let comment = rest.trim();
            if let Some(exit_str) = comment.strip_prefix("Expected exit:") {
                // Some samples explain the score as "154 = distance sum + hops".
                // The integer on the left is the required process exit.
                let annotation = exit_str
                    .split_once(" = ")
                    .map_or(exit_str, |(code, _)| code)
                    .trim();
                // A period ends the numeric annotation; explanatory prose
                // belongs to the next sentence. A decimal such as 0.5 does not.
                let digits = match annotation.split_once('.') {
                    Some((code, following))
                        if following.is_empty() || following.starts_with(char::is_whitespace) =>
                    {
                        code.trim()
                    }
                    _ => annotation.trim_end_matches('.'),
                };
                if let Ok(code) = digits.parse::<i32>() {
                    expected_exit = Some(code);
                }
            } else if let Some(out_str) = comment.strip_prefix("Expected output contains:") {
                expected_output = Some(out_str.trim().to_owned());
            }
        }
    }
    Ok((expected_exit, expected_output))
}

pub fn bound_targets(sample_dir: &Path) -> Result<BTreeSet<String>, String> {
    let build = strip_comments(&optional_text(&sample_dir.join("build.omg"))?.unwrap_or_default());
    Ok(build
        .split(',')
        .filter_map(|slot| {
            let (target, name) = slot.trim().split_once("::")?;
            let target = target.trim_end();
            (name.trim_start() == "ProgramEntry"
                && target.starts_with(|c: char| c.is_ascii_lowercase())
                && target
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || c == b'_'))
            .then(|| target.to_owned())
        })
        .collect())
}

/// Exit 1 alone also describes unrelated compiler errors. A negative sample
/// needs a diagnostic oracle before its refusal can earn credit.
fn expectations_usable(project: &SampleProject) -> Result<(), String> {
    if project.rejection.is_empty() && project.rejection_any.is_empty() {
        return Err("intended-invalid sample requires diagnostic expectations".to_owned());
    }
    if project
        .rejection
        .iter()
        .chain(&project.rejection_any)
        .any(|fragment| fragment.trim().is_empty())
    {
        return Err("intended-invalid diagnostic expectations contain a blank fragment".to_owned());
    }
    Ok(())
}

/// Whether a diagnostic line is a refusal the compiler gives for a program it
/// cannot judge yet, rather than a verdict on it.
fn unjudged_refusal(line: &str) -> bool {
    let message = line.trim_start();
    let message = message
        .strip_prefix("error:")
        .unwrap_or(message)
        .trim_start();
    message.starts_with("not supported yet")
        || message.starts_with("no product route yet")
        || message.starts_with("compiler defect:")
        || message.starts_with("internal compiler error:")
        || line.contains("the checker does not support this construct yet")
}

/// The lexer and parser prefix the reason with `path:line:column: `.
/// Later stages print the location on a separate line. Keep filenames in
/// the actual error, including qualified declarations and missing imports.
fn rejection_message(line: &str) -> Option<&str> {
    fn source_at_position(location: &str) -> Option<&str> {
        let (prefix, column) = location.rsplit_once(':')?;
        let (path, line) = prefix.rsplit_once(':')?;
        let decimal = |s: &str| !s.is_empty() && s.bytes().all(|byte| byte.is_ascii_digit());
        (decimal(line) && decimal(column) && !path.is_empty()).then_some(path)
    }

    let message = line.trim_start();
    if (message.starts_with("at ") || message.starts_with("in package `"))
        && source_at_position(message).is_some()
    {
        return None;
    }
    if let Some(error) = message.strip_prefix("error: ") {
        for (end, _) in error.match_indices(": ") {
            if let Some(path) = source_at_position(&error[..end])
                && (path.ends_with(".omg") || Path::new(path).is_absolute())
            {
                return Some(&error[end + 2..]);
            }
        }
    }
    Some(line)
}

/// Whether a negative sample's `--check` was refused for the reason it pins:
/// a normal rejection (exit 1) whose diagnostics hold every
/// `rejection_contains` fragment and, when given, one `rejection_any_contains`
/// fragment. `sample-gate` judges refusals with this.
pub fn judge_rejection(
    project: &SampleProject,
    exit: Option<i32>,
    diagnostics: &str,
) -> Result<(), String> {
    expectations_usable(project)?;
    let reasons = normal_rejection_reasons(exit, diagnostics)?;
    if let Some(site) = &project.rejection_at {
        return site.judge(project, diagnostics);
    }
    match_rejection_fragments(project, &reasons, diagnostics)
}

fn normal_rejection_reasons(exit: Option<i32>, diagnostics: &str) -> Result<String, String> {
    if exit != Some(1) {
        let mut reason = format!("expected rejection exit 1, got {exit:?}");
        if !diagnostics.trim().is_empty() {
            reason.push('\n');
            reason.push_str(diagnostics.trim());
        }
        return Err(reason);
    }
    // A refusal the checker gives without judging the program ("not
    // supported yet ... with no claim that it is wrong", or no product
    // route) says nothing about the fact a negative pins, even when its text
    // happens to contain the pinned fragment.
    let reasons = diagnostics
        .lines()
        .filter_map(rejection_message)
        .collect::<Vec<_>>()
        .join("\n");
    if let Some(line) = reasons.lines().find(|line| unjudged_refusal(line)) {
        return Err(format!("refused without a verdict: {}", line.trim()));
    }
    Ok(reasons)
}

fn match_rejection_fragments(
    project: &SampleProject,
    reasons: &str,
    diagnostics: &str,
) -> Result<(), String> {
    let fold = |text: &str| {
        if project.rejection_casefold {
            text.to_lowercase()
        } else {
            text.to_owned()
        }
    };
    let haystack = fold(reasons);
    for frag in &project.rejection {
        if !haystack.contains(&fold(frag)) {
            return Err(format!(
                "missing rejection fragment {frag:?} in: {diagnostics}"
            ));
        }
    }
    if !project.rejection_any.is_empty()
        && !project
            .rejection_any
            .iter()
            .any(|frag| haystack.contains(&fold(frag)))
    {
        return Err(format!(
            "missing any rejection fragment {:?} in: {diagnostics}",
            project.rejection_any
        ));
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum GateMode {
    Full,
    SavedPsi,
    CheckOnly,
    SourceOnly,
}

impl GateMode {
    fn executes(self) -> bool {
        matches!(self, Self::Full | Self::SavedPsi)
    }

    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Full => "full gate",
            Self::SavedPsi => "full gate with saved Psi",
            Self::CheckOnly => "check-only",
            Self::SourceOnly => "source-only",
        }
    }
}

pub fn verify_sample(
    cli: &Path,
    library: &Path,
    project: &SampleProject,
    target: &str,
    evidence: &Path,
) -> Result<String, String> {
    let fixtures = if !project.host_fixtures.is_empty() {
        foreign_fixture::prepare(
            &repo_root().map_err(|_| "missing repository")?,
            &evidence.join("fixture"),
            cli,
            library,
            std::slice::from_ref(project),
            target,
            GateMode::Full,
        )?
    } else {
        Default::default()
    };
    verify_sample_in_mode(
        SampleCompiler {
            peer: None,
            fixture: fixtures.get(&project.host_fixtures),
            path: cli,
            library,
            workers: None,
        },
        project,
        target,
        evidence,
        GateMode::Full,
    )
}

fn verify_sample_in_mode(
    cli: SampleCompiler<'_>,
    project: &SampleProject,
    target: &str,
    evidence: &Path,
    mode: GateMode,
) -> Result<String, String> {
    let Some(peer) = cli.peer else {
        return verify_one(cli, project, target, evidence, mode).map(|v| v.status);
    };
    let other = SampleCompiler {
        path: peer,
        peer: Some(cli.path),
        ..cli
    };
    hosted::compare(
        verify_one(cli, project, target, &evidence.join("rust"), mode),
        verify_one(other, project, target, &evidence.join("hosted"), mode),
    )
}

fn verify_one(
    cli: SampleCompiler<'_>,
    project: &SampleProject,
    target: &str,
    evidence: &Path,
    mode: GateMode,
) -> Result<hosted::Verdict, String> {
    let Some(entry) = &project.entry else {
        return Err("missing unambiguous entry".to_owned());
    };
    if let Some(inspection) = &project.saved_psi_inspection {
        if inspection.mode != SavedPsiInspectionMode::VerifyProfile {
            expectations_usable(project)?;
        }
        let targets = bound_targets(&project.directory)?;
        if !targets.is_empty() && !targets.contains(target) {
            return Ok(hosted::Verdict::status("not-host-runnable"));
        }
        if mode != GateMode::SourceOnly && project.package_workflow == PackageWorkflow::Locked {
            settle_review(
                cli,
                &project.directory,
                target,
                evidence,
                &project.source_inputs,
                &project.cli_args,
            )?;
        }
        let build = project.directory.join("build.omg");
        let product_entry = if build.is_file() { &build } else { entry };
        if let Some(verdict) =
            verify_saved_psi_inspection(cli, project, product_entry, target, evidence, inspection)?
        {
            return Ok(verdict);
        }
    }
    if project.role == "intended-invalid" || project.expects_incomplete() {
        if !project.expects_incomplete() {
            expectations_usable(project)?;
        }
        let mut cmd = cli.command();
        cmd.args(["--check", "--target", target]);
        if project.expects_incomplete() {
            // The provision follows the authored obligation, which may be longer
            // than the CLI's default display limit.
            cmd.arg("--verbose");
        }
        with_cli_args(&mut cmd, &project.cli_args, CliCommand::Check);
        with_source_inputs(&mut cmd, &project.source_inputs);
        cmd.arg(entry).stdin(Stdio::null());
        let out = execution::output(&mut cmd, evidence, "check")?;
        let diagnostics = String::from_utf8_lossy(&out.stderr);
        if let Some(expected) = &project.incomplete {
            expected.judge(out.status.code(), &diagnostics)?;
            return Ok(hosted::Verdict::check("incomplete", out));
        }
        judge_rejection(project, out.status.code(), &diagnostics)?;
        return Ok(hosted::Verdict::check("rejected", out));
    }

    if project.rel_path.starts_with("samples/programs/uefi/") {
        return Ok(hosted::Verdict::status("not-host-runnable"));
    }
    let targets = bound_targets(&project.directory)?;
    if !targets.is_empty() && !targets.contains(target) {
        return Ok(hosted::Verdict::status("not-host-runnable"));
    }

    if project.saved_psi_inspection.is_none()
        && mode != GateMode::SourceOnly
        && project.package_workflow == PackageWorkflow::Locked
    {
        if let Err(review_error) = settle_review(
            cli,
            &project.directory,
            target,
            evidence,
            &project.source_inputs,
            &project.cli_args,
        ) {
            if mode.executes()
                && let Some(fragments) = &project.native_rejection
            {
                if fragments.is_empty() {
                    return Err(format!("{NATIVE_REJECTION_FILE} pins no fragment"));
                }
                verify_check_accepts(
                    cli,
                    entry,
                    evidence,
                    &project.source_inputs,
                    &project.cli_args,
                )?;
                if (review_error.contains("exit status: 1")
                    || review_error.contains("exit code: 1"))
                    && !review_error.contains("internal compiler error")
                    && fragments
                        .iter()
                        .all(|fragment| review_error.contains(fragment.as_str()))
                {
                    return Ok(hosted::Verdict::status("native-rejected"));
                }
            }
            return Err(review_error);
        }
        // Review already checked the candidate for the requested target. A separate
        // whole-Product check may require policies for every target in the Build.
        if mode == GateMode::CheckOnly && !has_check_only_arg(&project.cli_args) {
            return Ok(hosted::Verdict::status("reviewed"));
        }
    }

    // The CLI selects Build from the file it is asked to run or compile.
    // The sample's source entry carries its expected exit and output.
    let build = project.directory.join("build.omg");
    let product_entry = if build.is_file() { &build } else { entry };

    if mode.executes()
        && let Some(fragments) = &project.native_rejection
    {
        return verify_native_rejection(
            cli,
            entry,
            product_entry,
            target,
            fragments,
            evidence,
            &project.source_inputs,
            &project.cli_args,
            mode != GateMode::SourceOnly && project.package_workflow == PackageWorkflow::Locked,
        )
        .map(hosted::Verdict::status);
    }

    let source_only_role = matches!(project.role.as_str(), "check-only" | "library");
    if !mode.executes() || source_only_role {
        let check_entry = if mode != GateMode::SourceOnly
            && project.package_workflow == PackageWorkflow::Locked
        {
            product_entry
        } else if source_only_role || project.native_rejection.is_some() {
            entry
        } else {
            product_entry
        };
        let mut cmd = cli.command();
        cmd.args(["--check", "--target", target]);
        with_cli_args(&mut cmd, &project.cli_args, CliCommand::Check);
        with_source_inputs(&mut cmd, &project.source_inputs);
        cmd.arg(check_entry).stdin(Stdio::null());
        let out = execution::output(&mut cmd, evidence, "check")?;
        if !out.status.success() {
            return Err(format!("check-fail: {}", captured_text(&out)));
        }
        return Ok(hosted::Verdict::check("checked", out));
    }

    if mode.executes() && is_wasm_target(target) {
        wasm::discover_wasmtime()
            .map_err(|reason| format!("wasmtime unavailable for --target {target}: {reason}"))?;
    }
    let input = project.directory.join("input.txt");
    let has_input = input
        .try_exists()
        .map_err(|error| format!("{}: {error}", input.display()))?;
    let oracle = application::Oracle::load(project, entry, target, evidence)?;
    if !has_input && oracle.is_empty() {
        if project.rel_path.split('/').any(|p| p == "probes") {
            return Ok(hosted::Verdict::status("no-oracle"));
        }
        let mut cmd = cli.command();
        cmd.args(["build", "--target", target]);
        with_cli_args(&mut cmd, &project.cli_args, CliCommand::Build);
        with_source_inputs(&mut cmd, &project.source_inputs);
        cmd.arg(product_entry).stdin(Stdio::null());
        let out = execution::output(&mut cmd, evidence, "compile")?;
        if !out.status.success() {
            return Err(format!("no-native-build: {}", captured_text(&out)));
        }
        return Ok(hosted::Verdict::status("no-oracle"));
    }

    application::compare(
        cli,
        project,
        product_entry,
        target,
        evidence,
        has_input.then_some(input.as_path()),
        &oracle,
        mode == GateMode::SavedPsi,
    )
}

// Compiler errors often put their cause after a heading. Keep those following
// lines in the report and name the retained command files for further inspection.
/// One row per sample, in sample order: what the gate found, in its own
/// words. `result` is the gate's verdict (`pass`, `checked`, `rejected`, `incomplete`,
/// `no-oracle`, `not-host-runnable` or `fail`); `detail` is the rest of its
/// message, the failure reason for a `fail`.
fn write_results(
    out: &Path,
    source: &serde_json::Value,
    target: &str,
    projects: &[SampleProject],
    results: &[Result<String, String>],
    mode: GateMode,
    filtered: bool,
) -> Result<(), String> {
    let commit = source["revision"]
        .as_str()
        .ok_or("compiler source revision missing")?;
    let rows: Vec<serde_json::Value> = projects
        .iter()
        .zip(results)
        .map(|(project, result)| {
            let (verdict, detail) = match result {
                Ok(state) => match state.split_once(' ') {
                    Some((verdict, rest)) => (verdict.to_owned(), rest.to_owned()),
                    None => (state.clone(), String::new()),
                },
                Err(reason) => ("fail".to_owned(), reason.chars().take(600).collect()),
            };
            serde_json::json!({
                "sample": project.rel_path,
                "role": project.role,
                "result": verdict,
                "detail": detail,
            })
        })
        .collect();
    let mut report = serde_json::json!({
        "commit": commit,
        "dirty_inputs_sha256": source["dirty_inputs_sha256"],
        "target": target,
        "samples": rows,
        "filtered": filtered,
        "mode": mode.name(),
    });
    if let Some(digest) = source.get("hosted_sha256") {
        report["hosted_sha256"] = digest.clone();
    }
    let text = serde_json::to_string(&report).map_err(|error| error.to_string())?;
    if let Some(parent) = out.parent().filter(|parent| !parent.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|error| format!("{}: {error}", parent.display()))?;
    }
    fs::write(out, text).map_err(|error| format!("{}: {error}", out.display()))
}

fn failure_report(sample: &str, reason: &str, evidence: &Path) -> String {
    format!(
        "FAIL\t{sample}\t{reason}\n  command evidence: {}",
        evidence.display()
    )
}

/// Build a bounded-length, collision-free per-sample evidence directory under
/// `run_evidence`.
///
/// Mirroring deep `samples/...` paths directly under `build/sample-gate-runs/`
/// pushes Windows child working directories, published executables, and
/// retained inputs past `MAX_PATH` (260 characters), and also nests a nested
/// sample's evidence directory inside its parent sample's evidence directory.
fn sample_evidence_directory(run_evidence: &Path, sample_rel_path: &str) -> PathBuf {
    let leaf = sample_rel_path.rsplit('/').next().unwrap_or("sample");
    let mut slug = String::new();
    for character in leaf.chars() {
        if slug.len() >= 24 {
            break;
        }
        if character.is_ascii_alphanumeric() || matches!(character, '_' | '-') {
            slug.push(character);
        } else {
            slug.push('_');
        }
    }
    if slug.is_empty() {
        slug.push_str("sample");
    }
    let digest = format!("{:x}", Sha256::digest(sample_rel_path.as_bytes()));
    run_evidence
        .join("samples")
        .join(format!("{slug}-{}", &digest[..12]))
}

/// Representative high-signal samples run by `sample-gate --canary` to catch
/// broad source-to-Psi regressions in ~10-15 seconds before merge.
const CANARY_SAMPLES: &[&str] = &[
    "samples/programs/algorithms/bubble_sort",
    "samples/programs/algorithms/insertion_sort",
    "samples/spec/layouts/fixed_layout_storage/local",
    "samples/spec/build/foreign_retained_shared_borrow/local",
    "samples/spec/build/generic_calling_policy/local",
];

#[derive(Debug, PartialEq, Eq)]
struct SampleGateOptions {
    filters: Vec<String>,
    exact: bool,
    facts_only: bool,
    facts_core_only: bool,
    programs_only: bool,
    jobs: usize,
    compare_hosted: bool,
    mode: GateMode,
    use_cache: bool,
    out: Option<PathBuf>,
    cli_override: Option<PathBuf>,
    target: String,
    show_help: bool,
}

fn parse_sample_gate_options(
    args: &[String],
    default_jobs: usize,
    default_target: &str,
) -> Result<SampleGateOptions, String> {
    let mut filters: Vec<String> = Vec::new();
    let mut exact = false;
    let mut canary = false;
    let mut facts_only = false;
    let mut facts_core_only = false;
    let mut programs_only = false;
    let mut jobs = default_jobs;
    let mut compare_hosted = false;
    let mut mode = GateMode::Full;
    let mut use_cache = true;
    let mut out: Option<PathBuf> = None;
    let mut cli_override: Option<PathBuf> = None;
    let mut target = default_target.to_owned();

    let mut argument_index = 0;
    while argument_index < args.len() {
        match args[argument_index].as_str() {
            "-h" | "--help" => {
                return Ok(SampleGateOptions {
                    filters,
                    exact,
                    facts_only,
                    facts_core_only,
                    programs_only,
                    jobs,
                    compare_hosted,
                    mode,
                    use_cache,
                    out,
                    cli_override,
                    target,
                    show_help: true,
                });
            }
            "--canary" => {
                if mode != GateMode::Full && mode != GateMode::SourceOnly {
                    return Err("select one verification mode".into());
                }
                canary = true;
                mode = GateMode::SourceOnly;
                use_cache = false;
                exact = true;
            }
            "--no-cache" => use_cache = false,
            "--compare-hosted" => compare_hosted = true,
            "--check-only" | "--source-only" | "--saved-psi" => {
                let selected = match args[argument_index].as_str() {
                    "--check-only" => GateMode::CheckOnly,
                    "--source-only" => GateMode::SourceOnly,
                    _ => GateMode::SavedPsi,
                };
                if mode != GateMode::Full && mode != selected {
                    return Err("select one verification mode".into());
                }
                mode = selected;
            }
            "--exact" => exact = true,
            "--facts" => facts_only = true,
            "--facts-core" => facts_core_only = true,
            "--programs-only" => programs_only = true,
            "--jobs" => {
                argument_index += 1;
                jobs = args
                    .get(argument_index)
                    .and_then(|value| value.parse().ok())
                    .filter(|jobs: &usize| *jobs > 0)
                    .ok_or_else(|| "--jobs requires a positive number".to_owned())?;
            }
            "--out" => {
                argument_index += 1;
                out = Some(PathBuf::from(
                    args.get(argument_index)
                        .ok_or_else(|| "--out requires a path".to_owned())?,
                ));
            }
            "--filter" => {
                argument_index += 1;
                let filter_value = args
                    .get(argument_index)
                    .ok_or_else(|| "--filter requires a value".to_owned())?;
                filters.extend(
                    filter_value
                        .split(',')
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                        .map(str::to_owned),
                );
            }
            "--target" => {
                argument_index += 1;
                target = args
                    .get(argument_index)
                    .cloned()
                    .ok_or_else(|| "--target requires a value".to_owned())?;
            }
            "--cli" => {
                argument_index += 1;
                let path = args
                    .get(argument_index)
                    .ok_or_else(|| "--cli requires a path".to_owned())?;
                cli_override = Some(PathBuf::from(path));
            }
            other => {
                return Err(format!("unknown option `{other}`"));
            }
        }
        argument_index += 1;
    }

    if canary {
        if !filters.is_empty() || facts_only || facts_core_only || programs_only {
            return Err(
                "--canary cannot be combined with --filter, --facts, --facts-core, or --programs-only"
                    .into(),
            );
        }
        filters.extend(CANARY_SAMPLES.iter().map(|sample| (*sample).to_owned()));
    }

    Ok(SampleGateOptions {
        filters,
        exact,
        facts_only,
        facts_core_only,
        programs_only,
        jobs,
        compare_hosted,
        mode,
        use_cache,
        out,
        cli_override,
        target,
        show_help: false,
    })
}

pub fn run(args: &[String]) -> Result<(), u8> {
    #[cfg(target_os = "macos")]
    if let [mode, artifact, record] = args
        && mode == darwin_exit::OBSERVER
    {
        return darwin_exit::observe(Path::new(artifact), Path::new(record)).map_err(|error| {
            eprintln!("sample-gate: cannot observe native termination: {error}");
            1
        });
    }
    if let [option, path] = args
        && option == "--summarize"
    {
        return summary::summarize(Path::new(path)).map_err(|e| {
            eprintln!("sample-gate: {e}");
            2u8
        });
    }
    let repo = repo_root()?;
    let available = std::thread::available_parallelism().map_or(1, usize::from);
    let available = std::env::var("MBX_HOST_CEILING_CPUS")
        .ok()
        .and_then(|s| s.parse::<std::num::NonZeroUsize>().ok())
        .map_or(available, |limit| available.min(limit.get()));
    let options = parse_sample_gate_options(args, available, host_target()).map_err(|error| {
        eprintln!("sample-gate: {error}");
        2u8
    })?;
    if options.show_help {
        println!(
            "usage: cargo xtask sample-gate [--canary] [--filter <paths-or-fragments>] [--exact] [--facts | --facts-core] [--programs-only] [--target <target>] [--cli <path>] [--jobs <n>] [--compare-hosted] [--check-only | --source-only | --saved-psi] [--no-cache] [--out <file.json>]\n       cargo xtask sample-gate --summarize <file.json>"
        );
        return Ok(());
    }
    let SampleGateOptions {
        filters,
        exact,
        facts_only,
        facts_core_only,
        programs_only,
        jobs,
        compare_hosted,
        mode,
        use_cache,
        out,
        cli_override,
        target,
        show_help: _,
    } = options;

    let search_root = if facts_core_only || facts_only {
        repo.join("samples/spec")
    } else if programs_only {
        repo.join("samples/programs")
    } else {
        repo.join("samples")
    };
    let mut projects = discover_samples(&search_root, &repo, &filters, exact).map_err(|e| {
        eprintln!("sample-gate: {e}");
        2u8
    })?;
    if programs_only {
        projects.retain(|p| {
            !p.rel_path
                .split('/')
                .any(|part| matches!(part, "probes" | "controls"))
                && p.role != "intended-invalid"
                && !p.expects_incomplete()
        });
    }
    if projects.is_empty() {
        eprintln!("sample-gate: no samples matched filter {:?}", filters);
        return Err(2);
    }

    if cli_override.is_some() {
        eprintln!(
            "sample-gate: --cli cannot authenticate an external executable; use the current-source builder"
        );
        return Err(2);
    }
    let evidence = execution::reserve_directory(&repo.join("build").join("sample-gate-runs"))
        .map_err(|e| {
            eprintln!("sample-gate: {e}");
            4u8
        })?;
    let mut producer = producer::prepare(&repo, &evidence.join("producer")).map_err(|e| {
        eprintln!("sample-gate: {e}");
        4u8
    })?;
    let jobs = jobs.min(projects.len());
    // Each Omega process creates its own compiler pool. Divide the CPUs once
    // so concurrent samples don't each start a full host-sized pool.
    let share = (available / jobs).max(1);
    let workers = std::env::var("RAYON_NUM_THREADS")
        .ok()
        .and_then(|s| s.parse::<std::num::NonZeroUsize>().ok())
        .map_or(share, |limit| share.min(limit.get()));
    let library = repo.join("source/library");
    let fixtures = foreign_fixture::prepare(
        &repo,
        &evidence.join("fixture"),
        &producer.cli,
        &library,
        &projects,
        &target,
        mode,
    )
            .map_err(|e| {
                eprintln!("sample-gate: {e}");
                4u8
            })?;
    let peer = compare_hosted
        .then(|| hosted::build(&mut producer, &repo, &evidence, workers))
        .transpose()
        .map_err(|e| {
            eprintln!("sample-gate: {e}");
            4u8
        })?;
    let cli = SampleCompiler {
        peer: peer.as_deref(),
        fixture: None,
        path: &producer.cli,
        library: &library,
        workers: Some(workers),
    };
    println!("sample-gate: {jobs} concurrent sample(s), {workers} compiler worker(s) per sample");

    let cache = if use_cache && !compare_hosted {
        SampleGateCache::prepare(&repo, &producer.cli, &library, &target, mode).ok()
    } else {
        None
    };

    // Each sample is verified on its own: its own directory, its own evidence
    // folder, the shared read-only compiler. `--jobs` runs that many at once;
    // the results are kept in sample order for `--out`.
    let results: Vec<std::sync::Mutex<Option<Result<String, String>>>> = projects
        .iter()
        .map(|_| std::sync::Mutex::new(None))
        .collect();
    let directories: Vec<&Path> = projects.iter().map(|p| p.directory.as_path()).collect();
    let schedule = NestedSchedule::new(&directories);
    let cache = cache.as_ref();
    std::thread::scope(|scope| {
        for _ in 0..jobs {
            scope.spawn(|| {
                while let Some((index, _claim)) = schedule.claim() {
                    let proj = &projects[index];
                    let cli = SampleCompiler {
                        fixture: fixtures.get(&proj.host_fixtures),
                        ..cli
                    };
                    let cache_key = cache.and_then(|c| c.key_for(proj, cli.fixture));
                    if let (Some(c), Some(key)) = (cache, cache_key.as_deref())
                        && let Some(cached) = c.load(key)
                    {
                        println!("{cached} (cached)\t{}", proj.rel_path);
                        *results[index].lock().expect("sample result") = Some(Ok(cached));
                        continue;
                    }
                    let sample_evidence = sample_evidence_directory(&evidence, &proj.rel_path);
                    let outcome = verify_sample_in_mode(cli, proj, &target, &sample_evidence, mode);
                    match &outcome {
                        Ok(state) => {
                            if let (Some(c), Some(key)) = (cache, cache_key.as_deref()) {
                                c.store(key, state);
                            }
                            println!("{state}\t{}", proj.rel_path);
                        }
                        Err(reason) => eprintln!(
                            "{}",
                            failure_report(&proj.rel_path, reason, &sample_evidence)
                        ),
                    }
                    *results[index].lock().expect("sample result") = Some(outcome);
                }
            });
        }
    });
    let results: Vec<Result<String, String>> = results
        .into_iter()
        .map(|slot| {
            slot.into_inner()
                .expect("sample result")
                .unwrap_or_else(|| Err("not verified".to_owned()))
        })
        .collect();
    let failed = results.iter().filter(|result| result.is_err()).count();
    producer
        .verify()
        .and_then(|()| fixtures.values().try_for_each(|fixture| fixture.verify()))
        .and_then(|()| {
            if producer::source_identity(&repo)? != producer.source {
                return Err("sample or compiler sources changed during verification".to_owned());
            }
            Ok(())
        })
        .map_err(|e| {
            eprintln!("sample-gate: {e}");
            4u8
        })?;
    if let Some(out) = &out {
        let filtered = !filters.is_empty() || facts_only || facts_core_only || programs_only;
        let mut source = producer.source.clone();
        if let Some(path) = &peer {
            source["hosted_sha256"] = execution::digest(path)
                .map_err(|e| {
                    eprintln!("sample-gate: {e}");
                    4u8
                })?
                .into();
        }
        write_results(out, &source, &target, &projects, &results, mode, filtered).map_err(|e| {
            eprintln!("sample-gate: {e}");
            4u8
        })?;
        println!(
            "sample-gate: wrote {} result(s) to {}",
            results.len(),
            out.display()
        );
    }

    if failed > 0 {
        eprintln!(
            "sample-gate: {failed} of {} sample(s) failed",
            projects.len()
        );
        Err(1)
    } else {
        println!(
            "sample-gate: {} sample(s) completed on {target} ({})",
            projects.len(),
            mode.name()
        );
        Ok(())
    }
}

struct SampleGateCache {
    dir: PathBuf,        // `build/sample-gate-cache`, holding `<sha256>.txt` verdict files.
    base_digest: String, // SHA-256 of cache version, compiler binary, `source/library` tree, target, and `GateMode`.
}

impl SampleGateCache {
    fn prepare(
        repo: &Path,
        cli_path: &Path,
        library_dir: &Path,
        target: &str,
        mode: GateMode,
    ) -> Result<Self, String> {
        let dir = repo.join("build/sample-gate-cache");
        fs::create_dir_all(&dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
        let mut hasher = Sha256::new();
        hasher.update(b"sample-gate-cache-v1\0");
        hasher.update(execution::digest(cli_path)?.as_bytes());
        hasher.update(b"\0");
        hash_tree(library_dir, &mut hasher)?;
        hasher.update(b"\0");
        hasher.update(target.as_bytes());
        hasher.update(b"\0");
        hasher.update(mode.name().as_bytes());
        Ok(Self {
            dir,
            base_digest: format!("{:x}", hasher.finalize()),
        })
    }

    fn key_for(
        &self,
        proj: &SampleProject,
        fixture: Option<&foreign_fixture::Fixture>,
    ) -> Option<String> {
        let build_path = proj.directory.join("build.omg");
        if let Ok(build_txt) = fs::read_to_string(&build_path)
            && build_txt.contains("Source::Path")
        {
            return None;
        }
        let mut hasher = Sha256::new();
        hasher.update(self.base_digest.as_bytes());
        hasher.update(b"\0");
        // Older gates ignored the source position even when the manifest contained it.
        if proj.rejection_at.is_some() {
            hasher.update(b"rejection-at-v1\0");
        }
        if proj.saved_psi_inspection.is_some() {
            hasher.update(b"saved-psi-inspection-v1\0");
        }
        if let Some(fixture) = fixture {
            hasher.update(fixture.host_digest.as_bytes());
            for library in &fixture.libraries {
                hasher.update(library.digest.as_bytes());
            }
        }
        if proj.role == "intended-invalid" {
            // Earlier gates credited some compiler defects as source rejections.
            hasher.update(b"source-rejection-v2\0");
        }
        hasher.update(proj.rel_path.as_bytes());
        hasher.update(b"\0");
        hash_tree(&proj.directory, &mut hasher).ok()?;
        Some(format!("{:x}", hasher.finalize()))
    }

    fn load(&self, key: &str) -> Option<String> {
        let content = fs::read_to_string(self.dir.join(format!("{key}.txt"))).ok()?;
        let trimmed = content.trim();
        (!trimmed.is_empty()).then(|| trimmed.to_owned())
    }

    fn store(&self, key: &str, state: &str) {
        let path = self.dir.join(format!("{key}.txt"));
        let _ = fs::write(path, format!("{state}\n"));
    }
}

fn hash_tree(root: &Path, hasher: &mut Sha256) -> Result<(), String> {
    let mut stack = vec![root.to_path_buf()];
    let mut files = Vec::new();
    while let Some(dir) = stack.pop() {
        let entries = fs::read_dir(&dir).map_err(|e| format!("read {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("entry in {}: {e}", dir.display()))?;
            let path = entry.path();
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if matches!(name.as_ref(), "build" | "target" | ".git" | "omega.lock") {
                continue;
            }
            let file_type = entry
                .file_type()
                .map_err(|e| format!("stat {}: {e}", path.display()))?;
            if file_type.is_dir() {
                stack.push(path);
            } else if file_type.is_file() {
                files.push(path);
            }
        }
    }
    files.sort();
    for file in files {
        let rel = file.strip_prefix(root).unwrap_or(&file);
        hasher.update(rel.to_string_lossy().replace('\\', "/").as_bytes());
        hasher.update(b"\0");
        let bytes = fs::read(&file).map_err(|e| format!("read {}: {e}", file.display()))?;
        hasher.update(&bytes);
        hasher.update(b"\0");
    }
    Ok(())
}

// Hands out sample indices to gate workers in order without ever running two
// samples at once when one directory contains the other. Samples run in place:
// a nested sample writes `omega.lock` and `build/` inside its ancestor's tree,
// which the ancestor's immutable source capture would observe changing mid-run.
struct NestedSchedule<'a> {
    directories: &'a [&'a Path],
    state: std::sync::Mutex<ScheduleState>,
    changed: std::sync::Condvar,
}

struct ScheduleState {
    claimed: Vec<bool>,  // Indexed by sample position; once true, never reset.
    running: Vec<usize>, // Currently active sample indices; guarded against nesting with any new claim.
}

impl<'a> NestedSchedule<'a> {
    fn new(directories: &'a [&'a Path]) -> Self {
        Self {
            directories,
            state: std::sync::Mutex::new(ScheduleState {
                claimed: vec![false; directories.len()],
                running: Vec::new(),
            }),
            changed: std::sync::Condvar::new(),
        }
    }

    fn nested(&self, left: usize, right: usize) -> bool {
        let (left, right) = (self.directories[left], self.directories[right]);
        left.starts_with(right) || right.starts_with(left)
    }

    /// The first unclaimed sample that nests with no running sample, waiting
    /// while every unclaimed sample nests with one; `None` once all are
    /// claimed.
    fn claim(&self) -> Option<(usize, ScheduleClaim<'_, 'a>)> {
        let mut state = self.state.lock().expect("sample schedule");
        loop {
            let mut any_unclaimed = false;
            let ready = (0..self.directories.len()).find(|&index| {
                if state.claimed[index] {
                    return false;
                }
                any_unclaimed = true;
                !state
                    .running
                    .iter()
                    .any(|&running| self.nested(index, running))
            });
            if let Some(index) = ready {
                state.claimed[index] = true;
                state.running.push(index);
                return Some((
                    index,
                    ScheduleClaim {
                        schedule: self,
                        index,
                    },
                ));
            }
            if !any_unclaimed {
                return None;
            }
            state = self.changed.wait(state).expect("sample schedule");
        }
    }

    fn finish(&self, index: usize) {
        let mut state = self
            .state
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        state.running.retain(|&running| running != index);
        drop(state);
        self.changed.notify_all();
    }
}

/// Releases a claimed sample directory on drop (including unwind) so a
/// panicking worker cannot leave sibling workers blocked in `claim`.
struct ScheduleClaim<'s, 'a> {
    schedule: &'s NestedSchedule<'a>,
    index: usize,
}

impl Drop for ScheduleClaim<'_, '_> {
    fn drop(&mut self) {
        self.schedule.finish(self.index);
    }
}

/// A failed command's stdout then stderr, trimmed. Compiler diagnostics start
/// with a blank line, and a one-line report of a failure must show the
/// diagnostic itself rather than an empty first line.
fn captured_text(out: &std::process::Output) -> String {
    let mut text = String::from_utf8_lossy(&out.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&out.stderr));
    text.trim().to_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_gate_never_runs_a_sample_beside_one_nested_in_it() {
        let paths = [
            PathBuf::from("/s/parent"),
            PathBuf::from("/s/parent/dependency"),
            PathBuf::from("/s/other"),
            PathBuf::from("/s/parent_sibling"),
        ];
        let directories: Vec<&Path> = paths.iter().map(PathBuf::as_path).collect();
        let schedule = NestedSchedule::new(&directories);
        let (idx0, claim0) = schedule.claim().expect("parent");
        assert_eq!(idx0, 0);
        // `parent/dependency` waits for `parent`; unrelated and
        // prefix-sharing siblings do not.
        let (idx2, claim2) = schedule.claim().expect("other");
        assert_eq!(idx2, 2);
        let (idx3, claim3) = schedule.claim().expect("parent_sibling");
        assert_eq!(idx3, 3);
        drop(claim0);
        let (idx1, claim1) = schedule.claim().expect("parent/dependency");
        assert_eq!(idx1, 1);
        drop(claim1);
        drop(claim2);
        drop(claim3);
        assert!(schedule.claim().is_none());
    }

    #[test]
    fn a_panicking_worker_releases_its_claim_for_waiting_nested_samples() {
        let paths = [
            PathBuf::from("/s/parent"),
            PathBuf::from("/s/parent/dependency"),
        ];
        let directories: Vec<&Path> = paths.iter().map(PathBuf::as_path).collect();
        let schedule = NestedSchedule::new(&directories);
        let completed = std::sync::atomic::AtomicBool::new(false);
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            std::thread::scope(|scope| {
                let first = scope.spawn(|| {
                    let (idx, _claim) = schedule.claim().expect("parent");
                    assert_eq!(idx, 0);
                    panic!("simulated worker panic");
                });
                let second = scope.spawn(|| {
                    while let Some((idx, _claim)) = schedule.claim() {
                        if idx == 1 {
                            completed.store(true, std::sync::atomic::Ordering::SeqCst);
                        }
                    }
                });
                let _ = first.join();
                second.join().expect("second worker should not deadlock");
            });
        }));
        assert!(completed.load(std::sync::atomic::Ordering::SeqCst));
    }

    #[test]
    fn large_review_timing_rows_leave_room_for_the_package_diagnostic() {
        use std::io::Write;

        let dir = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let path = dir.join("update.stderr");
        let mut stderr = fs::File::create(&path).unwrap();
        stderr.write_all(b"omega_review_timings ").unwrap();
        for _ in 0..257 {
            stderr.write_all(&[b'x'; 65536]).unwrap();
        }
        stderr.write_all(b"\n  error: missing evidence\n").unwrap();
        drop(stderr);
        assert_eq!(
            review_diagnostic(&path).unwrap(),
            "  error: missing evidence\n"
        );
        fs::remove_dir_all(dir).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn failed_preparation_reports_the_child_status_and_following_diagnostic_lines() {
        use std::os::unix::fs::PermissionsExt;

        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let cli = directory.join("compiler");
        for (name, script, expected_status) in [
            (
                "update",
                "#!/bin/sh\nprintf '\\nproject source discovery failed:\\n  error: missing access evidence\\n' >&2\nexit 37\n",
                37,
            ),
            ("silent", "#!/bin/sh\nexit 38\n", 38),
            (
                "resume",
                "#!/bin/sh\ncase \"$*\" in\n  *--resume*) printf '\\n  error: missing access evidence\\n' >&2; exit 39;;\n  *) exit 0;;\nesac\n",
                39,
            ),
        ] {
            let project = directory.join(name);
            fs::create_dir(&project).unwrap();
            if name == "resume" {
                let reviews = project.join("build/package-manager");
                fs::create_dir_all(&reviews).unwrap();
                fs::write(
                    reviews.join(format!("review-{}.txt", host_target())),
                    "decision row 0123abcd pending\n",
                )
                .unwrap();
            }
            let stage = "omega_review_timings note=stage_started stage=candidate_compilation";
            let script = if name == "silent" {
                script.to_owned()
            } else {
                script.replacen(
                    "#!/bin/sh\n",
                    &format!(
                        "#!/bin/sh\n[ \"$OMEGA_REVIEW_TIMINGS\" = 1 ] && echo '{stage}' >&2\n"
                    ),
                    1,
                )
            };
            fs::write(&cli, script).unwrap();
            fs::set_permissions(&cli, fs::Permissions::from_mode(0o700)).unwrap();
            let evidence = directory.join(format!("{name}-evidence"));
            let reason = settle_review(
                SampleCompiler {
                    peer: None,
                    fixture: None,
                    path: &cli,
                    library: &directory,
                    workers: None,
                },
                &project,
                host_target(),
                &evidence,
                &[],
                &[],
            )
            .unwrap_err();
            let report = failure_report(name, &reason, &evidence);
            assert!(
                report.contains(&format!("exit status: {expected_status}")),
                "{report}"
            );
            assert!(report.contains(evidence.to_str().unwrap()), "{report}");
            let command = if name == "resume" { "resume" } else { "update" };
            let receipt: serde_json::Value = serde_json::from_slice(
                &fs::read(evidence.join(format!("{command}.json"))).unwrap(),
            )
            .unwrap();
            assert_eq!(
                receipt["environment_overrides"]["OMEGA_REVIEW_TIMINGS"],
                "1"
            );
            let stderr = fs::read_to_string(evidence.join(format!("{command}.stderr"))).unwrap();
            if name == "silent" {
                assert!(stderr.is_empty());
            } else {
                let diagnostic = stderr.strip_prefix(&format!("{stage}\n")).unwrap();
                assert!(report.contains(diagnostic), "{report}");
                assert!(!report.contains(stage), "{report}");
            }
            if name != "silent" {
                assert!(
                    report.contains("  error: missing access evidence"),
                    "{report}"
                );
            }
        }
        fs::remove_dir_all(directory).unwrap();
    }

    /// A compiler diagnostic starts with a blank line; the one-line failure
    /// report must begin with the diagnostic itself.
    #[cfg(unix)]
    #[test]
    fn captured_failure_text_starts_with_the_diagnostic() {
        use std::os::unix::process::ExitStatusExt;
        let out = std::process::Output {
            status: std::process::ExitStatus::from_raw(256),
            stdout: Vec::new(),
            stderr: b"\n  error: native function table needs provenance\n".to_vec(),
        };
        assert_eq!(
            captured_text(&out),
            "error: native function table needs provenance"
        );
    }

    #[test]
    fn samples_must_name_a_known_package_workflow() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let metadata = directory.join("sample.json");
        let project = || project_at(&directory, &directory);
        assert_eq!(project().unwrap().package_workflow, PackageWorkflow::Staged);
        fs::write(&metadata, r#"{"package_workflow":"locked"}"#).unwrap();
        assert_eq!(project().unwrap().package_workflow, PackageWorkflow::Locked);
        fs::write(&metadata, "{}").unwrap();
        fs::write(directory.join("build.omg"), "machine build() {}").unwrap();
        assert_eq!(project().unwrap().package_workflow, PackageWorkflow::Locked);
        fs::write(&metadata, r#"{"package_workflow":"staged"}"#).unwrap();
        assert_eq!(project().unwrap().package_workflow, PackageWorkflow::Staged);
        fs::write(&metadata, r#"{"package_workflow":"stage"}"#).unwrap();
        assert!(project().unwrap_err().contains("package_workflow"));
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn samples_can_request_only_registered_host_fixtures() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let project = || project_at(&directory, &directory);
        let metadata = directory.join("sample.json");
        assert!(project().unwrap().host_fixtures.is_empty());
        fs::write(&metadata, r#"{"host_fixture":"nested_record_backing"}"#).unwrap();
        assert_eq!(
            project().unwrap().host_fixtures,
            [foreign_fixture::HostFixture::NestedRecordBacking]
        );
        fs::write(
            &metadata,
            r#"{"host_fixture":["retained_shared_borrow","retained_mutable_borrow"]}"#,
        )
        .unwrap();
        assert_eq!(
            project().unwrap().host_fixtures,
            [
                foreign_fixture::HostFixture::RetainedSharedBorrow,
                foreign_fixture::HostFixture::RetainedMutableBorrow,
            ]
        );
        fs::write(&metadata, r#"{"host_fixture":"./other/prepare.py"}"#).unwrap();
        assert!(project().unwrap_err().contains("host_fixture"));
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn samples_can_request_a_positive_psi_work_budget() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let metadata = directory.join("sample.json");
        let project = || project_at(&directory, &directory);
        assert!(project().unwrap().psi_work_budget.is_none());
        fs::write(&metadata, r#"{"psi_work_budget":100000000}"#).unwrap();
        assert_eq!(
            project().unwrap().psi_work_budget.unwrap().get(),
            100_000_000
        );
        fs::write(&metadata, r#"{"psi_work_budget":0}"#).unwrap();
        assert!(project().unwrap_err().contains("psi_work_budget"));
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn negative_projects_check_their_build_unless_the_sample_selects_a_source() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let metadata = directory.join("sample.json");
        let module = directory.join("invalid.omg");
        let build = directory.join("build.omg");
        fs::write(&metadata, r#"{"role":"intended-invalid"}"#).unwrap();
        fs::write(&module, "machine rejected() {}").unwrap();
        let entry = || project_at(&directory, &directory).unwrap().entry;
        assert_eq!(entry().as_ref(), Some(&module));
        fs::write(&build, "use invalid.omg;").unwrap();
        assert_eq!(entry().as_ref(), Some(&build));
        fs::write(
            &metadata,
            r#"{"role":"intended-invalid","entry":"invalid.omg"}"#,
        )
        .unwrap();
        assert_eq!(entry().as_ref(), Some(&module));
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn expected_incomplete_checks_the_obligation_and_provision_together() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        fs::write(directory.join("build.omg"), "").unwrap();
        let metadata = directory.join("sample.json");
        fs::write(&metadata, r#"{"role":"expected-incomplete","incomplete":{"code":37,"resource":"proof_search_goal_steps","obligation_contains":"checked_sum"}}"#).unwrap();
        let project = project_at(&directory, &directory).unwrap();
        assert_eq!(
            project.entry.as_deref(),
            Some(directory.join("build.omg").as_path())
        );
        let expected = project.incomplete.as_ref().unwrap();
        let error = "  error: not supported yet: checked_sum [Incomplete code 37 (proof_search_goal_steps): obligation 3]";
        assert!(expected.judge(Some(2), error).is_ok());
        for status in [Some(0), Some(1), Some(101), None] {
            assert!(expected.judge(status, error).is_err());
        }
        for wrong in [
            error.replace(
                "37 (proof_search_goal_steps)",
                "36 (coverage_proof_goal_forms)",
            ),
            error.replace("checked_sum", "other_sum"),
            error.replace("obligation 3]", "obligation unknown]"),
            format!("{error} [Incomplete code 36 (coverage_proof_goal_forms): obligation 3]"),
            format!("{error}\n  error: internal compiler error: checked_sum"),
            error.replace("error: not supported yet: ", "note: "),
        ] {
            assert!(expected.judge(Some(2), &wrong).is_err(), "{wrong}");
        }
        fs::write(&metadata, r#"{"role":"expected-incomplete"}"#).unwrap();
        assert!(project_at(&directory, &directory).is_err());
        fs::remove_dir_all(directory).unwrap();
    }

    fn invalid_sample(directory: &Path) -> SampleProject {
        fs::write(directory.join("main.omg"), "machine main() {}\n").unwrap();
        fs::write(directory.join("build.omg"), "").unwrap();
        fs::write(
            directory.join("sample.json"),
            r#"{"role":"intended-invalid"}"#,
        )
        .unwrap();
        project_at(directory, directory).unwrap()
    }

    #[test]
    fn locations_cannot_satisfy_a_sample_rejection() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let mut sample = invalid_sample(&directory);
        sample.rejection = vec!["lifetime".to_owned()];
        for diagnostic in [
            "error: /samples/caller_lifetime/main.omg:1:33: expected expression",
            r"error: C:\samples\caller_lifetime\main.omg:1:33: expected expression",
            "  error: expected expression\n    at caller_lifetime/main.omg:1:33",
            "  error: expected expression\n    in package `caller_lifetime`, main.omg:1:33",
        ] {
            let reason = judge_rejection(&sample, Some(1), diagnostic).unwrap_err();
            assert!(reason.contains("missing rejection fragment") && reason.contains(diagnostic));
        }
        let message = "error: path: with space/main.omg:2:3: lifetime differs in main.omg::view";
        sample.rejection_any = vec!["main.omg::view".to_owned()];
        assert!(judge_rejection(&sample, Some(1), message).is_ok());
        sample.rejection_any = vec!["with space".to_owned()];
        assert!(judge_rejection(&sample, Some(1), message).is_err());
        sample.rejection_any.clear();
        assert!(judge_rejection(&sample, Some(1), "error: lifetime ID 1:2:3: invalid").is_ok());
        fs::remove_dir_all(directory).unwrap();
    }

    /// A negative earns credit for a verdict that holds its pinned fragment,
    /// never for a refusal the checker gave without judging the program,
    /// even when that refusal's text holds the fragment too.
    #[test]
    fn a_rejection_earns_credit_only_as_a_verdict_for_the_pinned_reason() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let mut sample = invalid_sample(&directory);
        sample.rejection = vec!["may overflow `u64`".to_owned()];
        let verdict =
            "cannot compile\n  error: exact arithmetic in machine `f` may overflow `u64`\n";
        assert!(judge_rejection(&sample, Some(1), verdict).is_ok());
        let unjudged = "cannot compile\n  error: not supported yet: exact arithmetic in machine `f` \
                        may overflow `u64`; the checker does not support this construct yet, so the \
                        program is refused, with no claim that it is wrong\n";
        let refused = judge_rejection(&sample, Some(1), unjudged).unwrap_err();
        assert!(refused.contains("refused without a verdict"), "{refused}");
        let defect = "error: compiler defect: optimized Psi failed the lowered-form check: exact arithmetic in machine `f` may overflow `u64`";
        assert_eq!(
            judge_rejection(&sample, Some(1), defect).unwrap_err(),
            format!("refused without a verdict: {defect}")
        );
        let unrouted =
            "error: no product route yet: Build behavior exclusion admission may overflow `u64`\n";
        assert!(judge_rejection(&sample, Some(1), unrouted).is_err());
        assert!(judge_rejection(&sample, Some(101), verdict).is_err());
        let incomplete = "  error: not supported yet: the checker cannot judge this form";
        assert_eq!(
            judge_rejection(&sample, Some(2), incomplete).unwrap_err(),
            format!(
                "expected rejection exit 1, got Some(2)\n{}",
                incomplete.trim()
            )
        );
        fs::remove_dir_all(directory).unwrap();
    }

    /// A `fail/` fixture is negative; a package nested in its folder is its
    /// path dependency and checks, unless it pins a rejection of its own.
    #[test]
    fn a_dependency_inside_a_failing_fixture_is_not_a_negative() {
        let root = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let fixture = root.join("fixtures/core/fail/foreign_package");
        let owner = fixture.join("owner");
        fs::create_dir_all(&owner).unwrap();
        for directory in [&fixture, &owner] {
            fs::write(directory.join("main.omg"), "machine main() {}\n").unwrap();
            fs::write(directory.join("build.omg"), "").unwrap();
        }
        assert_eq!(
            project_at(&fixture, &root).unwrap().role,
            "intended-invalid"
        );
        assert_eq!(project_at(&owner, &root).unwrap().role, "check-only");
        fs::write(owner.join("expected.txt"), "cannot prove\n").unwrap();
        assert_eq!(project_at(&owner, &root).unwrap().role, "intended-invalid");
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn a_package_with_nested_modules_is_checked_through_its_build() {
        let root = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        fs::create_dir(root.join("choices")).unwrap();
        fs::write(root.join("choices/types.omg"), "public data Choice {}").unwrap();
        fs::write(
            root.join("build.omg"),
            r#"machine build(builder: @mutable BuildPlan) {
                builder.product = BuildProduct::Package { name: "choices" };
            }"#,
        )
        .unwrap();
        let samples = discover_samples(&root, &root, &[], false).unwrap();
        assert_eq!(samples.len(), 1);
        assert_eq!(samples[0].entry, Some(root.join("build.omg")));
        assert_eq!(samples[0].role, "check-only");
        assert!(
            samples[0]
                .source_inputs
                .contains(&"choices/types.omg".to_owned())
        );
        fs::write(root.join("sample.json"), r#"{"role":"program"}"#).unwrap();
        assert!(project_at(&root, &root).unwrap().entry.is_none());
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn exact_filters_select_each_named_project_once() {
        let root = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let parent = "samples/family";
        let child = "samples/family/nested";
        fs::create_dir_all(root.join(child)).unwrap();
        for path in [parent, child] {
            fs::write(root.join(path).join("sample.json"), "{}").unwrap();
        }
        let select = |paths: &[&str], exact| {
            let filters = paths
                .iter()
                .map(|path| (*path).to_owned())
                .collect::<Vec<_>>();
            discover_samples(&root.join("samples"), &root, &filters, exact)
                .map(|projects| projects.into_iter().map(|p| p.rel_path).collect::<Vec<_>>())
        };
        assert_eq!(select(&[parent], false).unwrap(), [parent, child]);
        assert_eq!(select(&[parent], true).unwrap(), [parent]);
        assert_eq!(
            select(&[child, parent, child], true).unwrap(),
            [parent, child]
        );
        assert!(
            select(&[parent, "absent"], true)
                .unwrap_err()
                .contains("absent")
        );
        assert!(select(&[], true).unwrap_err().contains("--filter"));
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn sample_input_errors_during_discovery_name_the_unreadable_root() {
        let root = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        assert!(
            discover_samples(&root, &root, &[], false)
                .unwrap()
                .is_empty()
        );
        let missing = root.join("missing-samples");
        let result = discover_samples(&missing, &root, &[], false);
        fs::remove_dir_all(root).unwrap();
        assert!(result.unwrap_err().contains("missing-samples"));
    }

    #[test]
    fn sample_input_errors_do_not_turn_unreadable_files_into_optional_inputs() {
        let root = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        fs::write(root.join("sample.json"), "{}").unwrap();
        fs::write(root.join("main.omg"), "machine main() {}").unwrap();
        assert_eq!(project_at(&root, &root).unwrap().role, "check-only");
        for name in ["build.omg", NATIVE_REJECTION_FILE] {
            let path = root.join(name);
            fs::write(&path, [0xff]).unwrap();
            let result = project_at(&root, &root);
            fs::remove_file(path).unwrap();
            assert!(result.unwrap_err().contains(name));
        }
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn reading_the_sample_header_distinguishes_an_absent_oracle_from_an_unreadable_entry() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let entry = directory.join("main.omg");
        fs::write(&entry, "machine main() {}").unwrap();
        assert_eq!(parse_header_oracle(&entry).unwrap(), (None, None));
        fs::remove_file(&entry).unwrap();
        assert!(
            parse_header_oracle(&entry)
                .unwrap_err()
                .contains("main.omg")
        );
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn malformed_source_inventory_cannot_fall_back_to_a_wide_capture() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        fs::write(directory.join("main.omg"), "machine main() {}\n").unwrap();
        for metadata in [
            r#"{"source_inputs":[]}"#,
            r#"{"source_inputs":"main.omg"}"#,
            r#"{"source_inputs":["main.omg",null]}"#,
            r#"{"source_inputs":[""]}"#,
        ] {
            fs::write(directory.join("sample.json"), metadata).unwrap();
            assert!(
                project_at(&directory, &directory)
                    .unwrap_err()
                    .contains("source_inputs")
            );
        }
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn each_project_captures_its_own_modules_and_checks_nested_projects_separately() {
        let root = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        for directory in ["modules", "examples/second", "build"] {
            fs::create_dir_all(root.join(directory)).unwrap();
        }
        for file in [
            "main.omg",
            "build.omg",
            "modules/helper.omg",
            "modules/input.txt",
            "examples/notes.txt",
            "examples/second/main.omg",
            "omega.lock",
            "build/output.txt",
        ] {
            fs::write(root.join(file), "").unwrap();
        }
        // A descriptor-only child is still independently discovered; no
        // directory spelling supplies the boundary or its rejection oracle.
        fs::write(root.join("examples/second/sample.json"), "{}").unwrap();
        let projects = discover_samples(&root, &root, &[], false).unwrap();
        assert_eq!(projects.len(), 2);
        let parent = projects
            .iter()
            .find(|project| project.directory == root)
            .unwrap();
        assert_eq!(
            parent.source_inputs,
            [
                "build.omg",
                "examples/notes.txt",
                "main.omg",
                "modules/helper.omg",
                "modules/input.txt",
            ]
        );
        let child = projects
            .iter()
            .find(|project| project.directory != root)
            .unwrap();
        assert_eq!(child.source_inputs, ["main.omg", "sample.json"]);

        fs::write(
            root.join("sample.json"),
            r#"{"source_inputs":["main.omg","build.omg","examples"]}"#,
        )
        .unwrap();
        assert_eq!(
            project_at(&root, &root).unwrap().source_inputs,
            ["main.omg", "build.omg", "examples"]
        );
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn sample_targets_come_from_target_module_entry_bindings() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        fs::write(
            directory.join("build.omg"),
            r#"machine build(builder: @mutable Build) {
                Build::bind(builder, windows_x86_64::ProgramEntry, main);
                Build::bind (builder,
                    linux_arm64 :: ProgramEntry,
                    main);
                Build::bind(builder, macos_arm64::ProgramEntryOther, main);
                Build::bind(builder, macos_x86_64\ProgramEntry, main);
                Build::application(builder, "unused\ProgramEntry");
                // Build::bind(builder, linux_x86_64::ProgramEntry, main);
            }"#,
        )
        .unwrap();
        assert_eq!(
            bound_targets(&directory).unwrap(),
            BTreeSet::from(["linux_arm64".to_owned(), "windows_x86_64".to_owned()])
        );
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn exit_oracles_keep_their_integer_before_a_following_sentence() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let entry = directory.join("main.omg");
        for (annotation, expected) in [
            ("0", Some(0)),
            ("0.", Some(0)),
            ("0. The entry checks the selected success result.", Some(0)),
            ("-7. A nonzero result is expected.", Some(-7)),
            (
                "154 = shortest-distance sum (150) + path hops (4).",
                Some(154),
            ),
            (
                "58 = found positions (3 + 1 + 4 + 1) + grown counts",
                Some(58),
            ),
            ("0.5 = one half", None),
            ("0.5", None),
            ("0 or 1", None),
            ("2147483648. Too large for an exit code.", None),
        ] {
            fs::write(
                &entry,
                format!("// Expected exit: {annotation}\nmachine main() {{}}\n"),
            )
            .unwrap();
            assert_eq!(
                parse_header_oracle(&entry).unwrap().0,
                expected,
                "{annotation}"
            );
        }
        fs::remove_dir_all(directory).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn sample_preparation_and_execution_receive_the_same_explicit_inventory() {
        use std::os::unix::fs::PermissionsExt;
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        fs::write(
            directory.join("main.omg"),
            "// Expected exit: 0\nmachine main() {}\n",
        )
        .unwrap();
        fs::write(directory.join("build.omg"), format!(
            "machine build(builder: @mutable Build) {{ Build::application(builder, \"sample\"); Build::bind(builder, {}::ProgramEntry, main); }}\n", host_target())).unwrap();
        fs::write(directory.join("empty.img"), []).unwrap();
        fs::write(
            directory.join("sample.json"),
            r#"{"source_inputs":["main.omg","build.omg"],"output_files":{"guest-state":"empty.img","lock":null}}"#,
        )
        .unwrap();
        let cli = directory.join("compiler");
        let library = directory.join("producer-library");
        fs::write(
            &cli,
            r#"#!/bin/sh
[ "$OMEGA_LIBRARY_ROOT" = "${0%/*}/producer-library" ] || exit 90
main=no
build=no
previous=''
for argument do
  if [ "$previous" = '--build-input' ]; then
    case "$argument" in main.omg) main=yes;; build.omg) build=yes;; esac
  fi
  previous="$argument"
done
if [ "$main" != yes ] || { [ -f "${0%/*}/build.omg" ] && [ "$build" != yes ]; }; then
  echo 'caller inventory was lost' >&2
  exit 91
fi
case "$1" in
  build)
    [ "$2" = --target ] || exit 94
    if [ "$4" = --build-dir ]; then shift 3; fi
    ;;
  run)
    [ "$2" = --target ] || exit 94
    shift 3
    set -- run "$@"
    ;;
esac
case "$1" in
  packages)
    [ -f "${0%/*}/build.omg" ] || exit 96
    case "$2" in
      update) exit 0;;
      *) exit 92;;
    esac
    ;;
  --build-dir|run)
    if [ -f "${0%/*}/build.omg" ]; then expected=build.omg; else expected=main.omg; fi
    if [ "$previous" != "${0%/*}/$expected" ]; then
      echo "expected the gate to launch $expected, got $previous" >&2
      exit 93
    fi
    if [ "$1" = --build-dir ]; then
      [ "$3" = --report-file ] || exit 94
      mkdir "$2" || exit 95
      cat > "$2/program" <<'GUEST'
#!/bin/sh
[ ! -e guest-state ] || exit 98
touch guest-state
cat
printf 'spoofed status -- native exit 9\377' >&2
GUEST
      chmod +x "$2/program"
      printf 'published native output to %s/program\nprocess-exit-excluded\ntrap-presentation: signal 4\n' "$2" > "$4"
    else
      [ "$2" = --outputs ] || exit 94
      mkdir "$3" || exit 95
      [ ! -e guest-state ] || exit 98
      if [ ! -f "${0%/*}/omit-file" ]; then touch guest-state; fi
      cat > "$3/stdout"
      printf 'spoofed status -- native exit 9\377' > "$3/stderr"
      printf 'psi\treturn\n' > "$3/termination.tsv"
      if [ -e "${0%/*}/diverge" ]; then
        printf '!' >> "$3/stderr"
      fi
    fi
    exit 0
    ;;
  *) exit 92;;
esac
"#,
        )
        .unwrap();
        fs::set_permissions(&cli, fs::Permissions::from_mode(0o700)).unwrap();
        fs::write(directory.join("input.txt"), [0xff, 0, b'\r', b'\n']).unwrap();
        fs::write(
            directory.join("expected_stdout.txt"),
            [0xff, 0, b'\r', b'\n'],
        )
        .unwrap();
        fs::write(directory.join("expected_native_exit.txt"), "7").unwrap();
        fs::write(
            directory.join(format!("expected_native_exit.{}.txt", host_target())),
            "0",
        )
        .unwrap();
        let project = project_at(&directory, &directory).unwrap();
        assert!(
            verify_sample(
                &cli,
                &library,
                &project,
                host_target(),
                &directory.join("evidence")
            )
            .unwrap()
            .starts_with("pass")
        );
        fs::write(directory.join("omit-file"), []).unwrap();
        let missing = verify_sample(
            &cli,
            &library,
            &project,
            host_target(),
            &directory.join("one-missing"),
        )
        .unwrap_err();
        assert!(
            missing.contains("Psi expectation: guest-state differs: present vs absent"),
            "{missing}"
        );
        assert!(
            missing.contains("comparison: guest-state differs: present vs absent"),
            "{missing}"
        );
        fs::remove_file(directory.join("omit-file")).unwrap();
        fs::write(directory.join("diverge"), []).unwrap();
        let mismatch = verify_sample(
            &cli,
            &library,
            &project,
            host_target(),
            &directory.join("mismatch"),
        )
        .unwrap_err();
        assert!(mismatch.contains("stderr differs at byte"), "{mismatch}");
        fs::remove_file(directory.join("diverge")).unwrap();
        fs::write(directory.join("expected_stdout.txt"), [0xfe]).unwrap();
        let wrong = verify_sample(
            &cli,
            &library,
            &project,
            host_target(),
            &directory.join("wrong"),
        )
        .unwrap_err();
        for fragment in [
            "native expectation: expected stdout differs at byte 0",
            "Psi expectation: expected stdout differs at byte 0",
            "comparison: native and Psi agree",
        ] {
            assert!(wrong.contains(fragment), "{wrong}");
        }
        fs::remove_file(directory.join("expected_stdout.txt")).unwrap();
        fs::remove_file(directory.join("build.omg")).unwrap();
        fs::write(
            directory.join("sample.json"),
            r#"{"role":"program","source_inputs":["main.omg"]}"#,
        )
        .unwrap();
        let standalone = project_at(&directory, &directory).unwrap();
        assert!(
            verify_sample(
                &cli,
                &library,
                &standalone,
                host_target(),
                &directory.join("standalone")
            )
            .unwrap()
            .starts_with("pass")
        );
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn intended_invalid_requires_a_nonblank_diagnostic_oracle_before_execution() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let cli = directory.join("missing-compiler");
        let mut sample = invalid_sample(&directory);
        for expected in [None, Some("  \n\t\n")] {
            if let Some(text) = expected {
                fs::write(directory.join("expected.txt"), text).unwrap();
                sample = project_at(&directory, &directory).unwrap();
            }
            let error = verify_sample(
                &cli,
                &directory,
                &sample,
                host_target(),
                &directory.join("evidence"),
            )
            .unwrap_err();
            assert!(
                error.contains("requires diagnostic expectations"),
                "{error}"
            );
        }
        for meta in [
            r#"{"role":"intended-invalid","rejection_contains":[]}"#,
            r#"{"role":"intended-invalid","rejection_contains":[" "]}"#,
            r#"{"role":"intended-invalid","rejection_any_contains":[""]}"#,
            r#"{"role":"intended-invalid","rejection_contains":["wanted"],"rejection_any_contains":["wanted",""]}"#,
        ] {
            fs::write(directory.join("sample.json"), meta).unwrap();
            sample = project_at(&directory, &directory).unwrap();
            let error = verify_sample(
                &cli,
                &directory,
                &sample,
                host_target(),
                &directory.join("evidence"),
            )
            .unwrap_err();
            assert!(error.contains("diagnostic expectations"), "{error}");
        }
        assert!(!directory.join("evidence").exists());
        fs::remove_dir_all(directory).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn native_rejection_requires_a_verdict_after_source_check() {
        use std::os::unix::fs::PermissionsExt;

        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        fs::write(directory.join("main.omg"), "machine main() {}").unwrap();
        fs::write(
            directory.join("sample.json"),
            r#"{"role":"program","package_workflow":"staged"}"#,
        )
        .unwrap();
        fs::write(directory.join(NATIVE_REJECTION_FILE), "missing issuer").unwrap();
        let sample = project_at(&directory, &directory).unwrap();
        let cli = directory.join("compiler");
        for (case, code, diagnostic, accepted) in [
            ("refusal", 1, "error: missing issuer", true),
            ("crash", 3, "error: missing issuer", false),
            ("incomplete", 2, "error: missing issuer", false),
            (
                "defect",
                1,
                "error: missing issuer\nerror: internal compiler error: native layout",
                false,
            ),
            (
                "location",
                1,
                "error: unrelated\n  at missing issuer.omg:1:1",
                false,
            ),
        ] {
            fs::write(&cli, format!(
                "#!/bin/sh\n[ \"$1\" = --check ] && exit 0\nprintf '%s\\n' '{diagnostic}' >&2\nexit {code}\n"
            )).unwrap();
            fs::set_permissions(&cli, fs::Permissions::from_mode(0o700)).unwrap();
            let result = verify_sample(
                &cli,
                &directory,
                &sample,
                host_target(),
                &directory.join(case),
            );
            if accepted {
                assert_eq!(result.unwrap(), "native-rejected");
            } else {
                assert!(result.is_err(), "{case}: {result:?}");
            }
        }
        fs::remove_dir_all(directory).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn paired_checks_compare_both_streams_after_each_rejection_matches() {
        use std::os::unix::fs::PermissionsExt;

        let dir = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let mut sample = invalid_sample(&dir);
        sample.rejection = vec!["required contract".into()];
        let compiler = |name: &str, stdout: &str, detail: &str| {
            let path = dir.join(name);
            fs::write(&path, format!(
                "#!/bin/sh\nprintf '%s' '{stdout}'\nprintf 'error: required contract {detail}\\n' >&2\nexit 1\n"
            )).unwrap();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
            path
        };
        let rust = compiler("reference", "", "missing");
        for (case, stdout, detail, difference) in [
            ("agree", "", "missing", None),
            (
                "reason",
                "",
                "invalid",
                Some("check stderr differs at byte"),
            ),
            (
                "extra",
                "!",
                "missing",
                Some("check stdout differs at byte 0"),
            ),
        ] {
            let hosted = compiler(case, stdout, detail);
            let cli = SampleCompiler {
                path: &rust,
                peer: Some(&hosted),
                library: &dir,
                workers: None,
                fixture: None,
            };
            let evidence = dir.join(format!("evidence-{case}"));
            let result =
                verify_sample_in_mode(cli, &sample, host_target(), &evidence, GateMode::SourceOnly);
            match difference {
                Some(expected) => assert!(result.unwrap_err().contains(expected)),
                None => assert_eq!(result.unwrap(), "rejected"),
            }
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn intended_invalid_requires_the_pinned_reason_and_a_normal_rejection() {
        use std::os::unix::fs::PermissionsExt;

        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let mut sample = invalid_sample(&directory);
        sample.rejection = vec!["required contract".to_owned()];
        sample.rejection_any = vec!["bound too small".to_owned(), "missing evidence".to_owned()];
        let cli = directory.join("compiler");
        for (name, diagnostic, code, expected) in [
            ("correct", "required contract: missing evidence", 1, None),
            (
                "internal-error",
                "error: internal compiler error: required contract: missing evidence",
                1,
                Some("refused without a verdict"),
            ),
            (
                "quoted-text",
                "error: required contract: missing evidence for `compiler defect:`",
                1,
                None,
            ),
            (
                "unrelated",
                "syntax error",
                1,
                Some("missing rejection fragment"),
            ),
            (
                "missing-alternative",
                "required contract",
                1,
                Some("missing any rejection fragment"),
            ),
            (
                "crashed",
                "required contract: missing evidence",
                101,
                Some("expected rejection exit 1"),
            ),
            (
                "accepted",
                "required contract: missing evidence",
                0,
                Some("expected rejection exit 1"),
            ),
        ] {
            fs::write(
                &cli,
                format!("#!/bin/sh\nprintf '%s\\n' '{diagnostic}' >&2\nexit {code}\n"),
            )
            .unwrap();
            fs::set_permissions(&cli, fs::Permissions::from_mode(0o700)).unwrap();
            let result = verify_sample(
                &cli,
                &directory,
                &sample,
                host_target(),
                &directory.join(name),
            );
            if let Some(fragment) = expected {
                let error = result.unwrap_err();
                assert!(error.contains(fragment), "{error}");
            } else {
                assert_eq!(result.unwrap(), "rejected");
            }
        }
        // An any-of pin can stand alone, and authored case folding still applies.
        sample.rejection.clear();
        sample.rejection_casefold = true;
        fs::write(
            &cli,
            "#!/bin/sh\nprintf 'MISSING EVIDENCE\\n' >&2\nexit 1\n",
        )
        .unwrap();
        assert_eq!(
            verify_sample(
                &cli,
                &directory,
                &sample,
                host_target(),
                &directory.join("casefold")
            )
            .unwrap(),
            "rejected"
        );
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn sample_review_edits_only_row_choices_and_preserves_the_source_bytes() {
        let input = b"decision root-role pending\r\ndecision row abcd pending\r\ndecision source-replacement 1234 pending\n";
        let expected = b"decision root-role pending\r\ndecision row abcd accept\r\ndecision source-replacement 1234 pending\n";
        assert_eq!(accept_pending_decisions(input).unwrap(), expected);
        assert_eq!(
            pending_non_row_decisions(input),
            vec![
                "decision root-role pending".to_owned(),
                "decision source-replacement 1234 pending".to_owned(),
            ]
        );
    }

    #[test]
    fn rewrites_pending_decisions_to_accept_preserving_lf() {
        let input = b"# header\ndecision row 0123abcd pending\nother line\n";
        let output = accept_pending_decisions(input).expect("should rewrite pending row");
        assert_eq!(
            output,
            b"# header\ndecision row 0123abcd accept\nother line\n"
        );
    }

    #[test]
    fn cli_args_parses_valid_flags_and_rejects_malformed_or_forbidden_entries() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let main_omg = directory.join("main.omg");
        fs::write(&main_omg, "public machine main() {}\n").unwrap();
        let meta = directory.join("sample.json");

        // Absent cli_args -> empty vec.
        assert!(
            project_at(&directory, &directory)
                .unwrap()
                .cli_args
                .is_empty()
        );

        // Valid check-role flags.
        for (json, expected) in [
            (
                r#"{"role":"check-only","cli_args":["--floor-only"]}"#,
                vec!["--floor-only"],
            ),
            (
                r#"{"role":"intended-invalid","cli_args":["--floor-only"]}"#,
                vec!["--floor-only"],
            ),
            (
                r#"{"role":"library","cli_args":["--verify","--offline","--verbose"]}"#,
                vec!["--verify", "--offline", "--verbose"],
            ),
            (
                r#"{"role":"check-only","cli_args":["--allow","ProgramLaunch","--program","/tools/p","./p","--program-read","in.txt","--program-write","out.txt","--program-timeout","5000"]}"#,
                vec![
                    "--allow",
                    "ProgramLaunch",
                    "--program",
                    "/tools/p",
                    "./p",
                    "--program-read",
                    "in.txt",
                    "--program-write",
                    "out.txt",
                    "--program-timeout",
                    "5000",
                ],
            ),
            (
                r#"{"role":"check-only","cli_args":["--allow","Network","--network-peer","127.0.0.1:9000","--network-max-datagram","512","--timings","--timings-tsv","--validator","V","--every-validator","--disable-optimization","O","--build-directories-readonly","h::/g","--build-directories-readwrite","w::/gw"]}"#,
                vec![
                    "--allow",
                    "Network",
                    "--network-peer",
                    "127.0.0.1:9000",
                    "--network-max-datagram",
                    "512",
                    "--timings",
                    "--timings-tsv",
                    "--validator",
                    "V",
                    "--every-validator",
                    "--disable-optimization",
                    "O",
                    "--build-directories-readonly",
                    "h::/g",
                    "--build-directories-readwrite",
                    "w::/gw",
                ],
            ),
        ] {
            fs::write(&meta, json).unwrap();
            let parsed = project_at(&directory, &directory).unwrap();
            assert_eq!(parsed.cli_args, expected, "{json}");
        }

        // Valid program-role flags.
        fs::write(
            &meta,
            r#"{"role":"program","cli_args":["--allow","ProgramLaunch","--compare-tests","--bootstrap-assumptions","b.rec","--interrupt-delivery-assumptions","i.rec","--run-allow","ProgramLaunch","--run-program","/r/p","./rp","--run-program-read","ri","--run-program-write","ro","--run-program-timeout","100","--run-directories-readonly","rh::/rg","--run-directories-readwrite","rw::/rw","--keep","--verbose"]}"#,
        )
        .unwrap();
        assert_eq!(
            project_at(&directory, &directory).unwrap().cli_args.len(),
            24
        );

        // Malformed shapes, NUL, whitespace, positional, "--", unknown, missing args, flags in value position.
        for (json, fragment) in [
            (r#"{"cli_args":[]}"#, "nonempty array"),
            (r#"{"cli_args":"--floor-only"}"#, "nonempty array"),
            (r#"{"cli_args":123}"#, "nonempty array"),
            (r#"{"cli_args":[1]}"#, "without NUL"),
            (r#"{"cli_args":[""]}"#, "without NUL"),
            (r#"{"cli_args":["   "]}"#, "without NUL"),
            (r#"{"cli_args":["\t\n"]}"#, "without NUL"),
            (r#"{"cli_args":["--allow\u0000"]}"#, "without NUL"),
            (r#"{"cli_args":["main.omg"]}"#, "bare positional token"),
            (r#"{"cli_args":["run"]}"#, "bare positional token"),
            (
                r#"{"role":"check-only","cli_args":["--floor-only","main.omg"]}"#,
                "bare positional token",
            ),
            (r#"{"cli_args":["--"]}"#, "cannot contain `--`"),
            (
                r#"{"role":"check-only","cli_args":["--floor-only","--"]}"#,
                "cannot contain `--`",
            ),
            (r#"{"cli_args":["--flor-only"]}"#, "unsupported flag"),
            (
                r#"{"cli_args":["--allow=ProgramLaunch"]}"#,
                "unsupported flag",
            ),
            (r#"{"cli_args":["--allow"]}"#, "requires 1 argument"),
            (r#"{"cli_args":["--program","/a"]}"#, "requires 2 argument"),
            (
                r#"{"cli_args":["--allow","--verbose"]}"#,
                "expected an argument, found option",
            ),
            (
                r#"{"cli_args":["--allow","-h"]}"#,
                "expected an argument, found option",
            ),
            (
                r#"{"cli_args":["--program","/a","--verbose"]}"#,
                "expected an argument, found option",
            ),
        ] {
            fs::write(&meta, json).unwrap();
            let err = project_at(&directory, &directory).unwrap_err();
            assert!(err.contains(fragment), "{json} -> {err}");
        }

        // Retired and gate-owned/mode-hijacking flags (both --flag and --flag=val).
        for forbidden in FORBIDDEN_CLI_FLAGS {
            for token in [*forbidden, &format!("{forbidden}=value")] {
                let json = serde_json::json!({
                    "role": "program",
                    "cli_args": [token],
                })
                .to_string();
                fs::write(&meta, &json).unwrap();
                let err = project_at(&directory, &directory).unwrap_err();
                assert!(
                    err.contains("gate-owned or forbidden flag"),
                    "{token} -> {err}"
                );
            }
        }

        // Role-compatibility checks.
        for (role, flag_tokens) in [
            ("program", vec!["--floor-only"]),
            ("example", vec!["--verify"]),
            ("check-only", vec!["--compare-tests"]),
            ("intended-invalid", vec!["--bootstrap-assumptions", "b.rec"]),
            ("library", vec!["--interrupt-delivery-assumptions", "i.rec"]),
            ("check-only", vec!["--run-allow", "ProgramLaunch"]),
            ("intended-invalid", vec!["--run-program", "/a", "./a"]),
            ("library", vec!["--run-program-read", "a"]),
            ("check-only", vec!["--run-program-write", "a"]),
            ("check-only", vec!["--run-program-timeout", "10"]),
            ("check-only", vec!["--run-directories-readonly", "h::/g"]),
            ("check-only", vec!["--run-directories-readwrite", "h::/g"]),
            ("library", vec!["--keep"]),
        ] {
            let json = serde_json::json!({
                "role": role,
                "cli_args": flag_tokens,
            })
            .to_string();
            fs::write(&meta, &json).unwrap();
            let err = project_at(&directory, &directory).unwrap_err();
            assert!(
                err.contains("requires role") || err.contains("cannot be used with role"),
                "{json} -> {err}"
            );
        }

        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn cli_args_routes_tokens_by_command_kind_without_leaking_values() {
        let args: Vec<String> = [
            "--floor-only",
            "--verify",
            "--allow",
            "ProgramLaunch",
            "--program",
            "/tools/p",
            "./p",
            "--program-read",
            "in.txt",
            "--program-write",
            "out.txt",
            "--program-timeout",
            "5000",
            "--allow",
            "Network",
            "--network-peer",
            "127.0.0.1:9000",
            "--network-max-datagram",
            "512",
            "--compare-tests",
            "--bootstrap-assumptions",
            "boot.rec",
            "--interrupt-delivery-assumptions",
            "intr.rec",
            "--offline",
            "--timings",
            "--timings-tsv",
            "--validator",
            "V",
            "--every-validator",
            "--disable-optimization",
            "Opt",
            "--build-directories-readonly",
            "bh::/bg",
            "--build-directories-readwrite",
            "bw::/bw",
            "--run-allow",
            "ProgramLaunch",
            "--run-program",
            "/run/p",
            "./rp",
            "--run-program-read",
            "rin.txt",
            "--run-program-write",
            "rout.txt",
            "--run-program-timeout",
            "1000",
            "--run-directories-readonly",
            "rh::/rg",
            "--run-directories-readwrite",
            "rw::/rw",
            "--keep",
            "--verbose",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();

        let routed = |kind: CliCommand| -> Vec<String> {
            let mut cmd = Command::new("omega");
            with_cli_args(&mut cmd, &args, kind);
            cmd.get_args()
                .map(|a| a.to_string_lossy().into_owned())
                .collect()
        };

        assert_eq!(
            routed(CliCommand::Check),
            vec![
                "--floor-only",
                "--verify",
                "--allow",
                "ProgramLaunch",
                "--program",
                "/tools/p",
                "./p",
                "--program-read",
                "in.txt",
                "--program-write",
                "out.txt",
                "--program-timeout",
                "5000",
                "--allow",
                "Network",
                "--network-peer",
                "127.0.0.1:9000",
                "--network-max-datagram",
                "512",
                "--offline",
                "--timings",
                "--timings-tsv",
                "--validator",
                "V",
                "--every-validator",
                "--disable-optimization",
                "Opt",
                "--build-directories-readonly",
                "bh::/bg",
                "--build-directories-readwrite",
                "bw::/bw",
                "--verbose",
            ]
        );

        assert_eq!(
            routed(CliCommand::Build),
            vec![
                "--allow",
                "ProgramLaunch",
                "--program",
                "/tools/p",
                "./p",
                "--program-read",
                "in.txt",
                "--program-write",
                "out.txt",
                "--program-timeout",
                "5000",
                "--allow",
                "Network",
                "--network-peer",
                "127.0.0.1:9000",
                "--network-max-datagram",
                "512",
                "--compare-tests",
                "--bootstrap-assumptions",
                "boot.rec",
                "--interrupt-delivery-assumptions",
                "intr.rec",
                "--offline",
                "--timings",
                "--timings-tsv",
                "--validator",
                "V",
                "--every-validator",
                "--disable-optimization",
                "Opt",
                "--build-directories-readonly",
                "bh::/bg",
                "--build-directories-readwrite",
                "bw::/bw",
                "--verbose",
            ]
        );

        assert_eq!(
            routed(CliCommand::PackageUpdate),
            vec![
                "--allow",
                "ProgramLaunch",
                "--program",
                "/tools/p",
                "./p",
                "--program-read",
                "in.txt",
                "--program-write",
                "out.txt",
                "--program-timeout",
                "5000",
                "--allow",
                "Network",
                "--network-peer",
                "127.0.0.1:9000",
                "--network-max-datagram",
                "512",
                "--offline",
                "--verbose",
            ]
        );

        let run_args = routed(CliCommand::Run);
        // Artifact execution has no Build phase or source directory grants.
        assert_eq!(routed(CliCommand::RunSaved), &run_args[4..]);
        assert_eq!(
            run_args,
            vec![
                "--build-directories-readonly",
                "bh::/bg",
                "--build-directories-readwrite",
                "bw::/bw",
                "--run-allow",
                "ProgramLaunch",
                "--run-program",
                "/run/p",
                "./rp",
                "--run-program-read",
                "rin.txt",
                "--run-program-write",
                "rout.txt",
                "--run-program-timeout",
                "1000",
                "--run-directories-readonly",
                "rh::/rg",
                "--run-directories-readwrite",
                "rw::/rw",
                "--keep",
                "--verbose",
            ]
        );
        assert!(
            !run_args
                .iter()
                .any(|a| a == "--allow" || a == "--floor-only")
        );
        assert!(
            !run_args
                .iter()
                .any(|a| a == "/tools/p" || a == "./p" || a == "Network")
        );

        assert!(has_check_only_arg(&["--floor-only".to_owned()]));
        assert!(has_check_only_arg(&[
            "--allow".to_owned(),
            "ProgramLaunch".to_owned(),
            "--verify".to_owned(),
        ]));
        assert!(!has_check_only_arg(&[
            "--allow".to_owned(),
            "ProgramLaunch".to_owned(),
            "--verbose".to_owned(),
        ]));
    }

    #[cfg(unix)]
    #[test]
    fn cli_args_routes_end_to_end_across_sample_modes() {
        use std::os::unix::fs::PermissionsExt;

        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let cli = directory.join("compiler");
        let library = directory.join("library");
        let log = directory.join("invocations.log");
        fs::create_dir(&library).unwrap();
        fs::write(
            &cli,
            format!(
                r#"#!/bin/sh
printf '%s\n' "$*" >> "{log}"
case "$1" in
  build)
    [ "$2" = --target ] || exit 94
    if [ "$4" = --build-dir ]; then shift 3; fi
    ;;
  run)
    [ "$2" = --target ] || exit 94
    shift 3
    set -- run "$@"
    ;;
esac
case "$1" in
  packages)
    case "$*" in
      *--floor-only*|*--timings*) echo 'unexpected check/compile flag in packages update' >&2; exit 64;;
    esac
    case "$*" in
      *"--allow ProgramLaunch"*) ;;
      *) echo 'missing --allow ProgramLaunch in packages update' >&2; exit 64;;
    esac
    exit 0
    ;;
  --check)
    case "$*" in
      *invalid.omg*) echo 'beyond the required automatic discharge floor' >&2; exit 1;;
      *) exit 0;;
    esac
    ;;
  --build-dir)
    case "$*" in
      *"--allow ProgramLaunch"*) ;;
      *) echo 'missing --allow ProgramLaunch in native build' >&2; exit 64;;
    esac
    case "$*" in
      *--run-allow*|*--floor-only*) echo 'unexpected run/check flag in native build' >&2; exit 64;;
    esac
    mkdir "$2" || exit 95
    printf '#!/bin/sh\nexit 0\n' > "$2/program"
    chmod +x "$2/program"
    printf 'published native output to %s/program\nprocess-exit-excluded\ntrap-presentation: signal 4\n' "$2" > "$4"
    exit 0
    ;;
  run)
    case "$*" in
      *--allow*|*--floor-only*) echo 'build/check flag leaked to omega run' >&2; exit 64;;
    esac
    case "$*" in
      *"--run-allow ProgramLaunch"*) ;;
      *) echo 'missing --run-allow ProgramLaunch in omega run' >&2; exit 64;;
    esac
    mkdir "$3" || exit 95
    : > "$3/stdout"
    : > "$3/stderr"
    printf 'psi\treturn\n' > "$3/termination.tsv"
    exit 0
    ;;
  build)
    case "$*" in
      *"--allow ProgramLaunch"*) exit 0;;
      *) echo 'missing --allow ProgramLaunch in no-oracle build' >&2; exit 64;;
    esac
    ;;
  *) exit 92;;
esac
"#,
                log = log.display()
            ),
        )
        .unwrap();
        fs::set_permissions(&cli, fs::Permissions::from_mode(0o700)).unwrap();

        let compiler = SampleCompiler {
            peer: None,
            fixture: None,
            path: &cli,
            library: &library,
            workers: None,
        };

        // 1. Locked check-only sample with --floor-only must still run --check in GateMode::CheckOnly.
        let locked_check = directory.join("locked_check");
        fs::create_dir(&locked_check).unwrap();
        fs::write(locked_check.join("main.omg"), "machine main() {}\n").unwrap();
        fs::write(locked_check.join("build.omg"), "machine build() {}\n").unwrap();
        fs::write(
            locked_check.join("sample.json"),
            r#"{"role":"check-only","cli_args":["--allow","ProgramLaunch","--floor-only","--timings"]}"#,
        )
        .unwrap();
        let locked_proj = project_at(&locked_check, &directory).unwrap();
        assert_eq!(
            verify_sample_in_mode(
                compiler,
                &locked_proj,
                host_target(),
                &directory.join("ev_locked_check"),
                GateMode::CheckOnly,
            )
            .unwrap(),
            "checked"
        );

        // 2. Intended-invalid sample with --floor-only forwards --floor-only to --check.
        let inv = directory.join("invalid");
        fs::create_dir(&inv).unwrap();
        fs::write(inv.join("invalid.omg"), "machine main() {}\n").unwrap();
        fs::write(
            inv.join("sample.json"),
            r#"{"role":"intended-invalid","entry":"invalid.omg","cli_args":["--floor-only"],"rejection_contains":["beyond the required automatic discharge floor"]}"#,
        )
        .unwrap();
        let inv_proj = project_at(&inv, &directory).unwrap();
        assert_eq!(
            verify_sample(
                &cli,
                &library,
                &inv_proj,
                host_target(),
                &directory.join("ev_inv"),
            )
            .unwrap(),
            "rejected"
        );

        // 3. No-oracle sample with --allow ProgramLaunch forwards it to native build.
        let no_oracle = directory.join("no_oracle");
        fs::create_dir(&no_oracle).unwrap();
        fs::write(no_oracle.join("main.omg"), "public machine main() {}\n").unwrap();
        fs::write(
            no_oracle.join("sample.json"),
            r#"{"role":"program","package_workflow":"staged","cli_args":["--allow","ProgramLaunch"]}"#,
        )
        .unwrap();
        let no_oracle_proj = project_at(&no_oracle, &directory).unwrap();
        assert_eq!(
            verify_sample(
                &cli,
                &library,
                &no_oracle_proj,
                host_target(),
                &directory.join("ev_no_oracle"),
            )
            .unwrap(),
            "no-oracle"
        );

        // 4. Oracle sample with both --allow and --run-allow routes Build vs Run cleanly.
        let compared = directory.join("compared");
        fs::create_dir(&compared).unwrap();
        fs::write(
            compared.join("main.omg"),
            "// Expected exit: 0\npublic machine main() {}\n",
        )
        .unwrap();
        fs::write(
            compared.join("sample.json"),
            r#"{"role":"program","package_workflow":"staged","cli_args":["--allow","ProgramLaunch","--run-allow","ProgramLaunch"]}"#,
        )
        .unwrap();
        let compared_proj = project_at(&compared, &directory).unwrap();
        assert!(
            verify_sample(
                &cli,
                &library,
                &compared_proj,
                host_target(),
                &directory.join("ev_compared"),
            )
            .unwrap()
            .starts_with("pass")
        );

        let recorded = fs::read_to_string(&log).unwrap();
        assert!(
            recorded.contains("packages update --project")
                && recorded.contains("--check")
                && recorded.contains("--floor-only"),
            "{recorded}"
        );
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn saved_psi_inspection_manifest_validates_modes_roles_and_replay_paths() {
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        fs::write(directory.join("main.omg"), "public machine main() {}\n").unwrap();
        let meta = directory.join("sample.json");

        assert!(
            project_at(&directory, &directory)
                .unwrap()
                .saved_psi_inspection
                .is_none()
        );

        fs::write(
            &meta,
            r#"{"role":"program","saved_psi_inspection":{"mode":"verify-profile"}}"#,
        )
        .unwrap();
        assert_eq!(
            project_at(&directory, &directory)
                .unwrap()
                .saved_psi_inspection,
            Some(SavedPsiInspection {
                mode: SavedPsiInspectionMode::VerifyProfile,
                replay_entry: None,
            })
        );

        for (json, expected_mode, expected_replay) in [
            (
                r#"{"role":"intended-invalid","saved_psi_inspection":{"mode":"tamper-artifact"}}"#,
                SavedPsiInspectionMode::TamperArtifact,
                None,
            ),
            (
                r#"{"role":"intended-invalid","saved_psi_inspection":{"mode":"tamper-profile"}}"#,
                SavedPsiInspectionMode::TamperProfile,
                None,
            ),
            (
                r#"{"role":"intended-invalid","saved_psi_inspection":{"mode":"replay-profile","replay_entry":"replay_build.omg"}}"#,
                SavedPsiInspectionMode::ReplayProfile,
                Some(PathBuf::from("replay_build.omg")),
            ),
        ] {
            fs::write(&meta, json).unwrap();
            assert_eq!(
                project_at(&directory, &directory)
                    .unwrap()
                    .saved_psi_inspection,
                Some(SavedPsiInspection {
                    mode: expected_mode,
                    replay_entry: expected_replay,
                })
            );
        }

        for (json, fragment) in [
            (
                r#"{"role":"intended-invalid","saved_psi_inspection":{"mode":"verify-profile"}}"#,
                "cannot use role",
            ),
            (
                r#"{"role":"program","saved_psi_inspection":{"mode":"verify-profile","replay_entry":"replay_build.omg"}}"#,
                "only valid for mode replay-profile",
            ),
            (
                r#"{"role":"program","saved_psi_inspection":{"mode":"tamper-artifact"}}"#,
                "require role intended-invalid",
            ),
            (
                r#"{"role":"check-only","saved_psi_inspection":{"mode":"tamper-profile"}}"#,
                "require role intended-invalid",
            ),
            (
                r#"{"role":"intended-invalid","saved_psi_inspection":{"mode":"tamper-profile","replay_entry":"replay_build.omg"}}"#,
                "only valid for mode replay-profile",
            ),
            (
                r#"{"role":"intended-invalid","saved_psi_inspection":{"mode":"replay-profile"}}"#,
                "sample-relative replay_entry",
            ),
            (
                r#"{"role":"intended-invalid","saved_psi_inspection":{"mode":"replay-profile","replay_entry":"../escape.omg"}}"#,
                "sample-relative replay_entry",
            ),
            (
                r#"{"role":"intended-invalid","saved_psi_inspection":{"mode":"replay-profile","replay_entry":""}}"#,
                "sample-relative replay_entry",
            ),
            (
                r#"{"role":"intended-invalid","saved_psi_inspection":{"mode":"unknown-mode"}}"#,
                "saved_psi_inspection",
            ),
            (
                r#"{"role":"program","saved_psi_inspection":{"mode":"verify-profile","extra":true}}"#,
                "saved_psi_inspection",
            ),
        ] {
            fs::write(&meta, json).unwrap();
            let error = project_at(&directory, &directory).unwrap_err();
            assert!(error.contains(fragment), "{json} -> {error}");
        }

        // Byte mutation helpers flip deterministic payload bytes and reject empty inputs.
        assert!(mutate_saved_psi_artifact_bytes(&[]).is_err());
        assert!(mutate_observation_profile_bytes(&[]).is_err());
        assert_eq!(
            mutate_saved_psi_artifact_bytes(&[0x10, 0x20, 0x30, 0x40]).unwrap(),
            vec![0x10, 0x20, 0xcf, 0x40]
        );
        assert_eq!(
            mutate_observation_profile_bytes(&[0x10, 0x20, 0x30]).unwrap(),
            vec![0x10, 0x20, 0xcf]
        );

        // Cache key changes when saved_psi_inspection is enabled.
        fs::write(
            &meta,
            r#"{"role":"program","saved_psi_inspection":{"mode":"verify-profile"}}"#,
        )
        .unwrap();
        let with_inspection = project_at(&directory, &directory).unwrap();
        let mut without_inspection = with_inspection.clone();
        without_inspection.saved_psi_inspection = None;
        let cache = SampleGateCache {
            dir: directory.clone(),
            base_digest: "compiler-and-library".to_owned(),
        };
        assert_ne!(
            cache.key_for(&with_inspection, None).unwrap(),
            cache.key_for(&without_inspection, None).unwrap()
        );

        fs::remove_dir_all(directory).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn saved_psi_inspection_verifies_untouched_baseline_and_rejects_tamper_and_replay() {
        use std::os::unix::fs::PermissionsExt;

        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let cli = directory.join("compiler");
        let library = directory.join("library");
        fs::create_dir(&library).unwrap();
        fs::write(
            &cli,
            r#"#!/bin/sh
if [ "$1" = build ] && [ "$2" = --target ] && [ "$4" = --emit-psi ]; then
  artifact="$5"
  entry=""
  for argument do
    entry="$argument"
  done
  case "$entry" in
    *replay_build.omg) printf 'PSITERM-REPLAY-PAYLOAD' > "$artifact";;
    *) printf 'PSITERM-MAIN-PAYLOAD' > "$artifact";;
  esac
  exit 0
fi
if [ "$1" = psi ] && [ "$2" = inspect ] && [ "$3" = --artifact ]; then
  artifact="$4"
  action="$5"
  profile="$6"
  payload="$(cat "$artifact")"
  if [ "$payload" != 'PSITERM-MAIN-PAYLOAD' ] && [ "$payload" != 'PSITERM-REPLAY-PAYLOAD' ]; then
    echo 'cannot inspect Psi artifact: corrupted payload' >&2
    exit 1
  fi
  if [ "$action" = --emit-observation-profile ]; then
    printf 'PROFILE:%s' "$payload" > "$profile"
    echo 'psi program_fingerprint=00112233'
    exit 0
  fi
  if [ "$action" = --verify-observation-profile ]; then
    supplied="$(cat "$profile")"
    if [ "$supplied" = "PROFILE:$payload" ]; then
      echo 'psi program_fingerprint=00112233'
      exit 0
    fi
    case "$supplied" in
      PROFILE:PSITERM-*)
        echo 'cannot inspect Psi observation profile: observation profile differs from the canonical module observer (ModuleCommitment)' >&2
        ;;
      *)
        echo 'cannot inspect Psi observation profile: observation profile wire error' >&2
        ;;
    esac
    exit 1
  fi
fi
if [ "$1" = --check ]; then
  exit 0
fi
echo "unexpected invocation: $*" >&2
exit 99
"#,
        )
        .unwrap();
        fs::set_permissions(&cli, fs::Permissions::from_mode(0o700)).unwrap();

        let compiler = SampleCompiler {
            peer: None,
            fixture: None,
            path: &cli,
            library: &library,
            workers: None,
        };

        let make_case = |name: &str, json: &str, with_replay: bool| {
            let case_dir = directory.join(name);
            fs::create_dir(&case_dir).unwrap();
            fs::write(case_dir.join("main.omg"), "public machine main() {}\n").unwrap();
            fs::write(
                case_dir.join("build.omg"),
                format!(
                    "machine build(plan: @mutable BuildPlan) {{ Build::bind(plan, {}::ProgramEntry, main); }}\n",
                    host_target()
                ),
            )
            .unwrap();
            if with_replay {
                fs::write(case_dir.join("replay_build.omg"), "machine build() {}\n").unwrap();
            }
            fs::write(case_dir.join("sample.json"), json).unwrap();
            project_at(&case_dir, &directory).unwrap()
        };

        let valid = make_case(
            "valid",
            r#"{"role":"check-only","package_workflow":"staged","saved_psi_inspection":{"mode":"verify-profile"}}"#,
            false,
        );
        assert_eq!(
            verify_sample_in_mode(
                compiler,
                &valid,
                host_target(),
                &directory.join("ev-valid"),
                GateMode::CheckOnly,
            )
            .unwrap(),
            "checked"
        );

        let tamper_artifact = make_case(
            "invalid_tampered_artifact",
            r#"{"role":"intended-invalid","package_workflow":"staged","saved_psi_inspection":{"mode":"tamper-artifact"},"rejection_contains":["cannot inspect Psi artifact"]}"#,
            false,
        );
        assert_eq!(
            verify_sample(
                &cli,
                &library,
                &tamper_artifact,
                host_target(),
                &directory.join("ev-artifact"),
            )
            .unwrap(),
            "rejected"
        );

        let tamper_profile = make_case(
            "invalid_tampered_profile",
            r#"{"role":"intended-invalid","package_workflow":"staged","saved_psi_inspection":{"mode":"tamper-profile"},"rejection_contains":["cannot inspect Psi observation profile"]}"#,
            false,
        );
        assert_eq!(
            verify_sample(
                &cli,
                &library,
                &tamper_profile,
                host_target(),
                &directory.join("ev-profile"),
            )
            .unwrap(),
            "rejected"
        );

        let replay_profile = make_case(
            "invalid_replayed_profile",
            r#"{"role":"intended-invalid","package_workflow":"staged","saved_psi_inspection":{"mode":"replay-profile","replay_entry":"replay_build.omg"},"rejection_contains":["cannot inspect Psi observation profile","ModuleCommitment"]}"#,
            true,
        );
        assert_eq!(
            verify_sample(
                &cli,
                &library,
                &replay_profile,
                host_target(),
                &directory.join("ev-replay"),
            )
            .unwrap(),
            "rejected"
        );

        fs::remove_dir_all(directory).unwrap();
    }
}

#[cfg(test)]
mod result_file_tests {
    use super::*;

    /// `--out` keeps every sample in order with the gate's own verdict word,
    /// and a failure keeps its reason, so a report can be read without the
    /// console log.
    #[test]
    fn the_results_file_keeps_each_samples_verdict_and_reason() {
        let repo = repo_root().unwrap();
        let directory = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let sample = |path: &str| SampleProject {
            directory: repo.join(path),
            rel_path: path.to_owned(),
            entry: None,
            role: "program".to_owned(),
            package_workflow: PackageWorkflow::Locked,
            host_fixtures: Vec::new(),
            psi_work_budget: None,
            source_inputs: Vec::new(),
            cli_args: Vec::new(),
            saved_psi_inspection: None,
            output_files: Default::default(),
            rejection: Vec::new(),
            rejection_any: Vec::new(),
            rejection_casefold: false,
            rejection_at: None,
            incomplete: None,
            native_rejection: None,
        };
        let projects = [
            sample("samples/a"),
            sample("samples/b"),
            sample("samples/c"),
        ];
        let results = [
            Ok("pass (native exit 0, Psi exit 0)".to_owned()),
            Err("update failed: not supported yet".to_owned()),
            Ok("no-oracle".to_owned()),
        ];
        let out = directory.join("results.json");
        let source = serde_json::json!({"revision": "initial-revision", "dirty_inputs_sha256": "fixture-digest"});
        write_results(
            &out,
            &source,
            "windows_x86_64",
            &projects,
            &results,
            GateMode::Full,
            true,
        )
        .unwrap();
        let written: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(&out).unwrap()).unwrap();
        let rows = written["samples"].as_array().unwrap();
        let row = |index: usize, key: &str| rows[index][key].as_str().unwrap().to_owned();
        assert_eq!(written["target"], "windows_x86_64");
        assert_eq!(written["filtered"], true);
        assert_eq!(written["mode"], GateMode::Full.name());
        assert!(written.get("check_only").is_none());
        assert_eq!(written["commit"], "initial-revision");
        assert_eq!(written["dirty_inputs_sha256"], "fixture-digest");
        assert_eq!(row(0, "result"), "pass");
        assert_eq!(row(0, "detail"), "(native exit 0, Psi exit 0)");
        assert_eq!(row(1, "result"), "fail");
        assert_eq!(row(1, "detail"), "update failed: not supported yet");
        assert_eq!(row(2, "result"), "no-oracle");
        assert_eq!(row(2, "sample"), "samples/c");
        fs::remove_dir_all(directory).unwrap();
    }

    /// Initialized Git submodules under `samples/` (for example
    /// `samples/apps/squalr`) own their own verification workflow and must stay
    /// out of `discover_samples`.
    #[test]
    fn discover_samples_skips_git_submodule_directories() {
        let root = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let samples_dir = root.join("samples");
        let regular = samples_dir.join("cli/demo");
        let submodule = samples_dir.join("apps/external_app");
        let submodule_nested = submodule.join("nested_pkg");
        fs::create_dir_all(&regular).unwrap();
        fs::create_dir_all(&submodule_nested).unwrap();
        fs::write(regular.join("build.omg"), "machine build() {}\n").unwrap();
        fs::write(
            submodule.join(".git"),
            "gitdir: ../../../.git/modules/external_app\n",
        )
        .unwrap();
        fs::write(submodule.join("build.omg"), "machine build() {}\n").unwrap();
        fs::write(submodule_nested.join("build.omg"), "machine build() {}\n").unwrap();

        let discovered = discover_samples(&samples_dir, &root, &[], false).unwrap();
        let rel_paths: Vec<&str> = discovered.iter().map(|p| p.rel_path.as_str()).collect();
        assert_eq!(rel_paths, vec!["samples/cli/demo"]);

        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn discover_samples_skips_only_a_projects_own_build_output() {
        let root = execution::reserve_directory(&std::env::temp_dir()).unwrap();
        let samples_dir = root.join("samples");
        // `samples/spec/build/` mirrors `wiki/spec/build/` and holds samples.
        let spec_sample = samples_dir.join("spec/build/endpoint/local");
        // A project's own `build/` holds its compiled output.
        let output = spec_sample.join("build/stale");
        fs::create_dir_all(&output).unwrap();
        fs::write(spec_sample.join("build.omg"), "machine build() {}\n").unwrap();
        fs::write(output.join("build.omg"), "machine build() {}\n").unwrap();

        let discovered = discover_samples(&samples_dir, &root, &[], false).unwrap();
        let rel_paths: Vec<&str> = discovered.iter().map(|p| p.rel_path.as_str()).collect();
        assert_eq!(rel_paths, vec!["samples/spec/build/endpoint/local"]);

        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn sample_evidence_directory_stays_short_unique_and_non_nested() {
        let run_evidence = Path::new(
            r"C:\Users\jarod\omega-agent\worktrees\orchestrator\build\sample-gate-runs\7092-1797149667830651800",
        );
        let parent_sample = "samples/spec/packages/opaque_closed_carrier_exchange/independent_qualified/result/refinement/controls/component_launders_raw_result";
        let nested_producer = "samples/spec/packages/opaque_closed_carrier_exchange/independent_qualified/result/refinement/controls/component_launders_raw_result/producer";
        let sibling_producer = "samples/spec/packages/opaque_closed_carrier_exchange/independent_qualified/result/controls/component_launders_raw_result/producer";

        let parent_evidence = sample_evidence_directory(run_evidence, parent_sample);
        let nested_evidence = sample_evidence_directory(run_evidence, nested_producer);
        let sibling_evidence = sample_evidence_directory(run_evidence, sibling_producer);

        assert_eq!(
            nested_evidence,
            sample_evidence_directory(run_evidence, nested_producer)
        );
        assert_ne!(nested_evidence, sibling_evidence);
        assert!(!nested_evidence.starts_with(&parent_evidence));
        assert!(!parent_evidence.starts_with(&nested_evidence));

        let retained_lock = nested_evidence.join("accepted-inputs").join("omega.lock");
        assert!(
            retained_lock.as_os_str().len() < 200,
            "retained input path should stay well below Windows MAX_PATH: {}",
            retained_lock.display()
        );
    }

    #[test]
    fn canary_preset_selects_source_only_no_cache_and_exact_five_samples() {
        let args = vec!["--canary".to_owned()];
        let options = parse_sample_gate_options(&args, 8, "linux_x86_64").unwrap();
        assert_eq!(options.mode, GateMode::SourceOnly);
        assert!(!options.use_cache);
        assert!(options.exact);
        assert_eq!(options.filters.len(), CANARY_SAMPLES.len());
        assert_eq!(
            options
                .filters
                .iter()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            CANARY_SAMPLES
        );

        let idempotent_args = vec![
            "--canary".to_owned(),
            "--source-only".to_owned(),
            "--no-cache".to_owned(),
            "--jobs".to_owned(),
            "4".to_owned(),
        ];
        let idempotent = parse_sample_gate_options(&idempotent_args, 8, "linux_x86_64").unwrap();
        assert_eq!(idempotent.mode, GateMode::SourceOnly);
        assert!(!idempotent.use_cache);
        assert_eq!(idempotent.jobs, 4);

        for conflicting in [
            vec!["--canary".to_owned(), "--check-only".to_owned()],
            vec!["--check-only".to_owned(), "--canary".to_owned()],
            vec!["--canary".to_owned(), "--saved-psi".to_owned()],
            vec![
                "--canary".to_owned(),
                "--filter".to_owned(),
                "bubble_sort".to_owned(),
            ],
            vec!["--canary".to_owned(), "--facts".to_owned()],
            vec!["--canary".to_owned(), "--facts-core".to_owned()],
            vec!["--canary".to_owned(), "--programs-only".to_owned()],
        ] {
            assert!(
                parse_sample_gate_options(&conflicting, 8, "linux_x86_64").is_err(),
                "expected conflict for {conflicting:?}"
            );
        }
    }

    #[test]
    fn canary_samples_all_exist_in_repository() {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("xtask crate sits under tools/xtask");
        let filters: Vec<String> = CANARY_SAMPLES
            .iter()
            .map(|sample| (*sample).to_owned())
            .collect();
        let discovered = discover_samples(&repo.join("samples"), repo, &filters, true).unwrap();
        assert_eq!(discovered.len(), CANARY_SAMPLES.len());
    }
}
