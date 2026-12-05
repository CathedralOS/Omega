//! The matching-host library and Psi embedding executable used by retained-storage samples.
use super::{GateMode, SampleProject, execution, host_target, producer};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum HostFixture {
    NestedRecordBacking,
    RetainedMutableBorrow,
    RetainedSharedBorrow,
}

impl HostFixture {
    fn family(self) -> &'static str {
        match self {
            Self::NestedRecordBacking => "foreign_nested_record_backing",
            Self::RetainedMutableBorrow => "foreign_retained_mutable_borrow",
            Self::RetainedSharedBorrow => "foreign_retained_shared_borrow",
        }
    }
}

pub(super) struct Fixture {
    pub host: PathBuf,
    pub library: PathBuf,
    pub host_digest: String,
    pub library_digest: String,
}

pub(super) fn prepare(
    root: &Path,
    evidence: &Path,
    projects: &[SampleProject],
    target: &str,
    mode: GateMode,
) -> Result<BTreeMap<HostFixture, Fixture>, String> {
    let mut fixtures = BTreeMap::new();
    if mode != GateMode::Full
        || target != host_target()
        || !matches!(
            target,
            "macos_arm64" | "linux_x86_64" | "linux_arm64" | "windows_x86_64"
        )
    {
        return Ok(fixtures);
    }
    let selected: BTreeSet<_> = projects
        .iter()
        .filter_map(|project| project.host_fixture)
        .collect();
    if selected.is_empty() {
        return Ok(fixtures);
    }
    fs::create_dir_all(evidence).map_err(|e| e.to_string())?;
    let directory = evidence.canonicalize().map_err(|e| e.to_string())?;
    let host = producer::fixture_host(root, &directory)?;
    let host_digest = execution::digest(&host)?;
    for kind in selected {
        let output = directory.join(kind.family());
        fs::create_dir_all(&output).map_err(|e| e.to_string())?;
        let fixture = Fixture::build_library(root, kind, &output, &host, &host_digest)?;
        fixtures.insert(kind, fixture);
    }
    Ok(fixtures)
}

impl Fixture {
    fn build_library(
        root: &Path,
        kind: HostFixture,
        directory: &Path,
        host: &Path,
        host_digest: &str,
    ) -> Result<Self, String> {
        let output = execution::output(
            Command::new(if cfg!(windows) { "python" } else { "python3" })
                .arg(
                    root.join("samples/spec/build")
                        .join(kind.family())
                        .join("fixture/prepare.py"),
                )
                .arg("--output")
                .arg(directory)
                .current_dir(directory)
                .stdin(Stdio::null()),
            directory,
            "prepare-library",
        )?;
        if !output.status.success() {
            return Err(format!(
                "prepare C fixture {}: {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        let receipt: serde_json::Value =
            serde_json::from_slice(&output.stdout).map_err(|e| e.to_string())?;
        let library = PathBuf::from(
            receipt["library"]
                .as_str()
                .ok_or("C fixture omitted library path")?,
        );
        let library = library.canonicalize().map_err(|e| e.to_string())?;
        if library.parent() != Some(directory) {
            return Err("C fixture library is outside its output directory".into());
        }
        let fixture = Self {
            host_digest: host_digest.to_owned(),
            host: host.to_owned(),
            library,
            library_digest: receipt["library_sha256"]
                .as_str()
                .ok_or("C fixture omitted library digest")?
                .into(),
        };
        fixture.verify()?;
        Ok(fixture)
    }

    pub fn verify(&self) -> Result<(), String> {
        if execution::digest(&self.host)? != self.host_digest
            || execution::digest(&self.library)? != self.library_digest
        {
            return Err("sample fixture host or library changed during verification".into());
        }
        Ok(())
    }

    pub fn configure_loader(&self, command: &mut Command) -> Result<(), String> {
        let path = self.library.parent().ok_or("missing fixture directory")?;
        if cfg!(windows) {
            let existing = std::env::var_os("PATH").unwrap_or_default();
            let paths = std::iter::once(path.to_path_buf()).chain(std::env::split_paths(&existing));
            command.env(
                "PATH",
                std::env::join_paths(paths).map_err(|e| e.to_string())?,
            );
        } else {
            command.env(
                if cfg!(target_os = "macos") {
                    "DYLD_LIBRARY_PATH"
                } else {
                    "LD_LIBRARY_PATH"
                },
                path,
            );
        }
        Ok(())
    }

    pub fn name(&self) -> Result<&OsStr, String> {
        self.library
            .file_name()
            .ok_or_else(|| "missing fixture library name".into())
    }
}
