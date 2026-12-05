//! The matching-host library and Psi embedding executable used by retained-storage samples.
use super::{GateMode, SampleProject, execution, host_target, producer};
use std::{
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

const FAMILY: &str = "samples/spec/build/foreign_nested_record_backing";
#[derive(Clone, Copy, Debug, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum HostFixture {
    NestedRecordBacking,
}

pub(super) struct Fixture {
    pub host: PathBuf,
    pub library: PathBuf,
    pub host_digest: String,
    pub library_digest: String,
}

impl Fixture {
    pub fn prepare(
        root: &Path,
        evidence: &Path,
        projects: &[SampleProject],
        target: &str,
        mode: GateMode,
    ) -> Result<Option<Self>, String> {
        if mode != GateMode::Full
            || target != host_target()
            || !matches!(
                target,
                "macos_arm64" | "linux_x86_64" | "linux_arm64" | "windows_x86_64"
            )
            || !projects.iter().any(|project| {
                matches!(project.host_fixture, Some(HostFixture::NestedRecordBacking))
            })
        {
            return Ok(None);
        }
        fs::create_dir_all(evidence).map_err(|e| e.to_string())?;
        let directory = evidence.canonicalize().map_err(|e| e.to_string())?;
        let host = producer::fixture_host(root, &directory)?;
        let output = execution::output(
            Command::new(if cfg!(windows) { "python" } else { "python3" })
                .arg(root.join(FAMILY).join("fixture/prepare.py"))
                .arg("--output")
                .arg(&directory)
                .current_dir(&directory)
                .stdin(Stdio::null()),
            &directory,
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
        if library.parent() != Some(directory.as_path()) {
            return Err("C fixture library is outside its output directory".into());
        }
        let fixture = Self {
            host_digest: execution::digest(&host)?,
            host,
            library,
            library_digest: receipt["library_sha256"]
                .as_str()
                .ok_or("C fixture omitted library digest")?
                .into(),
        };
        fixture.verify()?;
        Ok(Some(fixture))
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
