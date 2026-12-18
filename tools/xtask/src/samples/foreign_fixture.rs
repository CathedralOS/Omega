/*
Support module for `samples`: locates or compiles matching-host C/system shared
libraries and builds the Psi embedding fixture host for samples declaring
`host_fixture`, verifying SHA-256 digests before and after the gate run.
*/
use super::{GateMode, SampleProject, execution, host_target, producer};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum HostFixture {
    ArrayDivision,
    DarwinStat,
    NestedDivision,
    #[serde(alias = "linux_alsa_playback")]
    HostAudioPlayback,
    NestedRecordBacking,
    Memset,
    RetainedMutableBorrow,
    RetainedNativeImage,
    RetainedSharedBorrow,
    ZeroLeafArrayStorage,
}

impl HostFixture {
    fn family(self) -> Option<&'static str> {
        Some(match self {
            Self::ArrayDivision => "build/foreign_scalar_record_result/arrays",
            Self::NestedDivision => "build/foreign_scalar_record_result/nested",
            Self::HostAudioPlayback => "build/host_audio_playback",
            Self::NestedRecordBacking => "build/foreign_nested_record_backing",
            Self::RetainedMutableBorrow => "build/foreign_retained_mutable_borrow",
            Self::RetainedSharedBorrow => "build/foreign_retained_shared_borrow",
            Self::DarwinStat => "layouts/darwin_stat_abi",
            Self::ZeroLeafArrayStorage => "resources/nested_zero_leaf_array_storage",
            Self::Memset | Self::RetainedNativeImage => return None,
        })
    }
}

pub(super) struct Fixture {
    pub host: PathBuf, // Built Psi embedding executable (`producer::fixture_host`).
    pub host_digest: String, // SHA-256 checked before and after the gate run to detect tampering.
    pub scratch_filesystem: bool,
    pub allows_memset: bool,
    pub allows_host_audio: bool, // True only on non-Linux hosts; Linux uses system `libasound.so.2`.
    pub retained_native_image: bool,
    pub libraries: Vec<Library>,
}

#[derive(Clone)]
pub(super) struct Library {
    path: PathBuf,      // Canonical path to the compiled or located shared library.
    pub digest: String, // SHA-256 checked before and after the gate run.
}

pub(super) fn prepare(
    root: &Path,
    evidence: &Path,
    projects: &[SampleProject],
    target: &str,
    mode: GateMode,
) -> Result<BTreeMap<Vec<HostFixture>, Fixture>, String> {
    let mut fixtures = BTreeMap::new();
    if !mode.executes()
        || target != host_target()
        || !matches!(
            target,
            "macos_arm64"
                | "macos_x86_64"
                | "linux_x86_64"
                | "linux_arm64"
                | "windows_x86_64"
                | "windows_arm64"
        )
    {
        return Ok(fixtures);
    }
    let selected: BTreeSet<_> = projects
        .iter()
        .map(|project| &project.host_fixtures)
        .filter(|kinds| !kinds.is_empty())
        .collect();
    if selected.is_empty() {
        return Ok(fixtures);
    }
    fs::create_dir_all(evidence).map_err(|e| e.to_string())?;
    let directory = evidence.canonicalize().map_err(|e| e.to_string())?;
    let host = producer::fixture_host(root, &directory)?;
    let host_digest = execution::digest(&host)?;
    let mut libraries = BTreeMap::new();
    for kinds in selected {
        let mut group = Vec::with_capacity(kinds.len());
        for &kind in kinds {
            if kind == HostFixture::HostAudioPlayback
                && !matches!(target, "linux_x86_64" | "linux_arm64")
            {
                continue;
            }
            let Some(family) = kind.family() else {
                continue;
            };
            let library = match libraries.entry(kind) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    let output = directory.join(family);
                    fs::create_dir_all(&output).map_err(|e| e.to_string())?;
                    let fixture = root.join("samples/spec").join(family).join("fixture");
                    entry.insert(match kind {
                        HostFixture::HostAudioPlayback => {
                            Library::locate_linux_alsa(&output, target)?
                        }
                        HostFixture::ZeroLeafArrayStorage => {
                            Library::compile_c(&fixture, &output, "omega_zeroleaf_fixture")?
                        }
                        _ => Library::prepare(&fixture, &output)?,
                    })
                }
            };
            group.push(library.clone());
        }
        let fixture = Fixture {
            host: host.clone(),
            host_digest: host_digest.clone(),
            scratch_filesystem: kinds.contains(&HostFixture::HostAudioPlayback),
            allows_memset: kinds.contains(&HostFixture::Memset),
            allows_host_audio: kinds.contains(&HostFixture::HostAudioPlayback)
                && !matches!(target, "linux_x86_64" | "linux_arm64"),
            retained_native_image: kinds.contains(&HostFixture::RetainedNativeImage),
            libraries: group,
        };
        fixture.verify()?;
        fixtures.insert(kinds.clone(), fixture);
    }
    Ok(fixtures)
}

impl Library {
    fn locate_linux_alsa(directory: &Path, target: &str) -> Result<Self, String> {
        let (expected_entry, architecture_label) = match target {
            "linux_x86_64" => ("libasound.so.2 (libc6,x86-64)", "x86-64"),
            "linux_arm64" => ("libasound.so.2 (libc6,AArch64)", "AArch64"),
            _ => {
                return Err(format!(
                    "Linux audio sample fixture does not support target `{target}`"
                ));
            }
        };
        let output = execution::output(
            Command::new("ldconfig")
                .arg("-p")
                .current_dir(directory)
                .stdin(Stdio::null()),
            directory,
            "locate-libasound",
        )?;
        if !output.status.success() {
            return Err(format!("read system library cache: {}", output.status));
        }
        let cache = String::from_utf8(output.stdout).map_err(|error| error.to_string())?;
        let path = cache
            .lines()
            .filter_map(|line| line.trim_start().split_once(" => "))
            .find(|(entry, _)| *entry == expected_entry)
            .map(|(_, path)| PathBuf::from(path))
            .filter(|path| {
                path.is_absolute()
                    && path
                        .file_name()
                        .is_some_and(|name| name == "libasound.so.2")
            })
            .ok_or_else(|| {
                format!(
                    "Linux audio sample fixture requires the system {architecture_label} libasound.so.2"
                )
            })?;
        // Keep the loader name used by the Build import and verify the file it resolves to.
        let digest = execution::digest(&path)?;
        Ok(Self { path, digest })
    }

    fn compile_c(fixture: &Path, directory: &Path, stem: &str) -> Result<Self, String> {
        let compiler = std::env::var_os("CC")
            .filter(|value| !value.is_empty())
            .unwrap_or_else(|| if cfg!(windows) { "clang" } else { "cc" }.into());
        let mut command = Command::new(compiler);
        command.args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"]);
        let name = if cfg!(target_os = "macos") {
            let name = format!("lib{stem}.dylib");
            command.args(["-dynamiclib", "-install_name", &name]);
            name
        } else if cfg!(windows) {
            command.arg("-shared");
            format!("{stem}.dll")
        } else {
            command
                .args([
                    "-shared",
                    "-fPIC",
                    "-Xlinker",
                    "--version-script",
                    "-Xlinker",
                ])
                .arg(fixture.join("provider.map"));
            format!("lib{stem}.so")
        };
        let path = directory.join(name);
        let output = execution::output(
            command
                .arg(fixture.join("provider.c"))
                .arg("-o")
                .arg(&path)
                .current_dir(directory)
                .stdin(Stdio::null()),
            directory,
            "compile-library",
        )?;
        if !output.status.success() {
            return Err(format!(
                "compile C fixture {}: {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        let digest = execution::digest(&path)?;
        Ok(Self { path, digest })
    }

    fn prepare(fixture: &Path, directory: &Path) -> Result<Self, String> {
        let output = execution::output(
            Command::new(if cfg!(windows) { "python" } else { "python3" })
                .arg(fixture.join("prepare.py"))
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
        Ok(Self {
            path: library,
            digest: receipt["library_sha256"]
                .as_str()
                .ok_or("C fixture omitted library digest")?
                .into(),
        })
    }
}

impl Fixture {
    pub fn verify(&self) -> Result<(), String> {
        if execution::digest(&self.host)? != self.host_digest {
            return Err("sample fixture host changed during verification".into());
        }
        for library in &self.libraries {
            if execution::digest(&library.path)? != library.digest {
                return Err(format!(
                    "{} changed during verification",
                    library.path.display()
                ));
            }
        }
        Ok(())
    }

    pub fn configure_loader(&self, command: &mut Command) -> Result<(), String> {
        if self.libraries.is_empty() {
            return Ok(());
        }
        let mut paths = self
            .libraries
            .iter()
            .map(|library| {
                library
                    .path
                    .parent()
                    .map(Path::to_owned)
                    .ok_or("missing fixture directory")
            })
            .collect::<Result<Vec<_>, _>>()?;
        let key = if cfg!(windows) {
            paths.extend(std::env::split_paths(
                &std::env::var_os("PATH").unwrap_or_default(),
            ));
            "PATH"
        } else if cfg!(target_os = "macos") {
            "DYLD_LIBRARY_PATH"
        } else {
            "LD_LIBRARY_PATH"
        };
        command.env(key, std::env::join_paths(paths).map_err(|e| e.to_string())?);
        Ok(())
    }

    pub fn library_names(&self) -> Result<OsString, String> {
        let names = self
            .libraries
            .iter()
            .map(|library| {
                library
                    .path
                    .file_name()
                    .ok_or("missing fixture library name")
            })
            .collect::<Result<Vec<_>, _>>()?;
        std::env::join_paths(names).map_err(|e| e.to_string())
    }
}
