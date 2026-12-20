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

fn c_compiler() -> OsString {
    std::env::var_os("CC")
        .filter(|value| !value.is_empty())
        .unwrap_or_else(|| if cfg!(windows) { "clang" } else { "cc" }.into())
}

#[cfg(target_os = "linux")]
fn linux_compiler_path(
    compiler: &std::ffi::OsStr,
    search: Option<&std::ffi::OsStr>,
) -> Result<PathBuf, String> {
    use std::os::unix::fs::PermissionsExt;
    let path = Path::new(compiler);
    let selected = if path
        .parent()
        .is_some_and(|parent| !parent.as_os_str().is_empty())
    {
        path.to_owned()
    } else {
        search
            .into_iter()
            .flat_map(std::env::split_paths)
            .map(|directory| directory.join(path))
            .find(|candidate| {
                candidate.metadata().is_ok_and(|metadata| {
                    metadata.is_file() && metadata.permissions().mode() & 0o111 != 0
                })
            })
            .ok_or_else(|| format!("cannot find executable C compiler {compiler:?} on PATH"))?
    };
    let absolute = std::path::absolute(selected).map_err(|error| error.to_string())?;
    if absolute.as_os_str().len() > 512 {
        return Err(format!(
            "C compiler path exceeds fixture limit of 512 bytes: {absolute:?}"
        ));
    }
    Ok(absolute)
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

    fn prepare_spec(self) -> Option<(&'static str, &'static str, bool, bool)> {
        Some(match self {
            Self::ArrayDivision => (
                "omega_arraydiv_fixture",
                "ARRAY_DIVISION_FIXTURE_TEST",
                false,
                false,
            ),
            Self::NestedDivision => (
                "omega_nesteddiv_fixture",
                "NESTED_DIVISION_FIXTURE_TEST",
                false,
                false,
            ),
            Self::NestedRecordBacking => (
                "omega_nestlease_fixture",
                "RETENTION_FIXTURE_TEST",
                true,
                false,
            ),
            Self::RetainedMutableBorrow => (
                "omega_mutretain_fixture",
                "RETENTION_FIXTURE_TEST",
                true,
                false,
            ),
            Self::RetainedSharedBorrow => (
                "omega_retention_fixture",
                "RETENTION_FIXTURE_TEST",
                true,
                false,
            ),
            Self::DarwinStat => (
                "omega_darwin_stat_fixture",
                "DARWIN_STAT_FIXTURE_TEST",
                false,
                true,
            ),
            Self::HostAudioPlayback
            | Self::ZeroLeafArrayStorage
            | Self::Memset
            | Self::RetainedNativeImage => return None,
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
    cli: &Path,
    library: &Path,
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
    let directory =
        strip_windows_verbatim_prefix(&evidence.canonicalize().map_err(|e| e.to_string())?);
    let host = producer::fixture_host(root, &directory)?;
    let host_digest = execution::digest(&host)?;
    let mut prepare_tool: Option<PathBuf> = None;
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
                    let output = join_relative_components(&directory, family);
                    fs::create_dir_all(&output).map_err(|e| e.to_string())?;
                    let fixture = join_relative_components(
                        &strip_windows_verbatim_prefix(root),
                        &format!("samples/spec/{family}/fixture"),
                    );
                    entry.insert(match kind {
                        HostFixture::HostAudioPlayback => {
                            Library::locate_linux_alsa(&output, target)?
                        }
                        HostFixture::ZeroLeafArrayStorage => {
                            Library::compile_c(&fixture, &output, "omega_zeroleaf_fixture")?
                        }
                        _ => {
                            let (stem, define, controls, darwin_stat) = kind
                                .prepare_spec()
                                .ok_or_else(|| format!("missing prepare spec for {kind:?}"))?;
                            let tool = match &prepare_tool {
                                Some(path) => path.clone(),
                                None => {
                                    let built = Library::build_prepare_tool(
                                        root, &directory, cli, library,
                                    )?;
                                    prepare_tool = Some(built.clone());
                                    built
                                }
                            };
                            Library::prepare(
                                &tool,
                                &fixture,
                                &output,
                                stem,
                                define,
                                target,
                                controls,
                                darwin_stat,
                            )?
                        }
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
        let mut command = Command::new(c_compiler());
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

    fn build_prepare_tool(
        root: &Path,
        directory: &Path,
        cli: &Path,
        library: &Path,
    ) -> Result<PathBuf, String> {
        let build_dir = directory.join("spec_fixture_prepare");
        let output = execution::output(
            Command::new(cli)
                .arg("build")
                .arg("--no-opt")
                .arg("--build-dir")
                .arg(&build_dir)
                .arg(root.join("tools/spec_fixture_prepare/build.omg"))
                .env("OMEGA_LIBRARY_ROOT", library)
                .current_dir(root)
                .stdin(Stdio::null()),
            directory,
            "build-spec-fixture-prepare",
        )?;
        if !output.status.success() {
            return Err(format!(
                "build spec_fixture_prepare {}: {}",
                output.status,
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        let binary = build_dir.join(if cfg!(windows) {
            "omega-program.exe"
        } else {
            "omega-program"
        });
        if !binary.is_file() {
            return Err(format!(
                "spec_fixture_prepare binary missing at {}",
                binary.display()
            ));
        }
        Ok(binary)
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare(
        tool: &Path,
        fixture: &Path,
        directory: &Path,
        stem: &str,
        define: &str,
        target: &str,
        controls: bool,
        darwin_stat: bool,
    ) -> Result<Self, String> {
        let mut command = Command::new(tool);
        // Linux ConsoleProcess uses execve directly, without a PATH search.
        #[cfg(target_os = "linux")]
        command.arg("--cc").arg(linux_compiler_path(
            &c_compiler(),
            std::env::var_os("PATH").as_deref(),
        )?);
        command
            .arg("--fixture")
            .arg(fixture)
            .arg("--output")
            .arg(directory)
            .arg("--stem")
            .arg(stem)
            .arg("--define")
            .arg(define)
            .arg("--target")
            .arg(target)
            .current_dir(directory)
            .stdin(Stdio::null());
        if controls {
            command.arg("--controls");
        }
        if darwin_stat {
            command.arg("--darwin-stat");
        }
        let output = execution::output(&mut command, directory, "prepare-library")?;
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
        let canonical_library = library.canonicalize().map_err(|e| e.to_string())?;
        let canonical_directory = directory.canonicalize().map_err(|e| e.to_string())?;
        if canonical_library.parent() != Some(canonical_directory.as_path()) {
            return Err("C fixture library is outside its output directory".into());
        }
        let library = strip_windows_verbatim_prefix(&canonical_library);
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

fn strip_windows_verbatim_prefix(path: &Path) -> PathBuf {
    #[cfg(windows)]
    {
        if let Some(raw) = path.to_str() {
            if let Some(unc) = raw.strip_prefix(r"\\?\UNC\") {
                return PathBuf::from(format!(r"\\{unc}"));
            }
            if let Some(local) = raw.strip_prefix(r"\\?\") {
                return PathBuf::from(local);
            }
        }
    }
    path.to_path_buf()
}

fn join_relative_components(base: &Path, relative: &str) -> PathBuf {
    relative
        .split('/')
        .fold(base.to_path_buf(), |path, segment| path.join(segment))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[cfg(target_os = "linux")]
    fn linux_fixture_compiler_resolves_names_and_preserves_explicit_paths() {
        let executable = std::env::current_exe().unwrap();
        let name = executable.file_name().unwrap();
        let search = executable.parent().unwrap().as_os_str();
        assert_eq!(linux_compiler_path(name, Some(search)).unwrap(), executable);
        assert_eq!(
            linux_compiler_path(executable.as_os_str(), None).unwrap(),
            executable
        );
        assert!(linux_compiler_path(name, None).is_err());
        assert!(
            linux_compiler_path(
                Path::new(&format!("/{}", "a".repeat(512))).as_os_str(),
                None
            )
            .is_err()
        );
    }

    #[test]
    fn join_relative_components_splits_posix_separators() {
        let joined = join_relative_components(Path::new("base"), "build/fixture/arrays");
        assert_eq!(
            joined,
            Path::new("base")
                .join("build")
                .join("fixture")
                .join("arrays")
        );
    }

    #[cfg(windows)]
    #[test]
    fn strip_windows_verbatim_prefix_removes_local_and_unc_prefixes() {
        assert_eq!(
            strip_windows_verbatim_prefix(Path::new(r"\\?\C:\Users\jarod\Omega")),
            PathBuf::from(r"C:\Users\jarod\Omega")
        );
        assert_eq!(
            strip_windows_verbatim_prefix(Path::new(r"\\?\UNC\server\share\dir")),
            PathBuf::from(r"\\server\share\dir")
        );
    }
}
