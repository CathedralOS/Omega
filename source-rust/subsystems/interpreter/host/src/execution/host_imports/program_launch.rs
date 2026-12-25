// We provide the runtime `ProgramLauncher` host import, executing pinned native
// executables through `bounded_process` inside private scratch directories with
// cleared environments and confined read/write staging.

use bounded_process::{
    BoundedCaptureBudget, BoundedCaptureLimits, BoundedProcessInput, BoundedProcessLimits,
    BoundedProcessPrepared, BoundedProcessRunError, run_bounded_process_truncating,
};
use platform_custody::capability::{
    ambient_authority,
    fs::{Dir as CapabilityDir, FollowSymlinks, OpenOptions as CapabilityOpenOptions},
};
use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMappings};
use platform_custody::temporary_directory::TemporaryDirectory;
use semantic_vocabulary::{
    BoundaryMachineId, CanonicalStructuralPathSegment as PathSegment, IntegerSign, IntegerType,
    IntegerValue, ScalarType,
};
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::time::Duration;
use terminal_interpreter::{
    TerminalAggregateValue, TerminalBoundaryStorageBuffer, TerminalBoundaryStorageValue,
    TerminalCallStorageRequirements, TerminalEffect, TerminalEffectHandler,
    TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter, TerminalImportSignature,
    TerminalProgram, TerminalScalarValue, TerminalStorageContents,
};
use terminal_psi::{BoundaryMachineDeclaration, StructuralAccess};
use terminal_semantics::{CapturedRunResultShape, HostedProgramLauncherShape, RunResultShape};

use super::TerminalRuntimeError;

pub const DEFAULT_RUNTIME_PROGRAM_TIMEOUT_MS: u64 = 60_000;
pub const MAX_RUNTIME_PROGRAM_TIMEOUT_MS: u64 = 300_000;

const MAX_STAGED_BYTES: usize = 64 << 20;
const MAX_STAGED_FILES: usize = 2048;
const MAX_STAGED_DEPTH: usize = 32;
const MAX_CAPTURE_DRAIN_BYTES: u64 = 64 << 20;
const MAX_ARGUMENTS: usize = 4096;
const MAX_ARGUMENT_BYTES: usize = 4 << 20;
const MAX_ENV_OVERRIDES: usize = 256;
const MAX_ENV_BYTES: usize = 256 << 10;

#[derive(Clone, Debug, Default)]
pub enum TerminalProgramLaunchDelegation {
    #[default]
    Unprovided,
    Granted(RuntimeProgramLaunchTable),
}

#[derive(Clone, Debug, Default)]
pub struct RuntimeProgramLaunchTable {
    grants: Vec<RuntimeProgramGrant>, // Sorted by logical_path for binary search.
}

fn search_grant(grants: &[RuntimeProgramGrant], logical_path: &str) -> Result<usize, usize> {
    let Some(first) = grants.first() else {
        return Err(0);
    };
    match first.logical_path.as_ref().cmp(logical_path) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = grants.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match grants[last_index].logical_path.as_ref().cmp(logical_path) {
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Less => return Err(grants.len()),
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match grants[1..last_index]
        .binary_search_by(|grant| grant.logical_path.as_ref().cmp(logical_path))
    {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

impl RuntimeProgramLaunchTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.grants.is_empty()
    }

    pub fn len(&self) -> usize {
        self.grants.len()
    }

    pub fn get(&self, logical_path: &str) -> Option<&RuntimeProgramGrant> {
        search_grant(&self.grants, logical_path)
            .ok()
            .map(|index| &self.grants[index])
    }

    pub fn insert(&mut self, grant: RuntimeProgramGrant) -> Result<(), String> {
        validate_logical_program_path(&grant.logical_path)?;
        if let Some(last) = self.grants.last() {
            match last.logical_path.cmp(&grant.logical_path) {
                std::cmp::Ordering::Less => {
                    self.grants.push(grant);
                    return Ok(());
                }
                std::cmp::Ordering::Equal => {
                    return Err(format!(
                        "duplicate program grant for `{}`",
                        grant.logical_path
                    ));
                }
                std::cmp::Ordering::Greater => {}
            }
        } else {
            self.grants.push(grant);
            return Ok(());
        }
        match search_grant(&self.grants, &grant.logical_path) {
            Ok(_) => Err(format!(
                "duplicate program grant for `{}`",
                grant.logical_path
            )),
            Err(index) => {
                self.grants.insert(index, grant);
                Ok(())
            }
        }
    }

    pub fn pin_with_artifact_store(
        &mut self,
        logical_path: String,
        executable: &Path,
        read_paths: impl IntoIterator<Item = impl AsRef<[u8]>>,
        write_paths: impl IntoIterator<Item = impl AsRef<[u8]>>,
        timeout: Option<Duration>,
        artifact_store_base: Option<PathBuf>,
    ) -> Result<(), String> {
        let mut grant =
            RuntimeProgramGrant::pin(logical_path, executable, read_paths, write_paths, timeout)?;
        if let Some(store_base) = artifact_store_base {
            grant = grant.with_artifact_store(store_base)?;
        }
        self.insert(grant)
    }

    pub fn pin(
        &mut self,
        logical_path: String,
        executable: &Path,
        read_paths: impl IntoIterator<Item = impl AsRef<[u8]>>,
        write_paths: impl IntoIterator<Item = impl AsRef<[u8]>>,
        timeout: Option<Duration>,
    ) -> Result<(), String> {
        self.pin_with_artifact_store(
            logical_path,
            executable,
            read_paths,
            write_paths,
            timeout,
            None,
        )
    }
}

/// Flat CSR pool of validated, sorted, deduplicated logical resource paths.
#[derive(Clone, Debug, Default)]
struct FlatBytePaths {
    bytes: Vec<u8>,
    /// Prefix offsets into `bytes`: entry `index` occupies `offsets[index]..offsets[index + 1]`.
    /// Empty when no paths are stored; otherwise has length `count + 1` with `offsets[0] == 0`.
    offsets: Vec<usize>,
}

impl FlatBytePaths {
    fn from_validated_paths(
        logical_path: &str,
        paths: impl IntoIterator<Item = impl AsRef<[u8]>>,
    ) -> Result<Self, String> {
        let mut raw_bytes = Vec::new();
        let mut ranges = Vec::new();
        for path in paths {
            let slice = path.as_ref();
            validate_resource_path(slice).map_err(|why| {
                format!("program `{logical_path}` has an invalid logical resource path: {why}")
            })?;
            let start = raw_bytes.len();
            raw_bytes.extend_from_slice(slice);
            ranges.push((start, raw_bytes.len()));
        }
        if ranges.is_empty() {
            return Ok(Self::default());
        }

        let already_sorted = ranges
            .windows(2)
            .all(|pair| raw_bytes[pair[0].0..pair[0].1] <= raw_bytes[pair[1].0..pair[1].1]);
        if !already_sorted {
            ranges.sort_unstable_by(|left, right| {
                raw_bytes[left.0..left.1].cmp(&raw_bytes[right.0..right.1])
            });
        }
        if ranges
            .windows(2)
            .any(|pair| raw_bytes[pair[0].0..pair[0].1] == raw_bytes[pair[1].0..pair[1].1])
        {
            return Err(format!("duplicate resource for `{logical_path}`"));
        }

        if already_sorted {
            let mut offsets = Vec::with_capacity(ranges.len() + 1);
            offsets.push(0);
            for &(_, end) in &ranges {
                offsets.push(end);
            }
            return Ok(Self {
                bytes: raw_bytes,
                offsets,
            });
        }

        let mut bytes = Vec::with_capacity(raw_bytes.len());
        let mut offsets = Vec::with_capacity(ranges.len() + 1);
        offsets.push(0);
        for &(start, end) in &ranges {
            bytes.extend_from_slice(&raw_bytes[start..end]);
            offsets.push(bytes.len());
        }
        Ok(Self { bytes, offsets })
    }

    fn is_empty(&self) -> bool {
        self.offsets.len() <= 1
    }

    fn iter(&self) -> impl Iterator<Item = &[u8]> + '_ {
        self.offsets
            .windows(2)
            .map(|window| &self.bytes[window[0]..window[1]])
    }
}

#[derive(Clone, Debug)]
pub struct RuntimeProgramGrant {
    logical_path: Arc<str>,
    canonical_path: Arc<Path>,
    pinned_identity: (u64, u64), // OS file identity captured at pin time and re-checked before launch.
    pinned_digest: [u8; 32], // BLAKE3 content digest verified before every launch against tampering.
    _pinned_handle: Arc<File>, // Held open so the OS cannot recycle the file identity while granted.
    read_paths: FlatBytePaths,
    write_paths: FlatBytePaths,
    default_timeout_ms: u64, // Used when guest passes `timeout_ms == 0`.
    max_timeout_ms: u64,     // Per-grant ceiling in 1..=MAX_RUNTIME_PROGRAM_TIMEOUT_MS.
    artifact_store_base: Option<Arc<Path>>,
}

impl RuntimeProgramGrant {
    pub fn pin(
        logical_path: String,
        executable: &Path,
        read_paths: impl IntoIterator<Item = impl AsRef<[u8]>>,
        write_paths: impl IntoIterator<Item = impl AsRef<[u8]>>,
        timeout: Option<Duration>,
    ) -> Result<Self, String> {
        let canonical_path = fs::canonicalize(executable)
            .map_err(|error| format!("cannot bind `{logical_path}`: {error}"))?;
        let file = File::open(&canonical_path)
            .map_err(|error| format!("cannot bind `{logical_path}`: {error}"))?;
        let timeout_ms = validate_timeout(&logical_path, timeout)?;
        Self::pin_open_file(
            logical_path,
            file,
            canonical_path,
            read_paths,
            write_paths,
            timeout_ms,
            timeout_ms,
        )
    }

    fn pin_open_file(
        logical_path: String,
        mut file: File,
        canonical_path: PathBuf,
        read_paths: impl IntoIterator<Item = impl AsRef<[u8]>>,
        write_paths: impl IntoIterator<Item = impl AsRef<[u8]>>,
        default_timeout_ms: u64,
        max_timeout_ms: u64,
    ) -> Result<Self, String> {
        validate_logical_program_path(&logical_path)?;
        let read_paths = FlatBytePaths::from_validated_paths(&logical_path, read_paths)?;
        let write_paths = FlatBytePaths::from_validated_paths(&logical_path, write_paths)?;

        let metadata = file
            .metadata()
            .map_err(|error| format!("cannot bind `{logical_path}`: {error}"))?;
        if !metadata.is_file() {
            return Err(format!(
                "cannot bind `{logical_path}`: program grant requires a regular executable"
            ));
        }
        let pinned_identity = platform_custody::filesystem_handle_identity(&file)
            .map_err(|error| format!("cannot bind `{logical_path}`: {error}"))?;
        let pinned_digest = verify_and_hash_executable(&mut file, &metadata)
            .map_err(|error| format!("cannot bind `{logical_path}`: {error}"))?;

        Ok(Self {
            logical_path: Arc::from(logical_path),
            canonical_path: Arc::from(canonical_path),
            pinned_identity,
            pinned_digest,
            _pinned_handle: Arc::new(file),
            read_paths,
            write_paths,
            default_timeout_ms,
            max_timeout_ms,
            artifact_store_base: None,
        })
    }

    fn with_artifact_store(mut self, store_base: PathBuf) -> Result<Self, String> {
        let canonical = fs::canonicalize(&store_base).map_err(|error| {
            format!(
                "cannot bind artifact store for `{}` at `{}`: {error}",
                self.logical_path,
                store_base.display()
            )
        })?;
        let metadata = fs::metadata(&canonical).map_err(|error| {
            format!(
                "cannot inspect artifact store for `{}` at `{}`: {error}",
                self.logical_path,
                canonical.display()
            )
        })?;
        if !metadata.is_dir() {
            return Err(format!(
                "artifact store for `{}` must be a directory: `{}`",
                self.logical_path,
                canonical.display()
            ));
        }
        self.artifact_store_base = Some(Arc::from(canonical));
        Ok(self)
    }

    pub fn logical_path(&self) -> &str {
        &self.logical_path
    }

    pub fn timeout_ms(&self) -> u64 {
        self.max_timeout_ms
    }

    fn verify_pinned_before_launch(&self) -> Result<(), String> {
        let parent = self.canonical_path.parent().ok_or_else(|| {
            format!(
                "pinned executable for `{}` has no parent directory",
                self.logical_path
            )
        })?;
        let leaf = self.canonical_path.file_name().ok_or_else(|| {
            format!(
                "pinned executable for `{}` has no file name",
                self.logical_path
            )
        })?;
        let directory =
            CapabilityDir::open_ambient_dir(parent, ambient_authority()).map_err(|error| {
                format!(
                    "pinned executable for `{}` parent is no longer accessible: {error}",
                    self.logical_path
                )
            })?;
        let mut open_options = CapabilityOpenOptions::new();
        open_options
            .read(true)
            .follow(FollowSymlinks::No)
            .nonblock(true);
        let mut file = directory
            .open_with(leaf, &open_options)
            .map_err(|error| {
                format!(
                    "pinned executable for `{}` is no longer accessible: {error}",
                    self.logical_path
                )
            })?
            .into_std();
        let metadata = file.metadata().map_err(|error| {
            format!(
                "pinned executable for `{}` metadata failed: {error}",
                self.logical_path
            )
        })?;
        if !metadata.is_file() {
            return Err(format!(
                "pinned executable for `{}` is no longer a regular file",
                self.logical_path
            ));
        }
        let identity = platform_custody::filesystem_handle_identity(&file).map_err(|error| {
            format!(
                "pinned executable for `{}` identity check failed: {error}",
                self.logical_path
            )
        })?;
        if identity != self.pinned_identity {
            return Err(format!(
                "pinned executable for `{}` changed identity after grant creation",
                self.logical_path
            ));
        }
        let digest = hash_file(&mut file).map_err(|error| {
            format!(
                "pinned executable for `{}` digest check failed: {error}",
                self.logical_path
            )
        })?;
        if digest != self.pinned_digest {
            return Err(format!(
                "pinned executable for `{}` changed content after grant creation",
                self.logical_path
            ));
        }
        Ok(())
    }
}

fn verify_and_hash_executable(file: &mut File, metadata: &fs::Metadata) -> io::Result<[u8; 32]> {
    let mut header = [0u8; 4096];
    let header_len = read_prefix(file, &mut header)?;
    let prefix = &header[..header_len];

    #[cfg(windows)]
    {
        let _ = metadata;
        require_pe_header(prefix)?;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if metadata.permissions().mode() & 0o111 == 0 {
            return Err(io::Error::other(
                "program grant requires an executable file",
            ));
        }
        #[cfg(target_os = "linux")]
        if !prefix.starts_with(b"\x7fELF") {
            return Err(io::Error::other(
                "program grant requires a native ELF executable image",
            ));
        }
        #[cfg(target_os = "macos")]
        {
            let magic = prefix
                .get(0..4)
                .map(|bytes| u32::from_ne_bytes(bytes.try_into().unwrap()));
            if !matches!(
                magic,
                Some(
                    0xFEED_FACE
                        | 0xFEED_FACF
                        | 0xCEFA_EDFE
                        | 0xCFFA_EDFE
                        | 0xCAFE_BABE
                        | 0xBEBA_FECA
                )
            ) {
                return Err(io::Error::other(
                    "program grant requires a native Mach-O executable image",
                ));
            }
        }
    }

    let mut hasher = wire::crypto::blake3::Hasher::new();
    hasher.update(prefix);
    let mut chunk = [0u8; 64 * 1024];
    loop {
        let bytes_read = file.read(&mut chunk)?;
        if bytes_read == 0 {
            break;
        }
        hasher.update(&chunk[..bytes_read]);
    }
    Ok(*hasher.finalize().as_bytes())
}

fn read_prefix(file: &mut File, buffer: &mut [u8]) -> io::Result<usize> {
    let mut total = 0;
    while total < buffer.len() {
        let bytes_read = file.read(&mut buffer[total..])?;
        if bytes_read == 0 {
            break;
        }
        total += bytes_read;
    }
    Ok(total)
}

fn hash_file(file: &mut File) -> io::Result<[u8; 32]> {
    let mut hasher = wire::crypto::blake3::Hasher::new();
    let mut chunk = [0u8; 64 * 1024];
    loop {
        let bytes_read = file.read(&mut chunk)?;
        if bytes_read == 0 {
            break;
        }
        hasher.update(&chunk[..bytes_read]);
    }
    Ok(*hasher.finalize().as_bytes())
}

#[cfg(windows)]
fn require_pe_header(image: &[u8]) -> io::Result<()> {
    const IMAGE_FILE_EXECUTABLE_IMAGE: u16 = 0x0002;
    const IMAGE_FILE_DLL: u16 = 0x2000;
    let bad = || io::Error::other("program grant requires a native Windows PE executable image");
    if image.len() < 0x40 || !image.starts_with(b"MZ") {
        return Err(bad());
    }
    let pe_offset = usize::try_from(u32::from_le_bytes(
        image.get(0x3c..0x40).ok_or_else(bad)?.try_into().unwrap(),
    ))
    .map_err(|_| bad())?;
    let header_end = pe_offset.checked_add(24).ok_or_else(bad)?;
    let header = image.get(pe_offset..header_end).ok_or_else(bad)?;
    if &header[0..4] != b"PE\0\0" {
        return Err(bad());
    }
    let machine = u16::from_le_bytes(header[4..6].try_into().unwrap());
    let expected_machine = match std::env::consts::ARCH {
        "x86_64" => 0x8664,
        "aarch64" => 0xAA64,
        _ => return Err(bad()),
    };
    if machine != expected_machine {
        return Err(bad());
    }
    let characteristics = u16::from_le_bytes(header[22..24].try_into().unwrap());
    if characteristics & IMAGE_FILE_EXECUTABLE_IMAGE == 0 || characteristics & IMAGE_FILE_DLL != 0 {
        return Err(bad());
    }
    Ok(())
}

fn validate_logical_program_path(path: &str) -> Result<(), String> {
    let Some(tail) = path.strip_prefix('/') else {
        return Err(format!(
            "invalid logical program path `{path}`: must be a normalized absolute path such as `/tools/packer`"
        ));
    };
    let valid = !tail.is_empty()
        && !tail.as_bytes().contains(&0)
        && !tail.contains('\\')
        && tail.split('/').all(|segment| {
            !segment.is_empty()
                && segment != "."
                && segment != ".."
                && (!cfg!(windows) || !segment.contains(':'))
                && matches!(
                    Path::new(segment).components().next(),
                    Some(Component::Normal(_))
                )
        });
    if !valid {
        return Err(format!(
            "invalid logical program path `{path}`: must be a normalized absolute path such as `/tools/packer`"
        ));
    }
    Ok(())
}

fn validate_resource_path(raw: &[u8]) -> Result<&str, &'static str> {
    let text = std::str::from_utf8(raw).map_err(|_| "program path must be UTF-8")?;
    if text.is_empty() || text.starts_with('/') || text.contains('\\') || text.contains('\0') {
        return Err("program resource path must be a normalized relative path");
    }
    for segment in text.split('/') {
        if segment.is_empty()
            || segment == "."
            || segment == ".."
            || (cfg!(windows) && segment.contains(':'))
            || !matches!(
                Path::new(segment).components().next(),
                Some(Component::Normal(_))
            )
        {
            return Err("program resource path contains an invalid segment");
        }
    }
    Ok(text)
}

fn validate_timeout(logical_path: &str, timeout: Option<Duration>) -> Result<u64, String> {
    let millis = timeout
        .map(|duration| duration.as_millis())
        .unwrap_or(u128::from(DEFAULT_RUNTIME_PROGRAM_TIMEOUT_MS));
    u64::try_from(millis)
        .ok()
        .filter(|millis_value| (1..=MAX_RUNTIME_PROGRAM_TIMEOUT_MS).contains(millis_value))
        .ok_or_else(|| {
            format!(
                "program `{logical_path}` timeout is outside the host's 1..{MAX_RUNTIME_PROGRAM_TIMEOUT_MS} millisecond budget"
            )
        })
}

fn relative_scratch_path(validated_relative: &str) -> PathBuf {
    let mut relative = PathBuf::new();
    for segment in validated_relative.split('/') {
        relative.push(segment);
    }
    relative
}

fn safe_relative_scratch_path(raw: &[u8]) -> Result<PathBuf, String> {
    let text = validate_resource_path(raw).map_err(str::to_owned)?;
    Ok(relative_scratch_path(text))
}

// Remove the private work tree strictly through its open capability handle on
// drop so child-created symlinks, junctions, or read-only files cannot redirect
// cleanup outside `work_dir` or strand scratch files.
struct WorkDirCleanup(Option<CapabilityDir>);

impl WorkDirCleanup {
    fn dir(&self) -> &CapabilityDir {
        self.0
            .as_ref()
            .expect("work directory handle remains open until drop")
    }
}

impl Drop for WorkDirCleanup {
    fn drop(&mut self) {
        if let Some(dir) = self.0.take() {
            let _ = dir.remove_open_dir_all();
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LaunchOutcome {
    Exited(u32),
    StartFailed,
    AbnormalExit,
    TimedOut,
}

struct LaunchObservation {
    outcome: LaunchOutcome,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    stdout_truncated: bool,
    stderr_truncated: bool,
    elapsed_ns: u64,
    cpu_ns: u64,
    peak_rss_bytes: u64,
}

fn process_limits(timeout: Duration) -> BoundedProcessLimits {
    // Allow multi-threaded child tools (such as `omega`) enough virtual address
    // space and parallel CPU seconds within the caller's wall-time ceiling.
    let cpu_seconds = timeout.as_secs().clamp(1, 300).saturating_mul(16).max(60);
    BoundedProcessLimits::new(
        cpu_seconds,
        64 << 30,
        256 << 20,
        1024,
        128,
        8 << 30,
        8 << 30,
    )
}

fn stage_read_file(
    file: &mut File,
    display_path: &str,
    work: &CapabilityDir,
    target: &Path,
    bytes_left: &mut usize,
    files_left: &mut usize,
) -> Result<(), String> {
    *files_left = files_left
        .checked_sub(1)
        .ok_or_else(|| "program inputs exceed their staged file count budget".to_owned())?;
    let mut contents = Vec::new();
    let limit = (*bytes_left as u64).saturating_add(1);
    Read::by_ref(file)
        .take(limit)
        .read_to_end(&mut contents)
        .map_err(|error| format!("cannot read program resource `{display_path}`: {error}"))?;
    *bytes_left = bytes_left
        .checked_sub(contents.len())
        .ok_or_else(|| "program inputs exceed their staging budget".to_owned())?;
    if let Some(parent) = target.parent()
        && !parent.as_os_str().is_empty()
    {
        work.create_dir_all(parent)
            .map_err(|error| format!("cannot prepare scratch directory for input: {error}"))?;
    }
    let mut create_options = CapabilityOpenOptions::new();
    create_options
        .write(true)
        .create(true)
        .truncate(true)
        .follow(FollowSymlinks::No);
    let mut staged = work
        .open_with(target, &create_options)
        .map_err(|error| format!("cannot stage program input: {error}"))?;
    staged
        .write_all(&contents)
        .map_err(|error| format!("cannot stage program input: {error}"))?;
    let mut permissions = staged
        .metadata()
        .map_err(|error| format!("cannot inspect staged program input: {error}"))?
        .permissions();
    permissions.set_readonly(true);
    staged
        .set_permissions(permissions)
        .map_err(|error| format!("cannot protect staged program input: {error}"))?;
    Ok(())
}

fn stage_read_directory(
    mappings: &DirectoryMappings,
    guest_dir: &str,
    rel_dir: &str,
    work: &CapabilityDir,
    depth: usize,
    bytes_left: &mut usize,
    files_left: &mut usize,
) -> Result<(), String> {
    if depth > MAX_STAGED_DEPTH {
        return Err(format!(
            "program input directory `{rel_dir}` exceeds maximum nesting depth"
        ));
    }
    let (mapping, relative) = mappings.resolve_entry(guest_dir.as_bytes()).map_err(|error| {
        format!("cannot resolve readable program directory `{rel_dir}` in Product directories: {error}")
    })?;
    let dir = mapping
        .subtree(relative)
        .map_err(|error| format!("cannot open readable program directory `{rel_dir}`: {error}"))?;
    let target_dir = safe_relative_scratch_path(rel_dir.as_bytes())?;
    work.create_dir_all(&target_dir)
        .map_err(|error| format!("cannot prepare scratch directory for `{rel_dir}`: {error}"))?;
    let entries = dir
        .list_entries()
        .map_err(|error| format!("cannot list readable program directory `{rel_dir}`: {error}"))?;
    for (name, is_dir) in entries {
        let child_rel = format!("{rel_dir}/{name}");
        let child_guest = format!("{guest_dir}/{name}");
        if is_dir {
            stage_read_directory(
                mappings,
                &child_guest,
                &child_rel,
                work,
                depth + 1,
                bytes_left,
                files_left,
            )?;
        } else {
            let (file_mapping, file_relative) =
                mappings.resolve_file(child_guest.as_bytes()).map_err(|error| {
                    format!(
                        "cannot resolve readable program resource `{child_rel}` in Product directories: {error}"
                    )
                })?;
            let mut file = file_mapping.open_read(file_relative).map_err(|error| {
                format!("cannot open readable program resource `{child_rel}`: {error}")
            })?;
            let target = safe_relative_scratch_path(child_rel.as_bytes())?;
            stage_read_file(&mut file, &child_rel, work, &target, bytes_left, files_left)?;
        }
    }
    Ok(())
}

fn stage_read_path(
    mappings: &DirectoryMappings,
    raw_path: &[u8],
    work: &CapabilityDir,
    bytes_left: &mut usize,
    files_left: &mut usize,
) -> Result<(), String> {
    let rel_text = validate_resource_path(raw_path).map_err(str::to_owned)?;
    let guest_path = format!("/{rel_text}");
    let (mapping, relative) = mappings.resolve_entry(guest_path.as_bytes()).map_err(|error| {
        format!("cannot resolve readable program resource `{rel_text}` in Product directories: {error}")
    })?;
    let is_dir = mapping.is_directory(relative).map_err(|error| {
        format!("cannot inspect readable program resource `{rel_text}`: {error}")
    })?;
    if is_dir {
        stage_read_directory(
            mappings,
            &guest_path,
            rel_text,
            work,
            0,
            bytes_left,
            files_left,
        )
    } else {
        let mut file = mapping.open_read(relative).map_err(|error| {
            format!("cannot open readable program resource `{rel_text}`: {error}")
        })?;
        let target = relative_scratch_path(rel_text);
        stage_read_file(&mut file, rel_text, work, &target, bytes_left, files_left)
    }
}

fn verify_writable_grant<'a>(
    mappings: &DirectoryMappings,
    raw_path: &'a [u8],
) -> Result<&'a str, String> {
    let rel_text = validate_resource_path(raw_path).map_err(str::to_owned)?;
    let guest_path = format!("/{rel_text}");
    let (mapping, _) = mappings.resolve_file(guest_path.as_bytes()).map_err(|error| {
        format!("cannot resolve writable program resource `{rel_text}` in Product directories: {error}")
    })?;
    if mapping.access() != DirectoryAccess::ReadWrite {
        return Err(format!(
            "writable program resource `{rel_text}` targets a read-only Product directory"
        ));
    }
    Ok(rel_text)
}

fn write_back_outputs(
    mappings: &DirectoryMappings,
    write_paths: &FlatBytePaths,
    work: &CapabilityDir,
) -> Result<(), String> {
    let mut open_options = CapabilityOpenOptions::new();
    open_options
        .read(true)
        .follow(FollowSymlinks::No)
        .nonblock(true);
    let mut budget = MAX_STAGED_BYTES;
    for raw_path in write_paths.iter() {
        let rel_text = validate_resource_path(raw_path).map_err(str::to_owned)?;
        let scratch_relative = relative_scratch_path(rel_text);
        let staged = match work.open_with(&scratch_relative, &open_options) {
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            Err(error) => {
                return Err(format!(
                    "cannot inspect program output `{rel_text}`: {error}"
                ));
            }
            Ok(file) => file,
        };
        let metadata = staged
            .metadata()
            .map_err(|error| format!("cannot inspect program output `{rel_text}`: {error}"))?;
        if !metadata.is_file() {
            return Err(format!(
                "program output `{rel_text}` must be a regular file inside scratch"
            ));
        }
        let mut bytes = Vec::new();
        let limit = (budget as u64).saturating_add(1);
        staged
            .take(limit)
            .read_to_end(&mut bytes)
            .map_err(|error| format!("cannot read staged program output `{rel_text}`: {error}"))?;
        budget = budget
            .checked_sub(bytes.len())
            .ok_or_else(|| "program outputs exceed their staging budget".to_owned())?;
        let guest_path = format!("/{rel_text}");
        let (mapping, relative) =
            mappings
                .resolve_file(guest_path.as_bytes())
                .map_err(|error| {
                    format!("cannot resolve writable program resource `{rel_text}`: {error}")
                })?;
        if mapping.access() != DirectoryAccess::ReadWrite {
            return Err(format!(
                "writable program resource `{rel_text}` targets a read-only Product directory"
            ));
        }
        let mut destination = mapping
            .open_write(relative)
            .map_err(|error| format!("cannot write program output `{rel_text}`: {error}"))?;
        destination
            .write_all(&bytes)
            .map_err(|error| format!("cannot commit program output `{rel_text}`: {error}"))?;
    }
    Ok(())
}

fn resolve_mapped_executable_path(
    logical_path: &str,
    mappings: &DirectoryMappings,
) -> Result<(File, PathBuf), String> {
    let try_resolve =
        |candidate: &str| -> Result<(File, PathBuf), String> {
            let (mapping, relative) =
                mappings.resolve_file(candidate.as_bytes()).map_err(|_| {
                    format!("Product has no ProgramLaunch grant for logical path `{logical_path}`")
                })?;
            mapping.resolve_regular_file_path(relative).map_err(|error| {
            format!("Product has no ProgramLaunch grant for logical path `{logical_path}`: {error}")
        })
        };
    #[cfg(not(windows))]
    {
        try_resolve(logical_path)
    }
    #[cfg(windows)]
    {
        match try_resolve(logical_path) {
            Ok(resolved) => Ok(resolved),
            Err(first_error) => {
                let has_exe_suffix = logical_path.len() >= 4
                    && logical_path[logical_path.len() - 4..].eq_ignore_ascii_case(".exe");
                if !has_exe_suffix {
                    let windows_candidate = format!("{logical_path}.exe");
                    if let Ok(resolved) = try_resolve(&windows_candidate) {
                        return Ok(resolved);
                    }
                }
                Err(first_error)
            }
        }
    }
}

fn resolve_mapped_executable_grant(
    logical_path: &str,
    mapped_directories: Option<&DirectoryMappings>,
) -> Result<RuntimeProgramGrant, String> {
    validate_logical_program_path(logical_path).map_err(|why| {
        format!("Product has no ProgramLaunch grant for logical path `{logical_path}`: {why}")
    })?;
    let mappings = mapped_directories.ok_or_else(|| {
        format!("Product has no ProgramLaunch grant for logical path `{logical_path}`")
    })?;
    let (file, canonical_path) = resolve_mapped_executable_path(logical_path, mappings)?;
    RuntimeProgramGrant::pin_open_file(
        logical_path.to_owned(),
        file,
        canonical_path,
        std::iter::empty::<&[u8]>(),
        std::iter::empty::<&[u8]>(),
        DEFAULT_RUNTIME_PROGRAM_TIMEOUT_MS,
        MAX_RUNTIME_PROGRAM_TIMEOUT_MS,
    )
}

struct MountedLinksCleanup(Vec<Arc<Path>>);

impl Drop for MountedLinksCleanup {
    fn drop(&mut self) {
        for link_path in self.0.drain(..).rev() {
            #[cfg(windows)]
            let _ = fs::remove_dir(&link_path);
            #[cfg(unix)]
            let _ = fs::remove_file(&link_path);
        }
    }
}

#[cfg(windows)]
fn strip_windows_verbatim_prefix(path: &Path) -> PathBuf {
    let text = path.to_string_lossy();
    if let Some(stripped) = text.strip_prefix(r"\\?\")
        && !stripped.starts_with(r"UNC\")
    {
        return PathBuf::from(stripped);
    }
    path.to_path_buf()
}

fn link_mapped_directory(link_path: &Path, host_target: &Path) -> Result<(), String> {
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(host_target, link_path).map_err(|error| {
            format!(
                "cannot expose mapped directory `{}`: {error}",
                link_path.display()
            )
        })
    }
    #[cfg(windows)]
    {
        let clean_link = strip_windows_verbatim_prefix(link_path);
        let clean_target = strip_windows_verbatim_prefix(host_target);
        let output = Command::new("cmd")
            .args(["/C", "mklink", "/J"])
            .arg(&clean_link)
            .arg(&clean_target)
            .output()
            .map_err(|error| {
                format!(
                    "cannot expose mapped directory `{}`: {error}",
                    link_path.display()
                )
            })?;
        if !output.status.success() {
            return Err(format!(
                "cannot expose mapped directory `{}`: {}",
                link_path.display(),
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
        Ok(())
    }
}

fn single_root_mapping(mappings: &DirectoryMappings) -> Option<&Path> {
    let mut entries = mappings.entries();
    let (guest_path, mapping) = entries.next()?;
    if guest_path == "/" && entries.next().is_none() {
        Some(mapping.backing().host_root())
    } else {
        None
    }
}

fn expose_mapped_directories_in_work_dir(
    mappings: &DirectoryMappings,
    work_dir: &Path,
    links: &mut MountedLinksCleanup,
) -> Result<(), String> {
    for (guest_path, mapping) in mappings.entries() {
        let Some(relative_guest) = guest_path.strip_prefix('/') else {
            continue;
        };
        if relative_guest.is_empty() {
            continue;
        }
        let target_in_work = work_dir.join(relative_scratch_path(relative_guest));
        if mappings.descendants(guest_path).next().is_some() {
            fs::create_dir_all(&target_in_work).map_err(|error| {
                format!("cannot prepare mapped parent directory `{guest_path}`: {error}")
            })?;
            continue;
        }
        if let Some(parent) = target_in_work.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent).map_err(|error| {
                format!("cannot prepare mapped parent directory `{guest_path}`: {error}")
            })?;
        }
        link_mapped_directory(&target_in_work, mapping.backing().host_root())?;
        links.0.push(Arc::from(target_in_work));
    }
    Ok(())
}

struct LaunchEnvironmentOptions<'a> {
    env_overrides: &'a [&'a [u8]],
    working_directory: Option<&'a str>,
    clear_ambient_env: bool,
}

impl Default for LaunchEnvironmentOptions<'_> {
    fn default() -> Self {
        Self {
            env_overrides: &[],
            working_directory: None,
            clear_ambient_env: true,
        }
    }
}

fn parse_env_overrides<'a>(
    raw_overrides: &'a [&'a [u8]],
) -> Result<Option<Vec<(&'a str, &'a str)>>, String> {
    if raw_overrides.len() > MAX_ENV_OVERRIDES {
        return Ok(None);
    }
    let mut parsed = Vec::with_capacity(raw_overrides.len());
    let mut bytes_left = MAX_ENV_BYTES;
    for entry in raw_overrides {
        let Some(remaining) = bytes_left.checked_sub(entry.len()) else {
            return Ok(None);
        };
        bytes_left = remaining;
        let Ok(text) = std::str::from_utf8(entry) else {
            return Ok(None);
        };
        if text.contains('\0') {
            return Ok(None);
        }
        let Some((key, value)) = text.split_once('=') else {
            return Ok(None);
        };
        if key.is_empty() {
            return Ok(None);
        }
        if key.eq_ignore_ascii_case("OMEGA_ARTIFACT_STORE_BASE") {
            return Err(
                "ProgramLauncher env_overrides cannot override host-controlled OMEGA_ARTIFACT_STORE_BASE"
                    .to_owned(),
            );
        }
        parsed.push((key, value));
    }
    Ok(Some(parsed))
}

fn resolve_mapped_working_directory(
    logical_cwd: &str,
    mappings: &DirectoryMappings,
) -> Result<Option<PathBuf>, String> {
    if !logical_cwd.starts_with('/') || logical_cwd.contains('\0') || logical_cwd.contains('\\') {
        return Err(format!(
            "ProgramLauncher working_directory `{logical_cwd}` must be a canonical logical path"
        ));
    }
    let (mapping, relative) = mappings
        .resolve_entry(logical_cwd.as_bytes())
        .map_err(|_| {
            format!("Product has no mapped directory grant for working_directory `{logical_cwd}`")
        })?;
    let host_root = fs::canonicalize(mapping.backing().host_root()).map_err(|error| {
        format!("cannot resolve mapped directory root for `{logical_cwd}`: {error}")
    })?;
    let candidate = if relative.is_empty() {
        host_root.clone()
    } else {
        let rel_str = std::str::from_utf8(relative)
            .map_err(|_| format!("working_directory `{logical_cwd}` is not valid UTF-8"))?;
        host_root.join(relative_scratch_path(rel_str))
    };
    let Ok(canonical_cwd) = fs::canonicalize(&candidate) else {
        return Ok(None);
    };
    if !canonical_cwd.starts_with(&host_root) {
        return Err(format!(
            "working_directory `{logical_cwd}` escapes its mapped Product directory"
        ));
    }
    if !canonical_cwd.is_dir() {
        return Ok(None);
    }
    Ok(Some(canonical_cwd))
}

fn execute_grant(
    grant: &RuntimeProgramGrant,
    arguments: &[&[u8]],
    environment: LaunchEnvironmentOptions<'_>,
    call_timeout_ms: u64,
    stdout_cap: usize,
    stderr_cap: usize,
    mapped_directories: Option<&DirectoryMappings>,
) -> Result<LaunchObservation, String> {
    let mut arg_strings = Vec::with_capacity(arguments.len());
    for argument in arguments {
        let Ok(text) = std::str::from_utf8(argument) else {
            return Ok(start_failed());
        };
        if text.contains('\0') {
            return Ok(start_failed());
        }
        arg_strings.push(text);
    }
    let Some(env_pairs) = parse_env_overrides(environment.env_overrides)? else {
        return Ok(start_failed());
    };

    grant.verify_pinned_before_launch()?;

    let effective_ms = if call_timeout_ms == 0 {
        grant.default_timeout_ms
    } else {
        call_timeout_ms.min(grant.max_timeout_ms)
    };
    let timeout = Duration::from_millis(effective_ms);

    let has_explicit_file_grants = !grant.read_paths.is_empty() || !grant.write_paths.is_empty();
    let requested_cwd = environment.working_directory.filter(|cwd| !cwd.is_empty());
    let direct_root_dir = if !has_explicit_file_grants {
        mapped_directories.and_then(single_root_mapping)
    } else {
        None
    };

    let _scratch;
    let work;
    let mut mounted_links = MountedLinksCleanup(Vec::new());
    let child_working_dir: PathBuf;

    if let Some(logical_cwd) = requested_cwd
        && !has_explicit_file_grants
    {
        let mappings = mapped_directories.ok_or_else(|| {
            format!("Product has no mapped directory grant for working_directory `{logical_cwd}`")
        })?;
        let Some(resolved) = resolve_mapped_working_directory(logical_cwd, mappings)? else {
            return Ok(start_failed());
        };
        _scratch = None;
        work = None;
        child_working_dir = resolved;
    } else if let Some(root_host_path) = direct_root_dir {
        _scratch = None;
        work = None;
        child_working_dir = root_host_path.to_path_buf();
    } else {
        let scratch = TemporaryDirectory::create("run-program", false)
            .map_err(|error| format!("cannot create private scratch directory: {error}"))?;
        let work_dir = scratch.path().join("work");
        fs::create_dir(&work_dir)
            .map_err(|error| format!("cannot create private scratch work directory: {error}"))?;
        let work_cleanup = WorkDirCleanup(Some(
            CapabilityDir::open_ambient_dir(&work_dir, ambient_authority())
                .map_err(|error| format!("cannot open private scratch work directory: {error}"))?,
        ));

        if has_explicit_file_grants {
            let mut bytes_left = MAX_STAGED_BYTES;
            let mut files_left = MAX_STAGED_FILES;
            let mappings = mapped_directories.ok_or_else(|| {
                format!(
                    "program `{}` requires mapped Product directories for its read/write grants",
                    grant.logical_path
                )
            })?;
            for read_path in grant.read_paths.iter() {
                stage_read_path(
                    mappings,
                    read_path,
                    work_cleanup.dir(),
                    &mut bytes_left,
                    &mut files_left,
                )?;
            }
            for write_path in grant.write_paths.iter() {
                let rel_text = verify_writable_grant(mappings, write_path)?;
                let target = relative_scratch_path(rel_text);
                if let Some(parent) = target.parent()
                    && !parent.as_os_str().is_empty()
                {
                    work_cleanup.dir().create_dir_all(parent).map_err(|error| {
                        format!("cannot prepare scratch directory for output: {error}")
                    })?;
                }
            }
        } else if let Some(mappings) = mapped_directories {
            expose_mapped_directories_in_work_dir(mappings, &work_dir, &mut mounted_links)?;
        }

        if let Some(logical_cwd) = requested_cwd {
            if !logical_cwd.starts_with('/')
                || logical_cwd.contains('\0')
                || logical_cwd.contains('\\')
            {
                return Err(format!(
                    "ProgramLauncher working_directory `{logical_cwd}` must be a canonical logical path"
                ));
            }
            let relative = logical_cwd.trim_start_matches('/');
            if relative
                .split('/')
                .any(|part| part == ".." || part == "." || part.is_empty())
                && !relative.is_empty()
            {
                return Err(format!(
                    "ProgramLauncher working_directory `{logical_cwd}` contains an invalid path segment"
                ));
            }
            let canonical_work = fs::canonicalize(&work_dir)
                .map_err(|e| format!("cannot canonicalize private scratch directory: {e}"))?;
            let candidate = if relative.is_empty() {
                canonical_work.clone()
            } else {
                canonical_work.join(relative_scratch_path(relative))
            };
            let Ok(canonical_cwd) = fs::canonicalize(&candidate) else {
                return Ok(start_failed());
            };
            if !canonical_cwd.starts_with(&canonical_work) {
                return Err(format!(
                    "working_directory `{logical_cwd}` escapes private scratch directory"
                ));
            }
            if !canonical_cwd.is_dir() {
                return Ok(start_failed());
            }
            child_working_dir = canonical_cwd;
        } else {
            child_working_dir = work_dir;
        }
        work = Some(work_cleanup);
        _scratch = Some(scratch);
    }

    let mut command = Command::new(&*grant.canonical_path);
    command.args(&arg_strings).current_dir(&child_working_dir);
    if environment.clear_ambient_env {
        command.env_clear();
    } else {
        command.env_remove("OMEGA_ARTIFACT_STORE_BASE");
    }
    for (key, value) in env_pairs {
        command.env(key, value);
    }
    if let Some(store_base) = &grant.artifact_store_base {
        command.env("OMEGA_ARTIFACT_STORE_BASE", store_base.as_ref());
    } else if let Some(host_store_base) = std::env::var_os("OMEGA_ARTIFACT_STORE_BASE")
        && let Ok(canonical_store) = fs::canonicalize(&host_store_base)
        && canonical_store.is_dir()
    {
        command.env("OMEGA_ARTIFACT_STORE_BASE", canonical_store);
    }
    let Ok(mut prepared) =
        BoundedProcessPrepared::new(command, process_limits(timeout), "runtime ProgramLauncher")
    else {
        return Ok(start_failed());
    };
    prepared.observe_abnormal_exit();

    let cleanup_timeout = Duration::from_millis(250);
    let capture_limits = BoundedCaptureLimits::new(
        stdout_cap,
        stderr_cap,
        timeout,
        cleanup_timeout,
        Duration::from_millis(2),
    );
    let drain_ceiling = (stdout_cap as u64)
        .saturating_add(stderr_cap as u64)
        .max(MAX_CAPTURE_DRAIN_BYTES);
    let result = run_bounded_process_truncating(
        prepared,
        BoundedProcessInput::Null,
        capture_limits,
        BoundedCaptureBudget::new(drain_ceiling),
    );

    // Always unlink exposed directory junctions/symlinks before writing back or
    // cleaning up `work`.
    drop(mounted_links);

    match result {
        Ok(output) => {
            let outcome =
                if !output.limits_reached.is_empty() || output.status.abnormal_termination() {
                    LaunchOutcome::AbnormalExit
                } else if let Some(code) = output.status.code_u32() {
                    LaunchOutcome::Exited(code)
                } else {
                    LaunchOutcome::AbnormalExit
                };

            if !grant.write_paths.is_empty()
                && let Some(mappings) = mapped_directories
                && let Some(work_cleanup) = work.as_ref()
            {
                write_back_outputs(mappings, &grant.write_paths, work_cleanup.dir())?;
            }

            let elapsed_ns = u64::try_from(output.elapsed.as_nanos()).unwrap_or(u64::MAX);
            let cpu_ns = output.resource_usage.as_ref().map_or(0, |usage| {
                usage
                    .user_cpu_ns
                    .unwrap_or(0)
                    .saturating_add(usage.system_cpu_ns.unwrap_or(0))
            });
            let peak_rss_bytes = output
                .resource_usage
                .as_ref()
                .and_then(|usage| usage.peak_resident_bytes)
                .unwrap_or(0);

            Ok(LaunchObservation {
                outcome,
                stdout: output.stdout,
                stderr: output.stderr,
                stdout_truncated: output.stdout_truncated,
                stderr_truncated: output.stderr_truncated,
                elapsed_ns,
                cpu_ns,
                peak_rss_bytes,
            })
        }
        Err(BoundedProcessRunError::TimedOut { .. }) => Ok(LaunchObservation {
            outcome: LaunchOutcome::TimedOut,
            stdout: Vec::new(),
            stderr: Vec::new(),
            stdout_truncated: false,
            stderr_truncated: false,
            elapsed_ns: effective_ms.saturating_mul(1_000_000),
            cpu_ns: 0,
            peak_rss_bytes: 0,
        }),
        Err(BoundedProcessRunError::Spawn(_)) => Ok(start_failed()),
        Err(BoundedProcessRunError::AggregateOutputOverflow { .. }) => Ok(LaunchObservation {
            outcome: LaunchOutcome::AbnormalExit,
            stdout: Vec::new(),
            stderr: Vec::new(),
            stdout_truncated: true,
            stderr_truncated: true,
            elapsed_ns: 0,
            cpu_ns: 0,
            peak_rss_bytes: 0,
        }),
        Err(error) => Err(error.to_string()),
    }
}

fn start_failed() -> LaunchObservation {
    LaunchObservation {
        outcome: LaunchOutcome::StartFailed,
        stdout: Vec::new(),
        stderr: Vec::new(),
        stdout_truncated: false,
        stderr_truncated: false,
        elapsed_ns: 0,
        cpu_ns: 0,
        peak_rss_bytes: 0,
    }
}

fn read_borrowed_byte_views(
    storage: &[TerminalBoundaryStorageBuffer],
    expected_argument_index: usize,
) -> Result<Option<Vec<&[u8]>>, TerminalEffectRejection> {
    let mut matching = storage.iter().filter_map(|buffer| match buffer {
        TerminalBoundaryStorageBuffer::Structural(argument)
            if argument.argument_index() == expected_argument_index =>
        {
            Some(argument)
        }
        TerminalBoundaryStorageBuffer::Structural(_)
        | TerminalBoundaryStorageBuffer::Scalar(_)
        | TerminalBoundaryStorageBuffer::ByteView(_) => None,
    });
    let (Some(argument), None) = (matching.next(), matching.next()) else {
        return Err(TerminalEffectRejection::new(
            "launcher argument requires one shared byte-view array",
        ));
    };
    if argument.access() != StructuralAccess::SharedBorrow {
        return Err(TerminalEffectRejection::new(
            "launcher argument array lost its borrowed access",
        ));
    }
    let [outer] = argument.values() else {
        return Err(TerminalEffectRejection::new(
            "launcher argument array has no retained backing",
        ));
    };
    let TerminalStorageContents::Elements { length, values } = &outer.contents else {
        return Err(TerminalEffectRejection::new(
            "launcher argument array has no element view",
        ));
    };
    if !outer.path.is_empty() || *length != values.len() {
        return Err(TerminalEffectRejection::new(
            "launcher argument array lost its checked extent",
        ));
    }
    if *length > MAX_ARGUMENTS {
        return Ok(None);
    }
    let mut items = Vec::with_capacity(*length);
    let mut bytes_left = MAX_ARGUMENT_BYTES;
    for (index, value) in values.iter().enumerate() {
        let TerminalStorageContents::Bytes(bytes) = &value.contents else {
            return Err(TerminalEffectRejection::new(
                "launcher argument element requires a byte view",
            ));
        };
        if value.path.as_slice() != [PathSegment::FixedIndex(index as u64)] {
            return Err(TerminalEffectRejection::new(
                "launcher argument element lost its array position",
            ));
        }
        let Some(remaining) = bytes_left.checked_sub(bytes.len()) else {
            return Ok(None);
        };
        bytes_left = remaining;
        items.push(bytes.as_ref());
    }
    Ok(Some(items))
}

fn u32_scalar(value: u32) -> Result<TerminalScalarValue, TerminalEffectRejection> {
    let scalar_type = IntegerType::new(IntegerSign::Unsigned, 32)
        .map_err(|_| TerminalEffectRejection::new("failed to construct u32 scalar type"))?;
    Ok(TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Unsigned(u128::from(value)),
    })
}

fn u64_scalar(value: u64) -> Result<TerminalScalarValue, TerminalEffectRejection> {
    let scalar_type = IntegerType::new(IntegerSign::Unsigned, 64)
        .map_err(|_| TerminalEffectRejection::new("failed to construct u64 scalar type"))?;
    Ok(TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Unsigned(u128::from(value)),
    })
}

fn scalar_storage(
    path: Vec<PathSegment>,
    value: TerminalScalarValue,
) -> TerminalBoundaryStorageValue {
    let stored_scalar = value.scalar_type();
    TerminalBoundaryStorageValue {
        path,
        contents: TerminalStorageContents::Scalar {
            value,
            stored_scalar,
        },
    }
}

fn encode_run_result(
    shape: RunResultShape,
    outcome: LaunchOutcome,
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let (case, fields) = match outcome {
        LaunchOutcome::StartFailed => (shape.start_failed, vec![]),
        LaunchOutcome::AbnormalExit => (shape.abnormal_exit, vec![]),
        LaunchOutcome::TimedOut => (shape.timed_out, vec![]),
        LaunchOutcome::Exited(code) => (
            shape.exited,
            vec![(
                vec![PathSegment::Field(shape.exited_status)],
                u32_scalar(code)?,
            )],
        ),
    };
    Ok(TerminalEffectResult::Aggregate(
        TerminalAggregateValue::from_scalars(shape.structural_type, Some(case), fields),
    ))
}

fn encode_captured_result(
    shape: CapturedRunResultShape,
    observation: &LaunchObservation,
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let outcome_case = match observation.outcome {
        LaunchOutcome::Exited(_) => shape.outcome_shape.exited,
        LaunchOutcome::StartFailed => shape.outcome_shape.start_failed,
        LaunchOutcome::AbnormalExit => shape.outcome_shape.abnormal_exit,
        LaunchOutcome::TimedOut => shape.outcome_shape.timed_out,
    };
    let mut fields = Vec::with_capacity(9);
    fields.push(TerminalBoundaryStorageValue {
        path: vec![PathSegment::Field(shape.outcome_field)],
        contents: TerminalStorageContents::Case(outcome_case),
    });
    if let LaunchOutcome::Exited(code) = observation.outcome {
        fields.push(scalar_storage(
            vec![
                PathSegment::Field(shape.outcome_field),
                PathSegment::Case(shape.outcome_shape.exited),
                PathSegment::Field(shape.outcome_shape.exited_status),
            ],
            u32_scalar(code)?,
        ));
    }
    fields.push(scalar_storage(
        vec![PathSegment::Field(shape.stdout_len)],
        u64_scalar(observation.stdout.len() as u64)?,
    ));
    fields.push(scalar_storage(
        vec![PathSegment::Field(shape.stderr_len)],
        u64_scalar(observation.stderr.len() as u64)?,
    ));
    fields.push(scalar_storage(
        vec![PathSegment::Field(shape.stdout_truncated)],
        TerminalScalarValue::Boolean(observation.stdout_truncated),
    ));
    fields.push(scalar_storage(
        vec![PathSegment::Field(shape.stderr_truncated)],
        TerminalScalarValue::Boolean(observation.stderr_truncated),
    ));
    fields.push(scalar_storage(
        vec![PathSegment::Field(shape.elapsed_ns)],
        u64_scalar(observation.elapsed_ns)?,
    ));
    fields.push(scalar_storage(
        vec![PathSegment::Field(shape.cpu_ns)],
        u64_scalar(observation.cpu_ns)?,
    ));
    fields.push(scalar_storage(
        vec![PathSegment::Field(shape.peak_rss_bytes)],
        u64_scalar(observation.peak_rss_bytes)?,
    ));
    Ok(TerminalEffectResult::Aggregate(TerminalAggregateValue {
        structural_type: shape.structural_type,
        result_case: None,
        fields,
    }))
}

pub(super) struct ProgramLauncherImport {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    shape: HostedProgramLauncherShape,
    u64_type: IntegerType,
    table: RuntimeProgramLaunchTable,
    mapped_directories: Option<DirectoryMappings>,
}

impl ProgramLauncherImport {
    pub(super) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        delegation: &TerminalProgramLaunchDelegation,
        mapped_directories: Option<&DirectoryMappings>,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(shape) =
            terminal_semantics::hosted_program_launcher(program.module(), declaration)
        else {
            return Ok(None);
        };
        let TerminalProgramLaunchDelegation::Granted(table) = delegation else {
            return Err(TerminalRuntimeError::missing(
                "runtime-program-launch",
                "program reaches `ProgramLaunch` without `--run-allow ProgramLaunch`",
            ));
        };
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| {
            TerminalRuntimeError::InvalidProvision("ProgramLauncher lost its u64 scalar carrier")
        })?;
        let signature = TerminalImportSignature::from(declaration);
        match shape {
            HostedProgramLauncherShape::LaunchProgram(_)
            | HostedProgramLauncherShape::LaunchCaptured(_) => {
                if signature.scalar_parameters != [ScalarType::Integer(u64_type)] {
                    return Err(TerminalRuntimeError::InvalidProvision(
                        "ProgramLauncher timeout parameter must be u64",
                    ));
                }
            }
            HostedProgramLauncherShape::LaunchCapturedWithEnv(_) => {
                let valid = matches!(
                    signature.scalar_parameters.as_slice(),
                    [
                        ScalarType::Boolean
                            | ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                        timeout
                    ] if *timeout == ScalarType::Integer(u64_type)
                );
                if !valid {
                    return Err(TerminalRuntimeError::InvalidProvision(
                        "ProgramLauncher launch_captured_with_env scalar parameters must be (bool8, u64)",
                    ));
                }
            }
        }
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            shape,
            u64_type,
            table: table.clone(),
            mapped_directories: mapped_directories.cloned(),
        }))
    }
}

import_signature_via_clone!(ProgramLauncherImport, contained: |_adapter| true);

impl TerminalEffectHandler for ProgramLauncherImport {
    fn storage_requirements(
        &self,
        boundary: BoundaryMachineId,
        _arguments: &[TerminalScalarValue],
    ) -> TerminalCallStorageRequirements<'_> {
        let arguments: &'static [usize] = if boundary != self.boundary {
            &[]
        } else {
            match self.shape {
                HostedProgramLauncherShape::LaunchProgram(_)
                | HostedProgramLauncherShape::LaunchCaptured(_) => &[1],
                HostedProgramLauncherShape::LaunchCapturedWithEnv(_) => &[1, 2],
            }
        };
        TerminalCallStorageRequirements {
            original: false,
            arguments,
        }
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (byte_buffers, storage_buffers) = memory.into_buffers()?;
        let invalid =
            super::refusal("ProgramLauncher arguments do not match its declared signature");
        let call = super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || call.structural_arguments.len() != self.signature.structural_parameters.len()
            || call.byte_sequence_arguments.len() != call.structural_arguments.len()
        {
            return Err(invalid());
        }
        let (clear_ambient_env, call_timeout_ms) = match self.shape {
            HostedProgramLauncherShape::LaunchProgram(_)
            | HostedProgramLauncherShape::LaunchCaptured(_) => {
                let [
                    TerminalScalarValue::Integer {
                        scalar_type,
                        value: IntegerValue::Unsigned(raw_timeout),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *scalar_type != self.u64_type {
                    return Err(invalid());
                }
                (true, u64::try_from(*raw_timeout).map_err(|_| invalid())?)
            }
            HostedProgramLauncherShape::LaunchCapturedWithEnv(_) => {
                let [
                    clear_val,
                    TerminalScalarValue::Integer {
                        scalar_type,
                        value: IntegerValue::Unsigned(raw_timeout),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                let clear_env = match *clear_val {
                    TerminalScalarValue::BooleanBits(
                        value,
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ) => value,
                    TerminalScalarValue::BooleanBits(_, _)
                    | TerminalScalarValue::Integer { .. }
                    | TerminalScalarValue::WideInteger { .. }
                    | TerminalScalarValue::HostAddress { .. }
                    | TerminalScalarValue::IeeeFloat { .. }
                    | TerminalScalarValue::UndeterminedNaN(_)
                    | TerminalScalarValue::Callable { .. } => return Err(invalid()),
                };
                if *scalar_type != self.u64_type {
                    return Err(invalid());
                }
                (
                    clear_env,
                    u64::try_from(*raw_timeout).map_err(|_| invalid())?,
                )
            }
        };
        let Some(Some(path_bytes)) = call.byte_sequence_arguments.first() else {
            return Err(invalid());
        };
        let logical_path = std::str::from_utf8(path_bytes).map_err(|_| {
            TerminalEffectRejection::new(
                "Product has no ProgramLaunch grant for non-UTF-8 logical path",
            )
        })?;
        let dynamic_grant;
        let grant = match self.table.get(logical_path) {
            Some(pinned) => pinned,
            None => {
                dynamic_grant =
                    resolve_mapped_executable_grant(logical_path, self.mapped_directories.as_ref())
                        .map_err(TerminalEffectRejection::new)?;
                &dynamic_grant
            }
        };
        let arguments = read_borrowed_byte_views(storage_buffers, 1)?;

        match self.shape {
            HostedProgramLauncherShape::LaunchProgram(run_shape) => {
                if !byte_buffers.is_empty() {
                    return Err(invalid());
                }
                let Some(arguments) = arguments else {
                    return encode_run_result(run_shape, LaunchOutcome::StartFailed);
                };
                let observation = execute_grant(
                    grant,
                    &arguments,
                    LaunchEnvironmentOptions::default(),
                    call_timeout_ms,
                    0,
                    0,
                    self.mapped_directories.as_ref(),
                )
                .map_err(TerminalEffectRejection::new)?;
                encode_run_result(run_shape, observation.outcome)
            }
            HostedProgramLauncherShape::LaunchCaptured(captured_shape) => {
                if byte_buffers.len() != 2 {
                    return Err(invalid());
                }
                let (mut stdout_slot, mut stderr_slot) = (None, None);
                for (buffer_index, buffer) in byte_buffers.iter().enumerate() {
                    match buffer.argument_index() {
                        2 => {
                            if stdout_slot.replace(buffer_index).is_some() {
                                return Err(invalid());
                            }
                        }
                        3 => {
                            if stderr_slot.replace(buffer_index).is_some() {
                                return Err(invalid());
                            }
                        }
                        _ => return Err(invalid()),
                    }
                }
                let (Some(stdout_index), Some(stderr_index)) = (stdout_slot, stderr_slot) else {
                    return Err(invalid());
                };
                let stdout_cap = byte_buffers[stdout_index].bytes().len();
                let stderr_cap = byte_buffers[stderr_index].bytes().len();
                let Some(arguments) = arguments else {
                    return encode_captured_result(captured_shape, &start_failed());
                };
                let observation = execute_grant(
                    grant,
                    &arguments,
                    LaunchEnvironmentOptions::default(),
                    call_timeout_ms,
                    stdout_cap,
                    stderr_cap,
                    self.mapped_directories.as_ref(),
                )
                .map_err(TerminalEffectRejection::new)?;
                if observation.stdout.len() > stdout_cap || observation.stderr.len() > stderr_cap {
                    return Err(TerminalEffectRejection::new(
                        "captured program output exceeded guest buffer capacity",
                    ));
                }
                byte_buffers[stdout_index].bytes_mut()[..observation.stdout.len()]
                    .copy_from_slice(&observation.stdout);
                byte_buffers[stderr_index].bytes_mut()[..observation.stderr.len()]
                    .copy_from_slice(&observation.stderr);
                encode_captured_result(captured_shape, &observation)
            }
            HostedProgramLauncherShape::LaunchCapturedWithEnv(captured_shape) => {
                if byte_buffers.len() != 2 {
                    return Err(invalid());
                }
                let env_overrides = read_borrowed_byte_views(storage_buffers, 2)?;
                let Some(Some(cwd_bytes)) = call.byte_sequence_arguments.get(3) else {
                    return Err(invalid());
                };
                let working_directory = std::str::from_utf8(cwd_bytes).map_err(|_| {
                    TerminalEffectRejection::new(
                        "ProgramLauncher working_directory must be valid UTF-8",
                    )
                })?;
                let (mut stdout_slot, mut stderr_slot) = (None, None);
                for (idx, buffer) in byte_buffers.iter().enumerate() {
                    match buffer.argument_index() {
                        4 => {
                            if stdout_slot.replace(idx).is_some() {
                                return Err(invalid());
                            }
                        }
                        5 => {
                            if stderr_slot.replace(idx).is_some() {
                                return Err(invalid());
                            }
                        }
                        _ => return Err(invalid()),
                    }
                }
                let (Some(stdout_idx), Some(stderr_idx)) = (stdout_slot, stderr_slot) else {
                    return Err(invalid());
                };
                let stdout_cap = byte_buffers[stdout_idx].bytes().len();
                let stderr_cap = byte_buffers[stderr_idx].bytes().len();
                let (Some(arguments), Some(env_overrides)) = (arguments, env_overrides) else {
                    return encode_captured_result(captured_shape, &start_failed());
                };
                let observation = execute_grant(
                    grant,
                    &arguments,
                    LaunchEnvironmentOptions {
                        env_overrides: &env_overrides,
                        working_directory: (!working_directory.is_empty())
                            .then_some(working_directory),
                        clear_ambient_env,
                    },
                    call_timeout_ms,
                    stdout_cap,
                    stderr_cap,
                    self.mapped_directories.as_ref(),
                )
                .map_err(TerminalEffectRejection::new)?;
                if observation.stdout.len() > stdout_cap || observation.stderr.len() > stderr_cap {
                    return Err(TerminalEffectRejection::new(
                        "captured program output exceeded guest buffer capacity",
                    ));
                }
                byte_buffers[stdout_idx].bytes_mut()[..observation.stdout.len()]
                    .copy_from_slice(&observation.stdout);
                byte_buffers[stderr_idx].bytes_mut()[..observation.stderr.len()]
                    .copy_from_slice(&observation.stderr);
                encode_captured_result(captured_shape, &observation)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pinning_rejects_non_executable_and_detects_post_pin_tampering() {
        let dir = TemporaryDirectory::create("pin-tamper", false).unwrap();
        let script = dir.path().join("not_a_binary.sh");
        fs::write(&script, b"#!/bin/sh\necho hi\n").unwrap();
        assert!(
            RuntimeProgramGrant::pin(
                "/tools/script".to_owned(),
                &script,
                std::iter::empty::<&[u8]>(),
                std::iter::empty::<&[u8]>(),
                None,
            )
            .is_err(),
            "non-native executable script must be refused at grant creation"
        );

        let self_exe = std::env::current_exe().unwrap();
        let copy = dir
            .path()
            .join(if cfg!(windows) { "tool.exe" } else { "tool" });
        fs::copy(&self_exe, &copy).unwrap();

        let grant = RuntimeProgramGrant::pin(
            "/tools/self".to_owned(),
            &copy,
            std::iter::empty::<&[u8]>(),
            std::iter::empty::<&[u8]>(),
            None,
        )
        .unwrap();
        grant.verify_pinned_before_launch().unwrap();

        let mut bytes = fs::read(&copy).unwrap();
        bytes.push(0x42);
        fs::write(&copy, bytes).unwrap();
        let err = grant
            .verify_pinned_before_launch()
            .expect_err("modified binary must fail pre-launch pin verification");
        assert!(
            err.contains("changed content after grant creation"),
            "{err}"
        );
    }

    #[test]
    fn flat_byte_paths_sort_deduplicate_and_validate() {
        let empty =
            FlatBytePaths::from_validated_paths("/tools/app", std::iter::empty::<&[u8]>()).unwrap();
        assert!(empty.is_empty());
        assert_eq!(empty.iter().count(), 0);

        let sorted = FlatBytePaths::from_validated_paths(
            "/tools/app",
            [b"a/one".as_slice(), b"b/two".as_slice()],
        )
        .unwrap();
        assert!(!sorted.is_empty());
        let sorted_entries: Vec<&[u8]> = sorted.iter().collect();
        assert_eq!(sorted_entries, vec![b"a/one".as_slice(), b"b/two"]);

        let reordered = FlatBytePaths::from_validated_paths(
            "/tools/app",
            [
                b"z/last".as_slice(),
                b"a/first".as_slice(),
                b"m/mid".as_slice(),
            ],
        )
        .unwrap();
        let reordered_entries: Vec<&[u8]> = reordered.iter().collect();
        assert_eq!(
            reordered_entries,
            vec![b"a/first".as_slice(), b"m/mid", b"z/last"]
        );

        let duplicate_error = FlatBytePaths::from_validated_paths(
            "/tools/app",
            [
                b"b/two".as_slice(),
                b"a/one".as_slice(),
                b"b/two".as_slice(),
            ],
        )
        .expect_err("duplicate paths must be rejected");
        assert!(
            duplicate_error.contains("duplicate resource"),
            "{duplicate_error}"
        );

        let invalid_error =
            FlatBytePaths::from_validated_paths("/tools/app", [b"../escape".as_slice()])
                .expect_err("invalid logical resource path must be rejected");
        assert!(
            invalid_error.contains("invalid logical resource path"),
            "{invalid_error}"
        );
    }

    #[test]
    fn mapped_directory_launch_resolution_accepts_executables_and_refuses_scripts_and_escapes() {
        let dir = TemporaryDirectory::create("mapped-launch", false).unwrap();
        let mount_root = dir.path().join("mount");
        let outside = dir.path().join("outside");
        fs::create_dir(&mount_root).unwrap();
        fs::create_dir(&outside).unwrap();

        let self_exe = std::env::current_exe().unwrap();
        let bin_name = if cfg!(windows) { "tool.exe" } else { "tool" };
        let inside_bin = mount_root.join(bin_name);
        let outside_bin = outside.join(bin_name);
        fs::copy(&self_exe, &inside_bin).unwrap();
        fs::copy(&self_exe, &outside_bin).unwrap();
        fs::write(mount_root.join("script.sh"), b"#!/bin/sh\necho nope\n").unwrap();

        #[cfg(unix)]
        std::os::unix::fs::symlink(&outside_bin, mount_root.join("escaped")).unwrap();

        let mut mappings = DirectoryMappings::default();
        mappings
            .grant(&mount_root, "/bin", DirectoryAccess::ReadOnly)
            .unwrap();

        let ok = resolve_mapped_executable_grant(&format!("/bin/{bin_name}"), Some(&mappings))
            .expect("regular native executable inside mapped directory must resolve");
        ok.verify_pinned_before_launch().unwrap();

        assert!(
            resolve_mapped_executable_grant("/bin/script.sh", Some(&mappings)).is_err(),
            "non-native script inside mapped directory must be refused"
        );
        assert!(
            resolve_mapped_executable_grant("/unmounted/tool", Some(&mappings)).is_err(),
            "path outside mapped directories must be refused"
        );
        #[cfg(unix)]
        assert!(
            resolve_mapped_executable_grant("/bin/escaped", Some(&mappings)).is_err(),
            "symlink escaping mapped directory must be refused"
        );
    }

    #[test]
    fn write_back_outputs_blocks_intermediate_symlinks_named_pipes_and_accepts_regular_files() {
        let dir = TemporaryDirectory::create("launch-write-back", false).unwrap();
        let output_root = dir.path().join("mapped_out");
        let outside = dir.path().join("outside");
        let work_dir = dir.path().join("work");
        fs::create_dir(&output_root).unwrap();
        fs::create_dir(&outside).unwrap();
        fs::create_dir(&work_dir).unwrap();
        fs::write(outside.join("secret.txt"), b"top-secret").unwrap();

        let mut mappings = DirectoryMappings::default();
        mappings
            .grant(&output_root, "/out", DirectoryAccess::ReadWrite)
            .unwrap();
        let work = CapabilityDir::open_ambient_dir(&work_dir, ambient_authority()).unwrap();

        // Positive control: a regular file inside `work_dir/out/result.txt` writes back cleanly.
        work.create_dir_all(Path::new("out")).unwrap();
        fs::write(work_dir.join("out/result.txt"), b"clean-output").unwrap();
        let ok_paths =
            FlatBytePaths::from_validated_paths("/tools/app", [b"out/result.txt".as_slice()])
                .unwrap();
        write_back_outputs(&mappings, &ok_paths, &work).unwrap();
        assert_eq!(
            fs::read(output_root.join("result.txt")).unwrap(),
            b"clean-output"
        );

        #[cfg(unix)]
        {
            // Intermediate directory symlink replacing `work_dir/out` with `outside`
            // must be refused instead of exfiltrating `outside/secret.txt`.
            fs::remove_dir_all(work_dir.join("out")).unwrap();
            std::os::unix::fs::symlink(&outside, work_dir.join("out")).unwrap();
            let escape_paths =
                FlatBytePaths::from_validated_paths("/tools/app", [b"out/secret.txt".as_slice()])
                    .unwrap();
            assert!(
                write_back_outputs(&mappings, &escape_paths, &work).is_err(),
                "intermediate symlink in scratch must not exfiltrate host files"
            );
            assert!(!output_root.join("secret.txt").exists());

            // A named pipe at the declared output leaf must fail closed without blocking.
            fs::remove_file(work_dir.join("out")).unwrap();
            work.create_dir_all(Path::new("out")).unwrap();
            let fifo_path = work_dir.join("out/pipe.bin");
            let status = std::process::Command::new("mkfifo")
                .arg(&fifo_path)
                .status()
                .unwrap();
            assert!(status.success(), "mkfifo failed");
            let fifo_paths =
                FlatBytePaths::from_validated_paths("/tools/app", [b"out/pipe.bin".as_slice()])
                    .unwrap();
            assert!(
                write_back_outputs(&mappings, &fifo_paths, &work).is_err(),
                "named pipe output must fail closed without blocking"
            );
            assert!(!output_root.join("pipe.bin").exists());
        }
    }

    #[test]
    fn parse_env_overrides_accepts_git_hardening_and_rejects_malformed_or_reserved_keys() {
        let valid: &[&[u8]] = &[
            b"GIT_NO_REPLACE_OBJECTS=1",
            b"GIT_CONFIG_NOSYSTEM=1",
            b"GIT_CONFIG_GLOBAL=/dev/null",
            b"GIT_CONFIG_SYSTEM=/dev/null",
            b"EMPTY_VALUE=",
        ];
        let parsed = parse_env_overrides(valid)
            .expect("valid KEY=VALUE entries must not error")
            .expect("valid KEY=VALUE entries must parse");
        assert_eq!(parsed.len(), 5);
        assert_eq!(parsed[0], ("GIT_NO_REPLACE_OBJECTS", "1"));
        assert_eq!(parsed[2], ("GIT_CONFIG_GLOBAL", "/dev/null"));
        assert_eq!(parsed[4], ("EMPTY_VALUE", ""));

        assert_eq!(
            parse_env_overrides(&[b"MISSING_EQUALS"]).unwrap(),
            None,
            "entry without '=' must fail closed"
        );
        assert_eq!(
            parse_env_overrides(&[b"=empty_key"]).unwrap(),
            None,
            "entry with empty key must fail closed"
        );
        assert_eq!(
            parse_env_overrides(&[b"BAD\0KEY=1"]).unwrap(),
            None,
            "entry with NUL in key must fail closed"
        );
        assert_eq!(
            parse_env_overrides(&[b"KEY=bad\0val"]).unwrap(),
            None,
            "entry with NUL in value must fail closed"
        );
        assert!(
            parse_env_overrides(&[b"OMEGA_ARTIFACT_STORE_BASE=/tmp/spoof"]).is_err(),
            "reserved OMEGA_ARTIFACT_STORE_BASE override must be refused"
        );
    }

    #[test]
    fn resolve_mapped_working_directory_confines_to_mapped_directories() {
        let dir = TemporaryDirectory::create("mapped-cwd", false).unwrap();
        let mount_root = dir.path().join("mount");
        let sub_dir = mount_root.join("repo");
        let outside = dir.path().join("outside");
        fs::create_dir(&mount_root).unwrap();
        fs::create_dir(&sub_dir).unwrap();
        fs::create_dir(&outside).unwrap();
        fs::write(mount_root.join("regular.txt"), b"not-a-dir").unwrap();

        #[cfg(unix)]
        std::os::unix::fs::symlink(&outside, mount_root.join("escaped")).unwrap();

        let mut mappings = DirectoryMappings::default();
        mappings
            .grant(&mount_root, "/", DirectoryAccess::ReadWrite)
            .unwrap();

        let resolved_sub = resolve_mapped_working_directory("/repo", &mappings)
            .expect("mapped subdirectory must resolve");
        assert!(resolved_sub.is_some());

        let resolved_root =
            resolve_mapped_working_directory("/", &mappings).expect("mapped root must resolve");
        assert!(resolved_root.is_some());

        let missing = resolve_mapped_working_directory("/does_not_exist", &mappings)
            .expect("missing directory yields None");
        assert!(missing.is_none());

        let non_dir = resolve_mapped_working_directory("/regular.txt", &mappings)
            .expect("regular file yields None");
        assert!(non_dir.is_none());

        assert!(
            resolve_mapped_working_directory("/../outside", &mappings).is_err(),
            "parent traversal must be refused"
        );
        assert!(
            resolve_mapped_working_directory("relative/path", &mappings).is_err(),
            "relative working_directory must be refused"
        );
        #[cfg(unix)]
        assert!(
            resolve_mapped_working_directory("/escaped", &mappings).is_err(),
            "symlink escaping mapped directory must be refused"
        );
    }
}
