//! Path-based program launch grants, launch tables, and forwarded files.
//!
//! Each grant binds a canonical Build-visible logical path (such as
//! `"/tools/packer"`) to an executable image captured at grant creation, along
//! with its readable/writable logical filesystem paths and finite timeout.
use std::{
    collections::BTreeMap,
    path::{Component, Path, PathBuf},
    sync::Arc,
    time::Duration,
};

pub const DEFAULT_PROGRAM_TIMEOUT_MS: u64 = 60_000;
pub const MAX_PROGRAM_TIMEOUT_MS: u64 = 300_000;

/// Validate a canonical absolute logical program path such as `"/tools/packer"`.
pub fn validate_logical_program_path(path: &str) -> Result<(), String> {
    let Some(tail) = path.strip_prefix('/') else {
        return Err(format!(
            "invalid logical program path `{path}`: must be a normalized absolute path such as `/tools/packer`"
        ));
    };
    if tail.is_empty() || !valid_logical_segments(tail) {
        return Err(format!(
            "invalid logical program path `{path}`: must be a normalized absolute path such as `/tools/packer`"
        ));
    }
    Ok(())
}

/// Validate a canonical absolute logical directory path such as `"/"` or `"/tools"`.
pub fn validate_logical_directory_path(path: &str) -> Result<(), String> {
    let Some(tail) = path.strip_prefix('/') else {
        return Err(format!(
            "invalid logical directory path `{path}`: must be a normalized absolute path"
        ));
    };
    if !tail.is_empty() && !valid_logical_segments(tail) {
        return Err(format!(
            "invalid logical directory path `{path}`: must be a normalized absolute path"
        ));
    }
    Ok(())
}

/// Apply child directory remaps `(from, to)` to a canonical logical program path
/// using longest-prefix matching.
pub fn remap_logical_program_path(
    path: &str,
    remaps: &[(String, String)],
) -> Result<String, String> {
    validate_logical_program_path(path)?;
    let mut best: Option<(usize, &str, &str)> = None;
    for (from, to) in remaps {
        validate_logical_directory_path(from)?;
        validate_logical_directory_path(to)?;
        let matched_suffix = if from == "/" {
            path.strip_prefix('/')
        } else {
            path.strip_prefix(from.as_str())
                .and_then(|rest| rest.strip_prefix('/'))
        };
        if let Some(suffix) = matched_suffix
            && best.is_none_or(|(best_len, _, _)| from.len() > best_len)
        {
            best = Some((from.len(), to.as_str(), suffix));
        }
    }
    let Some((_, to, suffix)) = best else {
        return Ok(path.to_owned());
    };
    let remapped = if to == "/" {
        format!("/{suffix}")
    } else {
        format!("{to}/{suffix}")
    };
    validate_logical_program_path(&remapped)?;
    Ok(remapped)
}

fn valid_logical_segments(tail: &str) -> bool {
    !tail.as_bytes().contains(&0)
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
        })
}

/// Root or child activation program-launch configuration.
#[derive(Clone, Debug, Default)]
pub struct BuildProgramInvocation {
    pub allow: bool,
    pub worker: Option<PathBuf>,
    /// Unpinned CLI bindings; pinned into `table` before Build execution.
    pub bindings: Vec<BuildProgramBinding>,
    /// Pinned launch table supplied directly by an embedding host or delegated by a parent Build.
    pub table: ProgramLaunchTable,
}

impl BuildProgramInvocation {
    /// Resolve and pin every unpinned CLI binding into `self.table` at grant creation.
    pub fn pin_bindings(&mut self) -> Result<(), String> {
        if self.bindings.is_empty() {
            return Ok(());
        }
        if !self.allow {
            return Err(
                "program bindings require the root `--allow ProgramLaunch` permission".into(),
            );
        }
        for binding in std::mem::take(&mut self.bindings) {
            let grant = ProgramGrant::capture_binding(&binding)?;
            self.table.insert(grant)?;
        }
        Ok(())
    }
}

/// One pinned executable grant mapped to a canonical logical path.
#[derive(Clone, Debug)]
pub struct ProgramGrant {
    pub image: build_program_launch::ReviewedProgram,
    pub meaning: build_consent::RestrictedProgramLaunch,
    pub files: Option<Arc<ForwardedProgramFiles>>,
}

impl ProgramGrant {
    /// Capture and pin the executable image immediately at grant creation.
    pub fn bind(
        logical_path: String,
        executable: &Path,
        readable: Vec<Vec<u8>>,
        writable: Vec<Vec<u8>>,
        timeout: Option<Duration>,
    ) -> Result<Self, String> {
        validate_logical_program_path(&logical_path)?;
        let (readable, writable) = canonicalize_grant_files(&logical_path, readable, writable)?;
        let timeout_ms = validate_timeout(&logical_path, timeout)?;
        let image = build_program_launch::ReviewedProgram::capture(executable)
            .map_err(|e| format!("cannot bind `{logical_path}`: {e}"))?;
        let meaning = build_consent::RestrictedProgramLaunch {
            logical_path,
            image_sha256: image.image_sha256(),
            readable,
            writable,
            timeout_ms,
        };
        Ok(Self {
            image,
            meaning,
            files: None,
        })
    }

    pub fn capture_binding(binding: &BuildProgramBinding) -> Result<Self, String> {
        Self::bind(
            binding.logical_path.clone(),
            &binding.executable,
            binding.read.clone(),
            binding.write.clone(),
            binding.timeout,
        )
    }

    pub fn logical_path(&self) -> &str {
        &self.meaning.logical_path
    }

    /// Produce an attenuated child grant keeping the exact same pinned executable
    /// identity and limits under the child's (possibly remapped) logical path.
    pub fn remapped(
        &self,
        child_logical_path: String,
        files: Option<Arc<ForwardedProgramFiles>>,
    ) -> Result<Self, String> {
        validate_logical_program_path(&child_logical_path)?;
        let mut meaning = self.meaning.clone();
        meaning.logical_path = child_logical_path;
        Ok(Self {
            image: self.image.clone(),
            meaning,
            files,
        })
    }

    pub fn same_grant(&self, other: &Self) -> bool {
        self.meaning == other.meaning
            && match (&self.files, &other.files) {
                (Some(left), Some(right)) => left.same_view(right),
                (None, None) => true,
                _ => false,
            }
    }
}

/// Canonical logical-path launch table for one Build activation.
#[derive(Clone, Debug, Default)]
pub struct ProgramLaunchTable {
    grants: BTreeMap<String, ProgramGrant>,
}

impl ProgramLaunchTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.grants.is_empty()
    }

    pub fn len(&self) -> usize {
        self.grants.len()
    }

    pub fn get(&self, logical_path: &str) -> Option<&ProgramGrant> {
        self.grants.get(logical_path)
    }

    pub fn values(&self) -> impl Iterator<Item = &ProgramGrant> {
        self.grants.values()
    }

    pub fn insert(&mut self, grant: ProgramGrant) -> Result<(), String> {
        validate_logical_program_path(grant.logical_path())?;
        if self.grants.contains_key(grant.logical_path()) {
            return Err(format!(
                "duplicate program grant for `{}`",
                grant.logical_path()
            ));
        }
        self.grants
            .insert(grant.meaning.logical_path.clone(), grant);
        Ok(())
    }

    /// Capture an executable image now and insert it into the launch table.
    pub fn bind(
        &mut self,
        logical_path: String,
        executable: &Path,
        readable: Vec<Vec<u8>>,
        writable: Vec<Vec<u8>>,
        timeout: Option<Duration>,
    ) -> Result<(), String> {
        let grant = ProgramGrant::bind(logical_path, executable, readable, writable, timeout)?;
        self.insert(grant)
    }

    pub fn same_grants(&self, other: &Self) -> bool {
        self.grants.len() == other.grants.len()
            && self.grants.iter().all(|(path, grant)| {
                other
                    .grants
                    .get(path)
                    .is_some_and(|candidate| grant.same_grant(candidate))
            })
    }

    /// Return the first logical path required by `required` that is missing or
    /// incompatible in `self`.
    pub fn missing_from<'a>(&self, required: &'a Self) -> Option<&'a str> {
        required.grants.iter().find_map(|(path, needed)| {
            let ok = self
                .grants
                .get(path)
                .is_some_and(|available| needed.same_grant(available));
            (!ok).then_some(path.as_str())
        })
    }
}

/// The activation's private staging service. A forwarded grant exposes only
/// the paths retained in ProgramOutputBacking.
pub trait ProgramOutputSink: Send + Sync {
    fn require_live(&self) -> Result<(), String>;
    fn write(&self, paths: &[Vec<u8>], files: Vec<Option<Vec<u8>>>) -> Result<(), String>;
}

pub struct ProgramOutputBacking {
    sink: Arc<dyn ProgramOutputSink>,
    paths: Vec<Vec<u8>>,
}

impl ProgramOutputBacking {
    pub fn new(sink: Arc<dyn ProgramOutputSink>, paths: Vec<Vec<u8>>) -> Self {
        Self { sink, paths }
    }

    pub fn require_live(&self) -> Result<(), String> {
        self.sink.require_live()
    }

    pub fn write(&self, files: Vec<Option<Vec<u8>>>) -> Result<(), String> {
        self.sink.write(&self.paths, files)
    }
}

pub struct ForwardedProgramFiles {
    pub initial: BTreeMap<Vec<u8>, Arc<[u8]>>,
    pub output: Option<ProgramOutputBacking>,
    pub storage: build_model::accounting::EvaluationStorageLease,
}

impl std::fmt::Debug for ForwardedProgramFiles {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ForwardedProgramFiles")
            .field("inputs", &self.initial.keys())
            .field("has_output", &self.output.is_some())
            .finish()
    }
}

impl ForwardedProgramFiles {
    fn same_view(&self, other: &Self) -> bool {
        self.initial == other.initial
            && match (&self.output, &other.output) {
                (Some(left), Some(right)) => {
                    left.paths == right.paths && Arc::ptr_eq(&left.sink, &right.sink)
                }
                (None, None) => true,
                _ => false,
            }
    }
}

/// Unpinned CLI specification for one `--program <logical-path> <executable>` grant.
#[derive(Clone, Debug)]
pub struct BuildProgramBinding {
    pub logical_path: String,
    pub executable: PathBuf,
    pub read: Vec<Vec<u8>>,
    pub write: Vec<Vec<u8>>,
    pub timeout: Option<Duration>,
}

impl BuildProgramBinding {
    pub fn new(logical_path: String, executable: PathBuf) -> Result<Self, String> {
        validate_logical_program_path(&logical_path)?;
        Ok(Self {
            logical_path,
            executable,
            read: Vec::new(),
            write: Vec::new(),
            timeout: None,
        })
    }

    pub fn add_path(&mut self, value: Vec<u8>, write: bool) -> Result<(), String> {
        if !filesystem_authority::canonical_filesystem_metadata_path_is_canonical(&value, false) {
            return Err("program resource path must be a normalized relative path".into());
        }
        let paths = if write {
            &mut self.write
        } else {
            &mut self.read
        };
        if paths.contains(&value) {
            return Err(format!(
                "duplicate program resource `{}`",
                String::from_utf8_lossy(&value)
            ));
        }
        paths.push(value);
        Ok(())
    }
}

fn canonicalize_grant_files(
    logical_path: &str,
    mut readable: Vec<Vec<u8>>,
    mut writable: Vec<Vec<u8>>,
) -> Result<(Vec<Vec<u8>>, Vec<Vec<u8>>), String> {
    for path in readable.iter().chain(&writable) {
        if !filesystem_authority::canonical_filesystem_metadata_path_is_canonical(path, false) {
            return Err(format!(
                "program `{logical_path}` has an invalid logical resource path"
            ));
        }
    }
    readable.sort();
    writable.sort();
    if readable.windows(2).any(|p| p[0] == p[1]) || writable.windows(2).any(|p| p[0] == p[1]) {
        return Err(format!("duplicate resource for `{logical_path}`"));
    }
    Ok((readable, writable))
}

fn validate_timeout(logical_path: &str, timeout: Option<Duration>) -> Result<u64, String> {
    let millis = timeout
        .map(|duration| duration.as_millis())
        .unwrap_or(u128::from(DEFAULT_PROGRAM_TIMEOUT_MS));
    u64::try_from(millis)
        .ok()
        .filter(|n| (1..=MAX_PROGRAM_TIMEOUT_MS).contains(n))
        .ok_or_else(|| {
            format!(
                "program `{logical_path}` timeout is outside the host's 1..{MAX_PROGRAM_TIMEOUT_MS} millisecond budget"
            )
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn logical_program_path_validation_and_remapping() {
        assert!(validate_logical_program_path("/tools/packer").is_ok());
        assert!(validate_logical_program_path("/packer").is_ok());
        for bad in [
            "",
            "/",
            "tools/packer",
            "/tools/",
            "/tools//packer",
            "/tools/../packer",
            "/tools/./packer",
            "/tools\\packer",
            "/tools/\0packer",
        ] {
            assert!(
                validate_logical_program_path(bad).is_err(),
                "must reject {bad:?}"
            );
        }

        let remaps = vec![
            ("/tools".into(), "/sdk".into()),
            ("/tools/special".into(), "/opt".into()),
        ];
        assert_eq!(
            remap_logical_program_path("/tools/packer", &remaps).unwrap(),
            "/sdk/packer"
        );
        assert_eq!(
            remap_logical_program_path("/tools/sub/packer", &remaps).unwrap(),
            "/sdk/sub/packer"
        );
        assert_eq!(
            remap_logical_program_path("/tools/special/tool", &remaps).unwrap(),
            "/opt/tool"
        );
        assert_eq!(
            remap_logical_program_path("/tools-other/packer", &remaps).unwrap(),
            "/tools-other/packer"
        );
        assert_eq!(
            remap_logical_program_path("/tools/packer", &[("/tools".into(), "/".into())]).unwrap(),
            "/packer"
        );
        assert_eq!(
            remap_logical_program_path("/tools/packer", &[("/".into(), "/sdk".into())]).unwrap(),
            "/sdk/tools/packer"
        );
    }
}
