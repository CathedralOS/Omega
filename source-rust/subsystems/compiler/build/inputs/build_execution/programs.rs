// Program launch permissions, sorted launch tables, logical path remapping,
// and forwarded file views for Builds.
use std::{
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

/// Remaps a logical program path using the longest matching `(from, to)` prefix.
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

/// Program-launch settings for a root or child Build.
#[derive(Clone, Debug, Default)]
pub struct BuildProgramInvocation {
    pub allow: bool, // Must be true before `pin_bindings` will admit CLI bindings.
    pub worker: Option<PathBuf>, // Optional helper worker binary path for isolated launches.
    /// Unpinned CLI bindings, resolved into `table` before the Build runs.
    pub bindings: Vec<BuildProgramBinding>,
    /// Pinned launch table from an embedding host or parent Build.
    pub table: ProgramLaunchTable,
}

impl BuildProgramInvocation {
    /// Captures and pins every pending CLI binding into `self.table`.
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

/// Pinned executable permission mapped to a logical path.
#[derive(Clone, Debug)]
pub struct ProgramGrant {
    pub image: build_program_launch::ReviewedProgram, // Captured executable bytes and verified digest.
    pub meaning: build_consent::RestrictedProgramLaunch, // Logical path, SHA-256, canonical read/write lists, and timeout.
    pub files: Option<Arc<ForwardedProgramFiles>>, // Present when a parent Build forwards staged inputs/outputs to a child.
}

impl ProgramGrant {
    /// Captures and pins the executable image on disk.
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
            binding.read.to_vecs(),
            binding.write.to_vecs(),
            binding.timeout,
        )
    }

    pub fn logical_path(&self) -> &str {
        &self.meaning.logical_path
    }

    /// Clones this grant for a child Build under `child_logical_path`, keeping
    /// the pinned image and limits.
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

/// Map of logical paths to pinned program grants for one Build.
#[derive(Clone, Debug, Default)]
pub struct ProgramLaunchTable {
    grants: Vec<ProgramGrant>, // Kept strictly sorted by `logical_path` with no duplicates.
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
        lookup_sorted_by(&self.grants, |grant| grant.logical_path().cmp(logical_path))
            .map(|index| &self.grants[index])
    }

    pub fn values(&self) -> impl Iterator<Item = &ProgramGrant> {
        self.grants.iter()
    }

    pub fn insert(&mut self, grant: ProgramGrant) -> Result<(), String> {
        validate_logical_program_path(grant.logical_path())?;
        if let Some(last) = self.grants.last() {
            match last.logical_path().cmp(grant.logical_path()) {
                std::cmp::Ordering::Less => {
                    self.grants.push(grant);
                    return Ok(());
                }
                std::cmp::Ordering::Equal => {
                    return Err(format!(
                        "duplicate program grant for `{}`",
                        grant.logical_path()
                    ));
                }
                std::cmp::Ordering::Greater => {}
            }
        } else {
            self.grants.push(grant);
            return Ok(());
        }
        let last_index = self.grants.len() - 1;
        match search_sorted_by(&self.grants[..last_index], |existing| {
            existing.logical_path().cmp(grant.logical_path())
        }) {
            Ok(_) => Err(format!(
                "duplicate program grant for `{}`",
                grant.logical_path()
            )),
            Err(insert_index) => {
                self.grants.insert(insert_index, grant);
                Ok(())
            }
        }
    }

    /// Captures an executable image and inserts its grant into the table.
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
            && self
                .grants
                .iter()
                .zip(&other.grants)
                .all(|(left, right)| left.same_grant(right))
    }

    /// Returns the first path in `required` missing or mismatched in `self`.
    pub fn missing_from<'a>(&self, required: &'a Self) -> Option<&'a str> {
        required.grants.iter().find_map(|needed| {
            let path = needed.logical_path();
            let ok = self
                .get(path)
                .is_some_and(|available| needed.same_grant(available));
            (!ok).then_some(path)
        })
    }
}

// Check endpoints before binary-searching the interior so small tables and
// monotonic appends avoid extra mid-point probes.
fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

fn search_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match compare(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                return Err(1);
            }
            match slice[1..last_index].binary_search_by(compare) {
                Ok(offset) => Ok(1 + offset),
                Err(offset) => Err(1 + offset),
            }
        }
    }
}

/// Contiguous range-indexed storage for a list of byte-encoded logical paths.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ProgramPathPool {
    bytes: Vec<u8>, // Packed path bytes without delimiters; sliced via `ends`.
    /// Cumulative end offset in `bytes` for each stored path.
    ends: Vec<usize>,
}

impl ProgramPathPool {
    pub const fn new() -> Self {
        Self {
            bytes: Vec::new(),
            ends: Vec::new(),
        }
    }

    pub fn from_slices<Item: AsRef<[u8]>>(paths: impl IntoIterator<Item = Item>) -> Self {
        let iterator = paths.into_iter();
        let (lower_bound, _) = iterator.size_hint();
        let mut pool = Self {
            bytes: Vec::new(),
            ends: Vec::with_capacity(lower_bound),
        };
        for path in iterator {
            pool.push(path.as_ref());
        }
        pool
    }

    pub fn len(&self) -> usize {
        self.ends.len()
    }

    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    pub fn push(&mut self, path: &[u8]) {
        self.bytes.extend_from_slice(path);
        self.ends.push(self.bytes.len());
    }

    pub fn get(&self, index: usize) -> Option<&[u8]> {
        let end = *self.ends.get(index)?;
        let start = index
            .checked_sub(1)
            .map_or(0, |previous_index| self.ends[previous_index]);
        Some(&self.bytes[start..end])
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &[u8]> {
        (0..self.ends.len()).map(|index| {
            let end = self.ends[index];
            let start = index
                .checked_sub(1)
                .map_or(0, |previous_index| self.ends[previous_index]);
            &self.bytes[start..end]
        })
    }

    pub fn contains(&self, target: &[u8]) -> bool {
        self.iter().any(|existing| existing == target)
    }

    pub fn to_vecs(&self) -> Vec<Vec<u8>> {
        self.iter().map(|path| path.to_vec()).collect()
    }
}

/// Staging sink for program outputs; forwarded grants expose only paths in
/// `ProgramOutputBacking`.
pub trait ProgramOutputSink: Send + Sync {
    fn require_live(&self) -> Result<(), String>;
    fn write(&self, paths: &ProgramPathPool, files: Vec<Option<Vec<u8>>>) -> Result<(), String>;
}

pub struct ProgramOutputBacking {
    sink: Arc<dyn ProgramOutputSink>,
    paths: ProgramPathPool,
}

impl ProgramOutputBacking {
    pub fn new(sink: Arc<dyn ProgramOutputSink>, paths: ProgramPathPool) -> Self {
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
    pub initial: Vec<(Vec<u8>, Arc<[u8]>)>, // `(relative_path, bytes)` pre-populated for the launched program.
    pub output: Option<ProgramOutputBacking>, // Optional sink collecting declared output files back into parent staging.
    pub storage: build_model::accounting::EvaluationStorageLease, // Storage budget lease shared with the parent activation.
}

impl std::fmt::Debug for ForwardedProgramFiles {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        struct InputPaths<'a>(&'a [(Vec<u8>, Arc<[u8]>)]);
        impl std::fmt::Debug for InputPaths<'_> {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.debug_list()
                    .entries(self.0.iter().map(|(path, _)| path))
                    .finish()
            }
        }
        f.debug_struct("ForwardedProgramFiles")
            .field("inputs", &InputPaths(&self.initial))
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

/// Unpinned CLI input for one `--program <logical-path> <executable>` grant.
#[derive(Clone, Debug)]
pub struct BuildProgramBinding {
    pub logical_path: String,
    pub executable: PathBuf,
    pub read: ProgramPathPool,
    pub write: ProgramPathPool,
    pub timeout: Option<Duration>,
    pub artifact_store: Option<PathBuf>,
}

impl BuildProgramBinding {
    pub fn new(logical_path: String, executable: PathBuf) -> Result<Self, String> {
        validate_logical_program_path(&logical_path)?;
        Ok(Self {
            logical_path,
            executable,
            read: ProgramPathPool::new(),
            write: ProgramPathPool::new(),
            timeout: None,
            artifact_store: None,
        })
    }

    pub fn add_path(&mut self, value: &[u8], write: bool) -> Result<(), String> {
        if !build_consent::filesystem_authority::canonical_filesystem_metadata_path_is_canonical(
            value, false,
        ) {
            return Err("program resource path must be a normalized relative path".into());
        }
        let paths = if write {
            &mut self.write
        } else {
            &mut self.read
        };
        if paths.contains(value) {
            return Err(format!(
                "duplicate program resource `{}`",
                String::from_utf8_lossy(value)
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
        if !build_consent::filesystem_authority::canonical_filesystem_metadata_path_is_canonical(
            path, false,
        ) {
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

    #[test]
    fn program_path_pool_and_binding_preserve_order_and_reject_duplicates() {
        let mut pool = ProgramPathPool::new();
        assert!(pool.is_empty());
        assert_eq!(pool.len(), 0);
        assert_eq!(pool.get(0), None);

        pool.push(b"alpha/in.bin");
        pool.push(b"");
        pool.push(b"beta/out.bin");
        assert_eq!(pool.len(), 3);
        assert!(!pool.is_empty());
        assert_eq!(pool.get(0), Some(b"alpha/in.bin".as_slice()));
        assert_eq!(pool.get(1), Some(b"".as_slice()));
        assert_eq!(pool.get(2), Some(b"beta/out.bin".as_slice()));
        assert_eq!(pool.get(3), None);
        assert!(pool.contains(b"beta/out.bin"));
        assert!(!pool.contains(b"gamma/missing.bin"));
        assert_eq!(
            pool.iter().collect::<Vec<_>>(),
            vec![
                b"alpha/in.bin".as_slice(),
                b"".as_slice(),
                b"beta/out.bin".as_slice(),
            ]
        );
        assert_eq!(
            pool,
            ProgramPathPool::from_slices([
                b"alpha/in.bin".as_slice(),
                b"".as_slice(),
                b"beta/out.bin".as_slice(),
            ])
        );

        let mut binding =
            BuildProgramBinding::new("/tools/packer".into(), PathBuf::from("./packer")).unwrap();
        binding.add_path(b"inputs/a.bin", false).unwrap();
        binding.add_path(b"inputs/b.bin", false).unwrap();
        assert!(binding.add_path(b"inputs/a.bin", false).is_err());
        binding.add_path(b"outputs/c.bin", true).unwrap();
        assert!(binding.add_path(b"outputs/c.bin", true).is_err());
        assert!(binding.add_path(b"../escape", false).is_err());
        assert_eq!(
            binding.read.to_vecs(),
            vec![b"inputs/a.bin".to_vec(), b"inputs/b.bin".to_vec()]
        );
        assert_eq!(binding.write.to_vecs(), vec![b"outputs/c.bin".to_vec()]);
    }
}
