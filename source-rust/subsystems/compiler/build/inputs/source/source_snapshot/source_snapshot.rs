// We bind neutral source acquisition (`build_consent::source_acquisition::capture::CapturedSourceTree`)
// and physical package roots to `Build`'s canonical input metadata
// (`CanonicalFilesystemMetadataIndex`, `CapturedBuildSourceInput`).
//
// We provide three capture and projection routes:
// 1. `retained_source_input` and `retained_scoped_source_input` derive
//    `CapturedBuildSourceInput` directly from an already-captured in-memory
//    `CapturedSourceTree` or `CapturedBuildSourceInput` without touching the host
//    filesystem, sharing `SlabBytes` file slices while computing `Build`'s
//    canonical metadata commitment under `OMEGA-CANONICAL-BUILD-SOURCE-CONTENT-V1`.
// 2. `capture_package_source_input` and `capture` traverse a physical sealed
//    package root in a single pass, enforcing canonical POSIX modes (`0o555`
//    directories, `0o444`/`0o555` files), row/byte ceilings, and drift-checked
//    file reads (`file_read`) so retained bytes and `CanonicalFilesystemMetadataIndex`
//    cannot disagree.
// 3. `capture_scoped_source_input` restricts physical capture to an explicit
//    caller-authorized `BuildSourceCaptureRequest` inventory (admitting ancestor
//    directory rows without enumerating unselected siblings) and verifies that
//    every `required_members` source file consumed by compilation under that root
//    is included.

// Why `BuildSourceCaptureRequest` rejects nested entry declarations:
// A declared file or symlink admits one member, whereas a declared directory
// admits its entire subtree. If one declared entry nested inside another, the
// outer directory declaration would silently swallow the inner declaration's
// boundary and obligation (`Required` vs `Optional`). Rejecting nested
// declarations upfront forces the caller to state non-overlapping inventory
// boundaries.

// Provenance:
// - Drift-checked canonical file reading and hashing: `source/source_snapshot/file_read.rs`.

mod file_read;

#[cfg(unix)]
use crate::source::canonical_fs::require_canonical_mode;
use crate::source::canonical_fs::{canonical_file_executable, os_str_bytes};
use build_consent::build_output::{CapturedBuildSourceInput, CapturedSourceEntry};
use build_consent::filesystem_authority::{
    CANONICAL_FILESYSTEM_METADATA_POLICY_VERSION, CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT,
    CanonicalFilesystemMetadataIndex, CanonicalFilesystemMetadataRow,
    CanonicalFilesystemMetadataRowKind, FILESYSTEM_ROOT_RELATIVE_PATH_BYTE_LIMIT,
};
use file_read::{hash_canonical_source_file, read_canonical_source_file};
use std::path::{Path, PathBuf};
use std::sync::Arc;

const CANONICAL_BUILD_SOURCE_CONTENT_DOMAIN: &[u8] = b"OMEGA-CANONICAL-BUILD-SOURCE-CONTENT-V1\0";
const CANONICAL_BUILD_SOURCE_CONTENT_BYTE_LIMIT: u64 = 512 * 1024 * 1024;

pub use build_consent::source_acquisition::selection::{
    SourceCaptureObligation as BuildSourceCaptureObligation,
    SourceCaptureRequest as BuildSourceCaptureRequest,
};

#[derive(Debug)]
struct CapturedSourceMetadataRow {
    kind: CanonicalFilesystemMetadataRowKind,
    content_digest: Option<[u8; 32]>, // `None` for directories; `Some(blake3)` for files and symlink target spellings.
}

struct RetainedSourceInputEntry {
    tree_ptr: usize,
    tree: std::sync::Weak<build_consent::source_acquisition::capture::CapturedSourceTree>,
    input: CapturedBuildSourceInput,
}

struct RetainedSourceInputCache {
    entries: Vec<RetainedSourceInputEntry>,
    sweep_threshold: usize,
}

impl RetainedSourceInputCache {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            sweep_threshold: 64,
        }
    }

    fn sweep_dead_entries_if_needed(&mut self) {
        if self.entries.len() >= self.sweep_threshold {
            self.entries.retain(|entry| entry.tree.strong_count() > 0);
            self.sweep_threshold = self.entries.len().saturating_mul(2).max(64);
        }
    }
}

static RETAINED_SOURCE_INPUT_CACHE: std::sync::OnceLock<
    std::sync::RwLock<RetainedSourceInputCache>,
> = std::sync::OnceLock::new();

pub(crate) fn clear_retained_source_input_cache() {
    if let Some(cache) = RETAINED_SOURCE_INPUT_CACHE.get() {
        let mut guard = cache.write().unwrap_or_else(|error| error.into_inner());
        guard.entries = Vec::new();
        guard.sweep_threshold = 64;
    }
}

pub(crate) fn retained_source_input_cached(
    tree: &Arc<build_consent::source_acquisition::capture::CapturedSourceTree>,
) -> Result<CapturedBuildSourceInput, String> {
    let cache = RETAINED_SOURCE_INPUT_CACHE
        .get_or_init(|| std::sync::RwLock::new(RetainedSourceInputCache::new()));
    let tree_ptr = Arc::as_ptr(tree) as usize;
    {
        let guard = cache.read().unwrap_or_else(|error| error.into_inner());
        let start = guard
            .entries
            .partition_point(|entry| entry.tree_ptr < tree_ptr);
        for entry in &guard.entries[start..] {
            if entry.tree_ptr != tree_ptr {
                break;
            }
            if entry.tree.strong_count() > 0 {
                return Ok(entry.input.clone());
            }
        }
    }
    let input = retained_source_input(tree)?;
    let mut guard = cache.write().unwrap_or_else(|error| error.into_inner());
    guard.sweep_dead_entries_if_needed();
    let insert_at = guard
        .entries
        .partition_point(|entry| entry.tree_ptr < tree_ptr);
    let already_present = guard.entries[insert_at..]
        .iter()
        .take_while(|entry| entry.tree_ptr == tree_ptr)
        .any(|entry| entry.tree.strong_count() > 0);
    if !already_present {
        guard.entries.insert(
            insert_at,
            RetainedSourceInputEntry {
                tree_ptr,
                tree: Arc::downgrade(tree),
                input: input.clone(),
            },
        );
    }
    Ok(input)
}

pub(crate) fn retained_source_input(
    tree: &build_consent::source_acquisition::capture::CapturedSourceTree,
) -> Result<CapturedBuildSourceInput, String> {
    let raw_entries = tree.entries_slice();
    let entries = raw_entries.iter().enumerate().map(|(index, (path, node))| {
        let relative_path = capture_relative_path_bytes(path)?;
        let entry = match node {
            build_consent::source_acquisition::capture::CapturedSourceNode::Directory => {
                CapturedSourceEntry::Directory
            }
            build_consent::source_acquisition::capture::CapturedSourceNode::File {
                bytes,
                executable,
            } => {
                let digest = tree
                    .content_digest_at(index)
                    .expect("file entry produces a verified content digest");
                CapturedSourceEntry::file_verified(bytes.clone(), digest, *executable)
            }
            build_consent::source_acquisition::capture::CapturedSourceNode::Symlink { target } => {
                CapturedSourceEntry::symlink(os_str_bytes(target.as_os_str())?)
            }
        };
        Ok((relative_path, entry))
    });
    retained_entries_input(entries)
}

pub(crate) fn retained_scoped_source_input(
    complete: &CapturedBuildSourceInput,
    request: &BuildSourceCaptureRequest,
    required_members: impl IntoIterator<Item = PathBuf>,
) -> Result<CapturedBuildSourceInput, String> {
    let root = CapturedSourceEntry::Directory;
    let mut available: Vec<(&[u8], &CapturedSourceEntry)> =
        Vec::with_capacity(complete.retained_entries().size_hint().0 + 1);
    available.push((&[], &root));
    available.extend(complete.retained_entries());
    if !available.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        available.sort_by_key(|(path, _)| *path);
    }
    let selected = build_consent::source_acquisition::selection::select_source_members(
        request,
        (
            CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT,
            FILESYSTEM_ROOT_RELATIVE_PATH_BYTE_LIMIT,
        ),
        |path| {
            Ok(
                lookup_sorted_by(&available, |(entry_path, _)| (*entry_path).cmp(path))
                    .map(|index| available[index].1),
            )
        },
        |entry| matches!(entry, CapturedSourceEntry::Directory),
        |path, visit_child| {
            let mut prefix = path.to_vec();
            if !prefix.is_empty() {
                prefix.push(b'/');
            }
            let start = first_sorted_index_by(&available, |(child, _)| *child < prefix.as_slice());
            for (child, _) in available[start..]
                .iter()
                .take_while(|(child, _)| child.starts_with(&prefix))
                .filter(|(child, _)| {
                    child.len() > prefix.len() && !child[prefix.len()..].contains(&b'/')
                })
            {
                visit_child(child)?;
            }
            Ok(())
        },
        |path| {
            build_consent::filesystem_authority::canonical_filesystem_metadata_path_is_canonical(
                path, false,
            )
        },
        |reason| reason.to_string(),
    )?;
    require_source_members(&selected, required_members)?;
    retained_entries_input(
        selected
            .into_iter()
            .filter(|(path, _)| !path.is_empty())
            .map(|(path, entry)| Ok((path, entry.clone()))),
    )
}

fn retained_entries_input(
    entries: impl IntoIterator<Item = Result<(Vec<u8>, CapturedSourceEntry), String>>,
) -> Result<CapturedBuildSourceInput, String> {
    let entries = entries.into_iter();
    let capacity_hint = entries
        .size_hint()
        .0
        .min(CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT);
    let mut rows = Vec::with_capacity(capacity_hint.saturating_add(1));
    rows.push((
        Vec::new(),
        CapturedSourceMetadataRow {
            kind: CanonicalFilesystemMetadataRowKind::Directory,
            content_digest: None,
        },
    ));
    let mut retained = Vec::with_capacity(capacity_hint);
    let mut aggregate_path_bytes = 0usize;
    let mut aggregate_content_bytes = 0u64;
    for entry in entries {
        if rows.len() >= CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT {
            return Err(format!(
                "Source metadata exceeds the {CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT}-row limit"
            ));
        }
        let (relative_path, entry) = entry?;
        charge_capture_path_bytes(&mut aggregate_path_bytes, &relative_path)?;
        if !build_consent::filesystem_authority::canonical_filesystem_metadata_path_is_canonical(
            &relative_path,
            false,
        ) {
            return Err(format!(
                "internal compiler error: captured Source path is not a normalized relative path: {relative_path:?}"
            ));
        }
        let kind = match &entry {
            CapturedSourceEntry::Directory => CanonicalFilesystemMetadataRowKind::Directory,
            CapturedSourceEntry::File {
                bytes, executable, ..
            } => {
                let logical_byte_length = u64::try_from(bytes.len())
                    .map_err(|_| "canonical Source file length exceeds u64".to_owned())?;
                charge_canonical_source_content(&mut aggregate_content_bytes, logical_byte_length)?;
                CanonicalFilesystemMetadataRowKind::File {
                    executable: *executable,
                    logical_byte_length,
                }
            }
            CapturedSourceEntry::Symlink { target, .. } => {
                let target_spelling_logical_byte_length = u64::try_from(target.len())
                    .map_err(|_| "canonical Source symlink target length exceeds u64".to_owned())?;
                charge_canonical_source_content(
                    &mut aggregate_content_bytes,
                    target_spelling_logical_byte_length,
                )?;
                CanonicalFilesystemMetadataRowKind::Symlink {
                    target_spelling_logical_byte_length,
                }
            }
        };
        let row = CapturedSourceMetadataRow {
            kind,
            content_digest: entry.content_digest(),
        };
        rows.push((relative_path.clone(), row));
        retained.push((relative_path, entry));
    }
    CapturedBuildSourceInput::from_capture_rows(
        finish_capture_index(rows, "source snapshot contains duplicate path")?,
        retained,
    )
    .map_err(|diagnostics| {
        diagnostics
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("; ")
    })
}

pub(crate) fn capture_relative_path_bytes(path: &Path) -> Result<Vec<u8>, String> {
    let mut relative = Vec::new();
    for component in path.components() {
        let std::path::Component::Normal(name) = component else {
            return Err(format!(
                "source path {} must be a normalized relative path",
                path.display()
            ));
        };
        if !relative.is_empty() {
            relative.push(b'/');
        }
        relative.extend_from_slice(&os_str_bytes(name)?);
    }
    Ok(relative)
}

fn require_source_members<Member>(
    selected: &[(Vec<u8>, Member)],
    required_members: impl IntoIterator<Item = PathBuf>,
) -> Result<(), String> {
    for member in required_members {
        let relative = capture_relative_path_bytes(&member)?;
        if lookup_sorted_by(selected, |(entry, _)| {
            entry.as_slice().cmp(relative.as_slice())
        })
        .is_none()
        {
            return Err(format!(
                "scoped source inventory omits required source member {}",
                member.display()
            ));
        }
    }
    Ok(())
}

pub(crate) fn capture(root: &Path) -> Result<CanonicalFilesystemMetadataIndex, String> {
    let (index, _) = capture_rows(root.to_path_buf(), capture_physical_row::<()>)?;
    Ok(index)
}

pub fn capture_package_source_input(
    source_root: &Path,
) -> Result<CapturedBuildSourceInput, String> {
    let canonical_root = crate::package::canonical_source_root(source_root)?;
    let (index, retained) = capture_rows(canonical_root.clone(), capture_physical_row)?;
    source_input_from_rows(index, retained)
}

pub(crate) fn capture_scoped_source_input(
    source_root: &Path,
    request: &BuildSourceCaptureRequest,
    required_members: impl IntoIterator<Item = PathBuf>,
) -> Result<CapturedBuildSourceInput, String> {
    let canonical_root = crate::package::canonical_source_root(source_root)?;
    let (index, retained) =
        capture_scoped_rows(canonical_root.clone(), request, capture_physical_row)?;
    for member in required_members {
        let relative = match member.canonicalize() {
            Ok(canonical) => canonical
                .strip_prefix(&canonical_root)
                .ok()
                .map(Path::to_path_buf),
            Err(_) => member.strip_prefix(source_root).ok().map(Path::to_path_buf),
        };
        let Some(relative) = relative else { continue };
        let relative_bytes = capture_relative_path_bytes(&relative)?;
        if lookup_sorted_by(&retained, |(entry, _)| {
            entry.as_slice().cmp(relative_bytes.as_slice())
        })
        .is_none()
        {
            return Err(format!(
                "scoped source inventory omits required source member {}",
                member.display()
            ));
        }
    }
    source_input_from_rows(index, retained)
}

fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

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

fn source_input_from_rows(
    index: CanonicalFilesystemMetadataIndex,
    retained: Vec<(Vec<u8>, CapturedSourceEntry)>,
) -> Result<CapturedBuildSourceInput, String> {
    CapturedBuildSourceInput::from_capture_rows(index, retained).map_err(|diagnostics| {
        diagnostics
            .iter()
            .map(|diagnostic| diagnostic.to_string())
            .collect::<Vec<_>>()
            .join("; ")
    })
}

fn capture_rows<T>(
    canonical_root: PathBuf,
    mut row_for: impl FnMut(
        &Path,
        &std::fs::Metadata,
        &mut u64,
    ) -> Result<(CapturedSourceMetadataRow, T), String>,
) -> Result<(CanonicalFilesystemMetadataIndex, Vec<(Vec<u8>, T)>), String> {
    let mut stack = vec![(canonical_root, Vec::<u8>::new())];
    let mut rows = Vec::<(Vec<u8>, CapturedSourceMetadataRow)>::new();
    let mut retained = Vec::<(Vec<u8>, T)>::new();
    let mut aggregate_path_bytes = 0usize;
    let mut aggregate_content_bytes = 0u64;

    while let Some((path, relative_path)) = stack.pop() {
        let physical = std::fs::symlink_metadata(&path)
            .map_err(|error| format!("could not inspect source metadata path: {error}"))?;
        if admit_capture_row(
            &path,
            &relative_path,
            &physical,
            &mut aggregate_content_bytes,
            &mut rows,
            &mut retained,
            &mut row_for,
        )? {
            enqueue_capture_children(
                &path,
                &relative_path,
                rows.len(),
                &mut stack,
                &mut aggregate_path_bytes,
            )?;
        }
    }
    Ok((
        finish_capture_index(rows, "source directory scan found duplicate path")?,
        retained,
    ))
}

fn capture_scoped_rows<T>(
    canonical_root: PathBuf,
    request: &BuildSourceCaptureRequest,
    mut row_for: impl FnMut(
        &Path,
        &std::fs::Metadata,
        &mut u64,
    ) -> Result<(CapturedSourceMetadataRow, T), String>,
) -> Result<(CanonicalFilesystemMetadataIndex, Vec<(Vec<u8>, T)>), String> {
    let selected = build_consent::source_acquisition::selection::select_source_members(
        request,
        (
            CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT,
            FILESYSTEM_ROOT_RELATIVE_PATH_BYTE_LIMIT,
        ),
        |relative| {
            let path = join_capture_path(&canonical_root, relative)?;
            match std::fs::symlink_metadata(path) {
                Ok(metadata) => Ok(Some(metadata)),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
                Err(error) => Err(format!("could not inspect source metadata path: {error}")),
            }
        },
        std::fs::Metadata::is_dir,
        |relative, visit_child| {
            let path = join_capture_path(&canonical_root, relative)?;
            let children = std::fs::read_dir(path).map_err(|error| {
                format!("could not enumerate canonical Source metadata directory: {error}")
            })?;
            let mut child_relative = Vec::new();
            for (child_count, child) in children.enumerate() {
                if child_count >= CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT {
                    return Err(format!(
                        "Source metadata exceeds the {CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT}-row limit"
                    ));
                }
                let child = child.map_err(|error| {
                    format!("could not enumerate canonical Source metadata entry: {error}")
                })?;
                child_relative.clear();
                child_relative.extend_from_slice(relative);
                if !child_relative.is_empty() {
                    child_relative.push(b'/');
                }
                child_relative.extend_from_slice(&os_str_bytes(&child.file_name())?);
                visit_child(&child_relative)?;
            }
            Ok(())
        },
        |path| {
            build_consent::filesystem_authority::canonical_filesystem_metadata_path_is_canonical(
                path, false,
            )
        },
        |reason| reason.to_string(),
    )?;
    let mut rows = Vec::with_capacity(selected.len());
    let mut retained = Vec::with_capacity(selected.len());
    let mut aggregate_content_bytes = 0u64;
    for (relative_path, physical) in selected {
        let path = join_capture_path(&canonical_root, &relative_path)?;
        admit_capture_row(
            &path,
            &relative_path,
            &physical,
            &mut aggregate_content_bytes,
            &mut rows,
            &mut retained,
            &mut row_for,
        )?;
    }
    Ok((
        finish_capture_index(rows, "source directory scan found duplicate path")?,
        retained,
    ))
}

fn admit_capture_row<T>(
    path: &Path,
    relative_path: &[u8],
    physical: &std::fs::Metadata,
    aggregate_content_bytes: &mut u64,
    rows: &mut Vec<(Vec<u8>, CapturedSourceMetadataRow)>,
    retained: &mut Vec<(Vec<u8>, T)>,
    row_for: &mut impl FnMut(
        &Path,
        &std::fs::Metadata,
        &mut u64,
    ) -> Result<(CapturedSourceMetadataRow, T), String>,
) -> Result<bool, String> {
    if rows.len() >= CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT {
        return Err(format!(
            "Source metadata exceeds the {CANONICAL_FILESYSTEM_METADATA_ROW_LIMIT}-row limit"
        ));
    }
    let (captured, entry) = row_for(path, physical, aggregate_content_bytes)?;
    rows.push((relative_path.to_vec(), captured));
    if !relative_path.is_empty() {
        retained.push((relative_path.to_vec(), entry));
    }
    Ok(physical.is_dir())
}

fn enqueue_capture_children(
    path: &Path,
    relative_path: &[u8],
    row_count: usize,
    stack: &mut Vec<(PathBuf, Vec<u8>)>,
    aggregate_path_bytes: &mut usize,
) -> Result<(), String> {
    let children = std::fs::read_dir(path).map_err(|error| {
        format!("could not enumerate canonical Source metadata directory: {error}")
    })?;
    for child in children {
        let child = child.map_err(|error| {
            format!("could not enumerate canonical Source metadata entry: {error}")
        })?;
        crate::source::canonical_fs::check_metadata_row_ceiling(row_count, stack.len())?;
        let name = os_str_bytes(&child.file_name())?;
        let mut child_relative = relative_path.to_vec();
        if !child_relative.is_empty() {
            child_relative.push(b'/');
        }
        child_relative.extend_from_slice(&name);
        charge_capture_path_bytes(aggregate_path_bytes, &child_relative)?;
        if !build_consent::filesystem_authority::canonical_filesystem_metadata_path_is_canonical(
            &child_relative,
            false,
        ) {
            return Err(format!(
                "internal compiler error: physical Source path is not a normalized relative path: {child_relative:?}"
            ));
        }
        stack.push((child.path(), child_relative));
    }
    Ok(())
}

fn charge_capture_path_bytes(
    aggregate_path_bytes: &mut usize,
    relative_path: &[u8],
) -> Result<(), String> {
    *aggregate_path_bytes = aggregate_path_bytes
        .checked_add(relative_path.len())
        .filter(|bytes| *bytes <= FILESYSTEM_ROOT_RELATIVE_PATH_BYTE_LIMIT)
        .ok_or_else(|| {
            format!(
                "canonical Source metadata path bytes exceed {FILESYSTEM_ROOT_RELATIVE_PATH_BYTE_LIMIT}"
            )
        })?;
    Ok(())
}

fn join_capture_path(root: &Path, relative_path: &[u8]) -> Result<PathBuf, String> {
    let mut path = root.to_path_buf();
    for component in relative_path.split(|byte| *byte == b'/') {
        path.push(os_str_from_bytes(component)?);
    }
    Ok(path)
}

fn canonicalize_capture_rows(
    mut rows: Vec<(Vec<u8>, CapturedSourceMetadataRow)>,
    duplicate_label: &str,
) -> Result<Vec<(Vec<u8>, CapturedSourceMetadataRow)>, String> {
    if !rows.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        rows.sort_by(|(left, _), (right, _)| left.cmp(right));
        if let Some(duplicate) = rows.windows(2).find(|pair| pair[0].0 == pair[1].0) {
            return Err(format!("{duplicate_label}: {:?}", duplicate[0].0));
        }
    }
    Ok(rows)
}

fn finish_capture_index(
    rows: Vec<(Vec<u8>, CapturedSourceMetadataRow)>,
    duplicate_label: &str,
) -> Result<CanonicalFilesystemMetadataIndex, String> {
    let rows = canonicalize_capture_rows(rows, duplicate_label)?;
    let commitment = canonical_build_source_content_commitment(&rows)?;
    CanonicalFilesystemMetadataIndex::version_1(
        commitment,
        rows.into_iter()
            .map(|(path, row)| CanonicalFilesystemMetadataRow::new(path, row.kind)),
    )
    .map_err(|error| format!("could not construct canonical Source metadata: {error}"))
}

/// What a capture keeps beside each metadata row: nothing for a metadata-only
/// snapshot (files are hashed as they stream), or the entry's bytes for a
/// retained source input.
trait CapturedRowPayload: Sized {
    fn directory() -> Self;
    fn file(
        path: &Path,
        metadata: &std::fs::Metadata,
        executable: bool,
    ) -> Result<(Option<[u8; 32]>, Self), String>;
    fn symlink(target: Vec<u8>) -> (Option<[u8; 32]>, Self);
}

impl CapturedRowPayload for () {
    fn directory() -> Self {}

    fn file(
        path: &Path,
        metadata: &std::fs::Metadata,
        _executable: bool,
    ) -> Result<(Option<[u8; 32]>, Self), String> {
        Ok((Some(hash_canonical_source_file(path, metadata)?), ()))
    }

    fn symlink(target: Vec<u8>) -> (Option<[u8; 32]>, Self) {
        (Some(crate::digest_encoder::content_identity(&target)), ())
    }
}

impl CapturedRowPayload for CapturedSourceEntry {
    fn directory() -> Self {
        Self::Directory
    }

    fn file(
        path: &Path,
        metadata: &std::fs::Metadata,
        executable: bool,
    ) -> Result<(Option<[u8; 32]>, Self), String> {
        let entry = Self::file(read_canonical_source_file(path, metadata)?, executable);
        Ok((entry.content_digest(), entry))
    }

    fn symlink(target: Vec<u8>) -> (Option<[u8; 32]>, Self) {
        let entry = Self::symlink(target);
        (entry.content_digest(), entry)
    }
}

fn capture_physical_row<T: CapturedRowPayload>(
    path: &Path,
    metadata: &std::fs::Metadata,
    aggregate_content_bytes: &mut u64,
) -> Result<(CapturedSourceMetadataRow, T), String> {
    if metadata.is_dir() {
        #[cfg(unix)]
        require_canonical_mode(path, metadata, 0o555)?;
        return Ok((
            CapturedSourceMetadataRow {
                kind: CanonicalFilesystemMetadataRowKind::Directory,
                content_digest: None,
            },
            T::directory(),
        ));
    }
    if metadata.is_file() {
        let executable = canonical_file_executable(path, metadata)?;
        charge_canonical_source_content(aggregate_content_bytes, metadata.len())?;
        let (content_digest, payload) = T::file(path, metadata, executable)?;
        return Ok((
            CapturedSourceMetadataRow {
                kind: CanonicalFilesystemMetadataRowKind::File {
                    executable,
                    logical_byte_length: metadata.len(),
                },
                content_digest,
            },
            payload,
        ));
    }
    if metadata.file_type().is_symlink() {
        let (target, target_length) = crate::source::canonical_fs::canonical_symlink_target(
            path,
            aggregate_content_bytes,
            CANONICAL_BUILD_SOURCE_CONTENT_BYTE_LIMIT,
        )?;
        let (content_digest, payload) = T::symlink(target);
        return Ok((
            CapturedSourceMetadataRow {
                kind: CanonicalFilesystemMetadataRowKind::Symlink {
                    target_spelling_logical_byte_length: target_length,
                },
                content_digest,
            },
            payload,
        ));
    }
    Err(format!(
        "physical Source path {} has an unsupported filesystem kind",
        path.display()
    ))
}

fn charge_canonical_source_content(total: &mut u64, amount: u64) -> Result<(), String> {
    *total = total
        .checked_add(amount)
        .filter(|total| *total <= CANONICAL_BUILD_SOURCE_CONTENT_BYTE_LIMIT)
        .ok_or_else(|| {
            format!(
                "canonical Source content exceeds its {CANONICAL_BUILD_SOURCE_CONTENT_BYTE_LIMIT}-byte ceiling"
            )
        })?;
    Ok(())
}

fn canonical_build_source_content_commitment(
    rows: &[(Vec<u8>, CapturedSourceMetadataRow)],
) -> Result<[u8; 32], String> {
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(CANONICAL_BUILD_SOURCE_CONTENT_DOMAIN);
    digest.u32(CANONICAL_FILESYSTEM_METADATA_POLICY_VERSION);
    digest.u64(
        u64::try_from(rows.len())
            .map_err(|_| "canonical Source row count exceeds u64".to_owned())?,
    );
    for (path, row) in rows {
        digest.bytes(path);
        match row.kind {
            CanonicalFilesystemMetadataRowKind::Directory => digest.byte(0),
            CanonicalFilesystemMetadataRowKind::File {
                executable,
                logical_byte_length,
            } => {
                digest.byte(1);
                digest.byte(u8::from(executable));
                digest.u64(logical_byte_length);
                digest.raw(
                    &row.content_digest
                        .ok_or_else(|| "source file is missing a content digest".to_owned())?,
                );
            }
            CanonicalFilesystemMetadataRowKind::Symlink {
                target_spelling_logical_byte_length,
            } => {
                digest.byte(2);
                digest.u64(target_spelling_logical_byte_length);
                digest.raw(
                    &row.content_digest.ok_or_else(|| {
                        "canonical Source symlink omits content digest".to_owned()
                    })?,
                );
            }
        }
    }
    Ok(digest.finish())
}

#[cfg(unix)]
fn os_str_from_bytes(bytes: &[u8]) -> Result<std::ffi::OsString, String> {
    use std::os::unix::ffi::OsStrExt;
    Ok(std::ffi::OsStr::from_bytes(bytes).to_os_string())
}

#[cfg(not(unix))]
fn os_str_from_bytes(bytes: &[u8]) -> Result<std::ffi::OsString, String> {
    std::str::from_utf8(bytes)
        .map(std::ffi::OsString::from)
        .map_err(|_| "physical Source path is not portable UTF-8".to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dir_row() -> CapturedSourceMetadataRow {
        CapturedSourceMetadataRow {
            kind: CanonicalFilesystemMetadataRowKind::Directory,
            content_digest: None,
        }
    }

    #[test]
    fn canonicalize_capture_rows_preserves_sorted_and_sorts_unsorted() {
        let sorted = canonicalize_capture_rows(
            vec![
                (Vec::new(), dir_row()),
                (b"a.omg".to_vec(), dir_row()),
                (b"dir".to_vec(), dir_row()),
                (b"dir/b.omg".to_vec(), dir_row()),
            ],
            "source snapshot contains duplicate path",
        )
        .expect("sorted rows must canonicalize cleanly");
        let sorted_paths: Vec<&[u8]> = sorted.iter().map(|(p, _)| p.as_slice()).collect();
        assert_eq!(
            sorted_paths,
            vec![
                b"".as_slice(),
                b"a.omg".as_slice(),
                b"dir".as_slice(),
                b"dir/b.omg".as_slice(),
            ]
        );

        let unsorted = canonicalize_capture_rows(
            vec![
                (b"dir/b.omg".to_vec(), dir_row()),
                (b"a.omg".to_vec(), dir_row()),
                (Vec::new(), dir_row()),
                (b"dir".to_vec(), dir_row()),
            ],
            "source directory scan found duplicate path",
        )
        .expect("unsorted rows must sort into canonical byte order");
        let unsorted_paths: Vec<&[u8]> = unsorted.iter().map(|(p, _)| p.as_slice()).collect();
        assert_eq!(unsorted_paths, sorted_paths);
    }

    #[test]
    fn canonicalize_capture_rows_rejects_duplicate_paths_with_exact_label() {
        let error = canonicalize_capture_rows(
            vec![
                (b"dir/b.omg".to_vec(), dir_row()),
                (Vec::new(), dir_row()),
                (b"dir/b.omg".to_vec(), dir_row()),
            ],
            "source snapshot contains duplicate path",
        )
        .expect_err("duplicate paths must be rejected");
        assert!(
            error.starts_with("source snapshot contains duplicate path:"),
            "unexpected error: {error}"
        );
    }

    #[test]
    fn retained_entries_input_produces_identical_commitment_regardless_of_input_order() {
        let file_a = CapturedSourceEntry::file(b"alpha".to_vec(), false);
        let file_b = CapturedSourceEntry::file(b"beta".to_vec(), true);
        let ordered = retained_entries_input([
            Ok((b"a.omg".to_vec(), file_a.clone())),
            Ok((b"dir".to_vec(), CapturedSourceEntry::Directory)),
            Ok((b"dir/b.omg".to_vec(), file_b.clone())),
        ])
        .expect("ordered entries");
        let shuffled = retained_entries_input([
            Ok((b"dir/b.omg".to_vec(), file_b)),
            Ok((b"a.omg".to_vec(), file_a)),
            Ok((b"dir".to_vec(), CapturedSourceEntry::Directory)),
        ])
        .expect("shuffled entries");
        assert_eq!(
            ordered.canonical_source_metadata(),
            shuffled.canonical_source_metadata()
        );
    }

    #[test]
    fn retained_entries_input_rejects_duplicate_paths() {
        let file = CapturedSourceEntry::file(b"same".to_vec(), false);
        let error = retained_entries_input([
            Ok((b"a.omg".to_vec(), file.clone())),
            Ok((b"a.omg".to_vec(), file)),
        ])
        .expect_err("duplicate retained paths must fail");
        assert!(
            error.starts_with("source snapshot contains duplicate path:"),
            "unexpected error: {error}"
        );
    }
}
