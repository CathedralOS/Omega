// Package-relative immutable source tree (`CapturedSourceTree`) with explicit parent directories, contained symlink resolution, and lazily cached UTF-8 views.

use std::collections::VecDeque;
use std::ffi::OsString;
use std::io;
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, OnceLock};

#[derive(Clone, Debug, PartialEq, Eq, record_storage::Record)]
pub enum CapturedSourceNode {
    Directory,
    File { bytes: Arc<[u8]>, executable: bool },
    Symlink { target: PathBuf },
}

/// BLAKE3 content digest guaranteed to match a file node's exact immutable bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedContentDigest([u8; 32]);

impl VerifiedContentDigest {
    pub const fn as_bytes(self) -> [u8; 32] {
        self.0
    }
}

enum DigestSlot {
    Shared(Arc<OnceLock<[u8; 32]>>),
    Computed([u8; 32]),
}

#[derive(Default)]
pub struct CapturedSourceTree {
    entries: Vec<(PathBuf, CapturedSourceNode)>, // Strictly sorted unique canonical relative paths; every ancestor is an explicit `Directory`.
    // Lazily validated UTF-8 views indexed alongside `entries` so repeated
    // reads share one `Arc<str>` without re-validating or copying bytes.
    utf8_views: Box<[OnceLock<Option<Arc<str>>>]>,
    // Lazily computed BLAKE3 content digests indexed alongside `entries`;
    // shared across overlapping local captures via `SourceReads`.
    content_digests: Box<[OnceLock<DigestSlot>]>,
    has_symlinks: bool, // Without links, a canonical spelling absent from `entries` names nothing.
    tree_digest: OnceLock<[u8; 32]>, // Canonical `omega-source-tree-v4` digest of `entries`.
}

impl std::fmt::Debug for CapturedSourceTree {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("CapturedSourceTree")
            .field("entries", &self.entries)
            .finish()
    }
}

impl PartialEq for CapturedSourceTree {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self, other) || self.entries == other.entries
    }
}

impl Eq for CapturedSourceTree {}

impl record_storage::Record for CapturedSourceTree {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.sequence(self.entries.len())?;
        for (path, node) in &self.entries {
            path.write(output)?;
            node.write(output)?;
        }
        Ok(())
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let length = input.sequence::<(PathBuf, CapturedSourceNode)>()?;
        let mut entries: Vec<(PathBuf, CapturedSourceNode)> = Vec::with_capacity(length);
        let mut sorted = true;
        for _ in 0..length {
            let path = PathBuf::read(input)?;
            validate_entry_path(&path)
                .map_err(|_| input.error("captured entry path is not canonical"))?;
            let node = CapturedSourceNode::read(input)?;
            if entries.last().is_some_and(|(last, _)| last >= &path) {
                sorted = false;
            }
            entries.push((path, node));
        }
        if !sorted {
            entries.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            if entries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(input.error("duplicate map key"));
            }
        }
        if verify_explicit_parent_directories(&entries).is_err() {
            return Err(input.error("captured parent is not an explicit directory"));
        }
        Ok(Self::from_sorted_entries(entries))
    }
}

impl CapturedSourceTree {
    fn from_sorted_entries(entries: Vec<(PathBuf, CapturedSourceNode)>) -> Self {
        let count = entries.len();
        let utf8_views = std::iter::repeat_with(OnceLock::new).take(count).collect();
        let content_digests = std::iter::repeat_with(OnceLock::new).take(count).collect();
        let has_symlinks = entries
            .iter()
            .any(|(_, node)| matches!(node, CapturedSourceNode::Symlink { .. }));
        Self {
            entries,
            utf8_views,
            content_digests,
            has_symlinks,
            tree_digest: OnceLock::new(),
        }
    }

    pub fn has_symlinks(&self) -> bool {
        self.has_symlinks
    }

    pub fn tree_digest(&self) -> [u8; 32] {
        *self.tree_digest.get_or_init(|| {
            let mut rows: Vec<(Vec<u8>, usize)> = self
                .entries
                .iter()
                .enumerate()
                .map(|(index, (path, _))| {
                    (
                        crate::source_acquisition::tree::capture::canonical_relative_path_bytes(
                            path,
                        ),
                        index,
                    )
                })
                .collect();
            if !rows.is_sorted_by(|left, right| left.0 <= right.0) {
                rows.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            }
            let mut hasher =
                crate::source_acquisition::tree::identity::SourceIdentityHasher::new(rows.len());
            for (relative_bytes, index) in &rows {
                match &self.entries[*index].1 {
                    CapturedSourceNode::Directory => {
                        hasher.add_directory(
                            relative_bytes,
                            crate::source_acquisition::limits::CANONICAL_DIRECTORY_MODE,
                        );
                    }
                    CapturedSourceNode::File { bytes, executable } => {
                        hasher
                            .add_file(relative_bytes, *executable, bytes.as_ref())
                            .expect("captured source tree fits u64 byte limit");
                    }
                    CapturedSourceNode::Symlink { target } => {
                        hasher.add_symlink(relative_bytes, target.as_os_str().as_encoded_bytes());
                    }
                }
            }
            hasher.finish_with_digest().1
        })
    }

    pub fn entries_slice(&self) -> &[(PathBuf, CapturedSourceNode)] {
        &self.entries
    }

    /// Return the verified BLAKE3 content digest of the `File` entry at `index`,
    /// computing it at most once across overlapping captures sharing the same
    /// verified `SourceReads` observation.
    pub fn content_digest_at(&self, index: usize) -> Option<VerifiedContentDigest> {
        let (_, CapturedSourceNode::File { bytes, .. }) = self.entries.get(index)? else {
            return None;
        };
        let digest = match self.content_digests[index].get() {
            Some(DigestSlot::Shared(cell)) => *cell.get_or_init(|| {
                crate::source_acquisition::digest_encoder::content_identity(bytes.as_ref())
            }),
            Some(DigestSlot::Computed(digest)) => *digest,
            None => {
                let computed =
                    crate::source_acquisition::digest_encoder::content_identity(bytes.as_ref());
                let _ = self.content_digests[index].set(DigestSlot::Computed(computed));
                computed
            }
        };
        Some(VerifiedContentDigest(digest))
    }

    fn get_index(&self, path: &Path) -> Option<usize> {
        if is_clean_direct_path(path) {
            return self.clean_index(path);
        }
        let (first, _) = self.entries.first()?;
        match first.as_path().cmp(path) {
            std::cmp::Ordering::Equal => return Some(0),
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Less => {}
        }
        let last_index = self.entries.len() - 1;
        if last_index == 0 {
            return None;
        }
        let (last, _) = &self.entries[last_index];
        match last.as_path().cmp(path) {
            std::cmp::Ordering::Equal => return Some(last_index),
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Greater => {}
        }
        if last_index <= 1 {
            return None;
        }
        self.entries[1..last_index]
            .binary_search_by(|(existing, _)| existing.as_path().cmp(path))
            .ok()
            .map(|slot| slot + 1)
    }

    /// Binary search for a path that satisfies `is_clean_direct_path`. Stored
    /// entries are canonical too, so comparing spellings gives `Path` order
    /// without parsing either side into components at every probe.
    fn clean_index(&self, path: &Path) -> Option<usize> {
        let target = path.as_os_str().as_encoded_bytes();
        self.entries
            .binary_search_by(|(existing, _)| {
                compare_canonical_spellings(existing.as_os_str().as_encoded_bytes(), target)
            })
            .ok()
    }

    /// True when `path` is a canonical spelling that this link-free tree does
    /// not hold, so walking its components could only rediscover its absence.
    fn is_certainly_absent(&self, path: &Path) -> bool {
        !self.has_symlinks && is_clean_direct_path(path) && self.clean_index(path).is_none()
    }

    fn get(&self, path: &Path) -> Option<&CapturedSourceNode> {
        self.get_index(path).map(|index| &self.entries[index].1)
    }

    /// Resolves an already-canonical relative file or directory entry directly in
    /// one binary search without allocating component queues or walking prefixes.
    /// Sound because both `new` and `Record::read` guarantee every ancestor of a
    /// stored entry is an explicit `Directory` (never a `Symlink` or `File`).
    fn resolve_direct_index(&self, path: &Path) -> Option<usize> {
        if !is_clean_direct_path(path) {
            return None;
        }
        let index = self.clean_index(path)?;
        match self.entries[index].1 {
            CapturedSourceNode::Directory | CapturedSourceNode::File { .. } => Some(index),
            CapturedSourceNode::Symlink { .. } => None,
        }
    }

    fn resolve_direct(&self, path: &Path) -> Option<&CapturedSourceNode> {
        self.resolve_direct_index(path)
            .map(|index| &self.entries[index].1)
    }

    pub(crate) fn from_observed_entries_with_digest(
        mut observed: Vec<(
            PathBuf,
            CapturedSourceNode,
            Option<Arc<str>>,
            Option<Arc<OnceLock<[u8; 32]>>>,
        )>,
        precomputed_digest: Option<[u8; 32]>,
    ) -> io::Result<Self> {
        let mut sorted = true;
        for index in 0..observed.len() {
            validate_entry_path(&observed[index].0)?;
            if index > 0 && observed[index - 1].0 >= observed[index].0 {
                sorted = false;
            }
        }
        if !sorted {
            observed.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            if let Some(pair) = observed.windows(2).find(|pair| pair[0].0 == pair[1].0) {
                return Err(path_error(
                    io::ErrorKind::AlreadyExists,
                    &pair[1].0,
                    "duplicate captured entry",
                ));
            }
        }
        let count = observed.len();
        let mut entries = Vec::with_capacity(count);
        let mut utf8_views = Vec::with_capacity(count);
        let mut content_digests = Vec::with_capacity(count);
        let mut has_symlinks = false;
        for (path, node, text_view, shared_digest) in observed {
            if matches!(node, CapturedSourceNode::Symlink { .. }) {
                has_symlinks = true;
            }
            let view_slot = OnceLock::new();
            if let Some(text) = text_view {
                if let CapturedSourceNode::File { bytes, .. } = &node {
                    assert!(std::ptr::eq(bytes.as_ref(), text.as_bytes()));
                } else {
                    unreachable!("retained text view must belong to a file entry");
                }
                let _ = view_slot.set(Some(text));
            }
            let digest_slot = OnceLock::new();
            if let Some(digest) = shared_digest {
                debug_assert!(matches!(node, CapturedSourceNode::File { .. }));
                let _ = digest_slot.set(DigestSlot::Shared(digest));
            }
            entries.push((path, node));
            utf8_views.push(view_slot);
            content_digests.push(digest_slot);
        }
        if let Err(missing_parent_child) = verify_explicit_parent_directories(&entries) {
            return Err(path_error(
                io::ErrorKind::InvalidInput,
                missing_parent_child,
                "captured parent is not an explicit directory",
            ));
        }
        let tree_digest = OnceLock::new();
        if let Some(digest) = precomputed_digest {
            let _ = tree_digest.set(digest);
        }
        Ok(Self {
            entries,
            utf8_views: utf8_views.into_boxed_slice(),
            content_digests: content_digests.into_boxed_slice(),
            has_symlinks,
            tree_digest,
        })
    }

    pub(crate) fn observed_entries_under(
        &self,
        prefix: &Path,
        include: impl Fn(&Path) -> bool,
    ) -> Vec<(
        PathBuf,
        CapturedSourceNode,
        Option<Arc<str>>,
        Option<Arc<OnceLock<[u8; 32]>>>,
    )> {
        let start = self.prefix_start(prefix);
        let mut observed = Vec::new();
        for index in start..self.entries.len() {
            let (path, node) = &self.entries[index];
            if !prefix.as_os_str().is_empty() && !path.starts_with(prefix) {
                break;
            }
            let Ok(relative) = path.strip_prefix(prefix) else {
                continue;
            };
            if relative.as_os_str().is_empty() || !include(relative) {
                continue;
            }
            let text_view = self.utf8_views[index]
                .get()
                .and_then(|value| value.as_ref().map(Arc::clone));
            let shared_digest = match self.content_digests[index].get() {
                Some(DigestSlot::Shared(cell)) => Some(Arc::clone(cell)),
                Some(DigestSlot::Computed(digest)) => {
                    let cell = Arc::new(OnceLock::new());
                    let _ = cell.set(*digest);
                    Some(cell)
                }
                None => None,
            };
            observed.push((relative.to_owned(), node.clone(), text_view, shared_digest));
        }
        observed
    }

    fn prefix_start(&self, prefix: &Path) -> usize {
        if prefix.as_os_str().is_empty() {
            0
        } else if let Some((first, _)) = self.entries.first() {
            if first.as_path() >= prefix {
                0
            } else {
                let last_index = self.entries.len() - 1;
                if self.entries[last_index].0.as_path() < prefix {
                    self.entries.len()
                } else if last_index <= 1 {
                    1
                } else {
                    1 + self.entries[1..last_index]
                        .partition_point(|(path, _)| path.as_path() < prefix)
                }
            }
        } else {
            0
        }
    }

    pub fn new(
        entries: impl IntoIterator<Item = (PathBuf, CapturedSourceNode)>,
    ) -> io::Result<Self> {
        let entries = entries.into_iter();
        let mut captured_entries: Vec<(PathBuf, CapturedSourceNode)> =
            Vec::with_capacity(entries.size_hint().0);
        let mut sorted = true;
        for (path, node) in entries {
            validate_entry_path(&path)?;
            if captured_entries
                .last()
                .is_some_and(|(last, _)| last >= &path)
            {
                sorted = false;
            }
            captured_entries.push((path, node));
        }
        if !sorted {
            captured_entries.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            if let Some(pair) = captured_entries
                .windows(2)
                .find(|pair| pair[0].0 == pair[1].0)
            {
                return Err(path_error(
                    io::ErrorKind::AlreadyExists,
                    &pair[1].0,
                    "duplicate captured entry",
                ));
            }
        }
        if let Err(missing_parent_child) = verify_explicit_parent_directories(&captured_entries) {
            return Err(path_error(
                io::ErrorKind::InvalidInput,
                missing_parent_child,
                "captured parent is not an explicit directory",
            ));
        }
        Ok(Self::from_sorted_entries(captured_entries))
    }

    pub fn entries(&self) -> impl Iterator<Item = (&Path, &CapturedSourceNode)> {
        self.entries
            .iter()
            .map(|(path, node)| (path.as_path(), node))
    }

    pub fn entries_under<'a>(
        &'a self,
        prefix: &'a Path,
    ) -> impl Iterator<Item = (&'a Path, &'a CapturedSourceNode)> {
        let start = self.prefix_start(prefix);
        self.entries[start..]
            .iter()
            .take_while(move |(path, _)| prefix.as_os_str().is_empty() || path.starts_with(prefix))
            .map(|(path, node)| (path.as_path(), node))
    }

    pub fn canonicalize(&self, path: &Path) -> io::Result<PathBuf> {
        if path.as_os_str().is_empty() {
            return Ok(PathBuf::new());
        }
        if self.resolve_direct(path).is_some() {
            return Ok(path.to_path_buf());
        }
        let mut remaining = relative_components_with_directory_marker(path)?;
        let mut lexical_depth = 0usize;
        for component in &remaining {
            if component == "." {
                continue;
            }
            if component == ".." {
                lexical_depth = lexical_depth.checked_sub(1).ok_or_else(|| {
                    path_error(
                        io::ErrorKind::PermissionDenied,
                        path,
                        "path escapes captured root",
                    )
                })?;
            } else {
                lexical_depth += 1;
            }
        }
        let mut resolved = PathBuf::new();
        let mut link_traversals = 0usize;
        while let Some(component) = remaining.pop_front() {
            if component == "." {
                continue;
            }
            if component == ".." {
                if !resolved.pop() {
                    return Err(path_error(
                        io::ErrorKind::PermissionDenied,
                        path,
                        "path escapes captured root",
                    ));
                }
                continue;
            }
            resolved.push(component);
            match self.get(&resolved) {
                Some(CapturedSourceNode::Directory) => {}
                Some(CapturedSourceNode::File { .. }) => {
                    if !remaining.is_empty() {
                        return Err(path_error(
                            io::ErrorKind::NotADirectory,
                            &resolved,
                            "captured path component is a file",
                        ));
                    }
                }
                Some(CapturedSourceNode::Symlink { target }) => {
                    link_traversals += 1;
                    if link_traversals > 64 {
                        return Err(path_error(
                            io::ErrorKind::InvalidData,
                            path,
                            "captured symlink cycle or traversal limit exceeded",
                        ));
                    }
                    if target.as_os_str().is_empty() {
                        return Err(path_error(
                            io::ErrorKind::InvalidInput,
                            &resolved,
                            "captured symlink target is empty",
                        ));
                    }
                    let mut target_components = relative_components_with_directory_marker(target)
                        .map_err(|_| {
                        path_error(
                            io::ErrorKind::PermissionDenied,
                            &resolved,
                            "captured symlink target is not a contained relative path",
                        )
                    })?;
                    resolved.pop();
                    target_components.append(&mut remaining);
                    remaining = target_components;
                }
                None => {
                    return Err(path_error(
                        io::ErrorKind::NotFound,
                        &resolved,
                        "captured entry is absent",
                    ));
                }
            }
        }
        Ok(resolved)
    }

    pub fn exists(&self, path: &Path) -> bool {
        path.as_os_str().is_empty()
            || self.resolve_direct(path).is_some()
            || (!self.is_certainly_absent(path) && self.canonicalize(path).is_ok())
    }

    pub fn is_file(&self, path: &Path) -> bool {
        if let Some(node) = self.resolve_direct(path) {
            return matches!(node, CapturedSourceNode::File { .. });
        }
        if self.is_certainly_absent(path) {
            return false;
        }
        self.canonicalize(path).is_ok_and(|resolved| {
            matches!(self.get(&resolved), Some(CapturedSourceNode::File { .. }))
        })
    }

    pub fn is_dir(&self, path: &Path) -> bool {
        if path.as_os_str().is_empty() {
            return true;
        }
        if let Some(node) = self.resolve_direct(path) {
            return matches!(node, CapturedSourceNode::Directory);
        }
        if self.is_certainly_absent(path) {
            return false;
        }
        self.canonicalize(path).is_ok_and(|resolved| {
            resolved.as_os_str().is_empty()
                || matches!(self.get(&resolved), Some(CapturedSourceNode::Directory))
        })
    }

    /// Whether `path` names a captured file holding exactly `expected`.
    pub fn file_bytes_eq(&self, path: &Path, expected: &[u8]) -> bool {
        !self.is_certainly_absent(path)
            && self.file_bytes(path).is_ok_and(|bytes| bytes == expected)
    }

    pub fn file_bytes(&self, path: &Path) -> io::Result<&[u8]> {
        if let Some(node) = self.resolve_direct(path) {
            return read_node_bytes(path, node);
        }
        let resolved = self.canonicalize(path)?;
        match self.get(&resolved) {
            Some(node) => read_node_bytes(path, node),
            None => Err(path_error(
                io::ErrorKind::IsADirectory,
                path,
                "captured source is a directory",
            )),
        }
    }

    pub fn read_to_string(&self, path: &Path) -> io::Result<Arc<str>> {
        let index = if let Some(index) = self.resolve_direct_index(path) {
            index
        } else {
            let resolved = self.canonicalize(path)?;
            self.get_index(&resolved).ok_or_else(|| {
                path_error(
                    io::ErrorKind::IsADirectory,
                    path,
                    "captured source is a directory",
                )
            })?
        };
        let bytes = read_node_bytes(path, &self.entries[index].1)?;
        let text =
            self.utf8_views[index].get_or_init(|| std::str::from_utf8(bytes).ok().map(Arc::from));
        text.as_ref().map(Arc::clone).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "stream did not contain valid UTF-8",
            )
        })
    }
}

fn read_node_bytes<'a>(path: &Path, node: &'a CapturedSourceNode) -> io::Result<&'a [u8]> {
    match node {
        CapturedSourceNode::File { bytes, .. } => Ok(bytes.as_ref()),
        CapturedSourceNode::Directory | CapturedSourceNode::Symlink { .. } => Err(path_error(
            io::ErrorKind::IsADirectory,
            path,
            "captured source is a directory",
        )),
    }
}

fn verify_explicit_parent_directories(
    entries: &[(PathBuf, CapturedSourceNode)],
) -> Result<(), &Path> {
    // `entries` is strictly sorted in component-by-component `PathBuf` pre-order,
    // so every explicit parent directory precedes all of its descendants and stays
    // an ancestor of every entry until its subtree ends.
    let mut open_directories: Vec<&Path> = Vec::new();
    for (path, node) in entries {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            while let Some(&top) = open_directories.last() {
                if top == parent {
                    break;
                }
                if parent.starts_with(top) {
                    return Err(path.as_path());
                }
                open_directories.pop();
            }
            if open_directories.is_empty() {
                return Err(path.as_path());
            }
        }
        if matches!(node, CapturedSourceNode::Directory) {
            open_directories.push(path.as_path());
        }
    }
    Ok(())
}

/// Orders two canonical relative spellings as `Path` orders their components:
/// a finished component sorts before a longer one that extends it.
fn compare_canonical_spellings(left: &[u8], right: &[u8]) -> std::cmp::Ordering {
    let is_separator = |byte: u8| byte == b'/' || (cfg!(windows) && byte == b'\\');
    let rank = |byte: u8| {
        if is_separator(byte) {
            0
        } else {
            u16::from(byte) + 1
        }
    };
    let mut offset = 0usize;
    loop {
        offset += shared_prefix_length(&left[offset..], &right[offset..]);
        match (left.get(offset), right.get(offset)) {
            (None, None) => return std::cmp::Ordering::Equal,
            (None, Some(_)) => return std::cmp::Ordering::Less,
            (Some(_), None) => return std::cmp::Ordering::Greater,
            (Some(&left_byte), Some(&right_byte)) => {
                match rank(left_byte).cmp(&rank(right_byte)) {
                    // Windows spells one separator as either `/` or `\`.
                    std::cmp::Ordering::Equal => offset += 1,
                    std::cmp::Ordering::Less => return std::cmp::Ordering::Less,
                    std::cmp::Ordering::Greater => return std::cmp::Ordering::Greater,
                }
            }
        }
    }
}

fn shared_prefix_length(left: &[u8], right: &[u8]) -> usize {
    let (left_words, _) = left.as_chunks::<8>();
    let (right_words, _) = right.as_chunks::<8>();
    let equal_words = left_words
        .iter()
        .zip(right_words)
        .take_while(|(left_word, right_word)| left_word == right_word)
        .count();
    let start = equal_words * 8;
    start
        + left[start..]
            .iter()
            .zip(&right[start..])
            .take_while(|(left_byte, right_byte)| left_byte == right_byte)
            .count()
}

fn is_clean_direct_path(path: &Path) -> bool {
    let bytes = path.as_os_str().as_encoded_bytes();
    if bytes.is_empty() || bytes.contains(&0) {
        return false;
    }
    #[cfg(not(windows))]
    {
        if bytes[0] == b'/' || *bytes.last().expect("nonempty path") == b'/' {
            return false;
        }
        bytes
            .split(|&byte| byte == b'/')
            .all(|segment| !segment.is_empty() && segment != b"." && segment != b"..")
    }
    #[cfg(windows)]
    {
        if bytes.contains(&b'/')
            || bytes.contains(&b':')
            || bytes[0] == b'\\'
            || *bytes.last().expect("nonempty path") == b'\\'
        {
            return false;
        }
        bytes
            .split(|&byte| byte == b'\\')
            .all(|segment| !segment.is_empty() && segment != b"." && segment != b"..")
    }
}

fn validate_entry_path(path: &Path) -> io::Result<()> {
    if is_clean_direct_path(path) {
        return Ok(());
    }
    #[cfg(not(windows))]
    {
        let bytes = path.as_os_str().as_encoded_bytes();
        if bytes.is_empty() {
            return Err(path_error(
                io::ErrorKind::InvalidInput,
                path,
                "captured entry path must be nonempty and canonical",
            ));
        }
        if bytes.contains(&0) {
            return Err(path_error(
                io::ErrorKind::InvalidInput,
                path,
                "invalid captured path spelling",
            ));
        }
        if bytes[0] == b'/' {
            return Err(path_error(
                io::ErrorKind::InvalidInput,
                path,
                "captured path must be relative",
            ));
        }
        if *bytes.last().expect("nonempty path") == b'/' {
            return Err(path_error(
                io::ErrorKind::InvalidInput,
                path,
                "captured entry path is not canonical",
            ));
        }
        for segment in bytes.split(|&byte| byte == b'/') {
            if segment.is_empty() || segment == b"." {
                return Err(path_error(
                    io::ErrorKind::InvalidInput,
                    path,
                    "captured entry path is not canonical",
                ));
            }
            if segment == b".." {
                return Err(path_error(
                    io::ErrorKind::InvalidInput,
                    path,
                    "captured entry path must be nonempty and canonical",
                ));
            }
        }
        Ok(())
    }
    #[cfg(windows)]
    {
        let components = relative_components(path)?;
        if components.is_empty() || components.iter().any(|component| component == "..") {
            return Err(path_error(
                io::ErrorKind::InvalidInput,
                path,
                "captured entry path must be nonempty and canonical",
            ));
        }
        let canonical: PathBuf = components.into_iter().collect();
        // Package-relative paths are authored with `/` on every host
        // (`targets/linux_arm64`), and on Windows that names the same entry as
        // the `\` spelling the components rebuild. Compare the given spelling
        // with its separators made native, so a portable spelling is canonical
        // there too while `a//b` and `a/./b` are still refused.
        let given = PathBuf::from(path.to_string_lossy().replace('/', "\\"));
        if canonical.as_os_str() != given.as_os_str() {
            return Err(path_error(
                io::ErrorKind::InvalidInput,
                path,
                "captured entry path is not canonical",
            ));
        }
        Ok(())
    }
}

fn path_requires_directory(path: &Path) -> bool {
    #[cfg(not(windows))]
    {
        let bytes = path.as_os_str().as_encoded_bytes();
        bytes.ends_with(b"/") || bytes.ends_with(b"/.")
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStrExt;
        let units: Vec<u16> = path.as_os_str().encode_wide().collect();
        let is_separator = |unit: u16| unit == u16::from(b'/') || unit == u16::from(b'\\');
        match units.as_slice() {
            [.., last] if is_separator(*last) => true,
            [.., previous, last] if is_separator(*previous) && *last == u16::from(b'.') => true,
            _ => false,
        }
    }
}

fn relative_components_with_directory_marker(path: &Path) -> io::Result<VecDeque<OsString>> {
    let mut components = relative_components(path)?;
    if path_requires_directory(path) {
        components.push_back(OsString::from("."));
    }
    Ok(components)
}

fn relative_components(path: &Path) -> io::Result<VecDeque<OsString>> {
    if path.as_os_str().as_encoded_bytes().contains(&0) {
        return Err(path_error(
            io::ErrorKind::InvalidInput,
            path,
            "invalid captured path spelling",
        ));
    }
    path.components()
        .filter_map(|component| match component {
            Component::Normal(name) => Some(Ok(name.to_os_string())),
            Component::ParentDir => Some(Ok(OsString::from(".."))),
            Component::CurDir => None,
            Component::RootDir | Component::Prefix(_) => Some(Err(path_error(
                io::ErrorKind::InvalidInput,
                path,
                "captured path must be relative",
            ))),
        })
        .collect()
}

fn path_error(kind: io::ErrorKind, path: &Path, message: &str) -> io::Error {
    io::Error::new(kind, format!("{message}: {}", path.display()))
}

#[cfg(test)]
mod tests {
    /// Entries are sorted by `Path` order, so the spelling comparison must give
    /// that order for every pair, including names that extend a sibling with a
    /// byte below the separator and either Windows separator.
    #[test]
    fn canonical_spellings_order_exactly_as_their_path_components() {
        use super::{compare_canonical_spellings, is_clean_direct_path};
        use std::path::Path;

        let mut spellings = vec![
            "a".to_string(),
            "a!".into(),
            "a-b".into(),
            "a.b".into(),
            "a/b".into(),
            "a/b/c".into(),
            "a/b-c/d".into(),
            "a0".into(),
            "ab".into(),
            "b".into(),
            "abcdefgh".into(),
            "abcdefgh/i".into(),
            "abcdefgh-i".into(),
            "abcdefghijklmnop/q".into(),
            "abcdefghijklmnop.q".into(),
            "\u{e9}/a".into(),
            "\u{e9}a".into(),
        ];
        if cfg!(windows) {
            let respelled: Vec<_> = spellings
                .iter()
                .map(|spelling| spelling.replace('/', "\\"))
                .collect();
            spellings.extend(respelled);
            spellings.push("a/b\\c".into());
        }
        for left in &spellings {
            // Windows entries may keep `/`, but only `\` spellings are looked up
            // through the index.
            assert_eq!(
                is_clean_direct_path(Path::new(left)),
                cfg!(not(windows)) || !left.contains('/'),
                "{left}"
            );
            for right in &spellings {
                assert_eq!(
                    compare_canonical_spellings(left.as_bytes(), right.as_bytes()),
                    Path::new(left).cmp(Path::new(right)),
                    "{left} against {right}"
                );
            }
        }
    }

    /// Absence is decided from the index only when no link could supply the
    /// path; a linked parent must still be followed.
    #[test]
    fn absent_paths_are_refused_and_linked_parents_are_still_followed() {
        use super::{CapturedSourceNode, CapturedSourceTree};
        use std::path::{Path, PathBuf};
        use std::sync::Arc;

        let file = || CapturedSourceNode::File {
            bytes: Arc::from(b"alpha".as_slice()),
            executable: false,
        };
        let plain = [
            (PathBuf::from("src"), CapturedSourceNode::Directory),
            (PathBuf::from("src/a.omg"), file()),
        ];
        let link_free = CapturedSourceTree::new(plain.clone()).unwrap();
        let linked = CapturedSourceTree::new(plain.into_iter().chain([(
            PathBuf::from("alias"),
            CapturedSourceNode::Symlink {
                target: PathBuf::from("src"),
            },
        )]))
        .unwrap();

        let through_link = Path::new("alias/a.omg");
        assert!(linked.exists(through_link) && linked.is_file(through_link));
        assert!(linked.is_dir(Path::new("alias")));
        assert!(linked.file_bytes_eq(through_link, b"alpha"));
        for tree in [&link_free, &linked] {
            assert!(tree.file_bytes_eq(Path::new("src/a.omg"), b"alpha"));
            assert!(tree.is_file(Path::new("src/./a.omg")));
            assert!(!tree.file_bytes_eq(Path::new("src/a.omg"), b"beta"));
            for absent in ["src/b.omg", "src/a.omg/b", "missing", "missing/a.omg"] {
                let absent = Path::new(absent);
                assert!(!tree.exists(absent), "{}", absent.display());
                assert!(!tree.is_file(absent) && !tree.is_dir(absent));
                assert!(!tree.file_bytes_eq(absent, b"alpha"));
            }
        }
        assert!(!link_free.exists(through_link));
    }

    /// A package-relative path spelled with `/` is canonical on every host,
    /// and a spelling with an empty or `.` component never is.
    #[test]
    fn a_portable_entry_path_is_canonical_and_a_redundant_one_is_not() {
        use super::validate_entry_path;
        use std::path::Path;
        assert!(validate_entry_path(Path::new("targets/linux_arm64")).is_ok());
        assert!(validate_entry_path(Path::new("main.omg")).is_ok());
        for redundant in [
            "targets//linux_arm64",
            "targets/./linux_arm64",
            "targets/",
            "../x",
        ] {
            assert!(
                validate_entry_path(Path::new(redundant)).is_err(),
                "{redundant} must be refused"
            );
        }
    }

    #[test]
    fn unsorted_construction_direct_lookup_and_symlink_fallback_agree() {
        use super::{CapturedSourceNode, CapturedSourceTree};
        use std::io::ErrorKind;
        use std::path::{Path, PathBuf};
        use std::sync::Arc;

        let file = |text: &str| CapturedSourceNode::File {
            bytes: Arc::from(text.as_bytes()),
            executable: false,
        };
        let tree = CapturedSourceTree::new([
            (PathBuf::from("src/z.omg"), file("zeta")),
            (PathBuf::from("src/a.omg"), file("alpha")),
            (
                PathBuf::from("src/link.omg"),
                CapturedSourceNode::Symlink {
                    target: PathBuf::from("a.omg"),
                },
            ),
            (PathBuf::from("src"), CapturedSourceNode::Directory),
            (PathBuf::from("src/m.omg"), file("mid")),
        ])
        .unwrap();

        // Direct fast path hits clean files and directories.
        assert!(tree.is_dir(Path::new("")));
        assert!(tree.exists(Path::new("")));
        assert!(tree.is_dir(Path::new("src")));
        assert!(tree.is_file(Path::new("src/a.omg")));
        assert_eq!(
            tree.canonicalize(Path::new("src/z.omg")).unwrap(),
            PathBuf::from("src/z.omg")
        );
        assert_eq!(
            tree.read_to_string(Path::new("src/m.omg"))
                .unwrap()
                .as_ref(),
            "mid"
        );
        assert_eq!(
            tree.read_to_string(Path::new("src")).unwrap_err().kind(),
            ErrorKind::IsADirectory
        );

        // Symlinks and non-canonical spellings still fall back to full resolution.
        assert_eq!(
            tree.canonicalize(Path::new("src/link.omg")).unwrap(),
            PathBuf::from("src/a.omg")
        );
        assert_eq!(
            tree.read_to_string(Path::new("src/./link.omg"))
                .unwrap()
                .as_ref(),
            "alpha"
        );
        assert_eq!(
            tree.canonicalize(Path::new("../escape"))
                .unwrap_err()
                .kind(),
            ErrorKind::PermissionDenied
        );

        // Duplicate entries on unsorted input are still rejected with AlreadyExists.
        let duplicate = CapturedSourceTree::new([
            (PathBuf::from("src/b.omg"), file("b1")),
            (PathBuf::from("src"), CapturedSourceNode::Directory),
            (PathBuf::from("src/b.omg"), file("b2")),
        ]);
        assert_eq!(duplicate.unwrap_err().kind(), ErrorKind::AlreadyExists);

        // Repeated reads (direct or through a symlink) share one UTF-8 Arc,
        // while non-UTF-8 files still report InvalidData.
        let first_alpha = tree.read_to_string(Path::new("src/a.omg")).unwrap();
        let second_alpha = tree.read_to_string(Path::new("src/a.omg")).unwrap();
        let symlink_alpha = tree.read_to_string(Path::new("src/./link.omg")).unwrap();
        assert!(Arc::ptr_eq(&first_alpha, &second_alpha));
        assert!(Arc::ptr_eq(&first_alpha, &symlink_alpha));

        let binary_tree = CapturedSourceTree::new([(
            PathBuf::from("raw.bin"),
            CapturedSourceNode::File {
                bytes: Arc::from(&[0xffu8, 0xfeu8][..]),
                executable: false,
            },
        )])
        .unwrap();
        assert_eq!(
            binary_tree
                .read_to_string(Path::new("raw.bin"))
                .unwrap_err()
                .kind(),
            ErrorKind::InvalidData
        );
        assert_eq!(
            binary_tree
                .read_to_string(Path::new("raw.bin"))
                .unwrap_err()
                .kind(),
            ErrorKind::InvalidData
        );
    }

    #[test]
    fn canonicalize_enforces_trailing_directory_markers_on_files_and_symlink_targets() {
        use super::{CapturedSourceNode, CapturedSourceTree};
        use std::io::ErrorKind;
        use std::path::{Path, PathBuf};
        use std::sync::Arc;

        let tree = CapturedSourceTree::new([
            (PathBuf::from("src"), CapturedSourceNode::Directory),
            (
                PathBuf::from("src/a.omg"),
                CapturedSourceNode::File {
                    bytes: Arc::from(b"alpha".as_slice()),
                    executable: false,
                },
            ),
            (
                PathBuf::from("src/file_with_slash"),
                CapturedSourceNode::Symlink {
                    target: PathBuf::from("a.omg/"),
                },
            ),
            (
                PathBuf::from("src/dir_link"),
                CapturedSourceNode::Symlink {
                    target: PathBuf::from("."),
                },
            ),
        ])
        .unwrap();

        assert_eq!(
            tree.canonicalize(Path::new("src/")).unwrap(),
            PathBuf::from("src")
        );
        assert_eq!(
            tree.canonicalize(Path::new("src/.")).unwrap(),
            PathBuf::from("src")
        );
        assert_eq!(
            tree.canonicalize(Path::new("src/dir_link/")).unwrap(),
            PathBuf::from("src")
        );
        for bad in ["src/a.omg/", "src/a.omg/.", "src/file_with_slash"] {
            assert_eq!(
                tree.canonicalize(Path::new(bad)).unwrap_err().kind(),
                ErrorKind::NotADirectory,
                "{bad} must fail with NotADirectory"
            );
            assert!(!tree.is_file(Path::new(bad)));
            assert!(!tree.exists(Path::new(bad)));
        }
    }

    #[test]
    fn tree_digest_uses_canonical_relative_path_byte_order() {
        use super::{CapturedSourceNode, CapturedSourceTree};
        use std::path::PathBuf;
        use std::sync::Arc;

        let tree = CapturedSourceTree::new([
            (PathBuf::from("foo"), CapturedSourceNode::Directory),
            (
                PathBuf::from("foo/a.omg"),
                CapturedSourceNode::File {
                    bytes: Arc::from(b"inside".as_slice()),
                    executable: false,
                },
            ),
            (
                PathBuf::from("foo.omg"),
                CapturedSourceNode::File {
                    bytes: Arc::from(b"dot".as_slice()),
                    executable: false,
                },
            ),
            (
                PathBuf::from("foo-bar.omg"),
                CapturedSourceNode::File {
                    bytes: Arc::from(b"dash".as_slice()),
                    executable: true,
                },
            ),
        ])
        .unwrap();

        let mut expected = crate::source_acquisition::tree::identity::SourceIdentityHasher::new(4);
        expected.add_directory(
            b"foo",
            crate::source_acquisition::limits::CANONICAL_DIRECTORY_MODE,
        );
        expected.add_file(b"foo-bar.omg", true, b"dash").unwrap();
        expected.add_file(b"foo.omg", false, b"dot").unwrap();
        expected.add_file(b"foo/a.omg", false, b"inside").unwrap();
        let expected_digest = expected.finish_with_digest().1;

        assert_eq!(tree.tree_digest(), expected_digest);

        let encoded = record_storage::encode(&tree, Default::default()).unwrap();
        let decoded: CapturedSourceTree =
            record_storage::decode(&encoded, Default::default()).unwrap();
        assert_eq!(decoded.tree_digest(), expected_digest);
    }
}
