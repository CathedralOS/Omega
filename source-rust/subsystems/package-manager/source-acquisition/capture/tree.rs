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
        Self {
            entries,
            utf8_views,
            content_digests,
        }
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
        let index = self.get_index(path)?;
        match self.entries[index].1 {
            CapturedSourceNode::Directory | CapturedSourceNode::File { .. } => Some(index),
            CapturedSourceNode::Symlink { .. } => None,
        }
    }

    fn resolve_direct(&self, path: &Path) -> Option<&CapturedSourceNode> {
        self.resolve_direct_index(path)
            .map(|index| &self.entries[index].1)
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
        let start = if prefix.as_os_str().is_empty() {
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
        };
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
            || self.canonicalize(path).is_ok()
    }

    pub fn is_file(&self, path: &Path) -> bool {
        if let Some(node) = self.resolve_direct(path) {
            return matches!(node, CapturedSourceNode::File { .. });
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
        self.canonicalize(path).is_ok_and(|resolved| {
            resolved.as_os_str().is_empty()
                || matches!(self.get(&resolved), Some(CapturedSourceNode::Directory))
        })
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

    // Caller must pass an `Arc<str>` backed by the exact same allocation as the
    // stored `File` bytes (asserted below) so `utf8_views` never diverges from `entries`.
    pub(crate) fn retain_text(&self, path: &Path, text: Arc<str>) {
        let index = self.get_index(path).expect("selected file");
        let CapturedSourceNode::File { bytes, .. } = &self.entries[index].1 else {
            unreachable!()
        };
        assert!(std::ptr::eq(bytes.as_ref(), text.as_bytes()));
        let _ = self.utf8_views[index].set(Some(text));
    }

    pub(crate) fn retain_shared_digest(&self, path: &Path, digest: Arc<OnceLock<[u8; 32]>>) {
        let index = self.get_index(path).expect("selected file");
        debug_assert!(matches!(
            self.entries[index].1,
            CapturedSourceNode::File { .. }
        ));
        let _ = self.content_digests[index].set(DigestSlot::Shared(digest));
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
}
