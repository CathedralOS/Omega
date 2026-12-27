// Routes absolute and relative source lookups through mounted immutable `CapturedSourceTree` roots, falling back to physical disk only outside mounted subtrees.

use super::{CapturedSourceNode, CapturedSourceTree};
use std::borrow::Cow;
use std::ffi::{OsStr, OsString};
use std::io;
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

#[cfg(unix)]
#[inline]
fn is_clean_posix_path(bytes: &[u8]) -> bool {
    if bytes.first() != Some(&b'/') {
        return false;
    }
    if bytes.len() == 1 {
        return true;
    }
    if bytes[bytes.len() - 1] == b'/' {
        return false;
    }
    let mut seg_start = 1usize;
    let mut byte_index = 1usize;
    while byte_index <= bytes.len() {
        let is_end = byte_index == bytes.len() || bytes[byte_index] == b'/';
        if is_end {
            let seg_len = byte_index - seg_start;
            if seg_len == 0
                || (seg_len == 1 && bytes[seg_start] == b'.')
                || (seg_len == 2 && bytes[seg_start] == b'.' && bytes[seg_start + 1] == b'.')
            {
                return false;
            }
            seg_start = byte_index + 1;
        } else if bytes[byte_index] == b'\\' {
            return false;
        }
        byte_index += 1;
    }
    true
}

#[cfg(windows)]
#[inline]
fn is_clean_indexable_path(bytes: &[u8]) -> bool {
    let drive = bytes.strip_prefix(br"\\?\").unwrap_or(bytes);
    matches!(drive, [b'A'..=b'Z', b':', b'\\', ..])
        && !drive.contains(&b'/')
        && (drive.len() == 3
            || (drive[drive.len() - 1] != b'\\'
                && drive[3..]
                    .split(|&byte| byte == b'\\')
                    .all(|component| !matches!(component, b"" | b"." | b".."))))
}

#[cfg(unix)]
#[inline]
fn is_clean_indexable_path(bytes: &[u8]) -> bool {
    is_clean_posix_path(bytes)
}

#[cfg(not(any(unix, windows)))]
#[inline]
fn is_clean_indexable_path(_bytes: &[u8]) -> bool {
    false
}

#[cfg(all(test, unix))]
#[inline]
fn clean_posix_starts_with(path: &[u8], root: &[u8]) -> bool {
    path.starts_with(root)
        && (path.len() == root.len() || root.len() == 1 || path[root.len()] == b'/')
}

#[inline]
fn hash_path_bytes(bytes: &[u8]) -> u32 {
    const K: u64 = 0x517c_c1b7_2722_0a95;
    let mut hash = (bytes.len() as u64).wrapping_mul(K);
    let mut rest = bytes;
    while rest.len() >= 8 {
        let word = u64::from_ne_bytes([
            rest[0], rest[1], rest[2], rest[3], rest[4], rest[5], rest[6], rest[7],
        ]);
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(K);
        rest = &rest[8..];
    }
    if rest.len() >= 4 {
        let word = u32::from_ne_bytes([rest[0], rest[1], rest[2], rest[3]]) as u64;
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(K);
        rest = &rest[4..];
    }
    if rest.len() >= 2 {
        let word = u16::from_ne_bytes([rest[0], rest[1]]) as u64;
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(K);
        rest = &rest[2..];
    }
    if let Some(&tail) = rest.first() {
        hash = (hash.rotate_left(5) ^ u64::from(tail)).wrapping_mul(K);
    }
    hash ^= hash >> 33;
    hash = hash.wrapping_mul(0xff51_afd7_ed55_8ccd);
    hash ^= hash >> 33;
    hash as u32
}

#[inline]
fn rfind_sep(bytes: &[u8]) -> Option<usize> {
    let sep = std::path::MAIN_SEPARATOR as u8;
    let mut index = bytes.len();
    while index > 0 {
        index -= 1;
        if bytes[index] == sep {
            return Some(index);
        }
    }
    None
}

#[derive(Clone, Debug, Default)]
struct CaptureRootIndex {
    all_clean: bool, // True only when every mounted root is a clean indexable path.
    /// Open-addressed power-of-2 buckets storing `(hash_low, one_based_capture_slot)`.
    buckets: Vec<(u32, u32)>, // `one_based_capture_slot == 0` is the empty-slot sentinel.
}

impl CaptureRootIndex {
    fn rebuild(&mut self, captures: &[(PathBuf, Arc<CapturedSourceTree>)]) {
        self.buckets.clear();
        if captures.is_empty() {
            self.all_clean = true;
            return;
        }
        let all_clean = captures
            .iter()
            .all(|(root, _)| is_clean_indexable_path(root.as_os_str().as_encoded_bytes()));
        self.all_clean = all_clean;
        if !all_clean {
            return;
        }
        let capacity = captures
            .len()
            .saturating_mul(10)
            .div_ceil(7)
            .next_power_of_two()
            .max(8);
        let mask = capacity - 1;
        let mut buckets = vec![(0u32, 0u32); capacity];
        for (index, (root, _)) in captures.iter().enumerate() {
            let hash_low = hash_path_bytes(root.as_os_str().as_encoded_bytes());
            let one_based = u32::try_from(index + 1).expect("capture root count exceeds u32");
            let mut slot = (hash_low as usize) & mask;
            while buckets[slot].1 != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = (hash_low, one_based);
        }
        self.buckets = buckets;
    }

    #[inline]
    fn lookup_exact(
        &self,
        captures: &[(PathBuf, Arc<CapturedSourceTree>)],
        target: &[u8],
    ) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let hash_low = hash_path_bytes(target);
        let mask = self.buckets.len() - 1;
        let mut slot = (hash_low as usize) & mask;
        loop {
            let (stored_hash, one_based) = self.buckets[slot];
            if one_based == 0 {
                return None;
            }
            if stored_hash == hash_low {
                let index = (one_based - 1) as usize;
                if captures[index].0.as_os_str().as_encoded_bytes() == target {
                    return Some(index);
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn deepest_match(
        &self,
        captures: &[(PathBuf, Arc<CapturedSourceTree>)],
        clean_abs: &[u8],
    ) -> Option<usize> {
        if let Some(index) = self.lookup_exact(captures, clean_abs) {
            return Some(index);
        }
        #[cfg(windows)]
        let min_prefix = if clean_abs.starts_with(br"\\?\") {
            7usize
        } else {
            3usize
        };
        #[cfg(not(windows))]
        let min_prefix = 1usize;

        let mut end = clean_abs.len();
        while end > min_prefix {
            let Some(sep) = rfind_sep(&clean_abs[..end]) else {
                break;
            };
            if sep + 1 == min_prefix {
                if let Some(index) = self.lookup_exact(captures, &clean_abs[..min_prefix]) {
                    return Some(index);
                }
                break;
            }
            if sep < min_prefix {
                break;
            }
            if let Some(index) = self.lookup_exact(captures, &clean_abs[..sep]) {
                return Some(index);
            }
            end = sep;
        }
        None
    }
}

#[derive(Clone, Debug, Default)]
struct SourceFileSystemInner {
    captures: Vec<(PathBuf, Arc<CapturedSourceTree>)>, // Strictly sorted by `PathBuf`; every root is canonical and absolute.
    root_index: CaptureRootIndex, // Rebuilt on every mount/join to mirror `captures` for O(1) prefix lookup.
}

#[derive(Clone, Debug, Default)]
pub struct SourceFileSystem {
    inner: Arc<SourceFileSystemInner>,
}

impl PartialEq for SourceFileSystem {
    fn eq(&self, other: &Self) -> bool {
        if Arc::ptr_eq(&self.inner, &other.inner) {
            return true;
        }
        self.inner.captures.len() == other.inner.captures.len()
            && self
                .inner
                .captures
                .iter()
                .zip(&other.inner.captures)
                .all(|((lr, lt), (rr, rt))| {
                    (lr.as_os_str() == rr.as_os_str() || lr == rr)
                        && (Arc::ptr_eq(lt, rt) || lt == rt)
                })
    }
}

impl Eq for SourceFileSystem {}

impl record_storage::Record for SourceFileSystem {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.sequence(self.inner.captures.len())?;
        for (root, tree) in &self.inner.captures {
            root.write(output)?;
            tree.write(output)?;
        }
        Ok(())
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let length = input.sequence::<(PathBuf, Arc<CapturedSourceTree>)>()?;
        let mut captures: Vec<(PathBuf, Arc<CapturedSourceTree>)> = Vec::with_capacity(length);
        let mut sorted = true;
        for _ in 0..length {
            let root = PathBuf::read(input)?;
            if !is_canonical_absolute_capture_root(&root) {
                return Err(input.error("capture root must be canonical and absolute"));
            }
            let tree = Arc::<CapturedSourceTree>::read(input)?;
            if captures.last().is_some_and(|(last, _)| last >= &root) {
                sorted = false;
            }
            captures.push((root, tree));
        }
        if !sorted {
            captures.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            if captures.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(input.error("duplicate map key"));
            }
        }
        let mut root_index = CaptureRootIndex::default();
        root_index.rebuild(&captures);
        Ok(Self {
            inner: Arc::new(SourceFileSystemInner {
                captures,
                root_index,
            }),
        })
    }
}

fn find_capture_slot(
    captures: &[(PathBuf, Arc<CapturedSourceTree>)],
    target: &Path,
) -> Result<usize, usize> {
    let Some((first, _)) = captures.first() else {
        return Err(0);
    };
    match first.as_path().cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = captures.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match captures[last_index].0.as_path().cmp(target) {
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Less => return Err(captures.len()),
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match captures[1..last_index].binary_search_by(|(existing, _)| existing.as_path().cmp(target)) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

impl SourceFileSystem {
    fn get_capture(&self, root: &Path) -> Option<(&PathBuf, &Arc<CapturedSourceTree>)> {
        let root_bytes = root.as_os_str().as_encoded_bytes();
        if self.inner.root_index.all_clean && is_clean_indexable_path(root_bytes) {
            return self
                .inner
                .root_index
                .lookup_exact(&self.inner.captures, root_bytes)
                .map(|slot| (&self.inner.captures[slot].0, &self.inner.captures[slot].1));
        }
        find_capture_slot(&self.inner.captures, root)
            .ok()
            .map(|slot| (&self.inner.captures[slot].0, &self.inner.captures[slot].1))
    }

    #[inline]
    fn deepest_capture_for(&self, absolute: &Path) -> Option<(&PathBuf, &Arc<CapturedSourceTree>)> {
        let abs_bytes = absolute.as_os_str().as_encoded_bytes();
        if self.inner.root_index.all_clean && is_clean_indexable_path(abs_bytes) {
            return self
                .inner
                .root_index
                .deepest_match(&self.inner.captures, abs_bytes)
                .map(|slot| (&self.inner.captures[slot].0, &self.inner.captures[slot].1));
        }
        Self::deepest_capture_in(&self.inner.captures, absolute)
    }

    fn deepest_capture_in<'a>(
        captures: &'a [(PathBuf, Arc<CapturedSourceTree>)],
        absolute: &Path,
    ) -> Option<(&'a PathBuf, &'a Arc<CapturedSourceTree>)> {
        match captures {
            [] => None,
            [(root, tree)] => absolute.starts_with(root).then_some((root, tree)),
            _ => {
                if absolute < captures[0].0.as_path() {
                    return None;
                }
                let last_index = captures.len() - 1;
                let upper = if captures[last_index].0.as_path() <= absolute {
                    captures.len()
                } else if last_index <= 1 {
                    1
                } else {
                    1 + captures[1..last_index]
                        .partition_point(|(root, _)| root.as_path() <= absolute)
                };
                let candidate = &captures[upper - 1];
                if absolute.starts_with(&candidate.0) {
                    return Some((&candidate.0, &candidate.1));
                }
                let prefix_slice = &captures[..upper - 1];
                if prefix_slice.is_empty() {
                    return None;
                }
                for ancestor in absolute.ancestors() {
                    if let Ok(slot) = find_capture_slot(prefix_slice, ancestor) {
                        return Some((&prefix_slice[slot].0, &prefix_slice[slot].1));
                    }
                }
                None
            }
        }
    }

    pub fn has_captured_namespace(&self, canonical_root: &Path) -> bool {
        canonical_root.is_absolute() && self.deepest_capture_for(canonical_root).is_some()
    }

    pub fn hash_structural(
        &self,
        encoder: &mut crate::source_acquisition::digest_encoder::DomainDigestEncoder,
    ) {
        encoder.u64(self.inner.captures.len() as u64);
        for (root, tree) in &self.inner.captures {
            encoder.bytes(root.as_os_str().as_encoded_bytes());
            encoder.raw(&tree.tree_digest());
        }
    }

    /// Mount an authenticated whole directory. A previously acquired instance of
    /// this directory must agree, including helpers, with no nested replacements.
    pub fn mount_exact_capture(
        &mut self,
        root: PathBuf,
        tree: Arc<CapturedSourceTree>,
    ) -> io::Result<()> {
        if !is_canonical_absolute_capture_root(&root) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "capture root must be canonical and absolute: {}",
                    root.display()
                ),
            ));
        }
        let lookup = find_capture_slot(&self.inner.captures, root.as_path());
        let (before_end, after_start) = match lookup {
            Ok(slot) => (slot, slot + 1),
            Err(slot) => (slot, slot),
        };
        let has_descendant_overlap = self
            .inner
            .captures
            .get(after_start)
            .is_some_and(|(mount, _)| mount.starts_with(&root));
        let has_ancestor_overlap =
            Self::deepest_capture_in(&self.inner.captures[..before_end], &root).is_some();
        if has_descendant_overlap || has_ancestor_overlap {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("overlapping source captures at {}", root.display()),
            ));
        }
        if let Ok(slot) = lookup {
            return if self.inner.captures[slot].1 == tree {
                Ok(())
            } else {
                Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("source captures disagree at {}", root.display()),
                ))
            };
        }
        self.add_capture(root, tree)
    }

    pub fn join_captures(&mut self, other: &Self) -> io::Result<()> {
        if other.inner.captures.is_empty() || Arc::ptr_eq(&self.inner, &other.inner) {
            return Ok(());
        }
        let mut added_count = 0usize;
        let (mut left_index, mut right_index) = (0usize, 0usize);
        while left_index < self.inner.captures.len() && right_index < other.inner.captures.len() {
            match self.inner.captures[left_index]
                .0
                .cmp(&other.inner.captures[right_index].0)
            {
                std::cmp::Ordering::Less => left_index += 1,
                std::cmp::Ordering::Greater => {
                    added_count += 1;
                    right_index += 1;
                }
                std::cmp::Ordering::Equal => {
                    if self.inner.captures[left_index].1 != other.inner.captures[right_index].1 {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidInput,
                            format!(
                                "source captures disagree at {}",
                                other.inner.captures[right_index].0.display()
                            ),
                        ));
                    }
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        added_count += other.inner.captures.len() - right_index;
        if added_count == 0 {
            return Ok(());
        }
        let inner = Arc::make_mut(&mut self.inner);
        let existing = std::mem::take(&mut inner.captures);
        let mut merged = Vec::with_capacity(existing.len() + added_count);
        let mut left = existing.into_iter().peekable();
        let mut right = other.inner.captures.iter().peekable();
        while let (Some((left_root, _)), Some((right_root, _))) = (left.peek(), right.peek()) {
            match left_root.cmp(right_root) {
                std::cmp::Ordering::Less => {
                    merged.push(left.next().expect("peeked existing capture"));
                }
                std::cmp::Ordering::Greater => {
                    let (root, tree) = right.next().expect("peeked supplied capture");
                    merged.push((root.clone(), Arc::clone(tree)));
                }
                std::cmp::Ordering::Equal => {
                    merged.push(left.next().expect("peeked existing capture"));
                    let _ = right.next();
                }
            }
        }
        merged.extend(left);
        merged.extend(right.map(|(root, tree)| (root.clone(), Arc::clone(tree))));
        inner.captures = merged;
        inner.root_index.rebuild(&inner.captures);
        Ok(())
    }

    pub fn new() -> Self {
        Self::default()
    }

    /// Build a `SourceFileSystem` from a batch of `(root, tree)` captures in
    /// `O(N log N)` time, sorting and building `CaptureRootIndex` once instead
    /// of rebuilding the index on every insertion.
    pub fn from_captures(
        mut captures: Vec<(PathBuf, Arc<CapturedSourceTree>)>,
    ) -> io::Result<Self> {
        for (root, _) in &captures {
            if !is_canonical_absolute_capture_root(root) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!(
                        "capture root must be canonical and absolute: {}",
                        root.display()
                    ),
                ));
            }
        }
        if captures.len() > 1 && !captures.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            captures.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            if let Some(pair) = captures.windows(2).find(|pair| pair[0].0 == pair[1].0) {
                return Err(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    format!("capture root is already mounted: {}", pair[0].0.display()),
                ));
            }
        }
        let mut root_index = CaptureRootIndex::default();
        root_index.rebuild(&captures);
        Ok(Self {
            inner: Arc::new(SourceFileSystemInner {
                captures,
                root_index,
            }),
        })
    }

    /// Mount `root` with `tree`, or succeed in place when `root` is already
    /// mounted with an identical capture tree (failing closed on disagreement).
    pub fn mount_or_verify_capture(
        &mut self,
        root: PathBuf,
        tree: Arc<CapturedSourceTree>,
    ) -> io::Result<()> {
        if let Ok(slot) = find_capture_slot(&self.inner.captures, root.as_path()) {
            if self.inner.captures[slot].1 == tree {
                return Ok(());
            }
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("source captures disagree at {}", root.display()),
            ));
        }
        self.add_capture(root, tree)
    }

    pub fn add_capture(&mut self, root: PathBuf, tree: Arc<CapturedSourceTree>) -> io::Result<()> {
        if !is_canonical_absolute_capture_root(&root) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "capture root must be canonical and absolute: {}",
                    root.display()
                ),
            ));
        }
        let inner = Arc::make_mut(&mut self.inner);
        match inner.captures.last() {
            None => {
                inner.captures.push((root, tree));
                inner.root_index.rebuild(&inner.captures);
                return Ok(());
            }
            Some((existing, _)) => match existing.cmp(&root) {
                std::cmp::Ordering::Less => {
                    inner.captures.push((root, tree));
                    inner.root_index.rebuild(&inner.captures);
                    return Ok(());
                }
                std::cmp::Ordering::Equal => {
                    return Err(io::Error::new(
                        io::ErrorKind::AlreadyExists,
                        format!("capture root is already mounted: {}", root.display()),
                    ));
                }
                std::cmp::Ordering::Greater => {}
            },
        }
        match find_capture_slot(&inner.captures, root.as_path()) {
            Ok(_) => {
                return Err(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    format!("capture root is already mounted: {}", root.display()),
                ));
            }
            Err(slot) => inner.captures.insert(slot, (root, tree)),
        }
        inner.root_index.rebuild(&inner.captures);
        Ok(())
    }

    pub fn canonicalize(&self, path: &Path) -> io::Result<PathBuf> {
        match self.route(path)? {
            SourcePath::Captured {
                root,
                tree,
                relative,
            } => {
                let resolved = tree.canonicalize(&relative)?;
                Ok(if resolved.as_os_str().is_empty() {
                    root.to_path_buf()
                } else {
                    root.join(resolved)
                })
            }
            SourcePath::Physical(path) => std::fs::canonicalize(path.as_ref()),
        }
    }

    /// Whether lookups of `path` read a mounted capture rather than the live
    /// disk. Host links and Windows prefix spellings resolve as they do for reads,
    /// so a plain `Path::starts_with` against a mount root would disagree.
    pub fn routes_into_capture(&self, path: &Path) -> bool {
        matches!(self.route(path), Ok(SourcePath::Captured { .. }))
    }

    pub fn exists(&self, path: &Path) -> bool {
        match self.route(path) {
            Ok(SourcePath::Captured { tree, relative, .. }) => tree.exists(&relative),
            Ok(SourcePath::Physical(path)) => path.exists(),
            Err(_) => false,
        }
    }

    pub fn is_file(&self, path: &Path) -> bool {
        match self.route(path) {
            Ok(SourcePath::Captured { tree, relative, .. }) => tree.is_file(&relative),
            Ok(SourcePath::Physical(path)) => path.is_file(),
            Err(_) => false,
        }
    }

    pub fn is_dir(&self, path: &Path) -> bool {
        match self.route(path) {
            Ok(SourcePath::Captured { tree, relative, .. }) => tree.is_dir(&relative),
            Ok(SourcePath::Physical(path)) => path.is_dir(),
            Err(_) => false,
        }
    }

    pub fn check_file_bytes(&self, path: &Path, expected: &[u8]) -> io::Result<bool> {
        match self.route(path)? {
            SourcePath::Captured { tree, relative, .. } => {
                let actual = tree.file_bytes(&relative)?;
                Ok(std::ptr::eq(actual, expected) || actual == expected)
            }
            SourcePath::Physical(path) => {
                use platform_custody::capability::fs::File as CapabilityFile;
                use platform_custody::source_slab::{
                    SharedFileReadOutcome, read_file_into_shared_payload,
                };
                if let Some(loaded) =
                    crate::source_acquisition::tree::capture::workspace_arena::try_lookup_loaded_file(
                        path.as_ref(),
                    )
                {
                    return Ok(std::ptr::eq(&*loaded, expected) || &*loaded == expected);
                }
                let file = std::fs::File::open(path.as_ref())?;
                let metadata = platform_custody::capability::fs::Metadata::from_file(&file)?;
                if let Some(reads) = super::reads::current()
                    && !reads.is_empty()
                    && let Some(text) = reads.lookup(path.as_ref(), &metadata)
                {
                    return Ok(text.as_bytes() == expected);
                }
                if metadata.is_file()
                    && let Ok(expected_len) = usize::try_from(metadata.len())
                {
                    let mut capability_file = CapabilityFile::from_std(file);
                    if let SharedFileReadOutcome::Complete(payload) =
                        read_file_into_shared_payload(&mut capability_file, expected_len, false)?
                    {
                        super::read_accounting::record_source_file_read(
                            "frontend_load",
                            path.as_ref(),
                            payload.as_bytes().len() as u64,
                        );
                        return Ok(payload.as_bytes() == expected);
                    }
                }
                let bytes = std::fs::read(path.as_ref())?;
                super::read_accounting::record_source_file_read(
                    "frontend_load",
                    path.as_ref(),
                    bytes.len() as u64,
                );
                Ok(bytes.as_slice() == expected)
            }
        }
    }

    pub fn file_bytes_eq(&self, path: &Path, expected: &[u8]) -> bool {
        if let Ok(SourcePath::Captured { tree, relative, .. }) = self.route(path) {
            return tree.file_bytes_eq(&relative, expected);
        }
        self.check_file_bytes(path, expected).unwrap_or(false)
    }

    pub fn read_to_string(&self, path: &Path) -> io::Result<Arc<str>> {
        match self.route(path)? {
            SourcePath::Captured { tree, relative, .. } => tree.read_to_string(&relative),
            SourcePath::Physical(path) => {
                use crate::source_acquisition::tree::capture::FileBytes;
                use platform_custody::capability::fs::File as CapabilityFile;
                use platform_custody::source_slab::{
                    SharedFilePayload, SharedFileReadOutcome, read_file_into_shared_payload,
                };
                if let Some(loaded) =
                    crate::source_acquisition::tree::capture::workspace_arena::try_lookup_loaded_file(
                        path.as_ref(),
                    )
                {
                    return match loaded {
                        FileBytes::Text { text, .. } => Ok(text),
                        FileBytes::Shared { bytes, .. } => std::str::from_utf8(&bytes)
                            .map(Arc::from)
                            .map_err(|_| {
                                io::Error::new(
                                    io::ErrorKind::InvalidData,
                                    "stream did not contain valid UTF-8",
                                )
                            }),
                    };
                }
                let file = std::fs::File::open(path.as_ref())?;
                let metadata = platform_custody::capability::fs::Metadata::from_file(&file)?;
                if let Some(reads) = super::reads::current()
                    && !reads.is_empty()
                    && let Some(text) = reads.lookup(path.as_ref(), &metadata)
                {
                    return Ok(text);
                }
                if metadata.is_file()
                    && let Ok(expected_len) = usize::try_from(metadata.len())
                {
                    let mut capability_file = CapabilityFile::from_std(file);
                    match read_file_into_shared_payload(&mut capability_file, expected_len, true)? {
                        SharedFileReadOutcome::Complete(SharedFilePayload::Text(text)) => {
                            super::read_accounting::record_source_file_read(
                                "frontend_load",
                                path.as_ref(),
                                text.len() as u64,
                            );
                            return Ok(text);
                        }
                        SharedFileReadOutcome::Complete(SharedFilePayload::Bytes(_)) => {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                "stream did not contain valid UTF-8",
                            ));
                        }
                        SharedFileReadOutcome::SizeChanged => {}
                    }
                }
                let bytes = std::fs::read(path.as_ref())?;
                super::read_accounting::record_source_file_read(
                    "frontend_load",
                    path.as_ref(),
                    bytes.len() as u64,
                );
                let text = String::from_utf8(bytes).map_err(|_| {
                    io::Error::new(
                        io::ErrorKind::InvalidData,
                        "stream did not contain valid UTF-8",
                    )
                })?;
                Ok(Arc::from(text))
            }
        }
    }

    /// Returns the sole mounted `(mount_root, tree)` serving `directory` when
    /// `directory` routes into a capture with no distinct nested sub-captures
    /// beneath `directory`.
    pub fn exclusive_captured_mount(
        &self,
        directory: &Path,
    ) -> io::Result<Option<(PathBuf, Arc<CapturedSourceTree>)>> {
        self.exclusive_captured_mount_excluding(directory, &[])
    }

    /// Like [`Self::exclusive_captured_mount`], ignoring nested sub-captures
    /// covered by `excluded_paths` because callers already skip those subtrees.
    pub fn exclusive_captured_mount_excluding(
        &self,
        directory: &Path,
        excluded_paths: &[PathBuf],
    ) -> io::Result<Option<(PathBuf, Arc<CapturedSourceTree>)>> {
        match self.route(directory)? {
            SourcePath::Captured { root, .. } => {
                let captures = &self.inner.captures;
                let has_nested = if captures.len() <= 1 {
                    false
                } else {
                    // `captures` is strictly sorted by `Path::cmp` (component-lexicographical),
                    // so all mounts starting with `directory` form one contiguous range.
                    let excluded_sorted = excluded_paths.len() > 4
                        && excluded_paths.windows(2).all(|pair| pair[0] <= pair[1]);
                    let is_excluded = |mount: &Path| {
                        if excluded_sorted {
                            let end = excluded_paths
                                .partition_point(|excluded| excluded.as_path() <= mount);
                            excluded_paths[..end]
                                .last()
                                .is_some_and(|excluded| mount.starts_with(excluded))
                        } else {
                            excluded_paths
                                .iter()
                                .any(|excluded| mount.starts_with(excluded))
                        }
                    };
                    let start = captures.partition_point(|(mount, _)| mount.as_path() < directory);
                    captures[start..]
                        .iter()
                        .take_while(|(mount, _)| mount.starts_with(directory))
                        .any(|(mount, _)| mount.as_path() != root && !is_excluded(mount))
                };
                if has_nested {
                    Ok(None)
                } else {
                    Ok(self
                        .get_capture(root)
                        .map(|(mount_root, tree)| (mount_root.clone(), Arc::clone(tree))))
                }
            }
            SourcePath::Physical(_) => Ok(None),
        }
    }

    /// Enumerate regular source members from the already captured namespace.
    /// Logical module discovery must not reopen a live directory or turn an
    /// omitted row into an additional compiler input. Links need no extra rows:
    /// their contained targets already have one canonical inventory entry.
    pub fn captured_files(&self, directory: &Path) -> io::Result<Vec<PathBuf>> {
        match self.route(directory)? {
            SourcePath::Captured {
                root,
                tree,
                relative,
            } => {
                let relative = tree.canonicalize(&relative)?;
                if !tree.is_dir(&relative) {
                    return Err(io::Error::new(
                        io::ErrorKind::NotADirectory,
                        "logical source inventory root is not a directory",
                    ));
                }
                Ok(tree
                    .entries_under(&relative)
                    .filter(|(_, node)| matches!(node, CapturedSourceNode::File { .. }))
                    .map(|(path, _)| root.join(path))
                    .collect())
            }
            SourcePath::Physical(_) => Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "logical source discovery requires an immutable source capture",
            )),
        }
    }

    fn route<'a>(&'a self, path: &'a Path) -> io::Result<SourcePath<'a>> {
        if self.inner.captures.is_empty() {
            return Ok(SourcePath::Physical(Cow::Borrowed(path)));
        }
        if path.is_absolute()
            && let Some(capture) = self.route_capture_borrowed(path)?
        {
            return Ok(capture);
        }
        let mut routed_path: Cow<'a, Path> = if path.is_absolute() {
            Cow::Borrowed(path)
        } else {
            Cow::Owned(std::env::current_dir()?.join(path))
        };
        let mut prefix = PathBuf::new();
        for step in 0..64 {
            if (step > 0 || !path.is_absolute())
                && let Some(capture) = self.route_capture_owned(routed_path.as_ref())?
            {
                return Ok(capture);
            }
            prefix.clear();
            let mut components = routed_path.components();
            let mut redirected = None;
            while let Some(component) = components.next() {
                prefix.push(component.as_os_str());
                if let Ok(target) = std::fs::read_link(&prefix) {
                    let mut destination = if target.is_absolute() {
                        target
                    } else {
                        prefix
                            .parent()
                            .ok_or_else(|| {
                                io::Error::new(
                                    io::ErrorKind::InvalidInput,
                                    "host symlink has no parent directory",
                                )
                            })?
                            .join(target)
                    };
                    destination.extend(components.map(|component| component.as_os_str()));
                    redirected = Some(destination);
                    break;
                }
            }
            let Some(destination) = redirected else {
                return Ok(SourcePath::Physical(Cow::Borrowed(path)));
            };
            routed_path = Cow::Owned(destination);
        }
        Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "source filesystem alias cycle or traversal limit exceeded: {}",
                path.display()
            ),
        ))
    }

    /// Windows spells one directory as both `C:\dir` and the verbatim `\\?\C:\dir`
    /// that `canonicalize` returns. A mount under one spelling must also own the
    /// other, or a lookup in the other spelling would miss the capture and read
    /// the live disk instead.
    fn route_capture_borrowed<'a>(
        &'a self,
        absolute: &'a Path,
    ) -> io::Result<Option<SourcePath<'a>>> {
        let abs_bytes = absolute.as_os_str().as_encoded_bytes();
        if self.inner.root_index.all_clean && is_clean_indexable_path(abs_bytes) {
            if let Some(slot) = self
                .inner
                .root_index
                .deepest_match(&self.inner.captures, abs_bytes)
            {
                let (root, tree) = &self.inner.captures[slot];
                #[cfg(unix)]
                let relative = {
                    let root_bytes = root.as_os_str().as_encoded_bytes();
                    let rel_bytes = if abs_bytes.len() == root_bytes.len() {
                        &b""[..]
                    } else if root_bytes.len() == 1 {
                        &abs_bytes[1..]
                    } else {
                        &abs_bytes[root_bytes.len() + 1..]
                    };
                    Cow::Borrowed(Path::new(OsStr::from_bytes(rel_bytes)))
                };
                #[cfg(not(unix))]
                let relative = Cow::Borrowed(
                    // The index matched `root` as an exact leading spelling, so
                    // valid text can drop it without parsing components.
                    absolute
                        .to_str()
                        .and_then(|text| {
                            let below = text.get(root.as_os_str().len()..)?;
                            Some(Path::new(below.strip_prefix('\\').unwrap_or(below)))
                        })
                        .unwrap_or_else(|| {
                            absolute
                                .strip_prefix(root)
                                .expect("indexed capture root prefixes path")
                        }),
                );
                return Ok(Some(SourcePath::Captured {
                    root,
                    tree,
                    relative,
                }));
            }
            #[cfg(unix)]
            return Ok(None);
            #[cfg(not(unix))]
            return match alternate_prefix_spelling(absolute) {
                Some(prefix) => self.route_capture_spelling(absolute, Some(&prefix)),
                None => Ok(None),
            };
        }
        let has_dot = absolute
            .components()
            .any(|component| matches!(component, Component::CurDir | Component::ParentDir));
        if !has_dot {
            if let Some(capture) = self.route_capture_ancestors_borrowed(absolute)? {
                return Ok(Some(capture));
            }
        } else if let Some(capture) = self.route_capture_spelling(absolute, None)? {
            return Ok(Some(capture));
        }
        match alternate_prefix_spelling(absolute) {
            Some(prefix) => self.route_capture_spelling(absolute, Some(&prefix)),
            None => Ok(None),
        }
    }

    fn route_capture_owned(&self, absolute: &Path) -> io::Result<Option<SourcePath<'_>>> {
        let abs_bytes = absolute.as_os_str().as_encoded_bytes();
        if self.inner.root_index.all_clean && is_clean_indexable_path(abs_bytes) {
            if let Some(slot) = self
                .inner
                .root_index
                .deepest_match(&self.inner.captures, abs_bytes)
            {
                let (root, tree) = &self.inner.captures[slot];
                #[cfg(unix)]
                let relative = {
                    let root_bytes = root.as_os_str().as_encoded_bytes();
                    let rel_bytes = if abs_bytes.len() == root_bytes.len() {
                        &b""[..]
                    } else if root_bytes.len() == 1 {
                        &abs_bytes[1..]
                    } else {
                        &abs_bytes[root_bytes.len() + 1..]
                    };
                    Cow::Owned(PathBuf::from(OsStr::from_bytes(rel_bytes)))
                };
                #[cfg(not(unix))]
                let relative = Cow::Owned(
                    absolute
                        .strip_prefix(root)
                        .expect("indexed capture root prefixes path")
                        .to_path_buf(),
                );
                return Ok(Some(SourcePath::Captured {
                    root,
                    tree,
                    relative,
                }));
            }
            #[cfg(unix)]
            return Ok(None);
            #[cfg(not(unix))]
            return match alternate_prefix_spelling(absolute) {
                Some(prefix) => self.route_capture_spelling(absolute, Some(&prefix)),
                None => Ok(None),
            };
        }
        let has_dot = absolute
            .components()
            .any(|component| matches!(component, Component::CurDir | Component::ParentDir));
        if !has_dot {
            if let Some(capture) = self.route_capture_ancestors_owned(absolute)? {
                return Ok(Some(capture));
            }
        } else if let Some(capture) = self.route_capture_spelling(absolute, None)? {
            return Ok(Some(capture));
        }
        match alternate_prefix_spelling(absolute) {
            Some(prefix) => self.route_capture_spelling(absolute, Some(&prefix)),
            None => Ok(None),
        }
    }

    fn route_capture_ancestors_borrowed<'a>(
        &'a self,
        absolute: &'a Path,
    ) -> io::Result<Option<SourcePath<'a>>> {
        let Some((root, tree)) = self.deepest_capture_for(absolute) else {
            return Ok(None);
        };
        let relative = absolute
            .strip_prefix(root)
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?;
        Ok(Some(SourcePath::Captured {
            root,
            tree,
            relative: Cow::Borrowed(relative),
        }))
    }

    fn route_capture_ancestors_owned(&self, absolute: &Path) -> io::Result<Option<SourcePath<'_>>> {
        let Some((root, tree)) = self.deepest_capture_for(absolute) else {
            return Ok(None);
        };
        let relative = absolute
            .strip_prefix(root)
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?
            .to_path_buf();
        Ok(Some(SourcePath::Captured {
            root,
            tree,
            relative: Cow::Owned(relative),
        }))
    }

    /// Walk `absolute` one component at a time, optionally spelling its prefix
    /// as `prefix`. The walk resolves `..` itself so it can refuse a step out of
    /// a mounted root; `PathBuf::push` would resolve it silently on a verbatim path.
    fn route_capture_spelling(
        &self,
        absolute: &Path,
        prefix: Option<&OsStr>,
    ) -> io::Result<Option<SourcePath<'_>>> {
        let mut normalized = PathBuf::new();
        let mut capture: Option<(&PathBuf, &Arc<CapturedSourceTree>)> = None;
        for component in absolute.components() {
            match (component, prefix) {
                (Component::CurDir, _) => continue,
                (Component::ParentDir, _) => {
                    if capture.is_some_and(|(root, _)| root == &normalized) {
                        return Err(io::Error::new(
                            io::ErrorKind::PermissionDenied,
                            format!("path escapes captured root: {}", absolute.display()),
                        ));
                    }
                    normalized.pop();
                }
                (Component::Prefix(_), Some(prefix)) => normalized.push(prefix),
                _ => normalized.push(component.as_os_str()),
            }
            if let Some(mounted) = self.get_capture(&normalized) {
                capture = Some(mounted);
            }
        }
        let Some((root, tree)) = capture else {
            return Ok(None);
        };
        let relative = absolute
            .strip_prefix(root)
            .or_else(|_| normalized.strip_prefix(root))
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?
            .to_path_buf();
        Ok(Some(SourcePath::Captured {
            root,
            tree,
            relative: Cow::Owned(relative),
        }))
    }
}

fn is_canonical_absolute_capture_root(root: &Path) -> bool {
    #[cfg(unix)]
    {
        let bytes = root.as_os_str().as_encoded_bytes();
        if bytes.first() != Some(&b'/') {
            return false;
        }
        if bytes.len() == 1 {
            return true;
        }
        let mut segment_start = 1usize;
        for (byte_index, &byte) in bytes.iter().enumerate().skip(1) {
            if byte == 0 {
                return false;
            }
            if byte == b'/' {
                let segment = &bytes[segment_start..byte_index];
                if segment.is_empty() || segment == b"." || segment == b".." {
                    return false;
                }
                segment_start = byte_index + 1;
            }
        }
        let trailing_segment = &bytes[segment_start..];
        !trailing_segment.is_empty() && trailing_segment != b"." && trailing_segment != b".."
    }
    #[cfg(not(unix))]
    {
        let bytes = root.as_os_str().as_encoded_bytes();
        // Fast zero-allocation validation for canonical Windows drive and verbatim
        // drive paths. In WTF-8, ASCII bytes (< 0x80) never occur inside multi-byte
        // sequences, so scanning for NUL, '/', '\', '.', and '..' is exact.
        let tail = if bytes.len() >= 7
            && bytes[0] == b'\\'
            && bytes[1] == b'\\'
            && bytes[2] == b'?'
            && bytes[3] == b'\\'
            && bytes[4].is_ascii_alphabetic()
            && bytes[5] == b':'
            && bytes[6] == b'\\'
        {
            Some(&bytes[7..])
        } else if bytes.len() >= 3
            && bytes[0].is_ascii_alphabetic()
            && bytes[1] == b':'
            && bytes[2] == b'\\'
        {
            Some(&bytes[3..])
        } else {
            None
        };
        if let Some(tail) = tail {
            if tail.is_empty() {
                return true;
            }
            let mut segment_start = 0usize;
            for (byte_index, &byte) in tail.iter().enumerate() {
                if byte == 0 || byte == b'/' {
                    return false;
                }
                if byte == b'\\' {
                    let segment = &tail[segment_start..byte_index];
                    if segment.is_empty() || segment == b"." || segment == b".." {
                        return false;
                    }
                    segment_start = byte_index + 1;
                }
            }
            let trailing_segment = &tail[segment_start..];
            return !trailing_segment.is_empty()
                && trailing_segment != b"."
                && trailing_segment != b"..";
        }
        root.is_absolute()
            && !bytes.contains(&0)
            && !root
                .components()
                .any(|component| matches!(component, Component::CurDir | Component::ParentDir))
            && root
                .components()
                .map(|component| component.as_os_str())
                .collect::<PathBuf>()
                .as_os_str()
                == root.as_os_str()
    }
}

/// The other spelling of a Windows drive or UNC prefix: `C:` and `\\?\C:`,
/// or `\\server\share` and `\\?\UNC\server\share`. Paths without a prefix
/// (every Unix path) and other verbatim forms have none.
fn alternate_prefix_spelling(path: &Path) -> Option<OsString> {
    use std::path::Prefix;
    let Some(Component::Prefix(prefix)) = path.components().next() else {
        return None;
    };
    let share_spelling = |lead: &str, server: &OsStr, share: &OsStr| {
        let mut spelling = OsString::from(lead);
        spelling.push(server);
        spelling.push(r"\");
        spelling.push(share);
        spelling
    };
    Some(match prefix.kind() {
        Prefix::Disk(drive) => format!(r"\\?\{}:", char::from(drive)).into(),
        Prefix::VerbatimDisk(drive) => format!("{}:", char::from(drive)).into(),
        Prefix::UNC(server, share) => share_spelling(r"\\?\UNC\", server, share),
        Prefix::VerbatimUNC(server, share) => share_spelling(r"\\", server, share),
        Prefix::Verbatim(_) | Prefix::DeviceNS(_) => return None,
    })
}

enum SourcePath<'a> {
    Captured {
        root: &'a Path,
        tree: &'a CapturedSourceTree,
        relative: Cow<'a, Path>,
    },
    Physical(Cow<'a, Path>),
}

#[cfg(all(test, unix))]
mod unit_tests {
    use super::*;

    fn file_node(text: &str) -> CapturedSourceNode {
        CapturedSourceNode::File {
            bytes: Arc::from(text.as_bytes()),
            executable: false,
        }
    }

    #[test]
    fn deepest_capture_handles_nested_and_sibling_mounts_and_subtree_listing() {
        let root_tree = Arc::new(
            CapturedSourceTree::new([
                (PathBuf::from("a"), CapturedSourceNode::Directory),
                (PathBuf::from("a/x.omg"), file_node("ax")),
                (PathBuf::from("b"), CapturedSourceNode::Directory),
                (PathBuf::from("b/y.omg"), file_node("by")),
                (PathBuf::from("b/z.omg"), file_node("bz")),
                (PathBuf::from("c.omg"), file_node("c")),
            ])
            .unwrap(),
        );
        let nested_tree = Arc::new(
            CapturedSourceTree::new([(PathBuf::from("inner.omg"), file_node("inner"))]).unwrap(),
        );
        let mut fs = SourceFileSystem::new();
        fs.add_capture(PathBuf::from("/workspace"), Arc::clone(&root_tree))
            .unwrap();
        fs.add_capture(PathBuf::from("/workspace/nested"), Arc::clone(&nested_tree))
            .unwrap();

        // Sibling `/workspace/z.omg` sorts after `/workspace/nested` and must fall back to `/workspace`.
        assert!(fs.has_captured_namespace(Path::new("/workspace/z.omg")));
        assert_eq!(
            fs.read_to_string(Path::new("/workspace/nested/inner.omg"))
                .unwrap()
                .as_ref(),
            "inner"
        );
        assert_eq!(
            fs.read_to_string(Path::new("/workspace/b/y.omg"))
                .unwrap()
                .as_ref(),
            "by"
        );
        assert_eq!(
            fs.captured_files(Path::new("/workspace/b")).unwrap(),
            vec![
                PathBuf::from("/workspace/b/y.omg"),
                PathBuf::from("/workspace/b/z.omg"),
            ]
        );

        // `mount_exact_capture` rejects both descendant and ancestor overlaps in O(log M).
        assert!(
            fs.mount_exact_capture(
                PathBuf::from("/workspace/nested/sub"),
                Arc::clone(&nested_tree)
            )
            .is_err()
        );
        assert!(
            fs.mount_exact_capture(PathBuf::from("/"), Arc::clone(&nested_tree))
                .is_err()
        );
    }

    #[test]
    fn exclusive_captured_mount_excluding_ignores_excluded_nested_mounts_and_refuses_unexcluded() {
        let root_tree = Arc::new(
            CapturedSourceTree::new([(PathBuf::from("root.omg"), file_node("root"))]).unwrap(),
        );
        let nested_tree = Arc::new(
            CapturedSourceTree::new([(PathBuf::from("inner.omg"), file_node("inner"))]).unwrap(),
        );
        let mut fs = SourceFileSystem::new();
        fs.add_capture(PathBuf::from("/workspace"), Arc::clone(&root_tree))
            .unwrap();
        fs.add_capture(PathBuf::from("/workspace/nested"), Arc::clone(&nested_tree))
            .unwrap();

        // Negative twins: without excluding `/workspace/nested`, or excluding an unrelated path,
        // the parent mount is not exclusive.
        assert!(
            fs.exclusive_captured_mount(Path::new("/workspace"))
                .unwrap()
                .is_none()
        );
        assert!(
            fs.exclusive_captured_mount_excluding(
                Path::new("/workspace"),
                &[PathBuf::from("/workspace/other")]
            )
            .unwrap()
            .is_none()
        );

        // Positive twin: excluding the nested sub-mount yields the parent's sole captured mount.
        let (mount_root, tree) = fs
            .exclusive_captured_mount_excluding(
                Path::new("/workspace"),
                &[PathBuf::from("/workspace/nested")],
            )
            .unwrap()
            .expect("excluded nested sub-mount yields parent mount");
        assert_eq!(mount_root, PathBuf::from("/workspace"));
        assert!(Arc::ptr_eq(&tree, &root_tree));
    }

    #[cfg(unix)]
    #[test]
    fn clean_posix_path_classifier_and_prefix_checks_handle_boundaries() {
        assert!(is_clean_posix_path(b"/"));
        assert!(is_clean_posix_path(b"/a"));
        assert!(is_clean_posix_path(b"/a/.hidden/..foo/file.omg"));
        assert!(!is_clean_posix_path(b""));
        assert!(!is_clean_posix_path(b"relative/path"));
        assert!(!is_clean_posix_path(b"//"));
        assert!(!is_clean_posix_path(b"/a/"));
        assert!(!is_clean_posix_path(b"/a//b"));
        assert!(!is_clean_posix_path(b"/."));
        assert!(!is_clean_posix_path(b"/.."));
        assert!(!is_clean_posix_path(b"/a/./b"));
        assert!(!is_clean_posix_path(b"/a/../b"));
        assert!(!is_clean_posix_path(b"/a\\b"));

        assert!(clean_posix_starts_with(b"/a/b/c", b"/"));
        assert!(clean_posix_starts_with(b"/a/b", b"/a/b"));
        assert!(clean_posix_starts_with(b"/a/b/c", b"/a/b"));
        assert!(!clean_posix_starts_with(b"/a/bc", b"/a/b"));
    }

    #[cfg(windows)]
    #[test]
    fn windows_indexable_path_and_from_captures_route_cleanly() {
        assert!(is_clean_indexable_path(br"C:\workspace\pkg"));
        assert!(is_clean_indexable_path(br"\\?\C:\workspace\pkg"));
        assert!(is_clean_indexable_path(br"C:\"));
        assert!(!is_clean_indexable_path(br"C:\workspace\pkg\"));
        assert!(!is_clean_indexable_path(br"C:\workspace\..\pkg"));
        assert!(!is_clean_indexable_path(br"C:/workspace/pkg"));

        let tree_a = Arc::new(
            CapturedSourceTree::new([(
                PathBuf::from("main.omg"),
                CapturedSourceNode::File {
                    bytes: Arc::from(b"a".as_slice()),
                    executable: false,
                },
            )])
            .unwrap(),
        );
        let tree_b = Arc::new(
            CapturedSourceTree::new([(
                PathBuf::from("lib.omg"),
                CapturedSourceNode::File {
                    bytes: Arc::from(b"b".as_slice()),
                    executable: false,
                },
            )])
            .unwrap(),
        );
        let fs = SourceFileSystem::from_captures(vec![
            (PathBuf::from(r"C:\workspace\b"), Arc::clone(&tree_b)),
            (PathBuf::from(r"C:\workspace\a"), Arc::clone(&tree_a)),
        ])
        .unwrap();
        assert_eq!(
            fs.read_to_string(Path::new(r"C:\workspace\a\main.omg"))
                .unwrap()
                .as_ref(),
            "a"
        );
        assert_eq!(
            fs.read_to_string(Path::new(r"\\?\C:\workspace\b\lib.omg"))
                .unwrap()
                .as_ref(),
            "b"
        );
        assert_eq!(fs.clone(), fs);
        assert!(
            SourceFileSystem::from_captures(vec![
                (PathBuf::from(r"C:\workspace\a"), Arc::clone(&tree_a)),
                (PathBuf::from(r"C:\workspace\a"), Arc::clone(&tree_b)),
            ])
            .is_err()
        );
    }
}

#[cfg(test)]
mod record_decode_tests {
    use super::*;

    #[test]
    fn source_filesystem_record_decode_and_mount_reject_non_canonical_capture_roots() {
        let tree = Arc::new(
            CapturedSourceTree::new([(
                PathBuf::from("main.omg"),
                CapturedSourceNode::File {
                    bytes: Arc::from(b"ok".as_slice()),
                    executable: false,
                },
            )])
            .unwrap(),
        );
        #[cfg(unix)]
        let valid_root = PathBuf::from("/workspace/pkg");
        #[cfg(windows)]
        let valid_root = PathBuf::from(r"C:\workspace\pkg");

        let mut fs = SourceFileSystem::new();
        fs.mount_exact_capture(valid_root.clone(), Arc::clone(&tree))
            .unwrap();
        let encoded = record_storage::encode(&fs, Default::default()).unwrap();
        let decoded: SourceFileSystem =
            record_storage::decode(&encoded, Default::default()).unwrap();
        assert_eq!(decoded, fs);

        #[cfg(unix)]
        let bad_roots: Vec<PathBuf> = vec![
            PathBuf::from(""),
            PathBuf::from("relative/pkg"),
            PathBuf::from("/workspace/pkg/"),
            PathBuf::from("/workspace/./pkg"),
            PathBuf::from("/workspace/../pkg"),
            PathBuf::from("/workspace//pkg"),
            PathBuf::from("/workspace/\0pkg"),
        ];
        #[cfg(windows)]
        let bad_roots: Vec<PathBuf> = vec![
            PathBuf::from(""),
            PathBuf::from(r"relative\pkg"),
            PathBuf::from(r"C:\workspace\.\pkg"),
            PathBuf::from(r"C:\workspace\..\pkg"),
            PathBuf::from("C:\\workspace\\\0pkg"),
        ];

        for bad_root in bad_roots {
            let mut exact = SourceFileSystem::new();
            assert_eq!(
                exact
                    .mount_exact_capture(bad_root.clone(), Arc::clone(&tree))
                    .unwrap_err()
                    .kind(),
                io::ErrorKind::InvalidInput,
                "mount_exact_capture must reject {}",
                bad_root.display()
            );

            let raw_entries: Vec<(PathBuf, Arc<CapturedSourceTree>)> =
                vec![(bad_root.clone(), Arc::clone(&tree))];
            let bytes = record_storage::encode(&raw_entries, Default::default()).unwrap();
            assert!(
                record_storage::decode::<SourceFileSystem>(&bytes, Default::default()).is_err(),
                "SourceFileSystem::read must reject non-canonical root {}",
                bad_root.display()
            );
        }
    }
}
