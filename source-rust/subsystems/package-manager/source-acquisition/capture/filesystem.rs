//! Route source lookups through the immutable trees mounted for this acquisition.

use super::{CapturedSourceNode, CapturedSourceTree};
use std::borrow::Cow;
use std::ffi::{OsStr, OsString};
use std::io;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SourceFileSystem {
    captures: Vec<(PathBuf, Arc<CapturedSourceTree>)>,
}

impl record_storage::Record for SourceFileSystem {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.sequence(self.captures.len())?;
        for (root, tree) in &self.captures {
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
        for _ in 0..length {
            let root = PathBuf::read(input)?;
            let tree = Arc::<CapturedSourceTree>::read(input)?;
            if captures.last().is_none_or(|(last, _)| last < &root) {
                captures.push((root, tree));
            } else {
                match captures.binary_search_by(|(existing, _)| existing.cmp(&root)) {
                    Ok(_) => return Err(input.error("duplicate map key")),
                    Err(slot) => captures.insert(slot, (root, tree)),
                }
            }
        }
        Ok(Self { captures })
    }
}

impl SourceFileSystem {
    fn get_capture(&self, root: &Path) -> Option<(&PathBuf, &Arc<CapturedSourceTree>)> {
        self.captures
            .binary_search_by(|(existing, _)| existing.as_path().cmp(root))
            .ok()
            .map(|slot| (&self.captures[slot].0, &self.captures[slot].1))
    }

    pub fn has_captured_namespace(&self, canonical_root: &Path) -> bool {
        canonical_root.is_absolute()
            && self
                .captures
                .iter()
                .any(|(root, _)| canonical_root.starts_with(root))
    }

    /// Mount an authenticated whole directory. A previously acquired instance of
    /// this directory must agree, including helpers, with no nested replacements.
    pub fn mount_exact_capture(
        &mut self,
        root: PathBuf,
        tree: Arc<CapturedSourceTree>,
    ) -> io::Result<()> {
        if self.captures.iter().any(|(mount, _)| {
            mount != &root && (mount.starts_with(&root) || root.starts_with(mount))
        }) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("overlapping source captures at {}", root.display()),
            ));
        }
        if let Some((_, existing)) = self.get_capture(&root) {
            return if existing == &tree {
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
        for (root, tree) in &other.captures {
            if self
                .get_capture(root)
                .is_some_and(|(_, existing)| existing != tree)
            {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("source captures disagree at {}", root.display()),
                ));
            }
        }
        for (root, tree) in &other.captures {
            if let Err(slot) = self
                .captures
                .binary_search_by(|(existing, _)| existing.cmp(root))
            {
                self.captures.insert(slot, (root.clone(), Arc::clone(tree)));
            }
        }
        Ok(())
    }

    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_capture(&mut self, root: PathBuf, tree: Arc<CapturedSourceTree>) -> io::Result<()> {
        if !root.is_absolute()
            || root.as_os_str().as_encoded_bytes().contains(&0)
            || root
                .components()
                .any(|component| matches!(component, Component::CurDir | Component::ParentDir))
            || root
                .components()
                .map(|component| component.as_os_str())
                .collect::<PathBuf>()
                .as_os_str()
                != root.as_os_str()
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "capture root must be canonical and absolute: {}",
                    root.display()
                ),
            ));
        }
        match self
            .captures
            .binary_search_by(|(existing, _)| existing.cmp(&root))
        {
            Ok(_) => {
                return Err(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    format!("capture root is already mounted: {}", root.display()),
                ));
            }
            Err(slot) => self.captures.insert(slot, (root, tree)),
        }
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

    pub fn read_to_string(&self, path: &Path) -> io::Result<Arc<str>> {
        match self.route(path)? {
            SourcePath::Captured { tree, relative, .. } => tree.read_to_string(&relative),
            SourcePath::Physical(path) => {
                let bytes = std::fs::read(path.as_ref())?;
                super::read_accounting::record_source_file_read(
                    "frontend_load",
                    path.as_ref(),
                    bytes.len() as u64,
                );
                let text = std::str::from_utf8(&bytes).map_err(|_| {
                    io::Error::new(
                        io::ErrorKind::InvalidData,
                        "stream did not contain valid UTF-8",
                    )
                })?;
                Ok(Arc::from(text))
            }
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
                    .entries()
                    .filter(|(path, node)| {
                        path.starts_with(&relative)
                            && matches!(node, CapturedSourceNode::File { .. })
                    })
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
        if self.captures.is_empty() {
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
        for ancestor in absolute.ancestors() {
            if let Some((root, tree)) = self.get_capture(ancestor) {
                let relative = absolute
                    .strip_prefix(root)
                    .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?;
                return Ok(Some(SourcePath::Captured {
                    root,
                    tree,
                    relative: Cow::Borrowed(relative),
                }));
            }
        }
        Ok(None)
    }

    fn route_capture_ancestors_owned(&self, absolute: &Path) -> io::Result<Option<SourcePath<'_>>> {
        for ancestor in absolute.ancestors() {
            if let Some((root, tree)) = self.get_capture(ancestor) {
                let relative = absolute
                    .strip_prefix(root)
                    .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?
                    .to_path_buf();
                return Ok(Some(SourcePath::Captured {
                    root,
                    tree,
                    relative: Cow::Owned(relative),
                }));
            }
        }
        Ok(None)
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
