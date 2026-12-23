// Deduplicated `(PathBuf, DependencyScope)` import work queue for `source_imports`:
// tracks which captured files still need reading so a dependency handoff can cancel
// its own file read in one scope without affecting the other.

use std::borrow::Cow;
use std::path::{Path, PathBuf};

use source_provenance::DependencyScope;

// Hash Path itself so equivalent component spellings share a bucket.
// The full path and dependency scope still decide every match.
pub(super) fn path_hash(path: &Path) -> u64 {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let mut hasher = DefaultHasher::new();
    path.hash(&mut hasher);
    hasher.finish()
}

/// True when `bytes` has a single canonical spelling under `std::path::Path::eq`,
/// so raw byte hashing and equality are exact. Includes Windows verbatim disk
/// paths (`\\?\C:\...`) without empty segments, where `Path::components` keeps
/// `/` and `.` literal rather than normalizing them.
#[inline]
pub(super) fn has_unique_path_spelling(bytes: &[u8]) -> bool {
    crate::package::is_indexable_path(bytes) || is_windows_verbatim_path(bytes)
}

#[cfg(windows)]
#[inline]
fn is_windows_verbatim_path(bytes: &[u8]) -> bool {
    bytes.strip_prefix(br"\\?\").is_some_and(|drive| {
        matches!(drive, [b'A'..=b'Z', b':', b'\\', ..])
            && drive[3..]
                .split(|&byte| byte == b'\\')
                .all(|segment| !segment.is_empty())
    })
}

#[cfg(not(windows))]
#[inline]
fn is_windows_verbatim_path(_bytes: &[u8]) -> bool {
    false
}

#[inline]
pub(super) fn hash_clean_path(bytes: &[u8]) -> u64 {
    const MIX: u64 = 0x517c_c1b7_2722_0a95;
    let mut hash = (bytes.len() as u64).wrapping_mul(MIX);
    let mut remaining = bytes;
    while remaining.len() >= 8 {
        let word = u64::from_ne_bytes([
            remaining[0],
            remaining[1],
            remaining[2],
            remaining[3],
            remaining[4],
            remaining[5],
            remaining[6],
            remaining[7],
        ]);
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(MIX);
        remaining = &remaining[8..];
    }
    if remaining.len() >= 4 {
        let word =
            u32::from_ne_bytes([remaining[0], remaining[1], remaining[2], remaining[3]]) as u64;
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(MIX);
        remaining = &remaining[4..];
    }
    if remaining.len() >= 2 {
        let word = u16::from_ne_bytes([remaining[0], remaining[1]]) as u64;
        hash = (hash.rotate_left(5) ^ word).wrapping_mul(MIX);
        remaining = &remaining[2..];
    }
    if let Some(&tail) = remaining.first() {
        hash = (hash.rotate_left(5) ^ u64::from(tail)).wrapping_mul(MIX);
    }
    hash ^= hash >> 33;
    hash = hash.wrapping_mul(0xff51_afd7_ed55_8ccd);
    hash ^= hash >> 33;
    hash
}

#[derive(Debug)]
struct ImportSource {
    path: PathBuf,
    scope: DependencyScope,
    supplied: bool,
}

#[derive(Debug, Default)]
pub struct ImportQueue {
    sources: Vec<ImportSource>,
    // Only this index moves on insertion. Frontier order follows discovery.
    by_path: Vec<(u64, usize)>,
    pending: Vec<usize>,
    non_clean_paths: bool,
}

impl ImportQueue {
    pub fn seed(&mut self, path: PathBuf, scope: DependencyScope) {
        self.register(Cow::Owned(path), scope, false);
    }

    pub fn enqueue(
        &mut self,
        imports: Vec<(PathBuf, DependencyScope)>,
    ) -> Result<(), Vec<diagnostics::Diagnostic>> {
        for (path, scope) in imports {
            self.register(Cow::Owned(path), scope, false);
        }

        Ok(())
    }

    fn switch_to_component_hashing(&mut self) {
        self.non_clean_paths = true;
        for (key, index) in &mut self.by_path {
            *key = path_hash(&self.sources[*index].path);
        }
        self.by_path.sort_unstable_by_key(|&(key, _)| key);
    }

    fn register(&mut self, path: Cow<'_, Path>, scope: DependencyScope, supplied: bool) {
        let path_bytes = path.as_os_str().as_encoded_bytes();
        if !self.non_clean_paths && !has_unique_path_spelling(path_bytes) {
            self.switch_to_component_hashing();
        }
        let hash = if !self.non_clean_paths {
            hash_clean_path(path_bytes)
        } else {
            path_hash(&path)
        };
        let start = self.by_path.partition_point(|&(key, _)| key < hash);
        for &(key, index) in &self.by_path[start..] {
            if key != hash {
                break;
            }
            let source = &mut self.sources[index];
            let same_path = if !self.non_clean_paths {
                source.path.as_os_str().as_encoded_bytes() == path_bytes
            } else {
                source.path == *path
            };
            if source.scope == scope && same_path {
                source.supplied |= supplied;
                return;
            }
        }
        let index = self.sources.len();
        self.sources.push(ImportSource {
            path: path.into_owned(),
            scope,
            supplied,
        });
        self.by_path.insert(start, (hash, index));
        if !supplied {
            self.pending.push(index);
        }
    }

    pub fn contains(&self, path: &Path, scope: DependencyScope) -> bool {
        let path_bytes = path.as_os_str().as_encoded_bytes();
        if !self.non_clean_paths {
            if has_unique_path_spelling(path_bytes) {
                let hash = hash_clean_path(path_bytes);
                let start = self.by_path.partition_point(|&(key, _)| key < hash);
                for &(key, index) in &self.by_path[start..] {
                    if key != hash {
                        break;
                    }
                    let source = &self.sources[index];
                    if source.scope == scope
                        && source.path.as_os_str().as_encoded_bytes() == path_bytes
                    {
                        return true;
                    }
                }
                return false;
            }
            return self
                .sources
                .iter()
                .any(|source| source.scope == scope && source.path == path);
        }
        let hash = path_hash(path);
        let start = self.by_path.partition_point(|&(key, _)| key < hash);
        for &(key, index) in &self.by_path[start..] {
            if key != hash {
                break;
            }
            let source = &self.sources[index];
            if source.scope == scope && source.path == path {
                return true;
            }
        }
        false
    }

    pub fn mark_loaded(&mut self, path: &Path, scope: DependencyScope) {
        self.register(Cow::Borrowed(path), scope, true);
    }

    #[cfg(test)]
    pub fn pending_product_paths(&self) -> Vec<PathBuf> {
        self.pending
            .iter()
            .filter_map(|&index| {
                let source = &self.sources[index];
                (!source.supplied && source.scope == DependencyScope::Product)
                    .then(|| source.path.clone())
            })
            .collect()
    }

    pub fn take_frontier(&mut self) -> Option<Vec<(PathBuf, DependencyScope)>> {
        let mut frontier = Vec::with_capacity(self.pending.len());
        for index in self.pending.drain(..) {
            let source = &self.sources[index];
            if !source.supplied {
                frontier.push((source.path.clone(), source.scope));
            }
        }
        (!frontier.is_empty()).then_some(frontier)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use DependencyScope::{Build, Product};

    #[test]
    fn supplying_a_queued_import_cancels_only_its_own_file_read() {
        let mut imports = ImportQueue::default();
        let source = PathBuf::from("generated.omg");
        let authored = PathBuf::from("authored.omg");
        imports.seed(source.clone(), Build);
        imports.seed(authored.clone(), Build);
        imports.seed(source.clone(), Product);
        imports.mark_loaded(&source, Build);
        imports.seed(source.clone(), Build);

        assert_eq!(
            imports.take_frontier(),
            Some(vec![(authored, Build), (source, Product)])
        );
        assert_eq!(imports.take_frontier(), None);
    }

    #[test]
    fn out_of_order_updates_preserve_frontier_order() {
        let mut imports = ImportQueue::default();
        let a = PathBuf::from("a.omg");
        let b = PathBuf::from("b.omg");
        let c = PathBuf::from("c.omg");
        imports.seed(a.clone(), Build);
        imports.seed(b.clone(), Build);
        imports.seed(c.clone(), Build);
        imports.seed(c.clone(), Build);
        imports.seed(PathBuf::from("folder/./file.omg"), Build);
        imports.mark_loaded(Path::new("folder/file.omg"), Build);
        imports.mark_loaded(&c, Build);
        imports.mark_loaded(&PathBuf::from("d.omg"), Product);
        imports.seed(PathBuf::from("d.omg"), Product);
        imports.seed(a.clone(), Product);

        assert_eq!(
            imports.take_frontier(),
            Some(vec![(a.clone(), Build), (b, Build), (a, Product)])
        );
        assert_eq!(imports.take_frontier(), None);
        assert!(imports.contains(Path::new("folder/file.omg"), Build));
        assert!(imports.contains(Path::new("folder/./file.omg"), Build));
        assert!(!imports.contains(Path::new("folder/file.omg"), Product));
    }

    #[test]
    fn contains_handles_clean_and_equivalent_non_clean_paths() {
        let mut imports = ImportQueue::default();
        let clean = if cfg!(windows) {
            PathBuf::from(r"C:\work\core\alpha.omg")
        } else {
            PathBuf::from("/work/core/alpha.omg")
        };
        let alternate = if cfg!(windows) {
            PathBuf::from(r"C:\work\core\.\alpha.omg")
        } else {
            PathBuf::from("/work/core/./alpha.omg")
        };
        imports.mark_loaded(&clean, Build);
        assert!(imports.contains(&clean, Build));
        assert!(imports.contains(&alternate, Build));
        assert!(!imports.contains(&clean, Product));
    }

    #[cfg(windows)]
    #[test]
    fn windows_verbatim_disk_paths_have_unique_spelling_and_reject_empty_segments() {
        let verbatim_slash = Path::new(r"\\?\C:\work\core\hardware/assembly.omg");
        let verbatim_backslash = Path::new(r"\\?\C:\work\core\hardware\assembly.omg");
        let verbatim_empty = Path::new(r"\\?\C:\work\\core\assembly.omg");
        assert!(has_unique_path_spelling(
            verbatim_slash.as_os_str().as_encoded_bytes()
        ));
        assert!(has_unique_path_spelling(
            verbatim_backslash.as_os_str().as_encoded_bytes()
        ));
        assert!(!has_unique_path_spelling(
            verbatim_empty.as_os_str().as_encoded_bytes()
        ));
        // Windows verbatim prefixes treat `/` literally, so distinct byte spellings are distinct Paths.
        assert_ne!(verbatim_slash, verbatim_backslash);
        let mut imports = ImportQueue::default();
        imports.mark_loaded(verbatim_slash, Build);
        assert!(imports.contains(verbatim_slash, Build));
        assert!(!imports.contains(verbatim_backslash, Build));
    }
}
