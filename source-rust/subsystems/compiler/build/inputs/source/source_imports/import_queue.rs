// Deduplicated `(PathBuf, DependencyScope)` import work queue for `source_imports`:
// tracks which captured files still need reading so a dependency handoff can cancel
// its own file read in one scope without affecting the other.

use std::path::{Path, PathBuf};

use source_provenance::DependencyScope;

#[derive(Debug)]
enum ImportSource {
    CapturedFile,
    AlreadyLoaded,
}

#[derive(Debug, Default)]
pub struct ImportQueue {
    sources: Vec<((PathBuf, DependencyScope), ImportSource)>, // Sorted by `(path, scope)` so `find_slot` can fast-path ascending tails.
    pending: Vec<(PathBuf, DependencyScope)>, // Insertion-ordered frontier; filtered against `sources` in `take_frontier` so `mark_loaded` cancels queued reads in place.
}

impl ImportQueue {
    pub fn seed(&mut self, path: PathBuf, scope: DependencyScope) {
        self.push(path, scope);
    }

    pub fn enqueue(
        &mut self,
        imports: Vec<(PathBuf, DependencyScope)>,
    ) -> Result<(), Vec<diagnostics::Diagnostic>> {
        for (path, scope) in imports {
            self.push(path, scope);
        }

        Ok(())
    }

    fn find_slot(&self, path: &Path, scope: DependencyScope) -> Result<usize, usize> {
        match self.sources.last() {
            Some(((last_path, last_scope), _)) => match last_path
                .as_path()
                .cmp(path)
                .then_with(|| last_scope.cmp(&scope))
            {
                std::cmp::Ordering::Less => Err(self.sources.len()),
                std::cmp::Ordering::Equal => Ok(self.sources.len() - 1),
                std::cmp::Ordering::Greater => {
                    let last_index = self.sources.len() - 1;
                    search_sorted_by(
                        &self.sources[..last_index],
                        |((existing_path, existing_scope), _)| {
                            existing_path
                                .as_path()
                                .cmp(path)
                                .then_with(|| existing_scope.cmp(&scope))
                        },
                    )
                }
            },
            None => Err(0),
        }
    }

    pub fn mark_loaded(&mut self, path: &Path, scope: DependencyScope) {
        match self.find_slot(path, scope) {
            Ok(index) => self.sources[index].1 = ImportSource::AlreadyLoaded,
            Err(index) => self.sources.insert(
                index,
                ((path.to_path_buf(), scope), ImportSource::AlreadyLoaded),
            ),
        }
    }

    pub fn take_frontier(&mut self) -> Option<Vec<(PathBuf, DependencyScope)>> {
        let mut pending = std::mem::take(&mut self.pending);
        pending.retain(|file| {
            lookup_sorted_by(&self.sources, |(key, _)| key.cmp(file))
                .is_some_and(|index| matches!(self.sources[index].1, ImportSource::CapturedFile))
        });
        (!pending.is_empty()).then_some(pending)
    }

    fn push(&mut self, path: PathBuf, scope: DependencyScope) {
        match self.find_slot(path.as_path(), scope) {
            Ok(_) => {}
            Err(index) => {
                self.pending.push((path.clone(), scope));
                self.sources
                    .insert(index, ((path, scope), ImportSource::CapturedFile));
            }
        }
    }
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
    fn ascending_tail_fast_path_and_out_of_order_updates_stay_consistent() {
        let mut imports = ImportQueue::default();
        let a = PathBuf::from("a.omg");
        let b = PathBuf::from("b.omg");
        let c = PathBuf::from("c.omg");
        imports.seed(a.clone(), Build);
        imports.seed(b.clone(), Build);
        imports.seed(c.clone(), Build);
        imports.seed(c.clone(), Build);
        imports.mark_loaded(&c, Build);
        imports.mark_loaded(&PathBuf::from("d.omg"), Product);
        imports.seed(PathBuf::from("d.omg"), Product);
        imports.seed(a.clone(), Product);

        assert_eq!(
            imports.take_frontier(),
            Some(vec![(a.clone(), Build), (b, Build), (a, Product)])
        );
        assert_eq!(imports.take_frontier(), None);
    }
}
