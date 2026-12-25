//! The source files supplied to the lexer. The caller has captured the bytes,
//! assigned identifiers and selected the origin and scope of each occurrence.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We define the lexer's input records (`LoadedSource`, `LoadedSources`,
// `SourceOrigin`) and re-export the dense `FileSet` bitset (`file_set.rs`) and
// sliding-window `ProjectPool` (`project_pool.rs`).
//
// `LoadedSource::default` shares one process-wide `OnceLock<Arc<str>>` for
// empty source text so sentinel or placeholder entries allocate nothing on the
// heap. `SourceOrigin` distinguishes user files from the three toolchain
// custody tiers (`Toolchain`, `ToolchainContract`, `ToolchainLibrary`), which
// `is_toolchain` groups without coupling custody to lexical visibility.

// Scope boundary: this crate holds already-captured source bytes and
// caller-assigned `SourceId`s. Reading from disk, reconciling package graphs,
// and computing canonical source identity digests belong to admission/custody.

use arena::{Arena, HandleSpan};
use source_text::SourceId;
use std::path::Path;
use std::sync::{Arc, OnceLock};

mod file_set;
mod project_pool;

pub use file_set::{FileSet, FileSetIter};
pub use project_pool::{
    DEFAULT_META_CAPACITY, DEFAULT_RETAINED_CAPACITY, PoolSpan, PooledFileEntry, ProjectPool,
    RetainedDeclaration, STREAM_READ_CHUNK_BYTES, STREAM_WINDOW_BYTES,
};
pub use source_provenance::DependencyScope;

fn empty_source_text() -> Arc<str> {
    static EMPTY: OnceLock<Arc<str>> = OnceLock::new();
    Arc::clone(EMPTY.get_or_init(|| Arc::from("")))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoadedSource {
    pub source_id: SourceId,
    pub path: Box<Path>,
    pub source: Arc<str>,
    pub origin: Option<SourceOrigin>,
    pub scope: DependencyScope,
}

impl Default for LoadedSource {
    fn default() -> Self {
        Self {
            source_id: SourceId::default(),
            path: Box::from(Path::new("")),
            source: empty_source_text(),
            origin: None,
            scope: DependencyScope::Product,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct LoadedSources {
    pub sources: Arena<LoadedSource>,
    pub batch: HandleSpan<LoadedSource>,
}

impl FromIterator<LoadedSource> for LoadedSources {
    fn from_iter<Inputs: IntoIterator<Item = LoadedSource>>(inputs: Inputs) -> Self {
        let inputs = inputs.into_iter();
        let mut sources = Arena::with_capacity(inputs.size_hint().0);
        let batch = sources.insert_many(inputs);
        Self { sources, batch }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, record_storage::Record)]
pub enum SourceOrigin {
    #[default]
    User,
    Toolchain,
    // Compiler-issued contract sources retain custody without joining the core prelude.
    ToolchainContract,
    // Compiler-installed Build files require an ordinary file import.
    ToolchainLibrary,
}

impl SourceOrigin {
    /// The source supplier is independent of a declaration’s lexical visibility.
    pub const fn is_toolchain(self) -> bool {
        matches!(
            self,
            Self::Toolchain | Self::ToolchainContract | Self::ToolchainLibrary
        )
    }
}

#[cfg(test)]
mod tests {
    use super::{DependencyScope, LoadedSource, LoadedSources, SourceOrigin};
    use source_text::SourceId;
    use std::path::Path;
    use std::sync::Arc;

    #[test]
    fn default_loaded_source_shares_empty_arc_storage() {
        let first = LoadedSource::default();
        let second = LoadedSource::default();
        assert!(Arc::ptr_eq(&first.source, &second.source));
        assert!(first.source.is_empty());
        assert_eq!(first.origin, None);
        assert_eq!(first.scope, DependencyScope::Product);
    }

    #[test]
    fn loaded_sources_from_iter_and_origin_classification() {
        assert!(!SourceOrigin::User.is_toolchain());
        assert!(SourceOrigin::Toolchain.is_toolchain());
        assert!(SourceOrigin::ToolchainContract.is_toolchain());
        assert!(SourceOrigin::ToolchainLibrary.is_toolchain());

        let loaded: LoadedSources = [
            LoadedSource {
                source_id: SourceId(1),
                path: Path::new("main.omg").into(),
                source: Arc::from("data"),
                origin: Some(SourceOrigin::User),
                scope: DependencyScope::Product,
            },
            LoadedSource {
                source_id: SourceId(2),
                path: Path::new("core.omg").into(),
                source: Arc::from(""),
                origin: Some(SourceOrigin::ToolchainLibrary),
                scope: DependencyScope::Build,
            },
        ]
        .into_iter()
        .collect();
        assert_eq!(loaded.batch.len(), 2);
        let items = loaded.sources.span_or_empty(loaded.batch);
        assert_eq!(items[0].source.as_ref(), "data");
        assert_eq!(items[1].origin, Some(SourceOrigin::ToolchainLibrary));
    }
}
