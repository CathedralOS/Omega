// Mints and rejoins `BuildSourceSelection` tokens distinguishing authored Build entries from the compiler-default Build source.

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct BuildSourceSelection {
    entry: source_text::SourceSpan, // Exact free `build` / profile declaration span in its current `SourceMap`.
    kind: BuildSourceKind, // Mint-only tag separating authored Build files from core's default Build.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
enum BuildSourceKind {
    Authored,
    CompilerDefault,
}

impl BuildSourceSelection {
    pub fn source_id(self) -> source_text::SourceId {
        self.entry.source_id
    }
    pub fn entry(self) -> source_text::SourceSpan {
        self.entry
    }
    pub fn is_default(self) -> bool {
        self.kind == BuildSourceKind::CompilerDefault
    }
    pub(crate) fn authored(entry: source_text::SourceSpan) -> Self {
        Self {
            entry,
            kind: BuildSourceKind::Authored,
        }
    }
    pub(super) fn compiler_default(entry: source_text::SourceSpan) -> Self {
        Self {
            entry,
            kind: BuildSourceKind::CompilerDefault,
        }
    }
    pub fn rejoined(self, source_id: source_text::SourceId) -> Self {
        Self {
            entry: source_text::SourceSpan::new(source_id, self.entry.span),
            ..self
        }
    }
}
