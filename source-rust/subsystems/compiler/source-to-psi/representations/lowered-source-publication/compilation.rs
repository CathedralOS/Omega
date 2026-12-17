//! The roots and selections one compilation asks stage 05 to lower.

use semantic_vocabulary::PackageKeyIdentity;
use symbols::SymbolHandle;

/// Source-free compilation request carrying only roots, subjects, purpose, and
/// selected declarations without `TypedTrees`, `BoundCallableShape`, or `Supply`.
#[derive(Debug, Clone, Copy)]
pub struct SourceFreeCompilationRequest<'a> {
    pub declaration_metadata: &'a [SymbolHandle],
    pub entries: &'a [SymbolHandle],
    pub subjects: &'a [Option<PackageKeyIdentity>],
    pub purpose: source_provenance::DependencyScope,
    pub selected: &'a [SymbolHandle],
}

impl<'a> SourceFreeCompilationRequest<'a> {}
