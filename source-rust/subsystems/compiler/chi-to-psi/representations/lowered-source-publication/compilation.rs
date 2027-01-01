// Support module for `lowered-source-publication`: defines the source-free
// request (`SourceFreeCompilationRequest`) listing the roots, subjects,
// purpose, and selected declarations that Stage 05 is asked to lower.

use semantic_vocabulary::PackageKeyIdentity;
use symbols::SymbolHandle;

/// Source-free compilation request carrying only roots, subjects, purpose, and
/// selected declarations without `TypedTrees`, `BoundCallableShape`, or `Supply`.
#[derive(Debug, Clone, Copy)]
pub struct SourceFreeCompilationRequest<'a> {
    pub declaration_metadata: &'a [SymbolHandle],
    pub entries: &'a [SymbolHandle], // Root entry machines requested for this compilation.
    pub subjects: &'a [Option<PackageKeyIdentity>],
    pub purpose: source_provenance::DependencyScope,
    pub selected: &'a [SymbolHandle], // Declarations explicitly selected for lowering.
}

impl<'a> SourceFreeCompilationRequest<'a> {}
