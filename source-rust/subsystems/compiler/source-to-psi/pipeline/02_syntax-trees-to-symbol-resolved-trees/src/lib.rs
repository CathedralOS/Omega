//! Resolve parsed syntax trees into symbol-resolved trees through one entry
//! point, [`resolve`].
//!
//! [`resolve`] accepts three sealed [`ResolutionInput`] requests:
//! - [`ResolutionRequest`] indexes declarations and retains pending machine bodies in a
//!   [`DeferredResolvedFrontier`].
//! - [`EntryFileResolution`] indexes declarations and eagerly completes the bodies owned by
//!   selected entry files into the first [`DeferredResolvedFrontier`].
//! - [`ExtensionRequest`] appends a later-stratum forest onto a retained resolved base as a
//!   [`DeferredResolvedExtension`].
//!
//! Stage 02's internal `resolution` module and legacy split entry points are not part of its
//! public surface:
//!
//! ```compile_fail,E0603
//! use syntax_trees_to_symbol_resolved_trees::resolution;
//! ```
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::resolve_deferred;
//! ```
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::resolve_deferred_with_entry_files;
//! ```
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::resolve_deferred_extension;
//! ```
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::resolve_extension;
//! ```
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::fixture_file_bindings;
//! ```
//!
//! ```compile_fail,E0432
//! use syntax_trees_to_symbol_resolved_trees::fixture_local_and_core_imports;
//! ```
//!
//! External crates cannot add custom [`ResolutionInput`] implementations:
//!
//! ```compile_fail,E0277
//! struct ForeignInput;
//! impl syntax_trees_to_symbol_resolved_trees::ResolutionInput for ForeignInput {}
//! ```
#![forbid(unsafe_code)]

#[cfg(test)]
use source_admission::LoadedSource;
use source_declarations::{declaration_selection, source_selections};
#[cfg(test)]
use source_lexer as lexing;
#[cfg(test)]
use source_parser as parsing;
use source_symbol_table::{source_inputs, source_symbols, source_tables};
use symbol_resolved_trees::source_resolved;
#[cfg(test)]
#[path = "../../../../../../../tests/support/frontend_operations.rs"]
mod frontend_fixture;

#[path = "resolver.rs"]
mod resolution;

pub use resolution::{
    DeferredBodyScope, DeferredResolvedExtension, DeferredResolvedFrontier, EntryFileResolution,
    ExtensionRequest, ResolutionRequest, ResolvedBodyCompletion,
};

mod sealed {
    use diagnostics::Diagnostic;

    pub trait ResolutionInputSealed {
        type Output;

        fn resolve(self) -> Result<Self::Output, Vec<Diagnostic>>;
    }
}

/// Sealed input contract for Stage 02's single resolution entry point [`resolve`].
pub trait ResolutionInput: sealed::ResolutionInputSealed {}

/// Resolve parsed syntax into a deferred symbol-resolved frontier or an appended
/// source extension.
pub fn resolve<R: ResolutionInput>(request: R) -> Result<R::Output, Vec<diagnostics::Diagnostic>> {
    request.resolve()
}

impl sealed::ResolutionInputSealed for ResolutionRequest {
    type Output = DeferredResolvedFrontier;

    fn resolve(self) -> Result<Self::Output, Vec<diagnostics::Diagnostic>> {
        resolution::resolve_deferred(self)
    }
}
impl ResolutionInput for ResolutionRequest {}

impl sealed::ResolutionInputSealed for EntryFileResolution<'_> {
    type Output = DeferredResolvedFrontier;

    fn resolve(self) -> Result<Self::Output, Vec<diagnostics::Diagnostic>> {
        resolution::resolve_deferred_with_entry_files(self.request, self.entry_files)
    }
}
impl ResolutionInput for EntryFileResolution<'_> {}

impl sealed::ResolutionInputSealed for ExtensionRequest {
    type Output = DeferredResolvedExtension;

    fn resolve(self) -> Result<Self::Output, Vec<diagnostics::Diagnostic>> {
        resolution::resolve_deferred_extension(self)
    }
}
impl ResolutionInput for ExtensionRequest {}

/// Fixture and complete-tree helpers exposed only for compiler tests and benchmarks.
#[cfg(any(test, feature = "test-support"))]
pub mod test_support {
    pub use crate::resolution::{
        fixture_file_bindings, fixture_local_and_core_imports, resolve_complete,
    };
}
