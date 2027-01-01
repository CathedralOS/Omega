#![deny(clippy::wildcard_enum_match_arm)]
// Stage 05 lowered-source publication envelope: binds a lowered
// `TerminalCompilation` to the source-free publication metadata
// (`SourceFreePublicationSource`) that Stage 07 needs after the lowered-form
// checker accepts the program. The driver hands a
// `SourceFreeCompilationRequest` into Stage 05; Stage 05 constructs
// `LoweredSourceFreePublication` using its private `LoweringIssuer` capability
// so downstream stages receive a paired program and correspondence without
// retaining `PreparedTypedTrees` or `FrozenTypedTrees`.

// Scope boundary: nothing in `SourceCorrespondence` or `selection_questions`
// grants proof or execution authority. The lowered-form checker judges the
// `TerminalCompilation` alone, and Stage 07 reads this correspondence only to
// emit publication tables, review metadata, and diagnostics.
#![forbid(unsafe_code)]

#[path = "issuer/issuer.rs"]
pub mod issuer;

mod compilation;
mod correspondence;
pub mod selection_questions;

pub use compilation::SourceFreeCompilationRequest;
pub use correspondence::{
    DesignatedOperands, RequirementInvocation, RequirementReview, RequirementReviewMetadata,
    RequirementService, SourceCorrespondence, SourceDependencyCallSummary,
    SourceFormCorrespondence, SourceFreeCallSummary, SourceFreeConstructionSummary,
    SourceFreeNodeSlot,
};

use crate::issuer::LoweringIssuer;
use terminal_check_tables::compilation::{CompilationForPublication, TerminalCompilation};

/// Source-free publication metadata emitted by additive side-table Stage 05
/// lowering without retaining `PreparedTypedTrees` or `FrozenTypedTrees`.
pub struct SourceFreePublicationSource {
    pub publication: terminal_codec::TerminalPublication,
    pub correspondence: SourceCorrespondence,
}

/// A source-free lowered program bound to its publication metadata by Stage 05's
/// [`LoweringIssuer`] capability without `PreparedTypedTrees` or `FrozenTypedTrees`.
pub struct LoweredSourceFreePublication {
    program: TerminalCompilation, // Lowered program judged by Stage 06.
    source: SourceFreePublicationSource, // Source-free metadata consumed by Stage 07 publication.
}

impl CompilationForPublication for LoweredSourceFreePublication {
    type Source = SourceFreePublicationSource;

    fn into_program_and_source(self) -> (TerminalCompilation, Self::Source) {
        (self.program, self.source)
    }
}

impl LoweredSourceFreePublication {
    /// Bind a source-free lowered program to its publication metadata. Only
    /// stage 05 links [`LoweringIssuer`], enforced by `./target/release/xtask check-boundary`.
    pub fn from_lowering(
        _issuer: LoweringIssuer,
        program: TerminalCompilation,
        source: SourceFreePublicationSource,
    ) -> Self {
        Self { program, source }
    }

    pub const fn program(&self) -> &TerminalCompilation {
        &self.program
    }

    pub const fn source(&self) -> &SourceFreePublicationSource {
        &self.source
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::issuer::LOWERING;
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;

    #[test]
    fn lowered_source_free_publication_round_trips_program_and_metadata() {
        let source = SourceFreePublicationSource {
            publication: terminal_codec::TerminalPublication::default(),
            correspondence: SourceCorrespondence::default(),
        };
        let prepared = terminal_check_tables::PreparedCompilation {
            root_purpose: terminal_check_tables::RootPurpose::Execution,
            synchronization_providers: Vec::new(),
            closure: Err(terminal_check_tables::Refusal::at(
                terminal_check_tables::RefusalReason::Unsupported,
                terminal_check_tables::RefusalSite::Program,
                "round-trip fixture",
            )),
            further: Vec::new(),
            arrivals: Vec::new(),
            forms: Vec::new(),
            witnesses: Vec::new(),
            specializations: arena::IdTable::default(),
            selection_witnesses: Vec::new(),
            mathematics: Default::default(),
        };
        let lowered = LoweredSourceFreePublication::from_lowering(
            LOWERING,
            TerminalCompilation::Prepared(prepared),
            source,
        );
        let (_program, returned_source) = lowered.into_program_and_source();
        assert!(returned_source.correspondence.forms.is_empty());
    }

    #[test]
    fn declaration_custody_with_rejects_invalid_or_missing_symbols() {
        let invalid = symbols::SymbolHandle::invalid();
        assert!(
            selection_questions::declaration_custody_with(invalid, |_| {
                Some(DeclarationCustody::Toolchain)
            })
            .is_err()
        );
        let valid = symbols::SymbolHandle::from_parts(3, 1);
        assert!(selection_questions::declaration_custody_with(valid, |_| None).is_err());
        assert_eq!(
            selection_questions::declaration_custody_with(valid, |_| {
                Some(DeclarationCustody::Toolchain)
            }),
            Ok(DeclarationCustody::Toolchain)
        );
    }
}
