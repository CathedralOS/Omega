//! What stage 05 was asked to lower, and what it kept about the source beside
//! the lowered program. The driver hands the request to lowering. Publication
//! reads the correspondence after the checker has judged the lowered program.
#![forbid(unsafe_code)]

#[path = "issuer/issuer.rs"]
pub mod issuer;

mod compilation;
mod correspondence;
#[cfg(feature = "legacy-typed-trees")]
pub mod provider_selections;
pub mod selection_questions;
#[cfg(feature = "legacy-typed-trees")]
pub mod source_roster;

pub use compilation::SourceFreeCompilationRequest;
#[cfg(feature = "legacy-typed-trees")]
pub use compilation::{CallingPolicySelections, Compilation, ProgramEntryContractSelection};
pub use correspondence::{
    DesignatedOperands, RequirementInvocation, RequirementReview, RequirementReviewMetadata,
    RequirementService, SourceCorrespondence, SourceDependencyCallSummary,
    SourceFormCorrespondence, SourceFreeCallSummary, SourceFreeConstructionSummary,
    SourceFreeNodeSlot,
};

use crate::issuer::LoweringIssuer;
#[cfg(feature = "legacy-typed-trees")]
use prepared_source::PreparedTypedTrees;
#[cfg(feature = "legacy-typed-trees")]
use source_declarations::{declaration_selection, source_selections};
use terminal_check_tables::compilation::{CompilationForPublication, TerminalCompilation};
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::source_state;

/// A frozen source and its publication mode, bound to the exact terminal
/// compilation and correspondence stage 05 derived from them.
///
/// The checker takes this value, reads only the terminal compilation, and
/// returns the source with its verdicts. Stage 07 accepts a judgment of this
/// input type and no other.
#[cfg(feature = "legacy-typed-trees")]
pub struct LoweredSourcePublication {
    program: TerminalCompilation,
    source: PublicationSource,
}

#[cfg(feature = "legacy-typed-trees")]
pub struct PublicationSource {
    pub owner: PreparedTypedTrees,
    pub publication: terminal_codec::TerminalPublication,
    pub correspondence: SourceCorrespondence,
    #[cfg(feature = "legacy-typed-trees")]
    pub roster: Option<source_roster::SourceCompilationRoster>,
}

#[cfg(feature = "legacy-typed-trees")]
impl CompilationForPublication for LoweredSourcePublication {
    type Source = PublicationSource;

    fn into_program_and_source(self) -> (TerminalCompilation, Self::Source) {
        (self.program, self.source)
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl LoweredSourcePublication {
    /// Bind the lowered program to the source it was lowered from. The issuer
    /// argument is the reason no other crate can call this: only stage 05 links
    /// the crate that supplies one, and `mbx xtask check-boundary` refuses any
    /// other link.
    pub fn from_lowering(
        _issuer: LoweringIssuer,
        program: TerminalCompilation,
        mut source: PublicationSource,
    ) -> Self {
        if let Some(Some(primary)) = source.correspondence.forms.first_mut() {
            primary.mathematical_bodies.clear();
            if let TerminalCompilation::Prepared(prepared) = &program {
                primary.mathematical_bodies = mathematical_bodies(&prepared.mathematics);
            }
        }
        Self { program, source }
    }

    pub const fn program(&self) -> &TerminalCompilation {
        &self.program
    }

    pub const fn source(&self) -> &PublicationSource {
        &self.source
    }
}

// Keep only source identities. The checker consumes the signature, and
// publication exposes these rows only after the whole judgment succeeds.
fn mathematical_bodies(
    signature: &terminal_check_tables::mathematics::MathematicalSignature,
) -> Vec<symbols::SymbolHandle> {
    use terminal_check_tables::mathematics::{LawProof, SignatureEntryKind};
    let mut bodies = Vec::new();
    for (entry, declaration) in signature.entries.iter().zip(&signature.declarations) {
        if let SignatureEntryKind::Function { machine, .. } = entry.kind
            && declaration.body.is_some()
        {
            bodies.push(machine);
        }
    }
    for law in &signature.laws {
        if !matches!(law.proof, LawProof::Assumed) {
            bodies.push(law.machine);
        }
    }
    // Each guarantee has a separate law, all under the same source body.
    bodies.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
    bodies.dedup();
    bodies
}

/// Source-free publication metadata emitted by additive side-table Stage 05
/// lowering without retaining `PreparedTypedTrees` or `FrozenTypedTrees`.
pub struct SourceFreePublicationSource {
    pub publication: terminal_codec::TerminalPublication,
    pub correspondence: SourceCorrespondence,
    #[cfg(feature = "legacy-typed-trees")]
    pub roster: Option<source_roster::SourceCompilationRoster>,
}

/// A source-free lowered program bound to its publication metadata by Stage 05's
/// [`LoweringIssuer`] capability without `PreparedTypedTrees` or `FrozenTypedTrees`.
pub struct LoweredSourceFreePublication {
    program: TerminalCompilation,
    source: SourceFreePublicationSource,
}

impl CompilationForPublication for LoweredSourceFreePublication {
    type Source = SourceFreePublicationSource;

    fn into_program_and_source(self) -> (TerminalCompilation, Self::Source) {
        (self.program, self.source)
    }
}

impl LoweredSourceFreePublication {
    /// Bind a source-free lowered program to its publication metadata. Only
    /// stage 05 links [`LoweringIssuer`], enforced by `mbx xtask check-boundary`.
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
    fn mathematical_bodies_exclude_assumptions_and_preserve_exact_owners() {
        use terminal_check_tables::mathematics::{Law, LawProof, MathematicalSignature};
        let owner = symbols::SymbolHandle::from_parts(4, 1);
        let mut signature = MathematicalSignature::default();
        let law = Law {
            machine: owner,
            clause: 0,
            statement: 0,
            formals: Vec::new(),
            premises: Vec::new(),
            goal: arena::Handle::invalid(),
            declared: None,
            proof: LawProof::Integers,
            formal_names: Vec::new(),
            machine_name: "law".into(),
            text: String::new(),
            source: None,
        };
        signature.laws.push(law.clone());
        signature.laws.push(Law {
            clause: 1,
            ..law.clone()
        });
        assert_eq!(mathematical_bodies(&signature), [owner]);
        for clause in &mut signature.laws {
            clause.proof = LawProof::Assumed;
        }
        assert!(mathematical_bodies(&signature).is_empty());
        let other = symbols::SymbolHandle::from_parts(4, 2);
        signature.laws.push(Law {
            machine: other,
            ..law
        });
        assert_eq!(mathematical_bodies(&signature), [other]);
    }

    #[test]
    fn lowered_source_free_publication_round_trips_program_and_metadata() {
        let source = SourceFreePublicationSource {
            publication: terminal_codec::TerminalPublication::default(),
            correspondence: SourceCorrespondence::default(),
            #[cfg(feature = "legacy-typed-trees")]
            roster: None,
        };
        let lowered = LoweredSourceFreePublication::from_lowering(
            LOWERING,
            TerminalCompilation::FormationFailures(Vec::new()),
            source,
        );
        #[cfg(feature = "legacy-typed-trees")]
        assert!(lowered.source().roster.is_none());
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
