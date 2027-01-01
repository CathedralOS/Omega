// Defines generic form bundles, `CompilationForPublication`, and `CallableArrivalWitness` for the `lowered_program` crate.

use crate::{Checked, program::Elaboration};
pub use crate::{PreparedCompilation, TerminalCompilation};
use symbols::SymbolHandle;

/// Lowering may retain a source owner and correspondence for publication. The
/// checker reads only the terminal compilation and returns the source with its
/// verdicts. Publication accepts the particular input type issued by lowering.
pub trait CompilationForPublication {
    type Source;
    fn into_program_and_source(self) -> (TerminalCompilation, Self::Source);
}

impl CompilationForPublication for TerminalCompilation {
    type Source = ();

    fn into_program_and_source(self) -> (TerminalCompilation, Self::Source) {
        (self, ())
    }
}

#[derive(Debug, Clone)]
pub struct GenericForms {
    pub template: SymbolHandle,
    /// Diagnostic spelling only; dependencies use positions and exact identities.
    pub name: Box<str>,
    pub forms: Checked<Vec<Elaboration>>,
    /// Positions in the complete form roster. Missing correspondence stays unknown.
    pub applies: Option<Vec<usize>>,
}

/// A source-authenticated formal and its exact installed-argument projection.
#[derive(Debug, Clone)]
pub struct CallableInputOrigin {
    pub occurrence: symbols::ParameterOccurrence,
    pub projected_from: usize,
}

/// The source meaning of a nominal atom, beyond its local proposition number.
/// Applied domains are not approximated by this unapplied declaration receipt.
#[derive(Debug, Clone)]
pub struct NominalPremiseOrigin {
    pub atom: semantic_vocabulary::PropositionId,
    pub occurrence: symbols::ParameterOccurrence,
    pub path: symbols::SymbolPath,
    pub domain: source_admission::RetainedDeclaration,
}

/// An ordinary symbolic call under the complete installed source premises.
/// Hidden inputs remain in this proof telescope, independently of executable
/// parameter projection. The member arena belongs only to these source paths.
#[derive(Debug, Clone)]
pub struct CallableArrivalWitness {
    /// Diagnostic label; the retained declarations and model own identity.
    pub slot: Box<str>,
    pub semantic_schema: source_admission::RetainedDeclaration,
    pub requirement: source_admission::RetainedDeclaration,
    pub implementation: source_admission::RetainedDeclaration,
    /// The authenticated applied interface through which a declared conformer
    /// is called. Its member body remains a separate executable check.
    pub callee_requirement: Option<source_admission::RetainedDeclaration>,
    pub elaboration: Elaboration,
    pub required_inputs: Vec<CallableInputOrigin>,
    pub supplied_inputs: Vec<CallableInputOrigin>,
    pub nominal_premises: Vec<NominalPremiseOrigin>,
    pub members: arena::Arena<symbols::SymbolHandle>,
    pub address_model: Option<semantic_vocabulary::ScalarAddressModel>,
}
