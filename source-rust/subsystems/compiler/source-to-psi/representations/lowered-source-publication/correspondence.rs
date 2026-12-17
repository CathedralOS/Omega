//! Source correspondence retained by the driver, outside Terminal judgments.

use arena::IdTable;
use numerics::arithmetic::ArithmeticDomain;
use semantic_vocabulary::{MachineId, OperationId, ScalarType};

/// Source forms in the same order as the Terminal compilation: the primary
/// closure, its generic forms, then its conformance witnesses. A failed reader
/// keeps an absent row and cannot produce an accepted publication.
#[derive(Debug, Clone, Default)]
pub struct SourceCorrespondence {
    /// The source driver can recover body-derived precision if a witness refuses.
    pub used_mutable_stubs: bool,
    /// Callers requested as independent interfaces when lowering this compilation.
    pub entries: Vec<symbols::SymbolHandle>,
    pub forms: Vec<Option<SourceFormCorrespondence>>,
}

#[derive(Debug, Clone, Default)]
pub struct SourceFormCorrespondence {
    /// The public machine whose authored generic body this particular form checks.
    /// A conformance witness or an application does not review the template.
    pub generic_callable: Option<symbols::SymbolHandle>,
    /// On the primary form, definitions and proved laws in the compilation's
    /// mathematical signature. These have no executable machine ID.
    pub mathematical_bodies: Vec<symbols::SymbolHandle>,
    #[cfg(feature = "legacy-typed-trees")]
    pub records: Vec<crate::source_state::SourceRecordCorrespondence>,
    /// Declaration-owned review facts from this exact form. They become
    /// available only after every form of the source compilation accepts.
    pub review_requirements: Vec<RequirementReview>,
    /// The checked source predicate signature of each boundary in this form.
    /// It uses the concrete arguments and formal lanes of that occurrence.
    pub boundary_signatures: IdTable<
        semantic_vocabulary::BoundaryMachineId,
        terminal_check_tables::contracts::StaticSignature,
    >,
    pub designated: IdTable<MachineId, Vec<(OperationId, DesignatedOperands)>>,
    /// Each requirement a Build awaits a provider for
    /// (`DesignatedOperands::readiness`), with the identity of the trait that
    /// declares it. The module states the application's identity on the
    /// service row and the receiving slots on its boundaries; a Build that
    /// awaits a provider and calls none of its requirements has no boundary
    /// to read the trait from, so the trait is stated here.
    pub readiness: Vec<(
        semantic_vocabulary::ServiceId,
        terminal_psi::NominalDeclarationIdentity,
    )>,
    #[cfg(feature = "legacy-typed-trees")]
    pub calls: Vec<crate::source_state::SourceCallCorrespondence>,
    /// Pre-extracted call `(path, span, origin)` summaries computed during Stage 05
    /// so Stage 07 can compute `DependencyCallOrigins` without walking
    /// `FrozenTypedTrees` expression or statement tables.
    pub dependency_calls: Vec<SourceDependencyCallSummary>,
    #[cfg(feature = "legacy-typed-trees")]
    pub constructions: Vec<(
        MachineId,
        OperationId,
        symbols::SymbolHandle,
        crate::source_state::expression::ExpressionHandle,
    )>,
    #[cfg(feature = "legacy-typed-trees")]
    pub folded_calls:
        Vec<crate::source_state::SourceCallCorrespondence<semantic_vocabulary::EdgeId>>,
    #[cfg(feature = "legacy-typed-trees")]
    pub selection_questions: Option<crate::selection_questions::RawSelectionQuestions>,
}

/// An effect retains its source owner across check forms. Applied terms also
/// carry the checked, package-qualified application with its complete arguments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RequirementService {
    pub declaration: symbols::SymbolHandle,
    pub application: Option<String>,
}

pub type RequirementInvocation = semantic_vocabulary::SynchronousInvocation<RequirementService>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RequirementReviewMetadata {
    pub parameter_types: Vec<String>,
    /// Source parameter positions in the order used by borrow origins and qualifications.
    pub structural_parameter_positions: Vec<u32>,
    pub result_type: Option<String>,
    pub lifetime_parameter_count: usize,
    /// None is an open ceiling; Some(empty) is a closed empty ceiling.
    pub service_reach: Option<Vec<RequirementService>>,
    pub synchronous_invocations: Vec<RequirementInvocation>,
    /// None is open. A closed declaration owns all of its checked crash routes.
    pub published_crash_routes: Option<Vec<terminal_psi::CrashRouteBucket>>,
    pub result_lifetimes: Vec<terminal_psi::DeclaredResultLifetime<terminal_psi::LifetimeMember>>,
    /// Root domain applications keyed by source parameter position.
    pub parameter_qualifications: Vec<(u32, terminal_check_tables::program::DomainInstance)>,
    /// Source parameter position, scalar carrier and selected core arithmetic policy.
    pub parameter_policies: Vec<(u32, ScalarType, ArithmeticDomain)>,
    pub suspends: bool,
    pub blocks: bool,
    pub admitted_same_stack_bytes: u64,
    pub terminates: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RequirementReview {
    pub declaration: symbols::SymbolHandle,
    /// Unsupported metadata cannot turn into an empty policy claim.
    pub metadata: Result<RequirementReviewMetadata, String>,
}

/// The designated operands of one Build selection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DesignatedOperands {
    /// The request and the protocol operation as the typed trees hold
    /// them (`ExpressionTable::build_selection_call`).
    #[cfg(feature = "legacy-typed-trees")]
    pub request: arena::Handle<crate::source_state::expression::BuildSelectionCall>,
    /// The machine whose source wrote the selection. The declarations a
    /// selection names are resolved for the place that wrote it
    /// (scoped_execution.md: "using the occurrence's package authority,
    /// exact target, and complete expected slot/requirement signature"),
    /// and that is not always the machine whose lowered body holds the
    /// call: a call component lowers its members into one machine.
    pub selecting: MachineId,
    /// For provider readiness, the awaited requirement as the module's
    /// service row: the exact application of the boundary trait the
    /// selection names (provider_selection.md, "Build provider readiness").
    pub readiness: Option<semantic_vocabulary::ServiceId>,
}

/// Pre-extracted source call metadata emitted by Stage 05 so Stage 07 can
/// compute dependency call origins without reading `FrozenTypedTrees`
/// expression or statement tables.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceDependencyCallSummary {
    pub machine: MachineId,
    pub site: semantic_vocabulary::InvocationSite,
    pub path: String,
    pub span: source_text::SourceSpan,
    pub origin: Option<semantic_vocabulary::dependency_reach::DependencyCallOrigin>,
}

/// Dense frozen-syntax slot coordinate for a source-free call or construction
/// correspondence entry, replacing typed-tree `SourceNode` handles.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SourceFreeNodeSlot {
    Expression(u32),
    Statement(u32),
}

/// Source-free counterpart of `SourceCallCorrespondence` keyed by dense frozen
/// syntax slot rather than typed-tree handles.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceFreeCallSummary<Site = semantic_vocabulary::InvocationSite> {
    pub machine: MachineId,
    pub source_member: MachineId,
    pub site: Site,
    pub owner: symbols::SymbolHandle,
    pub slot: SourceFreeNodeSlot,
}

/// Source-free counterpart of `SourceFormCorrespondence::constructions` keyed
/// by dense frozen expression slot rather than typed-tree `ExpressionHandle`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceFreeConstructionSummary {
    pub machine: MachineId,
    pub operation: OperationId,
    pub owner: symbols::SymbolHandle,
    pub expression_slot: u32,
}
