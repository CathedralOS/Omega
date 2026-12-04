/*
The reader: one machine's frozen typed trees resolved into the closed body. This is where identity is fixed (`check_on_lowered_form.md`, "Identity
is fixed before elaboration"):

- A type is scalar only through `SymbolTable::builtin_type_atom` on its
  resolved symbol, through the shared scalar classification in `symbols`,
  never the spelling. A `Named` type whose symbol is invalid is refused as a spelling.
- A type is a record only through its `SymbolKind::Data` symbol and that
  symbol's declaration; a field is its declaration position, found from the
  field symbol on the literal or member (`places`).
- A name is a slot only when its path has one member and a valid symbol equal
  to a formal's or local's symbol. A name with no symbol is refused.
- The reserved `result` of a contract keeps invalid symbols, but its name
  path carries `reserved_result_of`, the contract owner stage 02 recorded
  when it decided the name is the reserved result. A term is the result
  pseudo-value only through that identity; a name spelled `result` without
  it is refused as a spelling like any other unresolved name.
- A callee is a `MachineId` reached from its symbol.

Every match over a typed-tree node kind lists every kind; a kind outside the
subset is refused with `Unsupported` and its name. A field the subset does not
serve is refused when it is set, never ignored.
*/

mod access_views;
mod bodies;
mod clauses;
mod invocations;
mod storage;
mod supply;
mod typing;

pub(crate) use bodies::machine::WitnessRequirement;
pub(crate) use clauses::logical;
pub(crate) use invocations::{calling, calling_abis};
pub(crate) use storage::{field_openings, storage_metadata};
pub(crate) use supply::authority::has_predicates;
pub(crate) use supply::services;
pub(crate) use typing::{quotients, templates};

use bodies::{dispatch, expressions, machine, rejections};
use clauses::{clause_terms, contracts, mathematics, proof_stratum, theorems};
use invocations::{calls, clause_calls};
use storage::{
    arrays, bytes, content_projections, places, references, regions, source_records, source_views,
    storage_path,
};
use supply::{authority, packages, subjects, traits};
use typing::{
    applications, carriers, casts, constant_values, families, nominal_applications,
    type_parameters, types,
};

use crate::source_state::TypedTrees;
use arena::IdTable;
use semantic_vocabulary::{
    CrashCause, MachineId, PackageKeyIdentity, ServiceId, ServiceReachId, StructuralTypeId,
};
use symbols::{SymbolHandle, SymbolKind};
use terminal_check_tables::{Checked, Construct};

use crate::body::{RecordType, Signature, ValueType};
use crate::{Unserved, refuse};

/// Refuses a construct of machine `machine` that the reader does not serve.
/// Nearly every refusal in the reader concerns the whole machine, so this
/// spares each site the `Construct::Machine` argument.
pub(crate) fn refuse_at(machine: MachineId, unserved: Unserved) -> terminal_check_tables::Refusal {
    refuse(machine, Construct::Machine, unserved)
}

/// Refuses machine `machine` with a detail that no `Unserved` family names.
pub(crate) fn unavailable(
    machine: MachineId,
    detail: impl Into<String>,
) -> terminal_check_tables::Refusal {
    terminal_check_tables::Refusal {
        reason: terminal_check_tables::RefusalReason::Unsupported,
        site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

/// What one parameter slot stands for in a static partition alternative.
#[derive(Clone, Copy)]
pub(crate) enum AlternativeArgument {
    Rigid,
    Closed(crate::source_state::types::TypeReferenceHandle),
    CarrierFamily(carriers::CarrierFamily),
}

/// One member of a complete static type partition. An opaque remainder
/// excludes exactly the closed types checked by the other members, so an
/// open classifier's fallback is checked without inventing runtime RTTI.
#[derive(Clone)]
pub(crate) struct TypeAlternative {
    pub arguments: Vec<AlternativeArgument>,
    pub remainder: Option<(usize, Vec<crate::source_state::types::TypeReferenceHandle>)>,
}

/// A generic check form's input for one computed length its signature
/// leaves open, such as `[u8; Count + Bias]` under a rigid `Count`. The input
/// has no definition: the form is checked for every length, and each closed
/// use evaluates the expression at its actual arguments. Equal canonical
/// type identities share one input, so `forward(value: Value) -> Value`
/// returns the same type it received.
#[derive(Debug, Clone)]
pub(crate) struct OpenExtent {
    identity: String,
    owner: semantic_vocabulary::MachineId,
    value: semantic_vocabulary::ValueId,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct ConstBinding {
    symbol: SymbolHandle,
    owner: semantic_vocabulary::MachineId,
    pub(crate) value: semantic_vocabulary::ValueId,
    scalar_type: semantic_vocabulary::ScalarType,
}

/// Source-unit permissions for local inference. Outcome inference changes
/// executable continuations; result inference currently extends a callable's
/// contract, so only private bodies may receive those additional clauses.
pub(crate) struct LocalSummaryBodies {
    pub outcomes: Vec<MachineId>,
    pub result_contracts: Vec<MachineId>,
}

/// Keeping a generic body's declared inputs does not hide what it returns.
/// A stored or selected callable instead keeps its full interface contract.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum FixedContract {
    Inputs(MachineId),
    Interface(MachineId),
}

impl FixedContract {
    fn machine(&self) -> &MachineId {
        match self {
            Self::Inputs(machine) | Self::Interface(machine) => machine,
        }
    }
}

pub(super) enum LocalSummaryScope {
    Compilation(Vec<Option<PackageKeyIdentity>>),
    Witness(Vec<Option<PackageKeyIdentity>>),
}

impl LocalSummaryScope {
    fn subjects(&self) -> &[Option<PackageKeyIdentity>] {
        match self {
            Self::Compilation(subjects) | Self::Witness(subjects) => subjects,
        }
    }
}

pub(crate) struct DeclaredDomain {
    /// Rigid indices remain in the declaring schema when its predicates are read.
    schema_scope: Option<traits::RequirementTypeScope>,
    pub instance: crate::body::DomainInstance,
    pub carrier: ValueType,
    pub required_memberships: crate::body::DomainSet,
    pub predicate: Option<semantic_vocabulary::Proposition>,
    pub content_projection: Option<content_projections::Definition>,
    pub complete_predicate_theory: bool,
}

impl DeclaredDomain {
    pub(crate) fn schema_source(&self) -> Option<&crate::source_state::SourceTypeScope> {
        self.schema_scope
            .as_ref()
            .map(|scope| scope.source.as_ref())
    }
}

pub(crate) struct PredicateDefinition {
    pub symbol: SymbolHandle,
    pub diagnostic: MachineId,
    pub parameters: Vec<terminal_psi::ValueDeclaration>,
    pub type_parameters: Vec<u32>,
    pub body: terminal_psi::MathematicalPredicateBody,
}

/// The reader assigns one construction ID to all the inputs for a public contract.
pub(crate) struct DeclarationContract<'t> {
    pub signature: Signature,
    pub source: &'t crate::source_state::signature::StateSignature,
    pub envelope: crate::publication::reach::SourceEnvelope,
    pub selection: Option<DeclarationSelection>,
}

/// A selected header retains its supplying call and application until publication.
pub(crate) struct DeclarationSelection {
    pub caller: MachineId,
    pub body: MachineId,
    pub dispatch: crate::source_state::StaticRequirementDispatch,
    pub operand: crate::source_state::expression::StaticMachineArgument,
    pub owner: SymbolHandle,
}

/// The concrete row a symbolic contract application selected and the equality
/// relating that operation to a call of its implementation.
pub(crate) struct AppliedOperation {
    pub owner: MachineId,
    pub supplier: SymbolHandle,
    pub requirement: SymbolHandle,
    pub realization: SymbolHandle,
    pub declaration: semantic_vocabulary::ClauseDeclaration,
    pub statement: semantic_vocabulary::Proposition,
}

pub(crate) struct Program<'t> {
    pub(crate) field_openings: field_openings::FieldOpenings,
    type_purpose: storage_metadata::TypePurpose,
    /// Sorted exact record IDs whose complete nested source type was read for a value use.
    value_records: Vec<StructuralTypeId>,
    pub publication: terminal_codec::TerminalPublication,
    pub(super) typed: &'t TypedTrees,
    /// Exact declarations admitted by this reader form, before source questions are captured.
    pub(crate) admitted_declarations: crate::source_state::references::DeclarationSelection,
    /// Source implementations actually read by this form. Synthetic witness
    /// bodies and signature-only requirements do not admit private source code.
    pub(crate) admitted_bodies: crate::source_state::references::DeclarationSelection,
    /// Applied signatures can share a declaration symbol while owning
    /// different source expressions. Capture the views this reader formed.
    pub(crate) admitted_signature_views: Vec<crate::source_state::signature::StateSignature>,
    /// The declaration each view above was read for, by position. A
    /// requirement applied by an implementation names that implementation's
    /// binders, so its references belong to the implementing machine.
    pub(crate) admitted_signature_view_owners: Vec<SymbolHandle>,
    /// While set, retained views are read for this implementing machine.
    pub(crate) signature_view_owner: Option<SymbolHandle>,
    /// Boundary applications whose ordinary parents need contract-owner admission.
    /// They are not service parents and grant no service reach.
    pub(crate) boundary_parent_contracts:
        Vec<crate::source_state::trait_definition::TraitApplicationEnvironment>,
    /// Choices made by this reader, prepared once before source admission.
    pub(crate) completed_operators: crate::publication::selection_questions::CompletedOperators,
    pub purpose: source_provenance::DependencyScope,
    /// One output slot per source mathematical declaration, not per call.
    /// Publication assigns portable identities to the prepared definitions.
    pub predicate_definitions: Vec<Option<PredicateDefinition>>,
    shared: crate::SharedReading,
    calling_policy_boundaries: Vec<SymbolHandle>,
    /// Rows whose body a selected calling policy publishes. Publication
    /// evaluates that body's plan, so a witness never replaces it with a
    /// callee summary.
    calling_policy_bodies: Vec<MachineId>,
    /// The typed-tree machine of each discovered `MachineId`.
    pub symbols: IdTable<MachineId, SymbolHandle>,
    pub signatures: IdTable<MachineId, Signature>,
    /// Symbols and signatures are consumed as dense columns by publication and
    /// call analysis. The remaining reader state lives together at the same ID.
    machine_rows: IdTable<MachineId, machine::ReservedMachineRow>,
    pub(crate) theorem_parameters: Vec<terminal_psi::TheoremParameter>,
    pub(crate) theorem_parameter_sources: Vec<theorems::PreparedTheoremParameter>,
    /// Requirement headers keep their exact source parameter origins until
    /// the call closure completes their omitted bounds.
    declared_envelope_policies: IdTable<MachineId, Option<services::Policy>>,
    /// Known invocation and operational limits survive an unrelated open reach.
    /// These checking headers never enter the executable callable catalog.
    pub(crate) checking_envelopes:
        IdTable<MachineId, Option<crate::callables::static_contracts::StaticSourceEnvelope>>,
    /// Per-axis `[suspends, blocks]` ceilings authored on a closed
    /// specialization that may narrow when its selected callbacks are sync.
    pub(crate) binder_operational_relaxations: IdTable<MachineId, [bool; 2]>,
    /// Per-cause `[Trap, Abort]` crash ceilings authored on a closed
    /// specialization that may narrow when its selected callbacks are crash-free.
    pub(crate) binder_crash_relaxations: IdTable<MachineId, [bool; 2]>,
    /// Contracts and exact code selections named by the read program. A
    /// selection retains code without adding an invocation to its call graph.
    pub callables: crate::callables::CallableNamespace,
    pub boundaries: crate::declare::boundaries::BoundaryNamespace,
    pub(crate) installed_interrupts: Vec<calls::installed_interrupts::SourceInstalledInterrupt>,
    pub(crate) native_callback_boundaries: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        Vec<calls::installed_interrupts::SourceInstalledCallback>,
    )>,
    pub(crate) access_views: Vec<access_views::ReadAccessView>,
    pub(crate) access_view_accessors: Vec<access_views::ReadAccessAccessor>,
    pub(crate) access_lifecycles: Vec<access_views::ReadAccessLifecycle>,
    /// Active `(boundary_trait, requirement_template)` while reading a provider
    /// body or conformance witness contract, so result `ensures` whose domain is
    /// established by this exact boundary requirement are not re-demanded from
    /// the provider body.
    pub(in crate::read) boundary_provider_requirement: Option<(SymbolHandle, SymbolHandle)>,
    pub external_providers: crate::declare::external_providers::ExternalProviderNamespace,
    pub static_contracts: crate::callables::static_contracts::StaticContracts,
    pub declaration_metadata: Vec<SymbolHandle>,
    pub declarations: IdTable<semantic_vocabulary::ContractId, DeclarationContract<'t>>,
    /// Construction coordinates are coalesced once after reading. Calls keep
    /// their construction coordinate until lowering translates it; the emitted
    /// module contains one header for each complete selected application.
    pub declaration_aliases:
        IdTable<semantic_vocabulary::ContractId, semantic_vocabulary::ContractId>,
    pub declaration_representatives:
        IdTable<semantic_vocabulary::ContractId, semantic_vocabulary::ContractId>,
    /// Only this root of a refinement witness exposes the member's own
    /// body contract. Every named call, including recursion, uses its route.
    implementation_body: Option<MachineId>,
    services: IdTable<
        semantic_vocabulary::ServiceId,
        (
            crate::source_state::trait_definition::AppliedTraitScope<'t>,
            Vec<semantic_vocabulary::ServiceId>,
        ),
    >,
    resolving_services: Vec<SymbolHandle>,
    /// A generic machine read at a call's type arguments resolves its
    /// authored reach rows at those arguments. Each row names the read
    /// machine, the template's source service and the applied service.
    applied_reach: Vec<(MachineId, ServiceReachId, ServiceId)>,
    /// The machines whose bodies a contract clause is unfolding, innermost
    /// last (`clause_calls`): a recursive predicate is refused.
    unfolding_calls: Vec<clause_calls::Unfolding>,
    /// The names a clause is being read through, innermost last: the
    /// parameters of the named propositions it applies
    /// (`contracts::named_proposition`) and the `let`s of a generic
    /// mathematical machine's body (`templates`).
    applied_propositions: Vec<contracts::AppliedProposition>,
    /// The values a for-every definition being read binds, innermost last:
    /// each binder's symbol, the place the clause names it by, and its type
    /// (`mathematics::universal_application`).
    universal_binders: Vec<(
        SymbolHandle,
        semantic_vocabulary::PlaceId,
        crate::body::ValueType,
    )>,
    /// The generic mathematical machine whose contract is being read, so
    /// that its body is read in the same scope (`templates`).
    reading_template: Option<SymbolHandle>,
    /// The body of each generic mathematical machine read so far.
    pub(crate) template_bodies: Vec<(MachineId, templates::TemplateBody)>,
    /// Each quotient of mathematical data read so far (`quotients`).
    pub(crate) quotients: Vec<quotients::QuotientRecord>,
    /// Proof-only field domains allocated while reading mathematical records.
    mathematical_fields: Vec<(mathematics::FieldDomain, StructuralTypeId)>,
    /// Each executable quotient of custody-free copyable data read so far (`quotients`).
    pub(crate) executable_quotients: Vec<quotients::ExecutableQuotient>,
    /// Each Identity of two classes of an executable quotient a contract
    /// states, with its relation read at their representatives, by the
    /// machine whose contract states it (`contracts::identity_clause`).
    pub(crate) quotient_soundness: Vec<(MachineId, terminal_check_tables::QuotientSoundness)>,
    /// Each machine a contract's clause names by its selected operation
    /// (`clause_terms::closed_conformance_requirement`), with what a call
    /// of it returns over its own formals, by the machine whose contract
    /// names it. Lowering hands each to the machines it was read for.
    pub(crate) applied_operations: Vec<AppliedOperation>,
    /// Opaque per-invocation callback result relations (`F::ensures(args, r)`)
    /// established on normal return of each abstract static callback requirement.
    pub(crate) callback_result_relations: Vec<(
        MachineId,
        semantic_vocabulary::ClauseDeclaration,
        semantic_vocabulary::Proposition,
    )>,
    /// Each member of an implementation whose own written contract ensures
    /// something, with those clauses over its formals and result, read
    /// before its caller-facing contract became its requirement's
    /// (`machine::signature`). Lowering hands them to the other members of
    /// the same implementation (`RealizedGuarantee`).
    pub(crate) realized_ensures: Vec<(SymbolHandle, Vec<semantic_vocabulary::Proposition>)>,
    /// Each data declaration indexed by values read so far (`families`).
    pub(crate) families: Vec<families::FamilyRecord>,
    /// Each theorem over such data read so far (`families`).
    pub(crate) family_theorems: Vec<(MachineId, families::FamilyTheorem)>,
    /// What each machine that runs does with evidence of such data
    /// (`families`).
    pub(crate) evidence_uses: Vec<families::EvidenceUse>,
    /// Each machine read so far whose body is one `Quotient::lift` or
    /// `Quotient::define` (`quotients`).
    pub(crate) lifted_operations: Vec<(MachineId, quotients::LiftedOperation)>,
    /// Each active clause retains the arguments an unfolded helper evaluates,
    /// even when its result does not use them. Frames keep nested scopes apart.
    clause_arguments: Vec<Vec<semantic_vocabulary::ScalarTerm>>,
    /// Entry `requires` clauses already read for the machine whose `ensures`
    /// clauses are currently being read, so clause unfolding can verify
    /// called-machine preconditions.
    enclosing_requires: Vec<semantic_vocabulary::Proposition>,
    reading_domain_memberships: Vec<crate::body::DomainInstance>,
    reading_clause_calls: Option<Vec<terminal_check_tables::program::ClauseCall>>,
    clause_at_completion: bool,
    pub(crate) clause_applications: Vec<(
        MachineId,
        Signature,
        Vec<terminal_check_tables::program::ClauseCall>,
    )>,
    /// Index equalities owed by same-family record transport, materialized as
    /// `ObligationKind::RecordIndexCompatibility` rows during elaboration.
    pub(crate) record_index_compatibilities: Vec<(
        MachineId,
        semantic_vocabulary::Proposition,
        crate::SourceOrigin,
    )>,
    /// The services a Build selection awaits a provider for, in first-read
    /// order (`designate`, `publish_readiness`).
    readiness: Vec<semantic_vocabulary::ServiceId>,
    /// Whether this is a generic check form: the entry's implementation
    /// parameters stay rigid, and a call through one names the requirement.
    rigid: bool,
    /// The machines that are a requirement's contract with no body.
    pub requirements: Vec<MachineId>,
    pub(crate) root_witness_callees: Vec<(
        MachineId,
        MachineId,
        crate::body::Signature,
        Option<Vec<terminal_psi::PortableWriteEntry>>,
    )>,
    /// Stubbed requirement callees whose original body does not return normally.
    pub(crate) non_returning_requirements: Vec<MachineId>,
    /// Only the ordinary/callable header reader allocates this family. Record
    /// member projections retain their separate receiver/member instance key.
    requirement_headers: Vec<(machine::RequirementHeaderOrigin, MachineId)>,
    /// Which declared contracts inference must keep unchanged. Ordinary generic
    /// applications retain their inputs; callable selections retain results too.
    pub(super) fixed_contracts: Vec<FixedContract>,
    /// Every declaration in these machines' verification subject is rooted;
    /// reaching one dependency helper alone does not close its possible uses.
    pub subject_machines: Vec<MachineId>,
    /// The request fixes which source bodies belong to this verification unit.
    /// Witnesses inherit that membership without rooting every declaration.
    /// Neither form supplies the complete caller roster for input inference.
    pub(super) local_summary_scope: Option<LocalSummaryScope>,
    /// Every call through an implementation parameter read so far.
    pub selections: Vec<crate::Selected>,
    /// What each type parameter in scope stands for while one machine's
    /// signature or body is read: a type parameter of a generic check
    /// form's entry is rigid, and a type parameter of a generic machine the
    /// entry calls is the type the call applies it at. A type that names
    /// such a parameter by its symbol is that type (`value_type`). Empty
    /// while a closed machine is read.
    scope: Vec<(SymbolHandle, ValueType)>,
    source_scope: std::sync::Arc<crate::source_state::SourceTypeScope>,
    /// A generic declaration checks its contract without claiming executable
    /// storage for a compound symbolic type. These types belong only to that
    /// schema form; demanded applications use ordinary formals and loans.
    reading_schema: bool,
    /// Runtime carriers keep their original binder even in applied callees.
    rigid_storage: Vec<Option<type_parameters::ParameterStorage>>,
    /// Mathematical roots share one signature. Each open declaration binds
    /// fresh types even when another declaration uses the same parameter name.
    mathematical_type_binders: Vec<SymbolHandle>,
    /// Binds sibling operations while reading a law supplied by this record.
    clause_supplier: Option<SymbolHandle>,
    /// Sibling operation selections `(requirement_symbol, selected_machine_symbol)`
    /// active while reading an evidence field's mathematical type in a record literal.
    sibling_operations: Vec<(SymbolHandle, SymbolHandle)>,
    /// Checked mathematical-evidence field citations collected while reading record literals.
    pub(crate) evidence_field_citations: Vec<terminal_check_tables::EvidenceFieldCitation>,
    /// The implementation whose rows a requirement's clauses name while its
    /// witness reads that requirement at the implementation's arguments.
    witness_conformance: Option<SymbolHandle>,
    /// Static width binders retain the actual machine-local input identity.
    /// Sorted by source symbol within this declaration's selected telescope.
    nominal_calls: Vec<nominal_applications::NominalCallSource>,
    const_scope: Vec<ConstBinding>,
    open_extents: Vec<OpenExtent>,
    /// While a generic data declaration's template is read
    /// (`subjects::generic_data`), the next input identity for a type
    /// equation its rigid binders leave open. `None` everywhere else.
    open_equation_inputs: Option<u64>,
    /// The generic machines a generic check form's entry calls at its own
    /// type parameters, each read once per tuple with its actual body. These
    /// applications also retain their independent template checks.
    pub applications: Vec<MachineId>,
    /// Exact type instances, ordered by machine ID, and the first caller that
    /// introduced each. Root forms have no caller. This bounds recursive
    /// expansion while allowing the same tuple to reuse its existing body.
    applied: Vec<(MachineId, Vec<ValueType>, Option<MachineId>)>,
    /// The source types a static alternative fixes the entry's parameters to.
    /// Materialize them under this reader's numbering before checking its body;
    /// record IDs from the reader that discovered the family cannot cross here.
    pub alternative: Option<TypeAlternative>,
    /// The locals of the body being read whose value is decided statically
    /// by closed type equations (`static_truth`), by the local's symbol.
    static_truths: Vec<(SymbolHandle, bool)>,
    /// What the premises of the generic check form being read say about
    /// each rigid type parameter's integer carrier family
    /// (`carriers::assume_premises`). Empty for every other reading.
    rigid_carriers: Vec<(
        terminal_check_tables::values::RigidType,
        carriers::CarrierFacts,
    )>,
    /// Whether the signature being read is a generic check form's entry,
    /// whose requirements are premises rather than obligations.
    premise_reading: bool,
    pub generic_binders: Vec<SymbolHandle>,
    pub static_reach_parameters: Vec<terminal_psi::static_reach::StaticReachParameter>,
    /// Every record type a formal, local, result, field or literal named, in
    /// discovery order; a nested record is discovered before its owner.
    pub records: IdTable<StructuralTypeId, RecordType>,
    pub byte_domains: Vec<crate::body::SourceByteDomain>,
    /// Resolve selected consumers after the current signature is registered;
    /// a record used by its own cleanup must not allocate that machine twice.
    pending_cleanup: Vec<(StructuralTypeId, SymbolHandle)>,
    pub(crate) scalar_applications: constant_values::ScalarApplications,
    /// Resolved domain declarations actually used by this verification unit.
    /// Lowering publishes these meanings, not just the carrier of their values.
    pub declared_domains: Vec<DeclaredDomain>,
    /// Only completed source contracts enter this stage-local query cache.
    /// It contains no value facts and is never published as evidence.
    inhabitation: terminal_semantics::inhabitation::Inhabitation,
    /// The symbols each record type was resolved from, by the same identity.
    record_sources: IdTable<StructuralTypeId, places::RecordSource>,
    record_applications: std::collections::BTreeMap<
        (
            usize,
            Option<crate::source_state::type_identity::NormalizedTypeIdentity>,
        ),
        Vec<StructuralTypeId>,
    >,
    /// Machine rows indexed by `SymbolHandle::arena_index()` for O(1) lookup.
    machines_by_symbol: std::collections::BTreeMap<usize, Vec<MachineId>>,
    closed_machines_by_symbol: std::collections::HashMap<usize, MachineId>,
    /// Structural records indexed by `source.declaration.arena_index()`.
    records_by_declaration: std::collections::BTreeMap<usize, Vec<StructuralTypeId>>,
    /// Structural records indexed by `RecordType::identity`.
    records_by_identity: std::collections::BTreeMap<String, Vec<StructuralTypeId>>,
    /// Synthetic `StorageShape::PrimitiveScalar` records.
    primitive_scalar_records: Vec<(
        semantic_vocabulary::ScalarType,
        crate::body::Qualification,
        StructuralTypeId,
    )>,
    /// Synthetic `StorageShape::ByteSequence` records without a valid declaration symbol.
    byte_sequence_records: Vec<(terminal_psi::ByteSequenceCarrier, StructuralTypeId)>,
    /// Synthetic `StorageShape::ElementView` records.
    element_view_records: Vec<(
        StructuralTypeId,
        crate::body::Qualification,
        Option<terminal_psi::StructuralAccess>,
        StructuralTypeId,
    )>,
    /// Synthetic `StorageShape::FixedArray` records.
    fixed_array_records: Vec<(
        StructuralTypeId,
        crate::body::Qualification,
        terminal_psi::ArrayExtent,
        StructuralTypeId,
    )>,
    package_witnesses: Vec<(SymbolHandle, StructuralTypeId)>,
    pub(crate) package_schemas: Vec<terminal_psi::TerminalPackageSchema>,
    /// The data declarations being resolved, outermost first: a declaration
    /// reached again while on this stack contains itself.
    resolving: Vec<(
        SymbolHandle,
        Option<crate::source_state::SourceTypeApplication>,
    )>,
    /// Set for the reader of the compilation's mathematical declarations
    /// (`crate::mathematics`). Only that reader admits data that
    /// contains itself and the machines over it; it lowers nothing.
    pub(crate) mathematical: bool,
    /// The records of data that contains itself, in identity order. Such a
    /// record names a mathematical type and has no storage.
    pub(crate) self_containing: Vec<StructuralTypeId>,
    /// While a clause over a family indexed by data values is read: each
    /// name that stands for such an index or payload value, with its type
    /// and the input a clause names it as (`families::index_place`).
    pub(crate) data_indices: Vec<(
        SymbolHandle,
        ValueType,
        semantic_vocabulary::StructuralCaseSubject,
    )>,
    /// The declaration being read, which is the lexical owner of the
    /// lifetimes its types name when the typed trees retained none for an
    /// occurrence: the data declaration whose members are read, or the
    /// machine whose signature or body is (`types`, `value_type`).
    lifetime_owner: SymbolHandle,
    /// The region tuples `body::Regions` names, by position; the first is
    /// the empty tuple (`regions`).
    region_tuples: Vec<Vec<regions::Region>>,
    /// Index of non-empty interned `region_tuples` for O(1) deduplication.
    region_tuple_index: std::collections::HashMap<Vec<regions::Region>, crate::body::Regions>,
    /// The text identities of `regions::Region::Fixed`, by position.
    fixed_regions: Vec<String>,
    /// Index of interned `fixed_regions` for O(1) deduplication.
    fixed_region_index: std::collections::HashMap<String, regions::Region>,
    /// Each region variable: what it was decided as, if it was, and the
    /// region a loan it stands for is within (`regions::RegionVariable`).
    region_variables: Vec<regions::RegionVariable>,
    /// What an elided lifetime stands for where a type is being read.
    elision: regions::Elision,
    /// Synthetic region parameters bound to elided reference handles while
    /// reading the substituted members of an applied generic record.
    elided_member_regions: Vec<(
        crate::source_state::types::TypeReferenceHandle,
        usize,
        regions::Region,
    )>,
    /// How many fresh lifetime parameters each machine's signature was
    /// given for its elided applications.
    elided_lifetimes: std::collections::HashMap<usize, usize>,
    /// The type the expression being read is expected to have, handed from
    /// `expression` to the call or literal it dispatches to, which takes it
    /// before reading anything nested (`regions`: a call instantiates its
    /// callee's lifetimes from it first).
    expected: Option<ValueType>,
    /// How many `StructuralFieldId`s the records above hold.
    fields_minted: u64,
    /// How many `StructuralCaseId`s the sums above hold.
    cases_minted: u64,
    /// The subject of each value-position `match` whose arms are being
    /// read, outermost first, by the capture identity stage 03 gave the
    /// match and every `SavedSubject` node of its arms.
    captures: Vec<(
        arena::Handle<crate::source_state::expression::CompletedValueCapture>,
        crate::body::Expression,
    )>,
    /// Lexically active subjects of structural matches inside contract clauses.
    clause_match_subjects: Vec<contracts::ClauseMatchSubject>,
    /// Requirements a generic trait's own check form reads because every
    /// other form defers them to it. Package review takes their declaration
    /// record from this form.
    owned_schema_requirements: Vec<SymbolHandle>,
    /// The subject's generic machines, set aside by `subject_declarations`.
    pub generic_templates: Vec<SymbolHandle>,
    /// The operations the subject's implementations select, set aside by
    /// `subject_declarations`.
    pub conformance_witnesses: Vec<crate::ConformanceWitness>,
    /// Polymorphic callbacks supplied to closed specializations, checked in
    /// separate rigid witness forms so no type-parameter storage enters a
    /// closed executable closure.
    pub callback_witnesses: Vec<crate::CallbackWitness>,
    /// The machine each chosen provider gives each requirement it supplies,
    /// recorded by `supplied_slots`.
    pub supplied: Vec<crate::SuppliedRequirement>,
    pub witness_boundary_requirement: Option<(MachineId, SymbolHandle)>,
    /// `Some` while a compilation reports every refusal it meets
    /// (`elaborate_source_for`): a declaration or body that is refused is
    /// recorded here and reading goes on with the next one, so one run names
    /// every machine the checker cannot read yet. `None`, as for a direct
    /// reading, refuses at the first.
    pub collected: Option<Vec<terminal_check_tables::Refusal>>,
    /// A later caller needs the same verdict and source location as the first.
    /// Keep each failed signature read before adding any caller's context.
    refused_signatures: Vec<(SymbolHandle, terminal_check_tables::Refusal)>,
    /// The locals of block values in the body statement being read, after
    /// the body's own slots, with their names. A block reads its statements
    /// while the enclosing statement is still being read, so its slots are
    /// numbered here and join the body's slots once that statement is read.
    block_slots: Vec<(Slot, String)>,
    /// How many body slots precede `block_slots`.
    block_slot_base: usize,
    /// While a block value's statements are read, the first slot that block
    /// binds: a slot below it is the enclosing scope's.
    block_floor: Option<usize>,
}

/// One slot of a body: formals first, then locals in binding order.
#[derive(Clone)]
struct Slot {
    symbol: SymbolHandle,
    value_type: ValueType,
    assignable: bool,
    /// A scalar local declared without an initializer: it is a storage home
    /// written by a store, not an SSA value rebound by assignment.
    homed: bool,
    /// An `[erased]` formal or local. A contract clause and an erased
    /// position may name it; a runtime expression may not.
    erased: bool,
    /// A reference formal or its captured binding, and its access. Its
    /// `value_type` is the referent's: the slot names the caller's storage, read and (for
    /// `@mutable`) written in place, never an SSA value or a root of its own.
    borrowed: Option<language_core::ReferenceAccess>,
    borrowed_regions: crate::body::Regions,
}
/// The closed crash cause of a `crashes` clause or `crash` statement.
fn crash_cause(cause: crate::source_state::signature::CrashCause) -> CrashCause {
    match cause {
        crate::source_state::signature::CrashCause::Trap => CrashCause::Trap,
        crate::source_state::signature::CrashCause::Abort => CrashCause::Abort,
    }
}

/// Reads a span of a typed-tree arena, refusing an invalid span instead of
/// reading it as empty.
fn span<T, Rows>(
    read: impl FnOnce(arena::HandleSpan<T>) -> Option<Rows>,
    span: arena::HandleSpan<T>,
    machine: MachineId,
    what: &'static str,
) -> Checked<Rows> {
    read(span).ok_or_else(|| refuse(machine, Construct::Machine, Unserved::Machine(what)))
}
impl<'t> Program<'t> {
    /// Each alternative in a finite family still checks the generic contract.
    pub(crate) fn is_generic_check_form(&self) -> bool {
        self.rigid || self.alternative.is_some()
    }
    pub(crate) fn begin_declaration_storage(
        &mut self,
        entry: MachineId,
        bodies: usize,
    ) -> Checked<()> {
        if self.type_purpose == storage_metadata::TypePurpose::StorageDescription
            || bodies != self.symbols.len()
        {
            return Err(refuse(
                entry,
                Construct::Machine,
                Unserved::Declaration("storage metadata before the complete body closure"),
            ));
        }
        self.type_purpose = storage_metadata::TypePurpose::StorageDescription;
        Ok(())
    }

    #[cfg(test)]
    pub fn new(typed: &'t TypedTrees, rigid: bool) -> Self {
        Self::with_captures(
            typed,
            rigid,
            source_provenance::DependencyScope::Product,
            crate::shared_reading(typed),
        )
    }

    /// Provider rows and other readings of this program use the same exact
    /// source identities; publication must not hash the source files per row.
    pub(crate) fn exact_toolchain_sources(
        &self,
    ) -> Result<&[(source_text::SourceId, [u8; 32])], &str> {
        self.shared.exact_toolchain_sources(self.typed)
    }

    pub fn with_captures(
        typed: &'t TypedTrees,
        rigid: bool,
        purpose: source_provenance::DependencyScope,
        shared: crate::SharedReading,
    ) -> Self {
        Self {
            publication: terminal_codec::TerminalPublication::Portable,
            purpose,
            declaration_metadata: Vec::new(),
            calling_policy_boundaries: Vec::new(),
            calling_policy_bodies: Vec::new(),
            predicate_definitions: std::iter::repeat_with(|| None)
                .take(typed.mathematical_definitions().len())
                .collect(),
            typed,
            type_purpose: storage_metadata::TypePurpose::Value,
            field_openings: Default::default(),
            value_records: Vec::new(),
            admitted_declarations:
                crate::source_state::references::DeclarationSelection::from_symbols([]),
            admitted_bodies: crate::source_state::references::DeclarationSelection::from_symbols([]),
            admitted_signature_views: Vec::new(),
            admitted_signature_view_owners: Vec::new(),
            signature_view_owner: None,
            boundary_parent_contracts: Vec::new(),
            completed_operators:
                crate::publication::selection_questions::CompletedOperators::default(),
            shared,
            symbols: IdTable::default(),
            signatures: IdTable::default(),
            machine_rows: IdTable::default(),
            theorem_parameters: Vec::new(),
            theorem_parameter_sources: Vec::new(),
            declared_envelope_policies: IdTable::default(),
            checking_envelopes: IdTable::default(),
            binder_operational_relaxations: IdTable::default(),
            binder_crash_relaxations: IdTable::default(),
            callables: crate::callables::CallableNamespace::default(),
            boundaries: crate::declare::boundaries::BoundaryNamespace::default(),
            installed_interrupts: Vec::new(),
            native_callback_boundaries: Vec::new(),
            access_views: Vec::new(),
            access_view_accessors: Vec::new(),
            access_lifecycles: Vec::new(),
            boundary_provider_requirement: None,
            external_providers:
                crate::declare::external_providers::ExternalProviderNamespace::default(),
            static_contracts: crate::callables::static_contracts::StaticContracts::default(),
            declarations: IdTable::default(),
            declaration_aliases: IdTable::default(),
            declaration_representatives: IdTable::default(),
            implementation_body: None,
            services: IdTable::default(),
            resolving_services: Vec::new(),
            applied_reach: Vec::new(),
            unfolding_calls: Vec::new(),
            applied_propositions: Vec::new(),
            universal_binders: Vec::new(),
            reading_template: None,
            template_bodies: Vec::new(),
            quotients: Vec::new(),
            mathematical_fields: Vec::new(),
            executable_quotients: Vec::new(),
            quotient_soundness: Vec::new(),
            applied_operations: Vec::new(),
            callback_result_relations: Vec::new(),
            realized_ensures: Vec::new(),
            families: Vec::new(),
            family_theorems: Vec::new(),
            evidence_uses: Vec::new(),
            lifted_operations: Vec::new(),
            clause_arguments: Vec::new(),
            enclosing_requires: Vec::new(),
            reading_domain_memberships: Vec::new(),
            reading_clause_calls: None,
            clause_at_completion: false,
            clause_applications: Vec::new(),
            record_index_compatibilities: Vec::new(),
            readiness: Vec::new(),
            rigid,
            requirements: Vec::new(),
            root_witness_callees: Vec::new(),
            requirement_headers: Vec::new(),
            fixed_contracts: Vec::new(),
            subject_machines: Vec::new(),
            local_summary_scope: None,
            selections: Vec::new(),
            scope: Vec::new(),
            source_scope: Default::default(),
            reading_schema: false,
            rigid_storage: Vec::new(),
            mathematical_type_binders: Vec::new(),
            clause_supplier: None,
            sibling_operations: Vec::new(),
            evidence_field_citations: Vec::new(),
            witness_conformance: None,
            nominal_calls: Vec::new(),
            const_scope: Vec::new(),
            open_extents: Vec::new(),
            open_equation_inputs: None,
            applications: Vec::new(),
            applied: Vec::new(),
            alternative: None,
            static_truths: Vec::new(),
            rigid_carriers: Vec::new(),
            premise_reading: false,
            generic_binders: Vec::new(),
            static_reach_parameters: Vec::new(),
            records: IdTable::default(),
            byte_domains: Vec::new(),
            pending_cleanup: Vec::new(),
            scalar_applications: Default::default(),
            declared_domains: Vec::new(),
            inhabitation: Default::default(),
            record_sources: IdTable::default(),
            record_applications: Default::default(),
            machines_by_symbol: Default::default(),
            closed_machines_by_symbol: Default::default(),
            records_by_declaration: Default::default(),
            records_by_identity: Default::default(),
            primitive_scalar_records: Vec::new(),
            byte_sequence_records: Vec::new(),
            element_view_records: Vec::new(),
            fixed_array_records: Vec::new(),
            package_witnesses: Default::default(),
            package_schemas: Vec::new(),
            resolving: Vec::new(),
            mathematical: false,
            self_containing: Vec::new(),
            data_indices: Vec::new(),
            lifetime_owner: SymbolHandle::invalid(),
            region_tuples: vec![Vec::new()],
            region_tuple_index: Default::default(),
            fixed_regions: Vec::new(),
            fixed_region_index: Default::default(),
            region_variables: Vec::new(),
            elision: regions::Elision::Declaration,
            elided_member_regions: Vec::new(),
            elided_lifetimes: Default::default(),
            expected: None,
            fields_minted: 0,
            cases_minted: 0,
            captures: Vec::new(),
            clause_match_subjects: Vec::new(),
            owned_schema_requirements: Vec::new(),
            generic_templates: Vec::new(),
            conformance_witnesses: Vec::new(),
            callback_witnesses: Vec::new(),
            supplied: Vec::new(),
            witness_boundary_requirement: None,
            collected: None,
            refused_signatures: Vec::new(),
            block_slots: Vec::new(),
            block_slot_base: 0,
            block_floor: None,
            non_returning_requirements: Vec::new(),
        }
    }

    /// Read calls independently, then group their headers once. Sorting the
    /// complete selected identities avoids rescanning prior headers for every
    /// call, and keeps different applications of one requirement separate.
    pub fn finish_declarations(&mut self, diagnostic: MachineId) -> Checked<()> {
        let unavailable = |reason| {
            refuse(
                diagnostic,
                Construct::Machine,
                Unserved::Declaration(reason),
            )
        };
        let mut ordered = Vec::with_capacity(self.declarations.len());
        for (coordinate, contract) in self.declarations.iter() {
            let source = contract.source;
            let key = if let Some(selection) = &contract.selection {
                if !self
                    .typed
                    .symbols
                    .symbols()
                    .nodes()
                    .is_valid(selection.owner)
                {
                    return Err(unavailable(
                        "selected contract lost its actual operand owner",
                    ));
                }
                let application_identity = self
                    .typed
                    .declared_static_operand_identity(
                        crate::source_state::type_identity::DeclaredStaticOperandIdentityRequest {
                            operand:
                                crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                                    &selection.operand,
                                ),
                            lexical_owner: selection.owner,
                            binders: &[],
                            lifetime_binders: &[],
                            exact_toolchain_sources: self
                                .shared
                                .exact_toolchain_sources(self.typed)
                                .map_err(|reason| self::unavailable(diagnostic, reason))?,
                        },
                    )
                    .ok_or_else(|| {
                        unavailable("selected contract has unresolved static argument identity")
                    })?;
                let (declaring, _) = self
                    .typed
                    .trait_machine_signature(source.symbol)
                    .ok_or_else(|| unavailable("selected contract lost its declaring trait"))?;
                let requirement_identity = self
                    .typed
                    .trait_requirement_callable_identity(declaring, source);
                if !requirement_identity.is_valid() {
                    return Err(unavailable(
                        "selected contract has no complete public signature identity",
                    ));
                }
                Some((
                    selection.caller,
                    application_identity,
                    requirement_identity,
                    selection.body,
                    (
                        selection.dispatch.evidence_parameter.arena_index(),
                        selection.dispatch.evidence_parameter.generation(),
                    ),
                ))
            } else {
                None
            };
            ordered.push((key, coordinate));
        }
        ordered.sort_unstable();
        let mut aliases = vec![None; self.declarations.len()];
        let mut representatives = IdTable::default();
        let mut previous = None;
        let mut representative = None;
        for (key, source) in ordered {
            let same = key.is_some() && previous.as_ref() == key.as_ref();
            let canonical = if same {
                let (canonical, original) = representative
                    .ok_or_else(|| unavailable("selected contract lost its representative"))?;
                let first = self
                    .declarations
                    .get(original)
                    .ok_or_else(|| unavailable("selected contract lost its representative"))?;
                let current = self.declarations.get(source).ok_or_else(|| {
                    unavailable("selected contract lost its construction coordinate")
                })?;
                if first.signature != current.signature || first.envelope != current.envelope {
                    return Err(unavailable(
                        "one selected application produced different public signatures or envelopes",
                    ));
                }
                canonical
            } else {
                let canonical = representatives.push(source);
                representative = Some((canonical, source));
                canonical
            };
            let slot = usize::try_from(source.get() - 1)
                .ok()
                .and_then(|position| aliases.get_mut(position))
                .ok_or_else(|| {
                    unavailable("public contract construction coordinate is unavailable")
                })?;
            *slot = Some(canonical);
            previous = key;
        }
        let mut declared_aliases = IdTable::default();
        for alias in aliases {
            declared_aliases.push(
                alias.ok_or_else(|| unavailable("public contract lost its emitted coordinate"))?,
            );
        }
        self.declaration_aliases = declared_aliases;
        self.declaration_representatives = representatives;
        Ok(())
    }
}

/// The refusal label for a name or callee that is not a slot or machine.
fn symbol_kind(kind: SymbolKind) -> &'static str {
    match kind {
        SymbolKind::Unknown => "unknown symbol",
        SymbolKind::Root => "root",
        SymbolKind::Module => "module",
        SymbolKind::BuiltinType => "builtin type",
        SymbolKind::BuiltinFunction => "builtin function",
        SymbolKind::Data => "data",
        SymbolKind::Domain => "domain",
        SymbolKind::Field => "field",
        SymbolKind::Variant => "variant",
        SymbolKind::Machine => "machine",
        SymbolKind::CallableContract => "callable contract",
        SymbolKind::Operator => "operator",
        SymbolKind::Measure => "measure",
        SymbolKind::Proposition => "proposition",
        SymbolKind::MathematicalDefinition => "mathematical definition",
        SymbolKind::State => "state",
        SymbolKind::Trait => "trait",
        SymbolKind::Conformance => "conformance",
        SymbolKind::Const => "const",
        SymbolKind::ConformanceParameter => "conformance parameter",
        SymbolKind::WireSchema => "wire schema",
        SymbolKind::Parameter => "parameter of another machine",
        SymbolKind::TypeParameter => "type parameter",
        SymbolKind::MachineParameter => "machine parameter",
        SymbolKind::PropositionParameter => "proposition parameter",
        SymbolKind::PropositionMachineParameter => "proposition machine parameter",
        SymbolKind::Local => "local of another scope",
        SymbolKind::HostCapability => "host capability",
        SymbolKind::Object => "object",
        SymbolKind::Function => "function",
        SymbolKind::Section => "section",
        SymbolKind::Import => "import",
        SymbolKind::TypeAlias => "type alias",
    }
}
#[cfg(test)]
mod tests;
