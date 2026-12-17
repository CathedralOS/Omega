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

#[path = "access_views/access_views.rs"]
pub(crate) mod access_views;
#[path = "bodies/bodies.rs"]
mod bodies;
#[path = "clauses/clauses.rs"]
mod clauses;
#[path = "invocations/invocations.rs"]
mod invocations;
#[path = "storage/storage.rs"]
mod storage;
#[path = "supply/supply.rs"]
mod supply;
#[path = "typing/typing.rs"]
mod typing;

pub(crate) use bodies::machine::WitnessRequirement;
pub(crate) use clauses::logical;
pub(crate) use invocations::{calling, calling_abis};
pub(crate) use storage::{field_openings, storage_metadata};
pub(crate) use supply::authority::has_predicates;
pub(crate) use supply::services;
pub(crate) use typing::{families, quotients, signature::IndexedDeclarations, templates};

use bodies::{dispatch, expressions, machine, rejections};
use clauses::{clause_terms, contracts, mathematics, proof_stratum, theorems};
use invocations::{calls, clause_calls};
use storage::{
    arrays, bytes, content_projections, places, references, regions, source_records, source_views,
    storage_path,
};
use supply::{authority, packages, subjects, traits};
use typing::{
    applications, carriers, casts, constant_values, nominal_applications, type_parameters, types,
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

/// A bound signature can fail before there is a machine to read.
pub(crate) fn append_declaration_context(
    detail: &mut String,
    typed: &TypedTrees,
    declaration: SymbolHandle,
    part: &str,
) {
    detail.push_str(&format!(
        " while reading {part} of `{}`",
        typed.symbols.display_path(declaration, "::")
    ));
}

/// Refuses a construct of `machine` with `Construct::Machine`.
pub(crate) fn refuse_at(machine: MachineId, unserved: Unserved) -> terminal_check_tables::Refusal {
    refuse(machine, Construct::Machine, unserved)
}

/// Refuses `machine` as `Unsupported` with a custom detail string.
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

/// Value of one parameter slot in a static type partition.
#[derive(Clone, Copy)]
pub(crate) enum AlternativeArgument {
    Rigid,
    Written(crate::source_state::types::TypeReferenceHandle),
    CarrierFamily(carriers::CarrierFamily),
}

/// One branch of a static type partition; `remainder` excludes the closed
/// types handled by earlier branches without needing runtime RTTI.
#[derive(Clone)]
pub(crate) struct TypeAlternative {
    pub arguments: Vec<AlternativeArgument>,
    pub remainder: Option<(usize, Vec<crate::source_state::types::TypeReferenceHandle>)>,
}

/// Symbolic array length input for a generic check form (for example,
/// `[u8; Count + Bias]` under rigid `Count`). Equal canonical type identities
/// share one input so round-trip signatures preserve the type.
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

/// Contracts kept fixed during inference: inputs only for generic bodies,
/// or full interfaces for stored/selected callables.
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

/// Public contract inputs keyed by construction ID.
pub(crate) struct DeclarationContract<'t> {
    pub signature: Signature,
    pub source: &'t crate::source_state::signature::StateSignature,
    pub envelope: crate::publication::reach::SourceEnvelope,
    pub selection: Option<DeclarationSelection>,
}

/// Calling site and static selection kept on a header until publication.
pub(crate) struct DeclarationSelection {
    pub caller: MachineId,
    pub body: MachineId,
    pub dispatch: crate::source_state::StaticRequirementDispatch,
    pub operand: crate::source_state::expression::StaticMachineArgument,
    pub owner: SymbolHandle,
}

/// Concrete row selected for a symbolic contract call and its result equality.
pub(crate) struct AppliedOperation {
    pub owner: MachineId,
    pub supplier: SymbolHandle,
    pub requirement: SymbolHandle,
    pub realization: SymbolHandle,
    pub declaration: semantic_vocabulary::ClauseDeclaration,
    pub statement: semantic_vocabulary::Proposition,
    /// Whether every machine's calls of the member read this statement, not
    /// only the owner's: the call congruence of a member a published
    /// contract names by its application (`denoting`).
    pub everywhere: bool,
}

pub(crate) struct Program<'t> {
    pub(crate) field_openings: field_openings::FieldOpenings,
    type_purpose: storage_metadata::TypePurpose,
    /// Dense bitset of record IDs whose full nested source types were read for value uses.
    value_records: arena::IdSet<StructuralTypeId>,
    pub publication: terminal_codec::TerminalPublication,
    pub(super) typed: &'t TypedTrees,
    /// Declarations accepted by this reader before source checks run.
    pub(crate) admitted_declarations: crate::source_state::references::DeclarationSelection,
    /// Source implementations read directly; synthetic proofs and signature-only
    /// requirements do not pull in private source code.
    pub(crate) admitted_bodies: crate::source_state::references::DeclarationSelection,
    /// Applied signature views formed during reading (one symbol can have multiple).
    pub(crate) admitted_signature_views: Vec<crate::source_state::signature::StateSignature>,
    /// Owning declaration for each view above; requirement references use the
    /// implementing machine's binders.
    pub(crate) admitted_signature_view_owners: Vec<SymbolHandle>,
    /// Current implementing machine owner for retained signature views.
    pub(crate) signature_view_owner: Option<SymbolHandle>,
    /// Boundary applications whose ordinary parents need contract-owner checks
    /// without granting service reach.
    pub(crate) boundary_parent_contracts:
        Vec<crate::source_state::trait_definition::TraitApplicationEnvironment>,
    boundary_parent_contract_hashes: Vec<usize>,
    boundary_parent_contract_slots: InlineOpenIndex,
    /// Operator selections recorded by this reader before source checks.
    pub(crate) completed_operators: crate::publication::selection_questions::CompletedOperators,
    pub purpose: source_provenance::DependencyScope,
    /// One slot per source mathematical declaration, indexed by publication.
    pub predicate_definitions: Vec<Option<PredicateDefinition>>,
    pub(crate) shared: crate::SharedReading,
    calling_policy_boundaries: Vec<SymbolHandle>,
    calling_policy_boundary_slots: InlineOpenIndex,
    /// Machines whose body a calling policy publishes; never replaced by a summary.
    calling_policy_bodies: arena::IdSet<MachineId>,
    /// Machines prepared as owned-activation workers and their transitive callees;
    /// never replaced by a summary so `caller_demand` has every checked frame.
    pub(crate) prepared_activation_bodies: arena::IdSet<MachineId>,
    pub(crate) reading_prepared_activation_body: bool,
    pub(crate) prepared_activation_stubbed_dependency: bool,
    pub(crate) demanded_toolchain_scope:
        Option<std::sync::Arc<crate::source_state::references::DeclarationSelection>>,
    /// The typed-tree machine of each discovered `MachineId`.
    pub symbols: IdTable<MachineId, SymbolHandle>,
    pub signatures: IdTable<MachineId, Signature>,
    /// Remaining per-machine reader state; `symbols` and `signatures` stay dense.
    machine_rows: IdTable<MachineId, machine::ReservedMachineRow>,
    pub(crate) theorem_parameters: Vec<terminal_psi::TheoremParameter>,
    pub(crate) theorem_parameter_sources: Vec<theorems::PreparedTheoremParameter>,
    /// Source envelope policies kept until the call closure fills omitted bounds.
    declared_envelope_policies: IdTable<MachineId, Option<services::Policy>>,
    /// Known call/effect ceilings kept for checking only, outside the executable catalog.
    pub(crate) checking_envelopes:
        IdTable<MachineId, Option<crate::callables::static_contracts::StaticSourceEnvelope>>,
    /// Per-axis `[suspends, blocks]` ceilings authored on a closed
    /// specialization that may narrow when its selected callbacks are sync.
    pub(crate) binder_operational_relaxations: IdTable<MachineId, [bool; 2]>,
    /// Per-cause `[Trap, Abort]` crash ceilings authored on a closed
    /// specialization that may narrow when its selected callbacks are crash-free.
    pub(crate) binder_crash_relaxations: IdTable<MachineId, [bool; 2]>,
    /// Contracts and code selections named by this program without adding call edges.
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
    /// or conformance proof, skipping result domain checks guaranteed by the boundary.
    pub(in crate::read) boundary_provider_requirement: Option<(SymbolHandle, SymbolHandle)>,
    pub external_providers: crate::declare::external_providers::ExternalProviderNamespace,
    pub static_contracts: crate::callables::static_contracts::StaticContracts,
    pub declaration_metadata: Vec<SymbolHandle>,
    pub(crate) address_type: semantic_vocabulary::IntegerType,
    pub declarations: IdTable<semantic_vocabulary::ContractId, DeclarationContract<'t>>,
    /// Maps per-call construction IDs to deduplicated headers after reading.
    pub declaration_aliases:
        IdTable<semantic_vocabulary::ContractId, semantic_vocabulary::ContractId>,
    pub declaration_representatives:
        IdTable<semantic_vocabulary::ContractId, semantic_vocabulary::ContractId>,
    /// Refinement proof root exposing the member's body contract; recursive calls
    /// still use its public route.
    implementation_body: Option<MachineId>,
    services: IdTable<
        semantic_vocabulary::ServiceId,
        (
            crate::source_state::trait_definition::AppliedTraitScope<'t>,
            Vec<semantic_vocabulary::ServiceId>,
        ),
    >,
    resolving_services: Vec<SymbolHandle>,
    /// Resolved service reach rows `(machine, template_reach, applied_service)` for
    /// generic machines instantiated at call type arguments.
    applied_reach: Vec<(MachineId, ServiceReachId, ServiceId)>,
    /// Active contract-clause call stack (`clause_calls`); rejects recursion.
    unfolding_calls: Vec<clause_calls::Unfolding>,
    /// Active clause substitution scopes: named proposition parameters
    /// (`contracts::named_proposition`) and generic math `let`s (`templates`).
    applied_propositions: Vec<contracts::AppliedProposition>,
    /// Active universal binders `(symbol, place, type)` (`mathematics::universal_application`).
    universal_binders: Vec<(
        SymbolHandle,
        semantic_vocabulary::PlaceId,
        crate::body::ValueType,
    )>,
    /// Generic math machine currently being read so contract and body share scope.
    reading_template: Option<SymbolHandle>,
    /// The body of each generic mathematical machine read so far.
    pub(crate) template_bodies: Vec<(MachineId, templates::TemplateBody)>,
    /// Each quotient of mathematical data read so far (`quotients`).
    pub(crate) quotients: Vec<quotients::QuotientRecord>,
    /// Proof-only field domains allocated while reading mathematical records.
    mathematical_fields: Vec<(mathematics::FieldDomain, StructuralTypeId)>,
    /// Executable quotients of copyable, ownership-free data read so far (`quotients`).
    pub(crate) executable_quotients: Vec<quotients::ExecutableQuotient>,
    /// Executable quotient class identities stated in contracts (`contracts::identity_clause`).
    pub(crate) quotient_soundness: Vec<(MachineId, terminal_check_tables::QuotientSoundness)>,
    /// Contract-named operations (`clause_terms::closed_conformance_requirement`)
    /// and their return equalities, passed to lowering per owning machine.
    pub(crate) applied_operations: Vec<AppliedOperation>,
    /// Bucket index over `applied_operations` keyed by `realization` symbol handle.
    pub(in crate::read) applied_operations_by_realization: AppliedOperationBucketIndex,
    /// `ensures` a machine states over a closed member's call as written,
    /// beside the same clause with the call unfolded to its body: owner,
    /// written clause, unfolded clause. The owner proves the unfolded one.
    pub(crate) restated_ensures: Vec<(MachineId, u32, u32)>,
    /// Set while reading the contract of a machine that is no implementation
    /// member: its callers relate a closed member's call it names to their
    /// own calls of that member.
    pub(in crate::read) denoting: bool,
    /// Set while reading a clause with each closed member's call kept as
    /// its application rather than unfolded to its body.
    pub(in crate::read) denoting_application: bool,
    /// How many clause operands were unfolded to a closed member's body.
    pub(in crate::read) unfolded_operands: u32,
    /// Set while reading a requirement's contract as the public header of
    /// one selected call.
    pub(in crate::read) selected_header: bool,
    /// Opaque per-invocation callback result relations (`F::ensures(args, r)`)
    /// established on normal return of each abstract static callback requirement.
    pub(crate) callback_result_relations: Vec<(
        MachineId,
        semantic_vocabulary::ClauseDeclaration,
        semantic_vocabulary::Proposition,
    )>,
    /// Written `ensures` clauses on implementation members, saved before switching
    /// to the requirement contract and shared with sibling members (`RealizedGuarantee`).
    pub(crate) realized_ensures: Vec<(SymbolHandle, Vec<semantic_vocabulary::Proposition>)>,
    /// Each data declaration indexed by values read so far (`families`).
    pub(crate) families: Vec<families::FamilyRecord>,
    /// Each theorem over such data read so far (`families`).
    pub(crate) family_theorems: Vec<(MachineId, families::FamilyTheorem)>,
    /// Runtime uses of indexed-data evidence (`families`).
    pub(crate) evidence_uses: Vec<families::EvidenceUse>,
    /// Each machine read so far whose body is one `Quotient::lift` or
    /// `Quotient::define` (`quotients`).
    pub(crate) lifted_operations: Vec<(MachineId, quotients::LiftedOperation)>,
    /// Arguments evaluated by unfolded clause helpers, stacked per nested scope.
    clause_arguments: Vec<Vec<semantic_vocabulary::ScalarTerm>>,
    /// Entry `requires` clauses already read for the machine whose `ensures`
    /// clauses are currently being read, so clause unfolding can verify
    /// called-machine preconditions.
    enclosing_requires: Vec<semantic_vocabulary::Proposition>,
    /// The application that supplied the predicate currently being read.
    predicate_instance: Option<crate::body::DomainInstance>,
    reading_domain_memberships: Vec<crate::body::DomainInstance>,
    reading_clause_calls: Option<Vec<terminal_check_tables::program::ClauseCall>>,
    clause_at_completion: bool,
    pub(crate) clause_applications: Vec<(
        MachineId,
        Signature,
        Vec<terminal_check_tables::program::ClauseCall>,
    )>,
    /// Index equalities required by same-family record transport, emitted as
    /// `ObligationKind::RecordIndexCompatibility` during lowering.
    pub(crate) record_index_compatibilities: Vec<(
        MachineId,
        semantic_vocabulary::Proposition,
        crate::SourceOrigin,
    )>,
    /// Services awaiting a Build provider, in first-read order (`designate`, `publish_readiness`).
    readiness: Vec<semantic_vocabulary::ServiceId>,
    /// True in a generic check form where implementation parameters stay rigid.
    rigid: bool,
    /// The machines that are a requirement's contract with no body.
    pub requirements: Vec<MachineId>,
    requirement_ids: arena::IdSet<MachineId>,
    pub(crate) root_witness_callees: Vec<(
        MachineId,
        MachineId,
        crate::body::Signature,
        Option<Vec<terminal_psi::PortableWriteEntry>>,
    )>,
    /// Stubbed requirement callees whose original body does not return normally.
    pub(crate) non_returning_requirements: Vec<MachineId>,
    /// Allocated only by the ordinary/callable header reader; record projections
    /// keep a separate receiver/member key.
    requirement_headers: Vec<(machine::RequirementHeaderOrigin, MachineId)>,
    /// Contracts inference must not weaken: inputs for generics, full contract for callables.
    pub(super) fixed_contracts: Vec<FixedContract>,
    /// Rooted verification-subject machines; reaching one helper does not close its uses.
    pub subject_machines: Vec<MachineId>,
    /// Source bodies in this verification unit. Conformance proofs inherit membership
    /// without rooting every declaration, and neither closes the full caller set.
    pub(super) local_summary_scope: Option<LocalSummaryScope>,
    /// Every call through an implementation parameter read so far.
    pub selections: Vec<crate::Selected>,
    /// Type parameter bindings in scope while reading a signature or body (rigid in
    /// a generic check form, instantiated in applied callees; empty for closed machines).
    scope: Vec<(SymbolHandle, ValueType)>,
    source_scope: std::sync::Arc<crate::source_state::SourceTypeScope>,
    /// True while reading a generic schema contract without allocating executable
    /// storage for compound symbolic types.
    reading_schema: bool,
    /// Runtime parameter storage keeps its original binder across applied callees.
    rigid_storage: Vec<Option<type_parameters::ParameterStorage>>,
    /// Fresh type binders per open mathematical declaration sharing one signature.
    mathematical_type_binders: Vec<SymbolHandle>,
    /// Binds sibling operations while reading a law supplied by this record.
    clause_supplier: Option<SymbolHandle>,
    /// Sibling operation selections `(requirement_symbol, selected_machine_symbol)`
    /// active while reading an evidence field's mathematical type in a record literal.
    sibling_operations: Vec<(SymbolHandle, SymbolHandle)>,
    /// Checked mathematical-evidence field citations collected while reading record literals.
    pub(crate) evidence_field_citations: Vec<terminal_check_tables::EvidenceFieldCitation>,
    /// Implementation whose rows supply clauses while reading a conformance proof.
    witness_conformance: Option<SymbolHandle>,
    /// Static width binders with local input IDs, sorted by source symbol.
    nominal_calls: Vec<nominal_applications::NominalCallSource>,
    const_scope: Vec<ConstBinding>,
    open_widths: Vec<OpenExtent>,
    open_extents: Vec<OpenExtent>,
    /// Next input ID for open type equations while reading a generic data template
    /// (`subjects::generic_data`); `None` elsewhere.
    open_equation_inputs: Option<u64>,
    /// Generic machines called by a generic entry at its own type parameters, read
    /// once per tuple while keeping independent template checks.
    pub applications: Vec<MachineId>,
    /// Instantiated `(machine, type_args, first_caller)` tuples; bounds recursion
    /// while reusing bodies for equal tuples.
    applied: AppliedMachineTable,
    /// Source types fixed by the current static partition branch, materialized
    /// under this reader's own record numbering.
    pub alternative: Option<TypeAlternative>,
    /// Locals decided statically by closed type equations (`static_truth`).
    static_truths: Vec<(SymbolHandle, bool)>,
    /// Integer-family premises on rigid type parameters (`carriers::assume_premises`).
    rigid_carriers: Vec<(
        terminal_check_tables::values::RigidType,
        carriers::CarrierFacts,
    )>,
    /// Type parameters bound by a `CarrierFamily` alternative whose machine
    /// did not prove `!carrier::<T>().qualified`, so `qualified` stays open.
    open_qualification_params: Vec<SymbolHandle>,
    /// True while reading a generic entry's signature, where requirements are premises.
    premise_reading: bool,
    pub generic_binders: Vec<SymbolHandle>,
    pub static_reach_parameters: Vec<terminal_psi::static_reach::StaticReachParameter>,
    /// Discovered record types in dependency order (nested records before owners).
    pub records: IdTable<StructuralTypeId, RecordType>,
    pub byte_domains: Vec<crate::body::SourceByteDomain>,
    /// Deferred cleanup lookups so a self-referencing record allocates its cleanup once.
    pending_cleanup: Vec<(StructuralTypeId, SymbolHandle)>,
    pub(crate) scalar_applications: constant_values::ScalarApplications,
    /// Resolved domain declarations used here; lowering publishes their predicates too.
    pub declared_domains: Vec<DeclaredDomain>,
    /// Stage-local cache of completed source contracts; holds no value facts or proofs.
    inhabitation: terminal_semantics::inhabitation::Inhabitation,
    /// The symbols each record type was resolved from, by the same identity.
    record_sources: IdTable<StructuralTypeId, places::RecordSource>,
    record_applications: FlatIndexMap<
        (
            usize,
            Option<crate::source_state::type_identity::NormalizedTypeIdentity>,
        ),
        Vec<StructuralTypeId>,
    >,
    /// Validated closed generic record applications `(data_ptr, executable_storage)`
    /// under an empty `source_scope`, caching `(template_symbol, substitutions)` so
    /// repeated `record_at` calls skip redundant O(F) member re-validation.
    validated_record_applications: FlatIndexMap<
        (usize, bool),
        (
            SymbolHandle,
            Vec<(
                SymbolHandle,
                crate::source_state::types::TypeReferenceHandle,
            )>,
        ),
    >,
    /// Machine rows indexed by `SymbolHandle::arena_index()` for O(1) lookup.
    machines_by_symbol: FlatIndexMap<usize, Vec<MachineId>>,
    closed_machines_by_symbol: FlatIndexMap<usize, MachineId>,
    /// Structural records indexed by `source.declaration.arena_index()`.
    records_by_declaration: FlatIndexMap<usize, Vec<StructuralTypeId>>,
    /// Structural records indexed by `RecordType::identity`.
    records_by_identity: FlatIndexMap<String, Vec<StructuralTypeId>>,
    /// Synthetic `StorageShape::PrimitiveScalar` records.
    primitive_scalar_records: Vec<(
        semantic_vocabulary::ScalarType,
        crate::body::Qualification,
        StructuralTypeId,
    )>,
    /// Synthetic `StorageShape::ByteSequence` records without a valid declaration symbol.
    byte_sequence_records: Vec<(terminal_psi::ByteSequenceCarrier, StructuralTypeId)>,
    /// One owned backing row per closed activation claim bound.
    activation_backings: Vec<(u64, StructuralTypeId)>,
    /// Synthetic `StorageShape::ElementView` records.
    element_view_records: Vec<(
        StructuralTypeId,
        crate::body::Qualification,
        Option<terminal_psi::StructuralAccess>,
        StructuralTypeId,
    )>,
    /// Intermediate `ElementView` rows synthesized between removal and addition
    /// in a simultaneous slice-element domain cast (`as [-A +B]`).
    intermediate_element_views: arena::IdSet<StructuralTypeId>,
    /// Synthetic `StorageShape::FixedArray` records.
    fixed_array_records: Vec<(
        StructuralTypeId,
        crate::body::Qualification,
        terminal_psi::ArrayExtent,
        StructuralTypeId,
    )>,
    package_witnesses: Vec<(SymbolHandle, StructuralTypeId)>,
    pub(crate) package_schemas: Vec<terminal_psi::TerminalPackageSchema>,
    /// Active data declarations on the resolution stack; cycles mark self-containing types.
    resolving: Vec<(
        SymbolHandle,
        Option<crate::source_state::SourceTypeApplication>,
    )>,
    /// True when reading mathematical declarations (`crate::mathematics`), which
    /// allows self-containing data and lowers no executable code.
    pub(crate) mathematical: bool,
    /// Self-containing mathematical records as a dense ID bitset (no runtime storage).
    pub(crate) self_containing: arena::IdSet<StructuralTypeId>,
    /// Active data-index and payload binders while reading indexed-family clauses
    /// (`families::index_place`).
    pub(crate) data_indices: Vec<(
        SymbolHandle,
        ValueType,
        semantic_vocabulary::StructuralCaseSubject,
    )>,
    /// Fallback lexical owner for lifetimes when typed trees retained none
    /// (`types`, `value_type`).
    lifetime_owner: SymbolHandle,
    /// The region tuples `body::Regions` names, by position; the first is
    /// the empty tuple (`regions`).
    region_tuples: Vec<Vec<regions::Region>>,
    /// Index of non-empty interned `region_tuples` for O(1) deduplication.
    region_tuple_index: FlatIndexMap<Vec<regions::Region>, crate::body::Regions>,
    /// The text identities of `regions::Region::Fixed`, by position.
    fixed_regions: Vec<String>,
    /// Index of interned `fixed_regions` for O(1) deduplication.
    fixed_region_index: FlatIndexMap<String, regions::Region>,
    /// Region variables, their resolved regions, and enclosing loan bounds.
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
    elided_lifetimes: FlatIndexMap<usize, usize>,
    /// Expected type passed from `expression` to calls or literals, consumed before
    /// reading nested subexpressions (`regions`).
    expected: Option<ValueType>,
    /// How many `StructuralFieldId`s the records above hold.
    fields_minted: u64,
    /// How many `StructuralCaseId`s the sums above hold.
    cases_minted: u64,
    /// Active value-position `match` subjects, outermost first, keyed by stage 03
    /// capture IDs for `SavedSubject` nodes.
    captures: Vec<(
        arena::Handle<crate::source_state::expression::CompletedValueCapture>,
        crate::body::Expression,
    )>,
    /// Lexically active subjects of structural matches inside contract clauses.
    clause_match_subjects: Vec<contracts::ClauseMatchSubject>,
    /// Lexically active structural local bindings (such as `DispatchSubject`
    /// locals) while unfolding a called predicate or value machine in a clause.
    clause_dispatch_subjects: Vec<clause_calls::ClauseDispatchSubject>,
    /// Qualifications of immutable scalar locals bound in contract blocks or
    /// dispatch scopes outside an `unfolding_calls` frame, keyed by
    /// `(scope.owner, binding_position)`.
    clause_bound_qualifications: Vec<(SymbolHandle, usize, crate::body::Qualification)>,
    /// Generic trait requirements read on the trait's own form for package review.
    owned_schema_requirements: Vec<SymbolHandle>,
    /// The subject's generic machines, set aside by `subject_declarations`.
    pub generic_templates: Vec<SymbolHandle>,
    generic_template_slots: InlineOpenIndex,
    /// The operations the subject's implementations select, set aside by
    /// `subject_declarations`.
    pub conformance_witnesses: Vec<crate::ConformanceWitness>,
    conformance_witness_slots: InlineOpenIndex,
    /// Polymorphic callbacks passed to closed specializations, checked in separate
    /// rigid proof forms so type-parameter storage stays out of closed code.
    pub callback_witnesses: Vec<crate::CallbackWitness>,
    callback_witness_slots: InlineOpenIndex,
    /// The machine each chosen provider gives each requirement it supplies,
    /// recorded by `supplied_slots`.
    pub supplied: Vec<crate::SuppliedRequirement>,
    /// Unique realizing machine symbol for each boundary requirement with one
    /// unambiguous fused Build-selected provider across this compilation's
    /// provider selections (`None` marks ambiguity or independent composition).
    pub(crate) selected_boundary_providers: SelectedBoundaryProviders,
    pub witness_boundary_requirement: Option<(MachineId, SymbolHandle)>,
    /// `Some` when collecting all read refusals across a compilation
    /// (`elaborate_source_for`); `None` stops at the first refusal.
    pub collected: Option<Vec<terminal_check_tables::Refusal>>,
    /// Cached signature read refusals before adding caller context.
    refused_signatures: Vec<(SymbolHandle, terminal_check_tables::Refusal)>,
    /// Locals from block expressions inside the current statement, merged into
    /// body slots once the statement finishes.
    block_slots: Vec<(Slot, String)>,
    /// How many body slots precede `block_slots`.
    block_slot_base: usize,
    /// First slot bound by the active block expression; lower indices are outer scope.
    block_floor: Option<usize>,
}

/// One slot of a body: formals first, then locals in binding order.
#[derive(Clone)]
struct Slot {
    symbol: SymbolHandle,
    value_type: ValueType,
    assignable: bool,
    /// Uninitialized scalar local stored in a stack slot rather than an SSA value.
    homed: bool,
    /// An `[erased]` formal or local. A contract clause and an erased
    /// position may name it; a runtime expression may not.
    erased: bool,
    /// Borrowed reference formal or capture; `value_type` is the referent type
    /// accessed in place in caller storage.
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

/// Reads an arena span, refusing invalid spans instead of treating them as empty.
fn span<T, Rows>(
    read: impl FnOnce(arena::HandleSpan<T>) -> Option<Rows>,
    span: arena::HandleSpan<T>,
    machine: MachineId,
    what: &'static str,
) -> Checked<Rows> {
    read(span).ok_or_else(|| crate::publication::identity(machine, what))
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
            return Err(crate::publication::identity(
                entry,
                "storage metadata before the complete body closure",
            ));
        }
        self.type_purpose = storage_metadata::TypePurpose::StorageDescription;
        Ok(())
    }

    /// Maps `BuiltinTypeAtom::Address` to this target compilation's `address` width.
    pub(in crate::read) fn address_carrier(&self) -> semantic_vocabulary::ClosedIntegerType {
        semantic_vocabulary::ClosedIntegerType::address(self.address_type.bits().unwrap_or(64))
            .unwrap_or_else(|_| {
                semantic_vocabulary::ClosedIntegerType::supported_address_representation()
            })
    }

    pub(in crate::read) fn atom_type(
        &self,
        atom: symbols::BuiltinTypeAtom,
        machine: MachineId,
    ) -> Checked<semantic_vocabulary::ScalarType> {
        crate::read::types::atom_type_with_address(atom, machine, self.address_type)
    }

    pub(in crate::read) fn mathematical_address_context(
        &self,
    ) -> crate::read::logical::MathematicalAddressContext<'static> {
        crate::read::logical::MathematicalAddressContext::Target(self.address_carrier())
    }

    pub(in crate::read) fn scope_address_context<'a>(
        &self,
        scope: &'a crate::read::contracts::ClauseScope<'a>,
    ) -> crate::read::logical::MathematicalAddressContext<'a> {
        scope
            .logical
            .map_or(self.mathematical_address_context(), |logical| {
                logical.address
            })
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

    pub(crate) fn is_demanded_toolchain_declaration(&self, symbol: SymbolHandle) -> bool {
        let Some(demanded) = &self.demanded_toolchain_scope else {
            return true;
        };
        if !symbol.is_valid() {
            return true;
        }
        let span = self
            .typed
            .symbols
            .symbol_provenance_source_span(symbol)
            .or_else(|| self.typed.symbols.symbol_source_span(symbol));
        let Some(file) = span.and_then(|span| self.typed.symbols.source_file(span)) else {
            return true;
        };
        if !file.origin.is_toolchain() {
            return true;
        }
        if demanded.contains(symbol) {
            return true;
        }
        if let Some(crate::read::LocalSummaryScope::Compilation(subjects)) =
            &self.local_summary_scope
            && crate::source_state::source_subjects::contains(
                self.typed,
                symbol,
                subjects,
                self.purpose,
            )
            .unwrap_or(false)
        {
            return true;
        }
        false
    }

    /// Cached source file hashes shared across rows so publication hashes files once.
    pub(crate) fn exact_toolchain_sources(
        &self,
    ) -> Result<&[(source_text::SourceId, [u8; 32])], &str> {
        self.shared.exact_toolchain_sources(self.typed)
    }

    pub(crate) fn retain_prepared_activation_body(&mut self, body: MachineId) {
        if !self.prepared_activation_bodies.contains(body) {
            self.prepared_activation_bodies.insert(body);
            if self.is_requirement_machine(body) {
                self.prepared_activation_stubbed_dependency = true;
            }
        }
    }

    pub(in crate::read) fn is_requirement_machine(&self, machine: MachineId) -> bool {
        self.requirement_ids.contains(machine)
    }

    pub(in crate::read) fn record_requirement_machine(&mut self, machine: MachineId) -> bool {
        if self.requirement_ids.contains(machine) {
            return false;
        }
        self.requirement_ids.insert(machine);
        self.requirements.push(machine);
        true
    }

    pub(in crate::read) fn contains_calling_policy_boundary(&self, boundary: SymbolHandle) -> bool {
        self.calling_policy_boundary_slots
            .find_position(
                &self.calling_policy_boundaries,
                hash_value(&boundary),
                |existing| *existing == boundary,
            )
            .is_some()
    }

    pub(in crate::read) fn record_calling_policy_boundary(&mut self, boundary: SymbolHandle) {
        if self.contains_calling_policy_boundary(boundary) {
            return;
        }
        let new_index = self.calling_policy_boundaries.len();
        self.calling_policy_boundaries.push(boundary);
        self.calling_policy_boundary_slots.record_pushed(
            &self.calling_policy_boundaries,
            new_index,
            hash_value,
        );
    }

    pub(in crate::read) fn contains_generic_template(&self, symbol: SymbolHandle) -> bool {
        self.generic_template_slots
            .find_position(&self.generic_templates, hash_value(&symbol), |existing| {
                *existing == symbol
            })
            .is_some()
    }

    pub(in crate::read) fn record_generic_template(&mut self, symbol: SymbolHandle) -> bool {
        if self.contains_generic_template(symbol) {
            return false;
        }
        let new_index = self.generic_templates.len();
        self.generic_templates.push(symbol);
        self.generic_template_slots
            .record_pushed(&self.generic_templates, new_index, hash_value);
        true
    }

    pub(in crate::read) fn record_conformance_witness(
        &mut self,
        witness: crate::ConformanceWitness,
    ) -> bool {
        let target_hash = conformance_witness_hash(&witness);
        if self
            .conformance_witness_slots
            .find_position(&self.conformance_witnesses, target_hash, |existing| {
                *existing == witness
            })
            .is_some()
        {
            return false;
        }
        let new_index = self.conformance_witnesses.len();
        self.conformance_witnesses.push(witness);
        self.conformance_witness_slots.record_pushed(
            &self.conformance_witnesses,
            new_index,
            conformance_witness_hash,
        );
        true
    }

    pub(in crate::read) fn record_callback_witness(
        &mut self,
        witness: crate::CallbackWitness,
    ) -> bool {
        let target_hash = callback_witness_hash(&witness);
        if self
            .callback_witness_slots
            .find_position(&self.callback_witnesses, target_hash, |existing| {
                *existing == witness
            })
            .is_some()
        {
            return false;
        }
        let new_index = self.callback_witnesses.len();
        self.callback_witnesses.push(witness);
        self.callback_witness_slots.record_pushed(
            &self.callback_witnesses,
            new_index,
            callback_witness_hash,
        );
        true
    }

    pub(in crate::read) fn record_boundary_parent_contract(
        &mut self,
        declaration: SymbolHandle,
        argument_owner: SymbolHandle,
        environment: crate::source_state::trait_definition::TraitApplicationEnvironment,
    ) -> bool {
        let target_hash = hash_value(&(declaration, argument_owner));
        if self
            .boundary_parent_contract_slots
            .find_position(&self.boundary_parent_contracts, target_hash, |existing| {
                *existing == environment
            })
            .is_some()
        {
            return false;
        }
        let new_index = self.boundary_parent_contracts.len();
        self.boundary_parent_contracts.push(environment);
        self.boundary_parent_contract_hashes.push(target_hash);
        let hashes = &self.boundary_parent_contract_hashes;
        self.boundary_parent_contract_slots.record_pushed_by_index(
            self.boundary_parent_contracts.len(),
            new_index,
            |idx| hashes[idx],
        );
        true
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
            address_type: semantic_vocabulary::IntegerType::supported_address_representation(),
            calling_policy_boundaries: Vec::new(),
            calling_policy_boundary_slots: InlineOpenIndex::default(),
            calling_policy_bodies: arena::IdSet::new(),
            prepared_activation_bodies: arena::IdSet::new(),
            reading_prepared_activation_body: false,
            prepared_activation_stubbed_dependency: false,
            demanded_toolchain_scope: None,
            predicate_definitions: std::iter::repeat_with(|| None)
                .take(typed.mathematical_definitions().len())
                .collect(),
            typed,
            type_purpose: storage_metadata::TypePurpose::Value,
            field_openings: Default::default(),
            value_records: arena::IdSet::new(),
            admitted_declarations:
                crate::source_state::references::DeclarationSelection::from_symbols([]),
            admitted_bodies: crate::source_state::references::DeclarationSelection::from_symbols([]),
            admitted_signature_views: Vec::new(),
            admitted_signature_view_owners: Vec::new(),
            signature_view_owner: None,
            boundary_parent_contracts: Vec::new(),
            boundary_parent_contract_hashes: Vec::new(),
            boundary_parent_contract_slots: InlineOpenIndex::default(),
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
            applied_operations_by_realization: Default::default(),
            restated_ensures: Vec::new(),
            denoting: false,
            denoting_application: false,
            unfolded_operands: 0,
            selected_header: false,
            callback_result_relations: Vec::new(),
            realized_ensures: Vec::new(),
            families: Vec::new(),
            family_theorems: Vec::new(),
            evidence_uses: Vec::new(),
            lifted_operations: Vec::new(),
            clause_arguments: Vec::new(),
            enclosing_requires: Vec::new(),
            predicate_instance: None,
            reading_domain_memberships: Vec::new(),
            reading_clause_calls: None,
            clause_at_completion: false,
            clause_applications: Vec::new(),
            record_index_compatibilities: Vec::new(),
            readiness: Vec::new(),
            rigid,
            requirements: Vec::new(),
            requirement_ids: arena::IdSet::new(),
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
            open_widths: Vec::new(),
            open_extents: Vec::new(),
            open_equation_inputs: None,
            applications: Vec::new(),
            applied: AppliedMachineTable::default(),
            alternative: None,
            static_truths: Vec::new(),
            rigid_carriers: Vec::new(),
            open_qualification_params: Vec::new(),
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
            validated_record_applications: Default::default(),
            machines_by_symbol: Default::default(),
            closed_machines_by_symbol: Default::default(),
            records_by_declaration: Default::default(),
            records_by_identity: Default::default(),
            primitive_scalar_records: Vec::new(),
            byte_sequence_records: Vec::new(),
            activation_backings: Vec::new(),
            element_view_records: Vec::new(),
            intermediate_element_views: arena::IdSet::new(),
            fixed_array_records: Vec::new(),
            package_witnesses: Default::default(),
            package_schemas: Vec::new(),
            resolving: Vec::new(),
            mathematical: false,
            self_containing: arena::IdSet::new(),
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
            clause_dispatch_subjects: Vec::new(),
            clause_bound_qualifications: Vec::new(),
            owned_schema_requirements: Vec::new(),
            generic_templates: Vec::new(),
            generic_template_slots: InlineOpenIndex::default(),
            conformance_witnesses: Vec::new(),
            conformance_witness_slots: InlineOpenIndex::default(),
            callback_witnesses: Vec::new(),
            callback_witness_slots: InlineOpenIndex::default(),
            supplied: Vec::new(),
            selected_boundary_providers: Default::default(),
            witness_boundary_requirement: None,
            collected: None,
            refused_signatures: Vec::new(),
            block_slots: Vec::new(),
            block_slot_base: 0,
            block_floor: None,
            non_returning_requirements: Vec::new(),
        }
    }

    /// Deduplicates call headers by sorting complete selected identities once,
    /// keeping distinct requirement applications separate.
    pub fn finish_declarations(&mut self, diagnostic: MachineId) -> Checked<()> {
        let foreign = |reason| crate::publication::identity(diagnostic, reason);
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
                    return Err(foreign("selected contract lost its actual operand owner"));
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
                                .map_err(foreign)?,
                        },
                    )
                    .ok_or_else(|| {
                        foreign("selected contract has unresolved static argument identity")
                    })?;
                let (declaring, _) = self
                    .typed
                    .trait_machine_signature(source.symbol)
                    .ok_or_else(|| foreign("selected contract lost its declaring trait"))?;
                let requirement_identity = self
                    .typed
                    .trait_requirement_callable_identity(declaring, source);
                if !requirement_identity.is_valid() {
                    return Err(foreign(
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
                    .ok_or_else(|| foreign("selected contract lost its representative"))?;
                let first = self
                    .declarations
                    .get(original)
                    .ok_or_else(|| foreign("selected contract lost its representative"))?;
                let current = self
                    .declarations
                    .get(source)
                    .ok_or_else(|| foreign("selected contract lost its construction coordinate"))?;
                if first.signature != current.signature || first.envelope != current.envelope {
                    return Err(foreign(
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
                .ok_or_else(|| foreign("public contract construction coordinate is unavailable"))?;
            *slot = Some(canonical);
            previous = key;
        }
        let mut declared_aliases = IdTable::default();
        for alias in aliases {
            declared_aliases
                .push(alias.ok_or_else(|| foreign("public contract lost its emitted coordinate"))?);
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

pub(crate) type SelectedBoundaryProviders = FlatIndexMap<(u32, u32), Option<SymbolHandle>>;

/// Flat open-addressed hash table using linear probing and `arena::BuildIndexHasher`.
#[derive(Clone)]
pub(crate) struct FlatIndexMap<K, V> {
    entries: Vec<(K, V)>,
    slots: Vec<Option<usize>>,
}

impl<K, V> Default for FlatIndexMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: Vec::new(),
        }
    }
}

pub(crate) struct FlatIndexEntry<'a, K, V> {
    map: &'a mut FlatIndexMap<K, V>,
    key: K,
    slot: usize,
    existing: Option<usize>,
}

impl<'a, K: Eq + std::hash::Hash, V> FlatIndexEntry<'a, K, V> {
    pub(crate) fn and_modify<F: FnOnce(&mut V)>(self, f: F) -> Self {
        if let Some(index) = self.existing {
            f(&mut self.map.entries[index].1);
        }
        self
    }

    pub(crate) fn or_insert(self, value: V) -> &'a mut V {
        match self.existing {
            Some(index) => &mut self.map.entries[index].1,
            None => {
                let index = self.map.entries.len();
                self.map.entries.push((self.key, value));
                self.map.slots[self.slot] = Some(index);
                &mut self.map.entries[index].1
            }
        }
    }

    pub(crate) fn or_default(self) -> &'a mut V
    where
        V: Default,
    {
        self.or_insert(V::default())
    }
}

impl<K: Eq + std::hash::Hash, V> FlatIndexMap<K, V> {
    fn hash_key<Q: ?Sized + std::hash::Hash>(key: &Q) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    fn grow(&mut self) {
        let target = if self.slots.is_empty() {
            8
        } else {
            self.slots.len() * 2
        };
        let mut next = vec![None; target];
        let mask = target - 1;
        for (index, (key, _)) in self.entries.iter().enumerate() {
            let mut slot = Self::hash_key(key) & mask;
            while next[slot].is_some() {
                slot = (slot + 1) & mask;
            }
            next[slot] = Some(index);
        }
        self.slots = next;
    }

    fn probe<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> Option<usize>
    where
        K: std::borrow::Borrow<Q>,
    {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_key(key) & mask;
        loop {
            match self.slots[slot] {
                Some(index) if self.entries[index].0.borrow() == key => return Some(index),
                Some(_) => slot = (slot + 1) & mask,
                None => return None,
            }
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(crate) fn get<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
    {
        self.probe(key).map(|index| &self.entries[index].1)
    }

    pub(crate) fn get_mut<Q: ?Sized + Eq + std::hash::Hash>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: std::borrow::Borrow<Q>,
    {
        self.probe(key).map(|index| &mut self.entries[index].1)
    }

    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        if self.slots.is_empty() || (self.entries.len() + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_key(&key) & mask;
        loop {
            match self.slots[slot] {
                Some(index) if self.entries[index].0 == key => {
                    return Some(std::mem::replace(&mut self.entries[index].1, value));
                }
                Some(_) => slot = (slot + 1) & mask,
                None => {
                    let index = self.entries.len();
                    self.entries.push((key, value));
                    self.slots[slot] = Some(index);
                    return None;
                }
            }
        }
    }

    pub(crate) fn entry(&mut self, key: K) -> FlatIndexEntry<'_, K, V> {
        if self.slots.is_empty() || (self.entries.len() + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_key(&key) & mask;
        loop {
            match self.slots[slot] {
                Some(index) if self.entries[index].0 == key => {
                    return FlatIndexEntry {
                        map: self,
                        key,
                        slot,
                        existing: Some(index),
                    };
                }
                Some(_) => slot = (slot + 1) & mask,
                None => {
                    return FlatIndexEntry {
                        map: self,
                        key,
                        slot,
                        existing: None,
                    };
                }
            }
        }
    }
}

const INLINE_OPEN_INDEX_THRESHOLD: usize = 16;

pub(crate) fn hash_value<T: std::hash::Hash + ?Sized>(value: &T) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(value) as usize
}

fn conformance_witness_hash(witness: &crate::ConformanceWitness) -> usize {
    hash_value(&(
        witness.declaring_trait,
        witness.requirement,
        witness.implementation,
        witness.value_arguments.len(),
    ))
}

fn callback_witness_hash(witness: &crate::CallbackWitness) -> usize {
    hash_value(&(
        witness.parameter,
        witness.application,
        witness.lexical_owner,
        witness.requirement_target,
    ))
}

/// Companion open-addressed slot table for an append-only dense slice.
/// Stays unallocated while the slice has at most 16 items and promotes to
/// power-of-two linear probing past that, preserving insertion order.
#[derive(Debug, Clone, Default)]
pub(crate) struct InlineOpenIndex {
    slots: Vec<Option<usize>>,
}

impl InlineOpenIndex {
    fn place_slot(slots: &mut [Option<usize>], key_hash: usize, entry_index: usize) {
        let mask = slots.len() - 1;
        let mut slot_position = key_hash & mask;
        loop {
            if slots[slot_position].is_none() {
                slots[slot_position] = Some(entry_index);
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    pub(crate) fn find_position<T>(
        &self,
        items: &[T],
        target_hash: usize,
        mut matches: impl FnMut(&T) -> bool,
    ) -> Option<usize> {
        if self.slots.is_empty() {
            return items.iter().position(matches);
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = target_hash & mask;
        loop {
            let entry_index = self.slots[slot_position]?;
            if matches(&items[entry_index]) {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    pub(crate) fn record_pushed<T>(
        &mut self,
        items: &[T],
        new_index: usize,
        hash_of: impl Fn(&T) -> usize,
    ) {
        self.record_pushed_by_index(items.len(), new_index, |entry_index| {
            hash_of(&items[entry_index])
        });
    }

    pub(crate) fn record_pushed_by_index(
        &mut self,
        item_count: usize,
        new_index: usize,
        hash_at: impl Fn(usize) -> usize,
    ) {
        if item_count <= INLINE_OPEN_INDEX_THRESHOLD {
            return;
        }
        if self.slots.is_empty() {
            let capacity = item_count
                .saturating_mul(2)
                .max(INLINE_OPEN_INDEX_THRESHOLD * 2)
                .next_power_of_two();
            self.rebuild_by_index(item_count, capacity, hash_at);
            return;
        }
        if item_count.saturating_mul(4) >= self.slots.len().saturating_mul(3) {
            let capacity = self.slots.len().saturating_mul(2);
            self.rebuild_by_index(item_count, capacity, hash_at);
            return;
        }
        Self::place_slot(&mut self.slots, hash_at(new_index), new_index);
    }

    fn rebuild_by_index(
        &mut self,
        item_count: usize,
        capacity: usize,
        hash_at: impl Fn(usize) -> usize,
    ) {
        let mut slots = vec![None; capacity];
        for entry_index in 0..item_count {
            Self::place_slot(&mut slots, hash_at(entry_index), entry_index);
        }
        self.slots = slots;
    }

    #[cfg(test)]
    pub(crate) fn rebuild<T>(&mut self, items: &[T], hash_of: impl Fn(&T) -> usize) {
        let item_count = items.len();
        if item_count <= INLINE_OPEN_INDEX_THRESHOLD {
            self.slots.clear();
            return;
        }
        let capacity = item_count
            .saturating_mul(2)
            .max(INLINE_OPEN_INDEX_THRESHOLD * 2)
            .next_power_of_two();
        self.rebuild_by_index(item_count, capacity, |entry_index| {
            hash_of(&items[entry_index])
        });
    }

    #[cfg(test)]
    pub(crate) fn is_open_addressed(&self) -> bool {
        !self.slots.is_empty()
    }
}

const APPLIED_MACHINE_INLINE_THRESHOLD: usize = 16;

struct AppliedMachineEntry {
    machine: MachineId,
    symbol: Option<SymbolHandle>,
    arguments: Vec<ValueType>,
    caller: Option<MachineId>,
}

/// Instantiated `(machine, type_args, first_caller)` table with O(1) dense
/// `MachineId` lookup and an inline-16-to-open-addressed template-symbol index.
#[derive(Default)]
pub(in crate::read) struct AppliedMachineTable {
    entries: Vec<AppliedMachineEntry>,
    by_machine: Vec<Option<usize>>,
    symbol_slots: Vec<Option<usize>>,
}

impl AppliedMachineTable {
    fn symbol_hash(symbol: SymbolHandle) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(symbol) as usize
    }

    fn place_symbol_slot(slots: &mut [Option<usize>], symbol: SymbolHandle, entry_index: usize) {
        let mask = slots.len() - 1;
        let mut slot_position = Self::symbol_hash(symbol) & mask;
        loop {
            if slots[slot_position].is_none() {
                slots[slot_position] = Some(entry_index);
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_symbol_slots(&mut self, capacity: usize) {
        let mut slots = vec![None; capacity];
        for (entry_index, entry) in self.entries.iter().enumerate() {
            if let Some(symbol) = entry.symbol {
                Self::place_symbol_slot(&mut slots, symbol, entry_index);
            }
        }
        self.symbol_slots = slots;
    }

    pub(in crate::read) fn insert(
        &mut self,
        machine: MachineId,
        symbol: Option<SymbolHandle>,
        arguments: Vec<ValueType>,
        caller: Option<MachineId>,
    ) {
        let entry_index = self.entries.len();
        self.entries.push(AppliedMachineEntry {
            machine,
            symbol,
            arguments,
            caller,
        });
        if let Some(machine_index) = machine
            .get()
            .checked_sub(1)
            .and_then(|raw| usize::try_from(raw).ok())
        {
            if machine_index >= self.by_machine.len() {
                self.by_machine.resize(machine_index + 1, None);
            }
            self.by_machine[machine_index] = Some(entry_index);
        }
        let entry_count = self.entries.len();
        if entry_count <= APPLIED_MACHINE_INLINE_THRESHOLD {
            return;
        }
        if self.symbol_slots.is_empty() {
            let capacity = entry_count
                .saturating_mul(2)
                .max(APPLIED_MACHINE_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            self.rebuild_symbol_slots(capacity);
            return;
        }
        if entry_count.saturating_mul(4) >= self.symbol_slots.len().saturating_mul(3) {
            let capacity = self.symbol_slots.len().saturating_mul(2);
            self.rebuild_symbol_slots(capacity);
            return;
        }
        if let Some(symbol) = symbol {
            Self::place_symbol_slot(&mut self.symbol_slots, symbol, entry_index);
        }
    }

    fn entry_index_for_machine(&self, machine: MachineId) -> Option<usize> {
        let machine_index = machine
            .get()
            .checked_sub(1)
            .and_then(|raw| usize::try_from(raw).ok())?;
        self.by_machine.get(machine_index).copied().flatten()
    }

    pub(in crate::read) fn contains_machine(&self, machine: MachineId) -> bool {
        self.entry_index_for_machine(machine).is_some()
    }

    pub(in crate::read) fn caller_of(&self, machine: MachineId) -> Option<Option<MachineId>> {
        self.entry_index_for_machine(machine)
            .map(|entry_index| self.entries[entry_index].caller)
    }

    pub(in crate::read) fn is_root_application(&self, machine: MachineId) -> bool {
        matches!(self.caller_of(machine), Some(None))
    }

    pub(in crate::read) fn find_for_symbol(
        &self,
        symbol: SymbolHandle,
        mut matches_arguments: impl FnMut(&[ValueType]) -> bool,
    ) -> Option<MachineId> {
        if self.symbol_slots.is_empty() {
            return self
                .entries
                .iter()
                .find(|entry| entry.symbol == Some(symbol) && matches_arguments(&entry.arguments))
                .map(|entry| entry.machine);
        }
        let mask = self.symbol_slots.len() - 1;
        let mut slot_position = Self::symbol_hash(symbol) & mask;
        loop {
            let entry_index = self.symbol_slots[slot_position]?;
            let entry = &self.entries[entry_index];
            if entry.symbol == Some(symbol) && matches_arguments(&entry.arguments) {
                return Some(entry.machine);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    #[cfg(test)]
    pub(in crate::read) fn is_using_open_symbol_slots(&self) -> bool {
        !self.symbol_slots.is_empty()
    }
}

#[derive(Default)]
pub(in crate::read) struct AppliedOperationBucketIndex {
    buckets: Vec<(SymbolHandle, usize)>,
    slots: Vec<Option<usize>>,
    next_in_bucket: Vec<Option<usize>>,
}

impl AppliedOperationBucketIndex {
    fn symbol_hash(symbol: SymbolHandle) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one((symbol.arena_index(), symbol.generation())) as usize
    }

    pub(in crate::read) fn record(
        &mut self,
        operations: &[AppliedOperation],
        operation_index: usize,
        realization: SymbolHandle,
    ) {
        if self.slots.is_empty() {
            if operations.len() <= INLINE_OPEN_INDEX_THRESHOLD {
                return;
            }
            let capacity = operations
                .len()
                .saturating_mul(2)
                .max(INLINE_OPEN_INDEX_THRESHOLD * 2)
                .next_power_of_two();
            self.slots = vec![None; capacity];
            self.buckets.clear();
            self.next_in_bucket = vec![None; operations.len()];
            for (existing_index, operation) in operations.iter().enumerate() {
                self.link(existing_index, operation.realization);
            }
            return;
        }
        if self.next_in_bucket.len() < operations.len() {
            self.next_in_bucket.resize(operations.len(), None);
        }
        self.link(operation_index, realization);
    }

    fn rehash(&mut self, new_capacity: usize) {
        let mask = new_capacity - 1;
        let mut slots: Vec<Option<usize>> = vec![None; new_capacity];
        for (bucket_index, &(symbol, _)) in self.buckets.iter().enumerate() {
            let mut slot_position = Self::symbol_hash(symbol) & mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Some(bucket_index);
        }
        self.slots = slots;
    }

    fn link(&mut self, operation_index: usize, realization: SymbolHandle) {
        let mask = self.slots.len() - 1;
        let mut slot_position = Self::symbol_hash(realization) & mask;
        loop {
            match self.slots[slot_position] {
                None => {
                    let bucket_index = self.buckets.len();
                    self.buckets.push((realization, operation_index));
                    self.next_in_bucket[operation_index] = None;
                    if self.buckets.len().saturating_mul(4) >= self.slots.len().saturating_mul(3) {
                        self.rehash(self.slots.len().saturating_mul(2));
                    } else {
                        self.slots[slot_position] = Some(bucket_index);
                    }
                    return;
                }
                Some(bucket_index) if self.buckets[bucket_index].0 == realization => {
                    let previous_head = self.buckets[bucket_index].1;
                    self.next_in_bucket[operation_index] = Some(previous_head);
                    self.buckets[bucket_index].1 = operation_index;
                    return;
                }
                Some(_) => {
                    slot_position = (slot_position + 1) & mask;
                }
            }
        }
    }

    pub(in crate::read) fn find_index(
        &self,
        operations: &[AppliedOperation],
        realization: SymbolHandle,
        predicate: impl Fn(&AppliedOperation) -> bool,
    ) -> Option<usize> {
        if self.slots.is_empty() {
            return operations.iter().position(|operation| {
                operation.realization == realization && predicate(operation)
            });
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = Self::symbol_hash(realization) & mask;
        let mut head = None;
        while let Some(bucket_index) = self.slots[slot_position] {
            if self.buckets[bucket_index].0 == realization {
                head = Some(self.buckets[bucket_index].1);
                break;
            }
            slot_position = (slot_position + 1) & mask;
        }
        let mut earliest_match: Option<usize> = None;
        let mut current = head;
        while let Some(operation_index) = current {
            if predicate(&operations[operation_index]) {
                earliest_match =
                    Some(earliest_match.map_or(operation_index, |prev| prev.min(operation_index)));
            }
            current = self.next_in_bucket[operation_index];
        }
        earliest_match
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod inline_open_index_tests {
    use super::*;

    #[test]
    fn inline_open_index_promotes_and_preserves_order_and_dedup() {
        let mut items: Vec<u64> = Vec::new();
        let mut index = InlineOpenIndex::default();
        for value in 0..48u64 {
            assert_eq!(
                index.find_position(&items, hash_value(&value), |existing| *existing == value),
                None
            );
            let new_position = items.len();
            items.push(value);
            index.record_pushed(&items, new_position, hash_value);
            if items.len() <= INLINE_OPEN_INDEX_THRESHOLD {
                assert!(!index.is_open_addressed());
            } else {
                assert!(index.is_open_addressed());
            }
        }
        for value in 0..48u64 {
            assert_eq!(
                index.find_position(&items, hash_value(&value), |existing| *existing == value),
                Some(value as usize)
            );
        }
        assert_eq!(
            index.find_position(&items, hash_value(&99u64), |existing| *existing == 99),
            None
        );
        index.rebuild(&items[..8], hash_value);
        assert!(!index.is_open_addressed());
        index.rebuild(&items, hash_value);
        assert!(index.is_open_addressed());
        assert_eq!(
            index.find_position(&items, hash_value(&47u64), |existing| *existing == 47),
            Some(47)
        );
    }

    #[test]
    fn applied_operation_bucket_index_promotes_and_preserves_earliest_match() {
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let range = builder.insert_children(
            root,
            (0..24).map(|_| (SymbolKind::Machine, SymbolNameRef::Static("realization"))),
        );
        let handles: Vec<SymbolHandle> = (0..24).map(|i| range.handle_at(i)).collect();
        let make_op = |owner_raw: u64, realization: SymbolHandle| AppliedOperation {
            owner: MachineId::new(owner_raw).unwrap(),
            supplier: realization,
            requirement: realization,
            realization,
            declaration: semantic_vocabulary::ClauseDeclaration::Source {
                supplier: None,
                member: (realization.arena_index(), realization.generation()),
            },
            statement: semantic_vocabulary::Proposition::Truth,
            everywhere: false,
        };
        let mut operations = Vec::new();
        let mut bucket_index = AppliedOperationBucketIndex::default();
        for (i, &sym) in handles.iter().enumerate() {
            let op_index = operations.len();
            operations.push(make_op((i + 1) as u64, sym));
            bucket_index.record(&operations, op_index, sym);
        }
        let dup_index = operations.len();
        operations.push(make_op(99, handles[4]));
        bucket_index.record(&operations, dup_index, handles[4]);

        assert!(!bucket_index.slots.is_empty());
        assert_eq!(
            bucket_index.find_index(&operations, handles[4], |_| true),
            Some(4)
        );
        assert_eq!(
            bucket_index.find_index(&operations, handles[4], |op| op.owner.get() == 99),
            Some(24)
        );
        assert_eq!(
            bucket_index.find_index(&operations, handles[0], |op| op.owner.get() == 99),
            None
        );
    }
}
