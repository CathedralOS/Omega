// Frontend-free owned handoff structures crossing between `source-to-chi`
// extraction (`prepared-typed-trees-to-chi`) and `chi-to-psi` lowering
// (`chi-to-lowered-program`).

use std::collections::VecDeque;
use std::sync::Arc;

use arena::{FlatFnvMap, IdSet, IdTable};
use language_core::sealed_intrinsics::WasmOperation;
use semantic_vocabulary::{
    BoundaryMachineId, CallableContractId, ContentAlgebra, ContentProjectionExpression, MachineId,
    OperationId, PackageKeyIdentity, Proposition, ServiceId, StructuralCaseId, StructuralFieldId,
    StructuralTypeId,
};
use source_text::SourceId;
use terminal_check_tables::Checked;
use terminal_check_tables::MachineTables;
use terminal_check_tables::mathematics::MathematicalSignature;
use terminal_check_tables::names::MachineNames;
use terminal_check_tables::program::{CallingOrigin, Elaboration, MachineSources};
use terminal_psi::{
    ClosedReachParameter, TerminalActivationStorage, TerminalIdentityIndex, TerminalIdentityTable,
    TerminalIdentityTableBuilder, TerminalMachine,
};

use crate::SourceOrigin;
use crate::body::{Body, DomainInstance, RecordType, Signature, ValueType};
use crate::callables::CallableNamespace;
use crate::declare::boundaries::BoundaryNamespace;
use crate::qualifications::{NominalApplication, ScalarApplication};
use crate::read::IndexedDeclarations;
use crate::read::access_views::{ReadAccessLifecycle, ReadAccessView};
use crate::read::field_openings::FieldOpenings;

/// Frontend-free origin classification for one source file in [`SourceOriginMap`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceFileOriginKind {
    ToolchainContract,
    Toolchain,
    ToolchainLibrary,
    User,
}

impl SourceFileOriginKind {
    pub const fn is_toolchain(self) -> bool {
        matches!(
            self,
            Self::Toolchain | Self::ToolchainContract | Self::ToolchainLibrary
        )
    }

    pub fn custody(
        self,
        package_identity: Option<PackageKeyIdentity>,
        policy_custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    ) -> semantic_vocabulary::compiler_evaluation::DeclarationCustody {
        use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
        match self {
            Self::ToolchainContract => DeclarationCustody::ToolchainContract,
            Self::Toolchain | Self::ToolchainLibrary => DeclarationCustody::Toolchain,
            Self::User => package_identity.map_or(policy_custody, DeclarationCustody::Package),
        }
    }
}

/// Frontend-free per-source metadata row indexed by [`SourceId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceFileMeta {
    pub origin: SourceFileOriginKind,
    pub package_identity: Option<PackageKeyIdentity>,
    pub logical_filename: Option<Arc<str>>,
    pub file_name: Option<Arc<str>>,
}

/// Dense frontend-free table of source file metadata indexed by `SourceId::0`.
#[derive(Debug, Clone, Default)]
pub struct SourceOriginMap {
    files: Vec<Option<SourceFileMeta>>,
}

impl SourceOriginMap {
    pub fn from_entries(entries: impl IntoIterator<Item = (SourceId, SourceFileMeta)>) -> Self {
        let mut map = Self::default();
        for (source_id, meta) in entries {
            map.insert(source_id, meta);
        }
        map
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            files: Vec::with_capacity(capacity),
        }
    }

    pub fn insert(&mut self, source_id: SourceId, meta: SourceFileMeta) {
        let index = source_id.0;
        if self.files.len() <= index {
            self.files.resize(index + 1, None);
        }
        self.files[index] = Some(meta);
    }

    pub fn get(&self, source_id: SourceId) -> Option<&SourceFileMeta> {
        self.files.get(source_id.0)?.as_ref()
    }

    pub fn is_toolchain(&self, source_id: SourceId) -> bool {
        self.get(source_id)
            .is_some_and(|meta| meta.origin.is_toolchain())
    }
}

/// Frontend-free coordinate for a boundary trait requirement (`owner_symbol` +
/// frozen syntax signature handle `(arena_index, generation)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoundaryRequirementKey {
    pub owner_symbol: u32,
    pub signature_index: u32,
    pub signature_generation: u32,
}

impl BoundaryRequirementKey {
    pub const fn new(owner_symbol: u32, signature_index: u32, signature_generation: u32) -> Self {
        Self {
            owner_symbol,
            signature_index,
            signature_generation,
        }
    }

    pub const fn same_signature(self, other: Self) -> bool {
        self.signature_index == other.signature_index
            && self.signature_generation == other.signature_generation
    }
}

pub fn format_scalar_carrier_name(scalar_type: semantic_vocabulary::ScalarType) -> String {
    match scalar_type {
        semantic_vocabulary::ScalarType::UnsizedBoolean => "bool".to_owned(),
        semantic_vocabulary::ScalarType::BooleanBits(width) => format!("bool{}", width.bits()),
        semantic_vocabulary::ScalarType::Integer(int_type) => {
            let prefix = match int_type.sign() {
                semantic_vocabulary::IntegerSign::Signed => "i",
                semantic_vocabulary::IntegerSign::Unsigned => "u",
            };
            match int_type.carrier() {
                semantic_vocabulary::IntegerCarrier::Address => "address".to_owned(),
                semantic_vocabulary::IntegerCarrier::Fixed
                | semantic_vocabulary::IntegerCarrier::Unbounded => match int_type.bits() {
                    Some(bits) => format!("{prefix}{bits}"),
                    None => prefix.to_owned(),
                },
            }
        }
        semantic_vocabulary::ScalarType::IeeeFloat(format) => match format {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => "f32".to_owned(),
            semantic_vocabulary::IeeeFloatFormat::Binary64 => "f64".to_owned(),
        },
        semantic_vocabulary::ScalarType::Callable(_) => "callable".to_owned(),
    }
}

pub fn ensure_side_table_structural_scalar(
    structural_types: &mut Vec<terminal_psi::StructuralTypeDeclaration>,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    scalar: semantic_vocabulary::ScalarType,
    name: &str,
) -> semantic_vocabulary::StructuralTypeId {
    if let Some(existing) = structural_types
        .iter()
        .find(|row| row.shape == terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar))
    {
        return existing.id;
    }
    let next_id = semantic_vocabulary::StructuralTypeId::new((structural_types.len() as u64) + 1)
        .expect("nonzero structural type id");
    let identity = identities.intern(name);
    structural_types.push(terminal_psi::StructuralTypeDeclaration {
        declaration_identity: terminal_psi::TerminalIdentityIndex::ABSENT,
        quotient_carrier: None,
        id: next_id,
        identity,
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar),
        scalar_restriction: None,
        requires: Vec::new(),
    });
    next_id
}

#[derive(Clone, Debug)]
pub struct LoweredRequirement {
    /// Closed operands keyed by their formal position, independent of display identities.
    pub constants: Vec<(usize, u64)>,
    pub callbacks: Vec<(usize, source_text::SourceSpan)>,
    pub requirement: BoundaryRequirementKey,
    pub boundary: BoundaryMachineId,
    pub service: ServiceId,
}

#[derive(Clone)]
pub struct DeclaredBoundaryMethod {
    pub requirement: BoundaryRequirementKey,
    pub method_name: Arc<str>,
    pub requirement_owner: Arc<str>,
    pub requirement_name: Arc<str>,
    pub parameter_types: Vec<Arc<str>>,
    pub result_type: Option<Arc<str>>,
}

#[derive(Clone)]
pub struct PhysicalEntry {
    pub method: BoundaryRequirementKey,
    pub owner: Arc<str>,
    pub requirement: Arc<str>,
}

/// Frontend-free provider selection passed from extraction into `chi-to-lowered-program`.
#[derive(Clone)]
pub struct ExtractedProviderSelection {
    pub composition_mode: semantic_vocabulary::source_selections::CompositionMode,
    pub target_name: Arc<str>,
    pub schema_name: Arc<str>,
    pub schema_application: Option<Arc<str>>,
    pub trait_symbol_id: u32,
    pub provider_name: Arc<str>,
    pub provider_application: Option<Arc<str>>,
    pub conformance_symbol_id: u32,
    pub subject_type_args: Vec<u32>,
    pub subject_type_arg_domains: Vec<Vec<u32>>,
    pub package: Option<PackageKeyIdentity>,
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    pub selected: bool,
    pub physical_entry: Option<PhysicalEntry>,
    pub exported: bool,
    pub methods: Vec<DeclaredBoundaryMethod>,
}

/// One boundary trait method realized by a side-table provider conformance.
pub struct SideTableProviderMethodInput<'a> {
    pub physical_entry: Option<&'a PhysicalEntry>,
    pub method_name: &'a str,
    pub requirement_owner: &'a str,
    pub requirement_name: &'a str,
    pub candidate_machine: MachineId,
    pub boundary_id: Option<BoundaryMachineId>,
    pub parameter_types: &'a [&'a str],
    pub result_type: Option<&'a str>,
}

/// Build-selected provider binding (or unselected user conformance for static
/// contract checking when `selected == false`).
pub struct SideTableProviderSelectionInput<'a> {
    pub calling_origin: Option<CallingOrigin>,
    pub composition_mode: semantic_vocabulary::source_selections::CompositionMode,
    pub target_name: &'a str,
    pub schema_name: &'a str,
    pub schema_application: Option<&'a str>,
    pub trait_symbol_id: u32,
    pub provider_name: &'a str,
    pub provider_application: Option<&'a str>,
    pub conformance_symbol_id: u32,
    pub package: Option<PackageKeyIdentity>,
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    pub calling_policy: Option<MachineId>,
    pub selected: bool,
    pub exported: bool,
    pub methods: &'a [SideTableProviderMethodInput<'a>],
}

/// Lowered member machine of a conformance item emitted on the side-table path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableLoweredConformanceMember {
    pub conformance_symbol_id: u32,
    pub requirement: Option<BoundaryRequirementKey>,
    pub machine_id: MachineId,
    pub boundary_id: Option<BoundaryMachineId>,
}

/// Source call-site `(machine, path, span)` captured during side-table body lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableCallSite {
    pub machine: MachineId,
    pub path: Arc<str>,
    pub span: source_text::SourceSpan,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SideTableScratchStats {
    pub machines_lowered: usize,
    pub read_only_completed: usize,
    pub deferred_count: usize,
    pub scratch_resets: usize,
    pub peak_slot_capacity: usize,
    pub peak_symbol_slot_capacity: usize,
    pub peak_name_slot_capacity: usize,
    pub peak_saved_subjects_capacity: usize,
    pub peak_statement_scratch_capacity: usize,
}

/// Flat CSR storage of sum-case payload field names indexed by case ordinal.
#[derive(Debug, Clone, Default)]
pub struct CaseFieldNames {
    names: Vec<Arc<str>>,
    offsets: Vec<u32>,
}

impl CaseFieldNames {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push_field(&mut self, name: impl Into<Arc<str>>) {
        if self.offsets.is_empty() {
            self.offsets.push(0);
        }
        self.names.push(name.into());
    }

    pub fn finish_case(&mut self) {
        if self.offsets.is_empty() {
            self.offsets.push(0);
        }
        let end = u32::try_from(self.names.len()).expect("case field name pool fits in u32");
        self.offsets.push(end);
    }

    pub fn push_case<S: Into<Arc<str>>>(&mut self, fields: impl IntoIterator<Item = S>) {
        if self.offsets.is_empty() {
            self.offsets.push(0);
        }
        self.names.extend(fields.into_iter().map(Into::into));
        let end = u32::try_from(self.names.len()).expect("case field name pool fits in u32");
        self.offsets.push(end);
    }

    pub fn get(&self, case_index: usize) -> Option<&[Arc<str>]> {
        let start = *self.offsets.get(case_index)? as usize;
        let end = *self.offsets.get(case_index + 1)? as usize;
        Some(&self.names[start..end])
    }

    pub fn iter(&self) -> impl Iterator<Item = &[Arc<str>]> {
        let case_count = self.offsets.len().saturating_sub(1);
        (0..case_count).map(|case_index| {
            let start = self.offsets[case_index] as usize;
            let end = self.offsets[case_index + 1] as usize;
            &self.names[start..end]
        })
    }
}

impl std::ops::Index<usize> for CaseFieldNames {
    type Output = [Arc<str>];

    fn index(&self, case_index: usize) -> &Self::Output {
        self.get(case_index)
            .expect("case field index out of bounds")
    }
}

/// Metadata for a lowered record or sum declaration, keyed by `StructuralTypeId`.
#[derive(Debug, Clone, Default)]
pub struct LoweredRecordMetadata {
    pub owner: Option<u32>,
    pub field_names: Vec<Arc<str>>,
    pub case_names: Vec<Arc<str>>,
    pub case_field_names: CaseFieldNames,
}

/// Nominal declarations for Core records and layout-backed storage.
pub struct RecordDeclarationIdentity {
    pub record_id: StructuralTypeId,
    pub declaration: Arc<str>,
    pub field_names: Arc<[Arc<str>]>,
    pub case_names: Arc<[Arc<str>]>,
    pub case_field_names: CaseFieldNames,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CheckedNumericImplementation {
    pub requirement: u32,
    pub implementation: u32,
    pub expected: language_core::float_operations::CheckedFloatMachine,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarAppEntry {
    LayoutObservation(StructuralTypeId, terminal_psi::LayoutMeasurement),
    Evaluate(MachineId),
    UnboundExtent(MachineId),
}

#[derive(Debug, Clone)]
pub struct LoweredNativeCallback {
    pub registrar_boundary: BoundaryMachineId,
    pub generic_formal_ordinal: u32,
    pub static_machine_ordinal: u32,
    pub binder_id: semantic_vocabulary::StaticMachineBinderId,
    // Installed entries occupy private fields, never ABI parameters.
    pub native_ordinal: Option<u32>,
    pub inbound_boundary: BoundaryMachineId,
    pub inbound_trait_symbol: u32,
    pub inbound_owner_name: Arc<str>,
    pub inbound_method_name: Arc<str>,
    pub body_machine: MachineId,
    pub body_span: Option<source_text::SourceSpan>,
}

/// Frontend-free specialized boundary method metadata retained after extraction.
#[derive(Debug, Clone)]
pub struct DetachedSpecializedBoundaryMethod {
    pub requirement: BoundaryRequirementKey,
    pub boundary_id: BoundaryMachineId,
    pub type_args: Arc<[u32]>,
    pub type_arg_domains: Arc<[Arc<[u32]>]>,
    pub const_overrides: Arc<[(usize, u64)]>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ActivationApplicationArgs {
    len: u8,
    args: [u32; 8],
}

impl ActivationApplicationArgs {
    pub fn from_slice(slice: &[u32]) -> Self {
        let mut args = [0u32; 8];
        let copy_len = slice.len().min(args.len());
        args[..copy_len].copy_from_slice(&slice[..copy_len]);
        Self {
            len: copy_len as u8,
            args,
        }
    }

    pub fn as_slice(&self) -> &[u32] {
        &self.args[..self.len as usize]
    }
}

#[derive(Debug, Clone)]
pub struct LoweredLayoutStorageCasePair {
    pub record_case: StructuralCaseId,
    pub schema_case: StructuralCaseId,
    pub payload_field_pairs: Arc<[(StructuralFieldId, StructuralFieldId)]>,
}

#[derive(Debug, Clone)]
pub struct LoweredLayoutStorageRecord {
    pub record_id: StructuralTypeId,
    pub schema_record_id: StructuralTypeId,
    pub value_symbol_id: u32,
    pub policy_symbol_id: u32,
    pub policy_const_args: Arc<[u64]>,
    pub field_pairs: Arc<[(StructuralFieldId, StructuralFieldId)]>,
    pub case_pairs: Arc<[LoweredLayoutStorageCasePair]>,
}

#[derive(Clone, Debug)]
pub struct MappedCrashDelegation {
    pub cause: semantic_vocabulary::CrashCause,
    pub type_param_index: u32,
    pub mapped_arguments: Option<Arc<[Option<semantic_vocabulary::ScalarTerm>]>>,
}

#[derive(Clone, Debug)]
pub struct BoundaryDelegationEvaluation {
    pub axes_by_type_param: [terminal_psi::ContractDependency<bool, Arc<[u32]>>; 5],
    pub delegated_callbacks: Arc<[(u32, u32)]>,
    pub type_args: Arc<[u32]>,
    pub fixed_crashes: Arc<[terminal_psi::CrashRouteBucket]>,
    pub mapped_crashes: Arc<[MappedCrashDelegation]>,
}

#[derive(Clone, Debug)]
pub struct DelegatedBoundaryRecord {
    pub boundary_id: BoundaryMachineId,
    pub evaluation: BoundaryDelegationEvaluation,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct WaitingAxes {
    pub suspends: bool,
    pub blocks: bool,
    pub crashes_trap: bool,
    pub crashes_abort: bool,
    pub terminates_premise: bool,
}

impl WaitingAxes {
    pub fn include(&mut self, other: Self) {
        self.suspends |= other.suspends;
        self.blocks |= other.blocks;
        self.crashes_trap |= other.crashes_trap;
        self.crashes_abort |= other.crashes_abort;
        self.terminates_premise |= other.terminates_premise;
    }

    pub fn permitted(self, bound: Self) -> Self {
        Self {
            suspends: self.suspends && bound.suspends,
            blocks: self.blocks && bound.blocks,
            crashes_trap: self.crashes_trap && bound.crashes_trap,
            crashes_abort: self.crashes_abort && bound.crashes_abort,
            terminates_premise: self.terminates_premise && bound.terminates_premise,
        }
    }
}

pub struct Forwarding {
    pub callee: usize,
    pub caller: usize,
    pub allowed: WaitingAxes,
}

#[derive(Default)]
pub struct CallbackDependencies {
    pub arguments: Arc<[WaitingAxes]>,
    pub forwarding: Arc<[Forwarding]>,
}

impl CallbackDependencies {
    pub fn forwarded_slot(&self, caller: usize, callee: usize) -> bool {
        let first = self.forwarding.partition_point(|edge| edge.callee < callee);
        self.forwarding[first..]
            .iter()
            .take_while(|edge| edge.callee == callee)
            .any(|edge| edge.caller == caller)
    }
}

/// Frontend-free mirror of `prepared_source::view_policies::PolicyRegion`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolicyRegion {
    Subject,
    Field { owner: u32, field: Box<str> },
}

pub type ContentDefinition = (ContentAlgebra, ContentProjectionExpression);

pub struct IssuedDomain {
    pub instance: DomainInstance,
    pub name: Arc<str>,
    pub carrier: ValueType,
    pub routes: Vec<Issuer>,
    pub restricted: bool,
    pub readers: Vec<AccessRule>,
    pub writers: Vec<AccessRule>,
    pub consumers: Vec<Vec<Issuer>>,
    pub auto_cleanup: Option<Issuer>,
    pub observations: Vec<AccessObservation>,
    pub predicate: Proposition,
    pub content: Option<ContentDefinition>,
}

pub struct AccessRule {
    pub region: PolicyRegion,
    pub callers: Vec<Issuer>,
}

pub struct AccessObservation {
    pub region: PolicyRegion,
    pub demand: Option<(
        access_vocabulary::ObservationDemand,
        access_vocabulary::AccessExposure,
    )>,
}

#[derive(Clone)]
pub struct Issuer {
    pub name: Arc<str>,
    pub declaration: Option<Arc<str>>,
    pub exact_path: Option<Arc<str>>,
    pub revision_source: Option<Vec<u8>>,
    pub kind: RouteKind,
    pub bodies: Vec<MachineId>,
    pub schema: Option<(Arc<str>, Vec<u8>)>,
}

#[derive(Clone)]
pub enum RouteKind {
    Exact,
    Boundary { applications: Vec<Arc<str>> },
    Requirement { boundary: bool },
}

pub struct PreExtractedConformer {
    pub machine_id: MachineId,
    pub name: Box<str>,
    pub owner: Box<str>,
    pub schema: Vec<u8>,
    pub arguments: Vec<Arc<str>>,
}

/// The selected syntax declaration supplies the file. Two imported machines
/// can have the same name, even when their packages also share a filename.
pub struct NominalSource {
    pub crypto_round: Option<terminal_psi::CheckedCryptoRound>,
    pub package: Option<PackageKeyIdentity>,
    pub owner: Arc<str>,
    pub path: Arc<str>,
}

impl NominalSource {
    pub fn identity(&self, state: Option<&str>) -> String {
        use application_identity::type_identity::{
            encoding::{atom, compound},
            vocabulary::{Label, NameForm},
        };
        let path_atom = match state {
            Some(state) => atom(Label::Path, &format!("{}::{state}", self.path)),
            None => atom(Label::Path, &self.path),
        };
        compound(
            NameForm::Nominal,
            [self.owner.as_ref().to_owned(), path_atom],
        )
    }

    pub fn is_core_synchronization(&self) -> bool {
        use application_identity::type_identity::{encoding::byte_atom, vocabulary::OwnerForm};
        static EXPECTED_OWNER: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
            byte_atom(
                OwnerForm::ToolchainSource,
                &language_core::bundled_files::core_revision::SYNCHRONIZATION,
            )
        });
        self.package.is_none()
            && self.owner.as_ref() == EXPECTED_OWNER.as_str()
            && self.path.starts_with("concurrency/synchronization.omg::")
    }
}

/// The storage proof needs the original declaration of each machine before
/// it can authorize decomposition of a record with a selected cleanup.
pub struct PlannedDeclaration {
    pub member_path: Option<Arc<str>>,
    pub machine: MachineId,
    pub origin: Option<SourceOrigin>,
    pub name: Arc<str>,
    pub state: Arc<str>,
    pub nominal: Option<NominalSource>,
    pub scalar: Option<crate::declare::BoundaryDeclarationSource>,
}

impl PlannedDeclaration {
    pub fn declaration_path(&self) -> String {
        self.member_path
            .as_deref()
            .map(str::to_owned)
            .unwrap_or_else(|| format!("side_table::{}#{}", self.name, self.machine.get()))
    }

    pub fn require_service_envelope(&mut self) {
        self.scalar = None;
    }

    pub fn machine_id(&self) -> MachineId {
        self.machine
    }

    pub fn is_core_synchronization(&self) -> bool {
        self.nominal
            .as_ref()
            .is_some_and(NominalSource::is_core_synchronization)
    }

    /// Grant routes and the published machine must name the same declaration.
    pub fn identities(
        &self,
        identities: &mut TerminalIdentityTableBuilder,
    ) -> (TerminalIdentityIndex, TerminalIdentityIndex) {
        if let Some(source) = &self.scalar {
            return (
                identities.intern(source.semantic_identity()),
                identities.intern(&source.callable),
            );
        }
        let path = self.declaration_path();
        (
            identities.intern(&path),
            identities.intern(&format!("machine {path}")),
        )
    }

    /// Canonical `(owner, entry, semantic, callable)` strings and interned
    /// `(owner_id, callable_id)` for access-policy caller binding.
    pub fn caller_identities(
        &self,
        identities: &mut TerminalIdentityTableBuilder,
    ) -> Option<(
        String,
        String,
        String,
        String,
        TerminalIdentityIndex,
        TerminalIdentityIndex,
    )> {
        if let Some(source) = &self.scalar {
            let owner_str = source.machine_identity().to_owned();
            let entry_str = source.state.as_ref().to_owned();
            let semantic_str = source.semantic_identity().to_owned();
            let callable_str = source.callable.as_ref().to_owned();
            let owner_id = identities.intern(&owner_str);
            let callable_id = identities.intern(&callable_str);
            return Some((
                owner_str,
                entry_str,
                semantic_str,
                callable_str,
                owner_id,
                callable_id,
            ));
        }
        let nominal = self.nominal.as_ref()?;
        let owner_str = nominal.identity(None);
        let entry_str = nominal.identity(Some(self.state.as_ref()));
        let path = self.declaration_path();
        let callable_str = format!("machine {path}");
        let owner_id = identities.intern(&owner_str);
        let callable_id = identities.intern(&callable_str);
        Some((
            owner_str,
            entry_str,
            path,
            callable_str,
            owner_id,
            callable_id,
        ))
    }
}

pub enum PreExtractedTypeIdentity {
    Fixed(Box<str>),
    Record(StructuralTypeId),
    Error(&'static str),
}

pub enum PreExtractedReplyIssuerArgs {
    Reply(PreExtractedTypeIdentity),
    Lease {
        mode: Result<&'static str, &'static str>,
        payload: PreExtractedTypeIdentity,
        reply: PreExtractedTypeIdentity,
    },
}

pub struct PreExtractedReplyIssuer {
    pub machine_id: MachineId,
    pub kind: &'static str,
    pub args: PreExtractedReplyIssuerArgs,
}

pub struct PreExtractedActivation {
    pub storages: Vec<(u32, TerminalActivationStorage)>,
    pub lease_modes: Vec<(u32, &'static str)>,
    pub type_arg_identities: Vec<(u32, PreExtractedTypeIdentity)>,
    pub app_workers: Vec<(usize, u32, MachineId)>,
    pub reply_custody_entry: Option<Vec<u8>>,
    pub reply_issuers: Vec<PreExtractedReplyIssuer>,
    pub has_sources: bool,
}

impl PreExtractedActivation {
    pub fn storage(&self, argument: u32) -> Option<TerminalActivationStorage> {
        let pos = self.storages.partition_point(|&(arg, _)| arg < argument);
        self.storages
            .get(pos)
            .filter(|&&(arg, _)| arg == argument)
            .map(|&(_, plan)| plan)
    }

    pub fn lease_mode_name(&self, argument: u32) -> Option<&'static str> {
        let pos = self.lease_modes.partition_point(|&(arg, _)| arg < argument);
        self.lease_modes
            .get(pos)
            .filter(|&&(arg, _)| arg == argument)
            .map(|&(_, mode)| mode)
    }

    pub fn worker_for(&self, app_index: usize, worker_arg: u32) -> Option<MachineId> {
        let pos = self
            .app_workers
            .partition_point(|&(idx, arg, _)| (idx, arg) < (app_index, worker_arg));
        self.app_workers
            .get(pos)
            .filter(|&&(idx, arg, _)| idx == app_index && arg == worker_arg)
            .map(|&(_, _, machine_id)| machine_id)
    }
}

pub struct PreExtractedLifecycleFixedLayout {
    pub target: terminal_psi::TargetLayoutInput,
    pub policy_identity: Box<str>,
    pub plan_identity: Box<str>,
    pub byte_size: u64,
    pub byte_alignment: u64,
    pub field_storages: Vec<(u32, semantic_vocabulary::AuthoredFieldStorage)>,
}

pub struct PreExtractedViews {
    pub machine_parameters: IdTable<MachineId, Vec<(Box<str>, bool, bool)>>,
    pub lifecycle_profile_supplies: Vec<Result<Vec<BoundaryMachineId>, &'static str>>,
    pub lifecycle_fixed_layouts: Vec<Vec<PreExtractedLifecycleFixedLayout>>,
}

pub struct PrivateDestination {
    pub declaration: String,
    pub callback: String,
    pub requirement: String,
    pub placements: Vec<layout_plans::LayoutPlacementReport>,
}

pub struct PreExtractedLayoutApplication {
    pub destinations: Vec<Vec<PrivateDestination>>,
    pub policy_name: Box<str>,
    pub plan_name: Box<str>,
    pub target_inputs: Vec<terminal_psi::TargetLayoutInput>,
    pub realizations: Vec<terminal_psi::TargetLayoutRealization>,
}

pub struct PreExtractedMachineEnvelopeMeta {
    pub eligible_private_decl: bool,
    pub open_conformance_error: bool,
    pub infer_entries: bool,
    pub infer_parameters: bool,
    pub authored_invocations: Option<Checked<Vec<terminal_psi::TerminalCallableInvocation>>>,
}

pub struct PreExtractedServiceDecl {
    pub name: Box<str>,
    pub revision_opt: Option<[u8; 32]>,
    pub parents: Vec<ServiceId>,
    pub parent_names: Vec<Box<str>>,
    pub package_owner: Option<PackageKeyIdentity>,
    pub core_revision: Option<[u8; 32]>,
    pub build_companion: bool,
}

pub struct PreExtractedProviderRoots {
    pub has_entry_specialization: bool,
    pub extra_root_machines: Vec<(u32, MachineId)>,
    pub policy_machines: Vec<(u32, MachineId, Option<CallingOrigin>)>,
    pub machine_sources: IdTable<MachineId, Option<SourceId>>,
    pub boundary_sources: Vec<(BoundaryMachineId, SourceId)>,
    pub conformance_members: Vec<SideTableLoweredConformanceMember>,
    pub specialized_boundary_operands: Vec<(
        BoundaryMachineId,
        Vec<(semantic_vocabulary::CallingOperandKind, Arc<str>)>,
    )>,
    pub native_callbacks: Vec<LoweredNativeCallback>,
    pub private_helpers: Vec<MachineId>,
    pub indexed_helpers: Vec<IndexedHelper>,
}

pub struct CallbackPlan {
    pub owner_machine: MachineId,
    pub parameters: Arc<[Option<MachineId>]>,
}

pub struct OwnedProviderPolicyMethod {
    pub boundary_id: Option<BoundaryMachineId>,
    pub requirement_owner: Arc<str>,
    pub requirement_name: Arc<str>,
    pub physical_entry: Option<PhysicalEntry>,
}

pub struct OwnedProviderPolicySelection {
    pub calling_origin: Option<CallingOrigin>,
    pub composition_mode: semantic_vocabulary::source_selections::CompositionMode,
    pub schema_name: Arc<str>,
    pub schema_application: Option<Arc<str>>,
    pub package: Option<PackageKeyIdentity>,
    pub calling_policy: Option<MachineId>,
    pub selected: bool,
    pub exported: bool,
    pub methods: Vec<OwnedProviderPolicyMethod>,
}

pub struct PreExtractedNativeCallback {
    pub callback: LoweredNativeCallback,
    pub conformance_symbol_id: u32,
    pub provider_name: Box<str>,
    pub package: Option<PackageKeyIdentity>,
}

pub struct PreExtractedStaticCallbackBound {
    pub owner_machine: MachineId,
    pub owner_span: source_text::SourceSpan,
    pub owner_name: Box<str>,
    pub param_name: Box<str>,
    pub param_index: u32,
    pub callee: MachineId,
    pub service_reach_closed: bool,
    pub suspends: bool,
    pub blocks: bool,
    pub terminates_guarantee: bool,
    pub queue_conformance: bool,
}

pub enum PreExtractedCallbackParameter {
    Type,
    Machine {
        callee: MachineId,
        bound_suspends_blocks: Option<(bool, bool)>,
    },
}

pub struct PreExtractedCallbackPlan {
    pub owner_machine: MachineId,
    pub machine_name: Box<str>,
    pub type_args_end: Option<usize>,
    pub parameters: Vec<PreExtractedCallbackParameter>,
}

pub struct PreExtractedBoundarySlotSpec {
    pub machine_id: MachineId,
    pub template_name: Box<str>,
    pub parameter_kinds: Vec<u8>,
    pub telescope: Vec<ClosedReachParameter>,
}

pub struct WasmProviderMember {
    pub requirement: BoundaryMachineId,
    pub implementation: BoundaryMachineId,
    pub operation: WasmOperation,
    pub symbol: u32,
    pub selection: usize,
    pub method: usize,
    pub member: Arc<str>,
}

pub struct PreExtractedPostStorageSources {
    pub native_callbacks: Vec<PreExtractedNativeCallback>,
    pub candidate_static_callback_bounds: Vec<(MachineId, Vec<PreExtractedStaticCallbackBound>)>,
    pub always_static_callback_bounds: Vec<PreExtractedStaticCallbackBound>,
    pub candidate_callback_plans: Vec<(MachineId, PreExtractedCallbackPlan)>,
    pub boundary_slot_specs: Vec<PreExtractedBoundarySlotSpec>,
}

pub struct PreExtractedPostStorage {
    pub policy_selections: Vec<OwnedProviderPolicySelection>,
    pub native_boundaries: Vec<BoundaryMachineId>,
    pub wasm_members: Vec<WasmProviderMember>,
    pub provider_selections: Vec<ExtractedProviderSelection>,
    pub native_callbacks: Vec<PreExtractedNativeCallback>,
    pub static_callback_bounds: Vec<PreExtractedStaticCallbackBound>,
    pub callback_plans: VecDeque<PreExtractedCallbackPlan>,
    pub callback_slot_ends: Vec<(MachineId, usize)>,
    pub callback_dependencies: CallbackDependencies,
    pub boundary_slot_specs: Vec<PreExtractedBoundarySlotSpec>,
}

pub struct InterruptHelper {
    pub selected: MachineId,
    pub requirement: Arc<str>,
    pub owner: Arc<str>,
}

pub struct InterruptSelection {
    pub boundary: BoundaryMachineId,
    pub helpers: Vec<InterruptHelper>,
    pub recovery_record: Option<StructuralTypeId>,
}

pub struct InterruptRegistrar {
    pub owner: Arc<str>,
    pub handlers: Vec<(LoweredNativeCallback, bool)>,
}

#[derive(Default)]
pub struct InterruptSources {
    pub selections: Vec<InterruptSelection>,
    pub owners: Vec<(MachineId, BoundaryMachineId)>,
    pub registrars: Vec<(BoundaryMachineId, Result<InterruptRegistrar, &'static str>)>,
    pub completions: Vec<(MachineId, bool)>,
}

pub struct PreExtractedPostElaboration {
    pub interrupts: InterruptSources,
    pub activation: PreExtractedActivation,
    pub task_runtime_workers: Vec<(BoundaryMachineId, MachineId)>,
    pub delegated_boundary_workers: Vec<Vec<Option<MachineId>>>,
    pub layout_applications: Vec<Option<PreExtractedLayoutApplication>>,
    pub record_spans: Vec<(StructuralTypeId, source_text::SourceSpan)>,
    pub build_record_names: Vec<(StructuralTypeId, Box<str>)>,
    pub inferred_service_machines: IdSet<MachineId>,
    pub machine_envelopes_meta: IdTable<MachineId, PreExtractedMachineEnvelopeMeta>,
    pub callback_plan_candidates: Vec<CallbackPlan>,
    pub service_decls: Vec<Option<PreExtractedServiceDecl>>,
    pub conformers: Vec<PreExtractedConformer>,
    pub views: PreExtractedViews,
    pub provider_roots: PreExtractedProviderRoots,
    pub post_storage_sources: PreExtractedPostStorageSources,
}

/// Completed finished-storage outputs for one closed prelude machine.
#[derive(Debug)]
pub struct FinishedPreludeEntry {
    pub machine: TerminalMachine,
    pub tables: MachineTables,
    pub sources: MachineSources,
    pub data_requires_origins: Arc<[(MachineId, OperationId, u32, u32)]>,
    pub semantics: Option<terminal_semantics::BorrowedStorageMachineSemantics>,
}

/// Frozen elaboration + finished-storage payload for a closed immutable prelude
/// tail range (`first_machine_id..=last_machine_id`).
#[derive(Debug)]
pub struct FrozenTailElaboration {
    pub first_machine_id: MachineId,
    pub last_machine_id: MachineId,
    pub pre_identities: TerminalIdentityTable,
    pub added_identities: Arc<[Arc<str>]>,
    pub entries: Arc<[FinishedPreludeEntry]>,
}

/// Frontend-free captured frozen tail returned from `finish_lowered_side_table_compilation`
/// so the caller can commit it into its frontend `BuildPreludeDeclarations` snapshot.
pub struct CapturedFrozenTail {
    pub first_machine_id: MachineId,
    pub last_machine_id: MachineId,
    pub names: Vec<MachineNames>,
    pub calls: Vec<SideTableCallSite>,
    pub elaboration: Arc<FrozenTailElaboration>,
}

/// Pending tail range + pre-storage captured metadata held inside `LoweredSideTableBodies`.
pub struct OwnedFrozenTailCommit {
    pub first_machine_id: MachineId,
    pub last_machine_id: MachineId,
    pub tail_names: Vec<MachineNames>,
    pub tail_calls: Vec<SideTableCallSite>,
    pub pre_identities: TerminalIdentityTable,
    pub added_identities: Vec<Arc<str>>,
}

/// Owned post-extraction state of `SideTableContext` with zero borrows into
/// frozen syntax or Stages 02–04 side-tables and zero frontend types.
pub struct DetachedSideTableContext {
    pub checked_numeric: Vec<CheckedNumericImplementation>,
    pub callback_bound_violations: Vec<(MachineId, Option<source_text::SourceSpan>, Arc<str>)>,
    pub boundary_display_names: Vec<(BoundaryMachineId, Arc<str>)>,
    pub finite_contracts: Vec<(StructuralTypeId, u64, CallableContractId)>,
    pub layout_storage_records: Vec<LoweredLayoutStorageRecord>,
    pub indexed: IndexedDeclarations,
    pub callback_dependencies: CallbackDependencies,
    pub symbol_to_machine: FlatFnvMap<u32, MachineId>,
    pub symbol_to_boundary: FlatFnvMap<u32, BoundaryMachineId>,
    pub lowered_requirements: Vec<LoweredRequirement>,
    pub build_requests: Vec<(
        BoundaryMachineId,
        u32,
        terminal_check_tables::program::BuildRequestOperation,
    )>,
    pub build_protocols: Vec<(
        BoundaryMachineId,
        terminal_check_tables::program::BuildProtocolOperation,
    )>,
    pub build_selections: Vec<terminal_check_tables::program::LoweredBuildSelection>,
    pub callables: CallableNamespace,
    pub numeric_boundaries: Vec<(
        BoundaryMachineId,
        language_core::float_operations::FloatDeclaration,
    )>,
    pub boundaries: BoundaryNamespace,
    pub spec_to_machine: Vec<Option<MachineId>>,
    pub nominal: Vec<NominalApplication>,
    pub scalar_applications: Vec<ScalarApplication>,
    pub clause_calls: Vec<(MachineId, terminal_check_tables::program::ClauseCall)>,
    pub layout_observations: Vec<ScalarAppEntry>,
    pub views: Vec<ReadAccessView>,
    pub access_lifecycles: Vec<ReadAccessLifecycle>,
    pub record_metadata: IdTable<StructuralTypeId, LoweredRecordMetadata>,
    pub records: IdTable<StructuralTypeId, RecordType>,
    pub data_type_requires_origins: Vec<(StructuralTypeId, Vec<Option<usize>>)>,
    pub package_schemas: Vec<terminal_psi::TerminalPackageSchema>,
    pub opaque_representations: Vec<(
        StructuralTypeId,
        StructuralTypeId,
        application_identity::opaque_representations::SelectedOpaqueApplication,
    )>,
    pub field_openings: FieldOpenings,
    pub planned_machine_ids: Vec<MachineId>,
    pub erased_private_machines: Vec<u32>,
    pub service_aliases: Vec<(u32, ServiceId)>,
    pub service_owners: Vec<Option<u32>>,
    pub activation_applications: Vec<(BoundaryMachineId, ActivationApplicationArgs)>,
    pub delegated_boundaries: Vec<DelegatedBoundaryRecord>,
    pub disambiguated_boundaries: Vec<(BoundaryMachineId, Arc<str>)>,
    pub specialized_boundary_methods: Vec<DetachedSpecializedBoundaryMethod>,
    pub theorem_parameters: Vec<terminal_psi::TheoremParameter>,
}

impl DetachedSideTableContext {
    pub fn boundary_for_symbol(&self, symbol_id: u32) -> Option<BoundaryMachineId> {
        self.symbol_to_boundary.get(symbol_id).copied()
    }

    pub fn machine_for_symbol(&self, symbol_id: u32) -> Option<MachineId> {
        self.symbol_to_machine.get(symbol_id).copied()
    }

    pub fn populate_elaboration_boundary_diagnostics(&self, elaboration: &mut Elaboration) {
        elaboration.callback_bound_violations = self
            .callback_bound_violations
            .iter()
            .map(|(machine, span, message)| (*machine, *span, Box::from(message.as_ref())))
            .collect();
        elaboration.boundary_display_names = self
            .boundary_display_names
            .iter()
            .map(|(id, name)| (*id, Box::from(name.as_ref())))
            .collect();
        elaboration
            .boundary_display_names
            .sort_unstable_by_key(|(id, _)| *id);
    }
}

/// Frontend-borrow-free handoff between body extraction (`prepared-typed-trees-to-chi`)
/// and canonical `TerminalModule` / `CheckTables` elaboration (`chi-to-lowered-program`).
pub struct ExtractedSideTableBodies {
    pub context: DetachedSideTableContext,
    pub pre_extracted: PreExtractedPostElaboration,
    pub has_prelude_snapshot: bool,
    pub bodies: IdTable<MachineId, Body>,
    pub signatures: IdTable<MachineId, Signature>,
    pub declarations: Vec<PlannedDeclaration>,
    pub binder_crash_relaxations: IdTable<MachineId, [bool; 2]>,
    pub record_declarations: Vec<RecordDeclarationIdentity>,
    pub projected_record_invocations: Vec<(
        MachineId,
        Checked<Vec<terminal_psi::TerminalCallableInvocation>>,
    )>,
    pub written_callback_binders: Vec<(MachineId, Arc<[u32]>)>,
    pub names: terminal_check_tables::CheckingRows<MachineId, MachineNames>,
    pub domains: Vec<IssuedDomain>,
    pub mathematics: MathematicalSignature,
    pub wasm_members: Vec<WasmProviderMember>,
    pub provider_selections: Vec<ExtractedProviderSelection>,
    pub native_selected_requirements: Vec<BoundaryRequirementKey>,
    pub collected_calls: Vec<SideTableCallSite>,
    pub scratch_stats: SideTableScratchStats,
    pub program_entry_present: bool,
    pub entry: MachineId,
    pub publication: terminal_codec::TerminalPublication,
    pub frozen_tail_hit: Option<Arc<FrozenTailElaboration>>,
    pub pending_tail_range: Option<(MachineId, MachineId)>,
    pub captured_tail_names: Vec<MachineNames>,
    pub captured_tail_calls: Vec<SideTableCallSite>,
}

impl ExtractedSideTableBodies {
    pub fn service_for_symbol(&self, symbol_raw: u32) -> Option<ServiceId> {
        if let Some((_, service_id)) = self
            .context
            .service_aliases
            .iter()
            .find(|(alias, _)| *alias == symbol_raw)
        {
            return Some(*service_id);
        }
        let index = self
            .context
            .service_owners
            .iter()
            .position(|owner| *owner == Some(symbol_raw))?;
        ServiceId::new(index as u64 + 1)
    }

    pub fn service_owners(&self) -> &[Option<u32>] {
        &self.context.service_owners
    }

    pub fn machine_for_symbol(&self, symbol_id: u32) -> Option<MachineId> {
        let mut targets = self
            .pre_extracted
            .provider_roots
            .extra_root_machines
            .iter()
            .filter_map(|&(symbol, machine_id)| (symbol == symbol_id).then_some(machine_id));
        let selected = targets.next()?;
        targets.all(|other| other == selected).then_some(selected)
    }
}

/// A private helper with erased indexed arguments is internal to the checked
/// implementation. Review every closed instance, including those reached only
/// through calls. An unused template has no executable instance.
pub struct IndexedHelper {
    pub symbol: u32,
    pub instances: Vec<MachineId>,
    pub member_instances: Vec<(usize, MachineId)>,
}

/// A plan and the helper machines it invokes may come from different packages.
/// Keep their declaration origins until the proof scope has been published.
pub struct SideTableLoweredRoots {
    pub private_helpers: Vec<MachineId>,
    pub indexed_helpers: Vec<IndexedHelper>,
    pub erased_private_machines: Vec<u32>,
    pub specializations: Vec<Option<MachineId>>,
    pub service_aliases: Vec<(u32, ServiceId)>,
    pub service_owners: Vec<Option<u32>>,
    pub machines: Vec<(u32, MachineId)>,
    pub policy_machines: Vec<(u32, MachineId, Option<CallingOrigin>)>,
    pub machine_sources: IdTable<MachineId, Option<SourceId>>,
    pub boundary_sources: Vec<(BoundaryMachineId, SourceId)>,
    pub specialized_boundary_operands: Vec<(
        BoundaryMachineId,
        Vec<(semantic_vocabulary::CallingOperandKind, Arc<str>)>,
    )>,
    pub native_callbacks: Vec<LoweredNativeCallback>,
    pub specialized_boundary_methods: Vec<DetachedSpecializedBoundaryMethod>,
}

impl SideTableLoweredRoots {
    /// The implicit free machine anchors lowering diagnostics only. Review
    /// checks all declarations without installing an executable entry.
    pub fn prepare_inventory(&mut self, elaboration: &mut Elaboration) {
        elaboration.purpose = terminal_check_tables::program::PublicationPurpose::PackageReview;
        elaboration.clear_program_entry();
        elaboration.private_helpers = std::mem::take(&mut self.private_helpers);
    }

    /// A generic adapter has one entry per concrete test in the same module.
    pub fn machine_for_spec_index(&self, zero_based_spec_index: usize) -> Option<MachineId> {
        self.specializations
            .get(zero_based_spec_index)
            .copied()
            .flatten()
    }

    pub fn service_owners(&self) -> &[Option<u32>] {
        &self.service_owners
    }

    pub fn service_for_symbol(&self, owner_raw: u32) -> Option<ServiceId> {
        if let Some((_, id)) = self
            .service_aliases
            .iter()
            .find(|(alias, _)| *alias == owner_raw)
        {
            return Some(*id);
        }
        let index = self
            .service_owners
            .iter()
            .position(|candidate| *candidate == Some(owner_raw))?;
        ServiceId::new(index as u64 + 1)
    }

    pub fn specialized_boundary_operands(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<&[(semantic_vocabulary::CallingOperandKind, Arc<str>)]> {
        self.specialized_boundary_operands
            .iter()
            .find_map(|(id, operands)| (*id == boundary).then_some(operands.as_slice()))
    }

    pub fn native_callbacks(&self) -> &[LoweredNativeCallback] {
        &self.native_callbacks
    }

    pub fn native_callbacks_for_registrar(
        &self,
        boundary: BoundaryMachineId,
    ) -> Vec<&LoweredNativeCallback> {
        self.native_callbacks
            .iter()
            .filter(|callback| callback.registrar_boundary == boundary)
            .collect()
    }

    pub fn into_review_bindings(
        self,
    ) -> (
        Vec<(u32, MachineId)>,
        Vec<IndexedHelper>,
        Vec<u32>,
        Vec<Option<u32>>,
    ) {
        (
            self.machines,
            self.indexed_helpers,
            self.erased_private_machines,
            self.service_owners,
        )
    }

    pub fn machine_for_symbol(&self, symbol: u32) -> Option<MachineId> {
        let mut targets = self
            .machines
            .iter()
            .filter_map(|&(candidate, machine)| (candidate == symbol).then_some(machine));
        let selected = targets.next()?;
        targets.all(|other| other == selected).then_some(selected)
    }

    pub fn application_ordinal(
        &self,
        requirement: BoundaryRequirementKey,
        boundary: BoundaryMachineId,
    ) -> Option<usize> {
        let index = self
            .specialized_boundary_methods
            .iter()
            .position(|row| row.boundary_id == boundary)?;
        self.specialized_boundary_methods[..index]
            .iter()
            .any(|row| row.requirement == requirement)
            .then_some(index + 1)
    }

    pub fn policy_machine_for_trait(&self, owner_trait_symbol: u32) -> Option<MachineId> {
        self.policy_machines
            .iter()
            .find_map(|&(owner, machine, _)| (owner == owner_trait_symbol).then_some(machine))
    }

    pub fn boundary_source(&self, boundary: BoundaryMachineId) -> Option<SourceId> {
        self.boundary_sources
            .iter()
            .find_map(|&(id, source)| (id == boundary).then_some(source))
    }
}

/// Frontend-free handoff holding lowered machine bodies and pre-extracted
/// post-storage metadata with zero borrows of frozen syntax or Stages 02–04
/// side-tables.
pub struct LoweredSideTableBodies {
    pub entry: MachineId,
    pub has_entry_specialization: bool,
    pub publication: terminal_codec::TerminalPublication,
    pub elaboration: Elaboration,
    pub mathematics: MathematicalSignature,
    pub extra_roots: SideTableLoweredRoots,
    pub requirements: Vec<LoweredRequirement>,
    pub calls: Vec<SideTableCallSite>,
    pub scratch_stats: SideTableScratchStats,
    pub post_storage: PreExtractedPostStorage,
    pub frozen_tail_hit: Option<Arc<FrozenTailElaboration>>,
    pub frozen_tail_commit: Option<OwnedFrozenTailCommit>,
}

impl LoweredSideTableBodies {
    pub fn extra_roots(&self) -> &SideTableLoweredRoots {
        &self.extra_roots
    }
}

/// Complete output of side-table lowering.
pub struct SideTableLoweredOutput {
    pub elaboration: Elaboration,
    pub mathematics: MathematicalSignature,
    pub extra_roots: SideTableLoweredRoots,
    pub requirements: Vec<LoweredRequirement>,
    pub calls: Vec<SideTableCallSite>,
    pub scratch_stats: SideTableScratchStats,
    pub captured_frozen_tail: Option<CapturedFrozenTail>,
}

/// Frontend-free declaration-form extraction payload lowered by `chi-to-lowered-program`
/// into `terminal_check_tables::compilation::GenericForms`.
pub enum ExtractedDeclarationForm {
    /// Pre-determined refusal or already-assembled `GenericForms`.
    Ready(terminal_check_tables::compilation::GenericForms),
    /// Single-form or multi-machine open checking form extracted from frontend syntax.
    Program(Box<ExtractedDeclarationFormProgram>),
}

/// One extracted declaration checking form ready for `chi-to-lowered-program`.
pub struct ExtractedDeclarationFormProgram {
    pub template: symbols::SymbolHandle,
    pub name: Box<str>,
    pub entry_id: MachineId,
    pub entry: Option<MachineId>,
    pub bodies: IdTable<MachineId, Body>,
    pub signatures: IdTable<MachineId, Signature>,
    pub declarations: Vec<PlannedDeclaration>,
    pub domains: Vec<ScalarApplication>,
    pub records: Option<IdTable<StructuralTypeId, RecordType>>,
    pub requirements: Vec<MachineId>,
    pub callables: Option<CallableNamespace>,
    pub nominal: Vec<NominalApplication>,
    pub layout_observations: Vec<ScalarAppEntry>,
    pub publish_layout_observations: bool,
    pub attach_single_declaration: Option<(Box<str>, Box<str>)>,
    pub callback_invocations_override: Option<Vec<terminal_psi::TerminalCallableInvocation>>,
    pub service_names: Vec<(ServiceId, Box<str>)>,
    pub applied_operations: Vec<terminal_check_tables::AppliedOperation>,
    pub populate_open_template_envelopes: bool,
    pub value_parameters: Option<IdTable<MachineId, usize>>,
    pub names: terminal_check_tables::CheckingRows<MachineId, MachineNames>,
    pub clause_calls: Vec<(MachineId, terminal_check_tables::program::ClauseCall)>,
    pub callback_bound_violations: Vec<(MachineId, Option<source_text::SourceSpan>, Arc<str>)>,
    pub boundary_display_names: Vec<(BoundaryMachineId, Arc<str>)>,
    pub propagate_errors: bool,
}

/// Supported primitive integer/address scalar for physical entry arrivals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhysicalArrivalScalar {
    Address,
    I32,
    I64,
    U32,
    U64,
}

/// Physical calling-ABI storage derived from a boundary declaration's Stage 03
/// type when no provider-synthesized `BoundaryMachineDeclaration` supplies a
/// full structural signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhysicalArrivalStorage {
    /// Direct integer/address primitive (`address`, `i32`, `i64`, `u32`, `u64`).
    Scalar(PhysicalArrivalScalar),
    /// Single-runtime-field transparent wrapper (e.g. `EfiImageHandle { raw: address }`)
    /// carrying a supported integer/address scalar without altering surface formatting.
    TransparentScalar(PhysicalArrivalScalar),
    /// Thin pointer reference (`@T` where `T` is not a slice), passed as an address word.
    ThinReference(terminal_psi::StructuralAccess),
    /// Non-scalar physical type that requires a provider-synthesized boundary ABI.
    Unsupported,
}

/// The published type spelling and its physical calling-ABI storage classification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhysicalEntryType {
    pub name: String,
    pub storage: PhysicalArrivalStorage,
}

impl PhysicalEntryType {
    pub fn scalar(name: impl Into<String>, scalar: PhysicalArrivalScalar) -> Self {
        Self {
            name: name.into(),
            storage: PhysicalArrivalStorage::Scalar(scalar),
        }
    }
}

/// Target entry-contract metadata attached to a side-table [`Elaboration`] so
/// `TerminalModule::program_entry_contract`, `TerminalModule::service_schema`,
/// and `CallingPolicyRequest` resolve the bound entry schema and target calling
/// policy without reopening frontend tables.
pub struct SideTableEntryContractInput<'a> {
    pub calling_origin: Option<CallingOrigin>,
    pub target_name: &'a str,
    pub entry_machine: Option<MachineId>,
    pub boundary_schema: &'a str,
    pub entry_schema: semantic_vocabulary::ProgramEntrySchema,
    pub semantic_arrival_requirement: &'a str,
    pub physical_arrival_requirement: Option<&'a str>,
    pub physical_parameters: &'a [PhysicalEntryType],
    pub physical_result: Option<&'a PhysicalEntryType>,
    pub physical_source_digest: [u8; 32],
    pub policy_machine: Option<MachineId>,
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
}

impl SideTableEntryContractInput<'_> {
    /// Keep the authenticated declaration distinct from its source-facing application.
    pub fn schema_identity(&self) -> String {
        use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
        match self.custody {
            DeclarationCustody::ToolchainContract => {
                format!("toolchain-contract::{}", self.boundary_schema)
            }
            DeclarationCustody::Package(owner) => {
                application_identity::type_identity::package_declaration_identity(
                    owner,
                    self.boundary_schema,
                )
            }
            DeclarationCustody::Toolchain
            | DeclarationCustody::UnownedUser
            | DeclarationCustody::Missing => self.boundary_schema.to_owned(),
        }
    }
}

/// One declared method coordinate inside a [`BoundaryServiceFact`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeMethodDeclaration {
    pub signature_index: u32,
    pub signature_generation: u32,
    pub path: Arc<str>,
}

/// Complete boundary service surface and commitment built once from a boundary
/// trait declaration and consumed frontend-free by `chi-to-lowered-program`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryServiceFact {
    pub declaring_package: Option<PackageKeyIdentity>,
    pub owner_symbol: u32,
    pub methods: Vec<NativeMethodDeclaration>,
    pub surface: Arc<service_surface::ServiceSurface>,
    pub commitment: [u8; 32],
}

pub fn complete_receiver(
    mut surface: service_surface::ServiceSurface,
) -> Result<service_surface::ServiceSurface, &'static str> {
    let trait_name = surface.trait_name;
    let trait_name_text = surface.identity_text(trait_name).to_owned();
    let mut requirement_identities = surface
        .methods
        .iter()
        .map(|method| method.requirement_identity)
        .collect::<Vec<_>>();
    requirement_identities.sort_unstable_by(|left, right| {
        surface
            .identity_text(*left)
            .cmp(surface.identity_text(*right))
    });
    requirement_identities.dedup();
    surface
        .receiver_applications
        .push(service_surface::ServiceReceiverApplication {
            application: trait_name,
            trait_name,
            trait_package_identity: surface.trait_package_identity,
            argument_identities: Vec::new(),
            lifetime_argument_identities: Vec::new(),
            requirement_identities,
        });
    let mut parent_owners: Vec<Box<str>> = surface
        .methods
        .iter()
        .filter(|method| *method.requirement_owner != *trait_name_text)
        .map(|method| method.requirement_owner.clone())
        .collect();
    parent_owners.sort_unstable();
    parent_owners.dedup();
    for owner in parent_owners {
        let mut parent_reqs: Vec<_> = surface
            .methods
            .iter()
            .filter(|method| method.requirement_owner == owner)
            .map(|method| method.requirement_identity)
            .collect();
        parent_reqs.sort_unstable_by(|left, right| {
            surface
                .identity_text(*left)
                .cmp(surface.identity_text(*right))
        });
        parent_reqs.dedup();
        let owner_id = surface.identities.intern(&owner);
        surface
            .receiver_applications
            .push(service_surface::ServiceReceiverApplication {
                application: owner_id,
                trait_name: owner_id,
                trait_package_identity: surface.trait_package_identity,
                argument_identities: Vec::new(),
                lifetime_argument_identities: Vec::new(),
                requirement_identities: parent_reqs,
            });
    }
    surface.validate_receiver_applications()?;
    Ok(surface)
}

impl BoundaryServiceFact {
    pub fn from_parts(
        declaring_package: Option<PackageKeyIdentity>,
        owner_symbol: u32,
        methods: Vec<NativeMethodDeclaration>,
        surface: service_surface::ServiceSurface,
    ) -> Result<Self, &'static str> {
        let commitment = surface.declaration_commitment();
        if commitment == [0; 32] {
            return Err("empty native service commitment");
        }
        Ok(Self {
            declaring_package,
            owner_symbol,
            methods,
            surface: Arc::new(surface),
            commitment,
        })
    }

    pub fn name(&self) -> &str {
        self.surface.identity_text(self.surface.trait_name)
    }

    pub fn commitment(&self) -> [u8; 32] {
        self.commitment
    }

    pub fn method_index(&self, requirement: BoundaryRequirementKey) -> Option<usize> {
        if requirement.owner_symbol != self.owner_symbol {
            return None;
        }
        self.methods.iter().position(|method| {
            method.signature_index == requirement.signature_index
                && method.signature_generation == requirement.signature_generation
        })
    }

    pub fn with_applications(
        &self,
        applications: &[(BoundaryRequirementKey, String)],
    ) -> Result<Self, &'static str> {
        let mut surface = self.surface.as_ref().clone();
        for (requirement, application) in applications {
            let position = self
                .method_index(*requirement)
                .ok_or("native binding lost its requirement declaration")?;
            let method = surface
                .methods
                .get_mut(position)
                .ok_or("missing selected method")?;
            method.requirement_identity = surface.identities.intern(application);
        }
        surface.receiver_applications.clear();
        let surface = Arc::new(complete_receiver(surface)?);
        let commitment = surface.declaration_commitment();
        if commitment == [0; 32] {
            return Err("empty native service commitment");
        }
        Ok(Self {
            surface,
            commitment,
            ..self.clone()
        })
    }

    pub fn method(
        &self,
        requirement: BoundaryRequirementKey,
    ) -> Option<&service_surface::ServiceMethod> {
        self.surface.methods.get(self.method_index(requirement)?)
    }

    pub fn identity(&self, requirement: BoundaryRequirementKey) -> Option<&str> {
        let method = self.method(requirement)?;
        Some(self.surface.identity_text(method.requirement_identity))
    }
}

/// Frontend-free calling-policy attachment info for one native service input.
#[derive(Clone, Debug)]
pub struct NativeServicePolicyAttach {
    pub policy_member_symbol: u32,
    pub origin: Option<CallingOrigin>,
}

/// Frontend-free native service input for `chi_to_lowered_program::attach_native_services`.
pub struct NativeServiceAttachInput<'source> {
    pub service: &'source BoundaryServiceFact,
    pub selected: Vec<BoundaryRequirementKey>,
    pub policy: Option<NativeServicePolicyAttach>,
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
}
