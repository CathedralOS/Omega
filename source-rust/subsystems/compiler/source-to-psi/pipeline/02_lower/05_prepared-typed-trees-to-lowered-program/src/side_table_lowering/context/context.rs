// Shared lowering context for Stage 05 additive side-table lowering, spanning
// frozen `SyntaxTrees` and the Stage 02–04 side-tables (`ResolvedSideTable`,
// `TypedSideTable`, `PreparedSideTable`). We store every symbol, type,
// specialization, record, boundary, and callable lookup in flat dense `Vec`s
// (indexed by 1-based `u32` IDs), CSR pools (`CaseFieldNames`,
// `DataInstanceTable`, `NominalIndexTable`), segmented stacks
// (`ActiveLayoutStack`, `OuterSpecTypeArgsStack`), and `FlatFnvMap` tables so
// lookups avoid `HashMap`/`BTreeMap` overhead and nested heap allocations.
//
// Scope boundary: this module owns module-wide declaration, type, boundary,
// and callable materialization state. Per-machine slot scopes and reusable
// lowering scratch buffers live in `bodies::BodyLoweringScratch`.

mod boundaries_and_interning;
mod domains_and_queries;
mod records;
mod services_and_symbols;
mod type_lowering;

use arena::{FlatFnvMap, IdTable, fnv1a_hash_bytes, fnv1a_mix_u32, fnv1a_mix_u64};
use prepared_source::side_table::{
    PreparedCallTarget, PreparedConstValue, PreparedSideTable, SpecId,
};
use semantic_vocabulary::{
    BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, ByteSequencePredicateSet,
    CallableContractId, IeeeFloatFormat, IntegerSign, IntegerType, MachineDescriptorId, MachineId,
    ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::expression::ExpressionHandle;
use syntax_trees::item::{
    ConformanceMember, DataDefinition, DataMember, DomainDefinition, Item, ItemHandle, Machine,
    StateSignatureHandle,
};
use syntax_trees::statement::StatementHandle;
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_check_tables::Checked;
use terminal_check_tables::program::BuildRequestOperation;
use terminal_psi::{ArrayExtent, ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity};
use typed_trees::side_table::{FixedArrayExtent, TypeId, TypeKind, TypedSideTable};

use crate::Unserved;
use crate::body::{
    Borrowed, BorrowedReferent, CaseType, Ceiling, CrashCeiling, OperationalCeilings, Policy,
    Qualification, RecordField, RecordType, Regions, Signature, StorageShape, Termination,
    ValueType, source_multiplicity,
};
use crate::callables::{CallableContract, CallableNamespace, MachineSelection};
use crate::declare::BoundaryDeclarationSource;
use crate::declare::boundaries::{BoundaryNamespace, BoundarySource};
use crate::declare::boundary_sources::BoundaryOrigin;
use crate::publication::reach::SourceEnvelope;

/// Services are published by identity, callbacks by runtime argument position.
#[derive(Default)]
pub(super) struct AuthoredInvocations {
    pub services: Vec<semantic_vocabulary::ServiceId>,
    pub parameters: Vec<u32>,
}

/// Call target resolved from Stage 02–04 side-tables.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ResolvedSideTableCall {
    Machine(MachineId),
    Boundary(BoundaryMachineId),
}

/// Root capability binding recorded from `StatementNode::RootBinding`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SideTableRootBinding {
    pub machine: MachineId,
    pub slot_path: std::sync::Arc<str>,
    pub implementation_path: std::sync::Arc<str>,
    pub span: source_text::SourceSpan,
}

/// Flat CSR storage of sum-case payload field names indexed by case ordinal.
#[derive(Debug, Clone, Default)]
pub(crate) struct CaseFieldNames {
    names: Vec<std::sync::Arc<str>>, // Concatenated field names across all cases.
    offsets: Vec<u32>, // Length `case_count + 1` once populated; case `i` owns `offsets[i]..offsets[i + 1]`.
}

impl CaseFieldNames {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn push_field(&mut self, name: impl Into<std::sync::Arc<str>>) {
        if self.offsets.is_empty() {
            self.offsets.push(0);
        }
        self.names.push(name.into());
    }

    pub(crate) fn finish_case(&mut self) {
        if self.offsets.is_empty() {
            self.offsets.push(0);
        }
        let end = u32::try_from(self.names.len()).expect("case field name pool fits in u32");
        self.offsets.push(end);
    }

    pub(crate) fn push_case<S: Into<std::sync::Arc<str>>>(
        &mut self,
        fields: impl IntoIterator<Item = S>,
    ) {
        if self.offsets.is_empty() {
            self.offsets.push(0);
        }
        self.names.extend(fields.into_iter().map(Into::into));
        let end = u32::try_from(self.names.len()).expect("case field name pool fits in u32");
        self.offsets.push(end);
    }

    pub(crate) fn get(&self, case_index: usize) -> Option<&[std::sync::Arc<str>]> {
        let start = *self.offsets.get(case_index)? as usize;
        let end = *self.offsets.get(case_index + 1)? as usize;
        Some(&self.names[start..end])
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &[std::sync::Arc<str>]> {
        let case_count = self.offsets.len().saturating_sub(1);
        (0..case_count).map(|case_index| {
            let start = self.offsets[case_index] as usize;
            let end = self.offsets[case_index + 1] as usize;
            &self.names[start..end]
        })
    }
}

impl std::ops::Index<usize> for CaseFieldNames {
    type Output = [std::sync::Arc<str>];

    fn index(&self, case_index: usize) -> &Self::Output {
        self.get(case_index)
            .expect("case field index out of bounds")
    }
}

/// Metadata for a lowered record or sum declaration, keyed by `StructuralTypeId`.
#[derive(Debug, Clone, Default)]
pub(crate) struct LoweredRecordMetadata {
    pub owner: Option<SymbolId>,
    pub field_names: Vec<std::sync::Arc<str>>,
    pub case_names: Vec<std::sync::Arc<str>>,
    pub case_field_names: CaseFieldNames,
}

/// Where a machine declaration lives in frozen `SyntaxTrees`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum MachineSource {
    /// Top-level or nested `Item::Machine` in `SyntaxTrees::items`.
    Item(ItemHandle),
    /// A default selected by Stage 03 and closed by Stage 04.
    TraitDefault {
        conformance_item: ItemHandle,
        index: usize,
    },
    /// Machine declared inside an `Item::Conformance` block.
    ConformanceMember {
        conformance_item: ItemHandle,
        member_index: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum ServiceArgKey {
    Integer(u64),
    Boolean(bool),
    Symbol(SymbolId),
    Type(u32),
    Applied(SymbolId, std::sync::Arc<[ServiceArgKey]>),
    Qualified(std::sync::Arc<ServiceArgKey>, std::sync::Arc<[u32]>),
    Unresolved(TypeReferenceHandle),
}

impl ServiceArgKey {
    pub(super) fn identity_fragment(&self) -> String {
        match self {
            Self::Integer(value) => format!("i{value}"),
            Self::Boolean(value) => format!("b{value}"),
            Self::Symbol(sym) => format!("s{}", sym.raw()),
            Self::Type(ty) => format!("t{ty}"),
            Self::Applied(sym, args) => {
                let inner = args
                    .iter()
                    .map(Self::identity_fragment)
                    .collect::<Vec<_>>()
                    .join(",");
                format!("s{}<{inner}>", sym.raw())
            }
            Self::Qualified(base, domains) => {
                let doms = domains
                    .iter()
                    .map(|domain| format!("d{domain}"))
                    .collect::<Vec<_>>()
                    .join("&");
                format!("{}[{doms}]", base.identity_fragment())
            }
            Self::Unresolved(handle) => format!("u{handle:?}"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum ServiceKey {
    Declaration(SymbolId),
    Applied(SymbolId, std::sync::Arc<[ServiceArgKey]>),
    Intrinsic(IntrinsicService),
    Unresolved(TypeReferenceHandle),
}

/// A provider assignment keeps the requirement's identity even when the
/// implementation is a differently named machine shared by several providers.
pub(super) struct SelectedProviderMethod {
    pub conformance: SymbolId,
    pub requirement: super::BoundaryRequirement,
    pub implementation: ItemHandle,
    pub explicit: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ScalarAppEntry {
    LayoutObservation(StructuralTypeId, terminal_psi::LayoutMeasurement),
    Evaluate(MachineId),
    UnboundExtent(MachineId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum IntrinsicService {
    MachineControl,
    PortIo,
    InterruptControl,
}

impl IntrinsicService {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::MachineControl => "MachineControl",
            Self::PortIo => "PortIo",
            Self::InterruptControl => "InterruptControl",
        }
    }
}

/// Concrete specialization of a generic `boundary trait` method recorded during Pass 3e.
#[derive(Debug, Clone)]
pub(crate) struct LoweredNativeCallback {
    pub(crate) registrar_boundary: BoundaryMachineId,
    pub(crate) generic_formal_ordinal: u32,
    pub(crate) static_machine_ordinal: u32,
    pub(crate) binder_id: semantic_vocabulary::StaticMachineBinderId,
    pub(crate) native_ordinal: u32,
    pub(crate) inbound_boundary: BoundaryMachineId,
    pub(crate) inbound_trait_symbol: u32,
    pub(crate) inbound_owner_name: std::sync::Arc<str>,
    pub(crate) inbound_method_name: std::sync::Arc<str>,
    pub(crate) body_machine: MachineId,
    pub(crate) body_span: Option<source_text::SourceSpan>,
}

#[derive(Debug, Clone)]
pub(crate) struct SpecializedBoundaryMethod {
    pub requirement: super::BoundaryRequirement,
    pub boundary_id: BoundaryMachineId,
    pub type_args: std::sync::Arc<[u32]>,
    pub type_arg_refs: std::sync::Arc<[TypeReferenceHandle]>,
    pub type_arg_domains: std::sync::Arc<[std::sync::Arc<[u32]>]>,
    pub const_overrides: std::sync::Arc<[(usize, u64)]>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BoundaryCallSiteScope {
    Unspecialized,
    Spec(SpecId),
    SyntheticConformance(usize),
}

/// One authored call expression as one lowered body sees it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BoundaryCallSite {
    scope: BoundaryCallSiteScope,
    expression_slot: u32,
}

impl arena::FnvKey for BoundaryCallSite {
    fn fnv1a_hash(self) -> u64 {
        let (kind, owner): (u32, usize) = match self.scope {
            BoundaryCallSiteScope::Unspecialized => (0, 0),
            BoundaryCallSiteScope::Spec(spec_id) => (1, spec_id.zero_based_index()),
            BoundaryCallSiteScope::SyntheticConformance(index) => (2, index),
        };
        arena::fnv1a_mix_u64((self.expression_slot, kind).fnv1a_hash(), owner as u64)
    }
}

/// The complete arena coordinate of a declaration that owns a machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct DeclarationItem(pub(super) ItemHandle);

impl arena::FnvKey for DeclarationItem {
    fn fnv1a_hash(self) -> u64 {
        (self.0.arena_index(), self.0.generation()).fnv1a_hash()
    }
}

impl BoundaryCallSiteScope {
    pub(crate) fn active_spec(self) -> Option<SpecId> {
        match self {
            Self::Spec(spec_id) => Some(spec_id),
            Self::Unspecialized | Self::SyntheticConformance(_) => None,
        }
    }

    pub(crate) fn sort_key(
        self,
        machine_for_spec: impl Fn(SpecId) -> Option<MachineId>,
    ) -> (u8, u64, usize) {
        match self {
            Self::Unspecialized => (0, 0, 0),
            Self::Spec(spec_id) => (
                1,
                machine_for_spec(spec_id).map_or(u64::MAX, MachineId::get),
                spec_id.zero_based_index(),
            ),
            Self::SyntheticConformance(index) => (2, index as u64, 0),
        }
    }
}

/// Synthetic specialization arguments for a generic Build-selected provider conformance member
/// or a generic `CallingPolicy` conformance `plan` machine.
#[derive(Debug, Clone)]
pub(crate) struct SyntheticConformanceSpec {
    pub type_args: std::sync::Arc<[u32]>,
    pub type_arg_refs: std::sync::Arc<[TypeReferenceHandle]>,
    pub const_overrides: std::sync::Arc<[(usize, u64)]>,
    pub boundary_id: Option<BoundaryMachineId>,
    pub calling_policy_owner_trait: Option<u32>,
    pub symbolic_const_params:
        std::sync::Arc<[(std::sync::Arc<str>, semantic_vocabulary::IntegerType)]>,
}

impl MachineSource {
    pub(super) fn conformance(self) -> Option<ItemHandle> {
        match self {
            Self::Item(_) => None,
            Self::TraitDefault {
                conformance_item, ..
            }
            | Self::ConformanceMember {
                conformance_item, ..
            } => Some(conformance_item),
        }
    }
}

/// A trait signature stores its entry state inline. Adapt its header once
/// per selected declaration, retaining the frozen parameter and body spans.
pub(super) struct TraitDefault {
    pub symbol: u32,
    pub trait_item: ItemHandle,
    pub machine: Machine,
    pub state: syntax_trees::item::State,
}

pub(super) fn trait_defaults(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
) -> Vec<TraitDefault> {
    let mut defaults = Vec::<TraitDefault>::new();
    for call in typed
        .trait_default_calls
        .iter()
        .chain(&typed.inherited_conformance_defaults)
    {
        let symbol = prepared_source::side_table::encode_conformance_method_symbol(
            call.conformance_symbol,
            call.member_index as usize,
        );
        if defaults.iter().any(|entry| entry.symbol == symbol) {
            continue;
        }
        let Some(application) = typed.type_pool.row(call.trait_application) else {
            continue;
        };
        let Some(&trait_item) = syntax.roots.items.iter().find(|&&item| {
            resolved
                .item_symbol(dense_index, item)
                .is_some_and(|id| id.raw() == application.data_first)
        }) else {
            continue;
        };
        let Item::Trait(definition) = syntax.items.item(trait_item) else {
            continue;
        };
        let Some(&handle) = syntax
            .items
            .state_signatures(definition.machines)
            .get(call.signature_index as usize)
        else {
            continue;
        };
        let signature = syntax.items.state_signature(handle);
        let Some(body) = signature.default_body else {
            continue;
        };
        defaults.push(TraitDefault {
            symbol,
            trait_item,
            machine: Machine {
                name: signature.name.clone(),
                default_body_trait: definition.name.clone(),
                is_public: true,
                lifetime_parameters: signature.lifetime_parameters.clone(),
                type_parameters: signature.type_parameters,
                terminates_guarantee: signature.terminates_guarantee,
                service_reach_keyword_source_spans: signature
                    .service_reach_keyword_source_spans
                    .clone(),
                service_reaches: signature.service_reaches,
                service_reach_is_installation_bound: signature.service_reach_is_installation_bound,
                invokes: signature.invokes,
                suspends: signature.suspends,
                blocks: signature.blocks,
                suspend_modality: signature.suspend_modality,
                block_modality: signature.block_modality,
                admitted_same_stack_bytes: signature.admitted_same_stack_bytes,
                assembly_verbatim: body.assembly_verbatim,
                contracts: signature.contracts,
                nested_machines: body.nested_machines,
                ..Machine::default()
            },
            state: syntax_trees::item::State {
                assembly_target_requirement: body.assembly_target_requirement,
                assembly_verbatim: body.assembly_verbatim,
                name: signature.name.clone(),
                parameters: signature.parameters,
                return_type: signature.return_type,
                statements: body.statements,
                ..Default::default()
            },
        });
    }
    defaults
}

/// One specialization/state scheduled for Stage 05 lowering.
#[derive(Debug, Clone, Copy)]
pub(crate) struct LoweredMachinePlan {
    pub machine_id: MachineId,
    pub spec_id: Option<SpecId>,
    pub synthetic_spec: Option<usize>,
    pub source: MachineSource,
    pub state_index: usize,
    pub(super) next_slot_for_source: Option<usize>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum BuiltinGenericSymbolKind {
    Atomic,
    UnsignedWidth,
    SignedWidth,
}

#[derive(Debug, Clone)]
pub(super) enum BoundaryRequireItem {
    Formal(std::sync::Arc<str>),
    Clause(crate::ClauseText),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct ActivationApplicationArgs {
    len: u8,
    args: [u32; 8],
}

impl ActivationApplicationArgs {
    pub(super) fn from_slice(slice: &[u32]) -> Self {
        let mut args = [0u32; 8];
        let copy_len = slice.len().min(args.len());
        args[..copy_len].copy_from_slice(&slice[..copy_len]);
        Self {
            len: copy_len as u8,
            args,
        }
    }

    pub(super) fn as_slice(&self) -> &[u32] {
        &self.args[..self.len as usize]
    }
}

/// Canonical structural identity for a generic data type argument, normalizing
/// equivalent constant encodings and recursively substituting active specialization
/// arguments inside nested `GenericInstance` arguments (e.g. `Choice<'storage, N>`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum CanonicalConformanceMember {
    Selected(u32),
    TraitDefault {
        declaring_trait: std::sync::Arc<str>,
        requirement_ordinal: usize,
    },
    OwnMember(u32, usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum CanonicalGenericArg {
    Witness(StructuralTypeId),
    ValueIndex,
    Raw(u32),
    ConstU64(u64),
    ConstBool(bool),
    GenericInstance {
        owner_symbol: u32,
        args: std::sync::Arc<[CanonicalGenericArg]>,
    },
    ConformanceValue {
        trait_symbol: u32,
        trait_args: std::sync::Arc<[CanonicalGenericArg]>,
        members: std::sync::Arc<[(std::sync::Arc<str>, CanonicalConformanceMember)]>,
    },
    Reference {
        access: u32,
        inner: std::sync::Arc<CanonicalGenericArg>,
    },
    Slice(std::sync::Arc<CanonicalGenericArg>),
}

#[derive(Debug, Clone, Copy)]
struct DataInstanceEntry {
    owner: u32,
    args_start: u32,
    args_len: u32,
    record: StructuralTypeId,
}

fn hash_canonical_generic_arg(mut hash: u64, arg: &CanonicalGenericArg) -> u64 {
    match arg {
        CanonicalGenericArg::Witness(record) => fnv1a_mix_u64(fnv1a_mix_u32(hash, 9), record.get()),
        CanonicalGenericArg::ValueIndex => fnv1a_mix_u32(hash, 1),
        CanonicalGenericArg::Raw(raw) => fnv1a_mix_u32(fnv1a_mix_u32(hash, 2), *raw),
        CanonicalGenericArg::ConstU64(value) => fnv1a_mix_u64(fnv1a_mix_u32(hash, 3), *value),
        CanonicalGenericArg::ConstBool(flag) => {
            fnv1a_mix_u32(fnv1a_mix_u32(hash, 7), u32::from(*flag))
        }
        CanonicalGenericArg::GenericInstance { owner_symbol, args } => {
            hash = fnv1a_mix_u32(fnv1a_mix_u32(hash, 4), *owner_symbol);
            hash = fnv1a_mix_u32(hash, args.len() as u32);
            for nested in args.iter() {
                hash = hash_canonical_generic_arg(hash, nested);
            }
            hash
        }
        CanonicalGenericArg::ConformanceValue {
            trait_symbol,
            trait_args,
            members,
        } => {
            hash = fnv1a_mix_u32(fnv1a_mix_u32(hash, 8), *trait_symbol);
            hash = fnv1a_mix_u32(hash, trait_args.len() as u32);
            for arg in trait_args.iter() {
                hash = hash_canonical_generic_arg(hash, arg);
            }
            hash = fnv1a_mix_u32(hash, members.len() as u32);
            for (name, member) in members.iter() {
                for &byte in name.as_bytes() {
                    hash = fnv1a_mix_u32(hash, u32::from(byte));
                }
                match member {
                    CanonicalConformanceMember::Selected(sym) => {
                        hash = fnv1a_mix_u32(fnv1a_mix_u32(hash, 1), *sym);
                    }
                    CanonicalConformanceMember::TraitDefault {
                        declaring_trait,
                        requirement_ordinal,
                    } => {
                        hash = fnv1a_mix_u32(hash, 2);
                        for &byte in declaring_trait.as_bytes() {
                            hash = fnv1a_mix_u32(hash, u32::from(byte));
                        }
                        hash = fnv1a_mix_u32(hash, *requirement_ordinal as u32);
                    }
                    CanonicalConformanceMember::OwnMember(sym, ord) => {
                        hash =
                            fnv1a_mix_u32(fnv1a_mix_u32(fnv1a_mix_u32(hash, 3), *sym), *ord as u32);
                    }
                }
            }
            hash
        }
        CanonicalGenericArg::Reference { access, inner } => {
            hash = fnv1a_mix_u32(fnv1a_mix_u32(hash, 5), *access);
            hash_canonical_generic_arg(hash, inner)
        }
        CanonicalGenericArg::Slice(inner) => {
            hash = fnv1a_mix_u32(hash, 6);
            hash_canonical_generic_arg(hash, inner)
        }
    }
}

fn hash_owner_args(owner: u32, arguments: &[CanonicalGenericArg]) -> u64 {
    const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    let mut hash = fnv1a_mix_u32(fnv1a_mix_u32(OFFSET, owner), arguments.len() as u32);
    for argument in arguments {
        hash = hash_canonical_generic_arg(hash, argument);
    }
    hash
}

/// Flat CSR storage for materialized generic data instances with O(1) FNV-1a indices.
#[derive(Debug, Clone, Default)]
pub(super) struct DataInstanceTable {
    entries: Vec<DataInstanceEntry>,
    args: Vec<CanonicalGenericArg>, // Backing pool sliced by `DataInstanceEntry::{args_start, args_len}`.
    by_record: FlatFnvMap<u64, usize>, // Maps `StructuralTypeId::get()` to its first `entries` index.
    /// Power-of-two open-addressed probe table storing `entry_index + 1`, or `0` for empty.
    owner_args_buckets: Vec<u32>, // Rehashed at 50% load factor (`entries.len() * 2 > len`).
}

impl DataInstanceTable {
    fn grow_owner_args_buckets(&mut self) {
        let new_len = if self.owner_args_buckets.is_empty() {
            16
        } else {
            self.owner_args_buckets
                .len()
                .checked_mul(2)
                .expect("data instance FNV bucket overflow")
        };
        let mut buckets = vec![0u32; new_len];
        let mask = new_len - 1;
        for (entry_index, entry) in self.entries.iter().enumerate() {
            let start = entry.args_start as usize;
            let entry_arguments = &self.args[start..start + entry.args_len as usize];
            let mut slot = (hash_owner_args(entry.owner, entry_arguments) as usize) & mask;
            while buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = (entry_index + 1) as u32;
        }
        self.owner_args_buckets = buckets;
    }

    pub(in crate::side_table_lowering) fn push(
        &mut self,
        owner: u32,
        arguments: impl IntoIterator<Item = CanonicalGenericArg>,
        record: StructuralTypeId,
    ) {
        let start = u32::try_from(self.args.len()).expect("data instance arg pool overflow");
        self.args.extend(arguments);
        let argument_count = u32::try_from(self.args.len() - start as usize)
            .expect("data instance arg span overflow");
        let entry_index = self.entries.len();
        self.entries.push(DataInstanceEntry {
            owner,
            args_start: start,
            args_len: argument_count,
            record,
        });
        if !self.by_record.contains_key(record.get()) {
            self.by_record.insert(record.get(), entry_index);
        }
        if self.owner_args_buckets.is_empty()
            || self.entries.len() * 2 > self.owner_args_buckets.len()
        {
            self.grow_owner_args_buckets();
        } else {
            let mask = self.owner_args_buckets.len() - 1;
            let entry_arguments =
                &self.args[start as usize..start as usize + argument_count as usize];
            let mut slot = (hash_owner_args(owner, entry_arguments) as usize) & mask;
            while self.owner_args_buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.owner_args_buckets[slot] = (entry_index + 1) as u32;
        }
    }

    fn entry_args(&self, entry: &DataInstanceEntry) -> &[CanonicalGenericArg] {
        let start = entry.args_start as usize;
        &self.args[start..start + entry.args_len as usize]
    }

    fn find_by_owner_args(
        &self,
        owner: u32,
        arguments: &[CanonicalGenericArg],
    ) -> Option<StructuralTypeId> {
        if self.owner_args_buckets.is_empty() {
            return None;
        }
        let mask = self.owner_args_buckets.len() - 1;
        let mut slot = (hash_owner_args(owner, arguments) as usize) & mask;
        loop {
            let encoded = self.owner_args_buckets[slot];
            if encoded == 0 {
                return None;
            }
            let entry = &self.entries[(encoded - 1) as usize];
            if entry.owner == owner && self.entry_args(entry) == arguments {
                return Some(entry.record);
            }
            slot = (slot + 1) & mask;
        }
    }

    pub(super) fn find_by_record(
        &self,
        record: StructuralTypeId,
    ) -> Option<(u32, &[CanonicalGenericArg])> {
        let &entry_index = self.by_record.get(record.get())?;
        let entry = &self.entries[entry_index];
        Some((entry.owner, self.entry_args(entry)))
    }

    fn iter_owner_records(&self) -> impl Iterator<Item = (u32, StructuralTypeId)> + '_ {
        self.entries.iter().map(|entry| (entry.owner, entry.record))
    }
}

/// Flat CSR storage for nominal domain application index arguments.
#[derive(Debug, Clone, Default)]
pub(super) struct NominalIndexTable {
    spans: Vec<(u32, u32)>,
    args: Vec<CanonicalGenericArg>,
}

impl NominalIndexTable {
    fn push(&mut self, arguments: Vec<CanonicalGenericArg>) {
        let start = u32::try_from(self.args.len()).expect("nominal index arg pool overflow");
        let len = u32::try_from(arguments.len()).expect("nominal index arg span overflow");
        self.args.extend(arguments);
        self.spans.push((start, len));
    }

    fn get(&self, position: usize) -> &[CanonicalGenericArg] {
        let (start, len) = self.spans[position];
        let start = start as usize;
        &self.args[start..start + len as usize]
    }
}

#[derive(Debug, Clone, Copy)]
struct ActiveLayoutFrame {
    owner: u32,
    args_start: u32,
    args_len: u32,
}

/// Flat segmented stack of in-progress data layout materializations.
#[derive(Debug, Default)]
struct ActiveLayoutStack {
    frames: Vec<ActiveLayoutFrame>, // Active recursion stack; checked by `contains` to break layout cycles.
    args: Vec<CanonicalGenericArg>, // Concatenated arg slices; `pop_into` drains or truncates back to `args_start`.
}

impl ActiveLayoutStack {
    fn contains(&self, owner: u32, arguments: &[CanonicalGenericArg]) -> bool {
        self.frames.iter().any(|frame| {
            let start = frame.args_start as usize;
            frame.owner == owner && &self.args[start..start + frame.args_len as usize] == arguments
        })
    }

    fn push(&mut self, owner: u32, arguments: Vec<CanonicalGenericArg>) {
        let start = u32::try_from(self.args.len()).expect("active layout arg pool overflow");
        let len = u32::try_from(arguments.len()).expect("active layout arg span overflow");
        self.args.extend(arguments);
        self.frames.push(ActiveLayoutFrame {
            owner,
            args_start: start,
            args_len: len,
        });
    }

    fn pop_into(&mut self, table: &mut DataInstanceTable, record: Option<StructuralTypeId>) {
        let frame = self.frames.pop().expect("active data layout");
        let start = frame.args_start as usize;
        if let Some(record_id) = record
            && frame.args_len > 0
        {
            table.push(frame.owner, self.args.drain(start..), record_id);
        } else {
            self.args.truncate(start);
        }
    }
}

/// Flat segmented stack of enclosing specialization type arguments.
#[derive(Debug, Default)]
pub(in crate::side_table_lowering) struct OuterSpecTypeArgsStack {
    spans: Vec<(u32, u32)>, // `(start, len)` into `values`; callers may temporarily mask top frames via `pop_frame_span`/`restore_frame_span`.
    frame_params: Vec<Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>>,
    values: Vec<u32>,
}

impl OuterSpecTypeArgsStack {
    pub(in crate::side_table_lowering) fn push(
        &mut self,
        spec_type_arguments: &[u32],
        type_parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
    ) {
        let start = u32::try_from(self.values.len()).expect("outer spec arg pool overflow");
        let len = u32::try_from(spec_type_arguments.len()).expect("outer spec arg span overflow");
        self.values.extend_from_slice(spec_type_arguments);
        self.spans.push((start, len));
        self.frame_params.push(type_parameters);
    }

    pub(in crate::side_table_lowering) fn pop(&mut self) {
        if let Some((start, _)) = self.spans.pop() {
            self.frame_params.pop();
            self.values.truncate(start as usize);
        }
    }

    fn pop_frame_span(
        &mut self,
    ) -> Option<(
        (u32, u32),
        Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
    )> {
        let span = self.spans.pop()?;
        let parameters = self.frame_params.pop().unwrap_or(None);
        Some((span, parameters))
    }

    fn restore_frame_span(
        &mut self,
        frame: (
            (u32, u32),
            Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
        ),
    ) {
        self.spans.push(frame.0);
        self.frame_params.push(frame.1);
    }

    fn slice(&self, span: (u32, u32)) -> &[u32] {
        let start = span.0 as usize;
        &self.values[start..start + span.1 as usize]
    }
}

/// Shared lowering context spanning frozen syntax trees, Stage 02–04 side-tables,
/// and Stage 05 dense declaration/specialization/type index maps.
#[derive(Debug, Clone)]
pub(super) struct LoweredLayoutStorageCasePair {
    pub record_case: StructuralCaseId,
    pub schema_case: StructuralCaseId,
    pub payload_field_pairs: std::sync::Arc<[(StructuralFieldId, StructuralFieldId)]>,
}

#[derive(Debug, Clone)]
pub(super) struct LoweredLayoutStorageRecord {
    pub record_id: StructuralTypeId,
    pub schema_record_id: StructuralTypeId,
    pub value_symbol_id: u32,
    pub policy_symbol_id: u32,
    pub policy_const_args: std::sync::Arc<[u64]>,
    pub field_pairs: std::sync::Arc<[(StructuralFieldId, StructuralFieldId)]>,
    pub case_pairs: std::sync::Arc<[LoweredLayoutStorageCasePair]>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum DerivedRecordKey {
    ElementView {
        element: StructuralTypeId,
        qualification: Qualification,
        access: Option<StructuralAccess>,
        multiplicity: StructuralMultiplicity,
    },
    ByteView {
        access: Option<StructuralAccess>,
        multiplicity: StructuralMultiplicity,
    },
    BoundedOwnedBytes {
        capacity: u64,
    },
    FixedArray {
        element: StructuralTypeId,
        qualification: Qualification,
        length: ArrayExtent,
    },
    AtomicCell {
        cell: semantic_vocabulary::AtomicCellType,
        qualification: Qualification,
    },
    PrimitiveScalar {
        scalar_type: ScalarType,
        qualification: Qualification,
    },
}

impl DerivedRecordKey {
    pub(super) fn from_shape_and_multiplicity(
        shape: &StorageShape,
        multiplicity: StructuralMultiplicity,
    ) -> Option<Self> {
        match *shape {
            StorageShape::ElementView {
                element,
                qualification,
                access,
            } => Some(Self::ElementView {
                element,
                qualification,
                access,
                multiplicity,
            }),
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
                Some(Self::ByteView {
                    access,
                    multiplicity,
                })
            }
            StorageShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity })
                if multiplicity == StructuralMultiplicity::Affine =>
            {
                Some(Self::BoundedOwnedBytes { capacity })
            }
            StorageShape::FixedArray {
                element,
                qualification,
                length,
            } => Some(Self::FixedArray {
                element,
                qualification,
                length,
            }),
            StorageShape::AtomicCell(cell, qualification) => Some(Self::AtomicCell {
                cell,
                qualification,
            }),
            StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            } => Some(Self::PrimitiveScalar {
                scalar_type,
                qualification,
            }),
            _ => None,
        }
    }
}

#[derive(Default)]
pub(super) struct DerivedRecordIndex {
    slots: crate::lower::index_slots::IndexSlots,
    entries: Vec<(DerivedRecordKey, StructuralTypeId)>,
}

impl DerivedRecordIndex {
    fn hash_key(entry: &(DerivedRecordKey, StructuralTypeId)) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(entry.0) as usize
    }

    pub(super) fn get(&self, key: DerivedRecordKey) -> Option<StructuralTypeId> {
        use std::hash::BuildHasher;
        let hash = arena::BuildIndexHasher.hash_one(key) as usize;
        match self
            .slots
            .find(&self.entries, || hash, |entry| entry.0 == key)
        {
            crate::lower::index_slots::Probe::Found(position) => Some(self.entries[position].1),
            crate::lower::index_slots::Probe::Vacant(_)
            | crate::lower::index_slots::Probe::Missing => None,
        }
    }

    pub(super) fn insert_if_absent(&mut self, key: DerivedRecordKey, id: StructuralTypeId) {
        use std::hash::BuildHasher;
        let hash = arena::BuildIndexHasher.hash_one(key) as usize;
        let location = self
            .slots
            .find(&self.entries, || hash, |entry| entry.0 == key);
        if matches!(location, crate::lower::index_slots::Probe::Found(_)) {
            return;
        }
        self.entries.push((key, id));
        self.slots
            .index_append(&self.entries, location, Self::hash_key);
    }
}

impl Clone for DerivedRecordIndex {
    fn clone(&self) -> Self {
        let mut copy = Self::default();
        for &(key, id) in &self.entries {
            copy.insert_if_absent(key, id);
        }
        copy
    }
}

pub(crate) struct SideTableContext<'a> {
    pub(super) checked_numeric: Vec<super::CheckedNumericImplementation>,
    pub(super) structural_laws: Vec<(&'a Machine, u32, MachineId, u32)>,
    machine_contract_ranges: FlatFnvMap<u64, (MachineId, u32, u32, u32)>,
    machine_contract_texts: Vec<crate::ClauseText>,
    pub(super) callback_bound_violations: Vec<(
        MachineId,
        Option<source_text::SourceSpan>,
        std::sync::Arc<str>,
    )>,
    /// Open-generic callback binders (`const F: Step`) lowered into abstract
    /// requirement `MachineId`s during generic template form checking.
    pub(super) open_callback_binders: Vec<(
        symbol_resolved_trees::side_table::SymbolId,
        MachineId,
        Signature,
    )>,
    boundary_requires_ranges: FlatFnvMap<u64, (u32, u32)>,
    boundary_requires: Vec<BoundaryRequireItem>,
    pub(super) boundary_display_names: Vec<(BoundaryMachineId, std::sync::Arc<str>)>,
    pub(super) finite_contracts: Vec<(StructuralTypeId, u64, CallableContractId)>,
    /// Structural field IDs declared `[erased]` on a record or sum case whose
    /// carrier is itself an erased zero-byte custody record (e.g. `Region`).
    pub(super) erased_structural_fields:
        FlatFnvMap<u64, std::sync::Arc<[semantic_vocabulary::StructuralFieldId]>>,
    pub(super) layout_storage_records: Vec<LoweredLayoutStorageRecord>,
    pub(super) deferred_const_initializers: Vec<(u32, ItemHandle, usize)>,
    pub(super) qualified_record_bases: Vec<(StructuralTypeId, StructuralTypeId)>,
    pub(super) explicit_entry_spec: Option<SpecId>,
    pub(super) publication: terminal_codec::TerminalPublication,
    pub(super) target: super::SideTableTarget<'a>,
    pub(super) indexed: crate::read::IndexedDeclarations,
    pub syntax: &'a SyntaxTrees,
    /// Valid, parameterless root aliases in source/name order. Equal keys keep
    /// declaration order for the first-match and unique-match lookup rules.
    local_aliases: std::sync::Arc<[((usize, &'a str), TypeReferenceHandle)]>,
    pub dense_index: &'a DenseSyntaxIndex,
    pub resolved: &'a ResolvedSideTable,
    pub typed: &'a TypedSideTable,
    pub prepared: &'a PreparedSideTable,
    /// Dense 1-based index into `prepared.expression_consts`, keyed by global
    /// expression slot (`0` means no monomorphic folded constant).
    pub(super) expression_const_slots: std::sync::Arc<[u32]>,
    pub(super) callback_dependencies: super::declarations::CallbackDependencies,
    pub(super) defaults: &'a [TraitDefault],

    /// Sparse FNV map from 1-based `SymbolId` to lowered `StructuralTypeId` (`None` = unbound).
    symbol_to_record: FlatFnvMap<u32, Option<StructuralTypeId>>,
    /// Sparse FNV map from 1-based `SymbolId` to monomorphic `MachineId`.
    symbol_to_machine: FlatFnvMap<u32, MachineId>,
    /// Indexed during the declaration walk. Absent means outside a generic scope.
    pub(super) enclosing_parameters:
        FlatFnvMap<usize, arena::HandleSpan<syntax_trees::item::TypeParameter>>,
    /// Immutable prelude fallback for `enclosing_parameters` (zero-copy when snapshotted).
    prelude_enclosing_parameters:
        Option<&'a FlatFnvMap<usize, arena::HandleSpan<syntax_trees::item::TypeParameter>>>,
    conformance_method_symbol_to_machine: FlatFnvMap<u32, MachineId>,
    /// Sparse FNV map from 1-based `SymbolId` to `BoundaryMachineId`.
    symbol_to_boundary: FlatFnvMap<u32, BoundaryMachineId>,
    /// Flat FNV-1a lookup from `PreparedCallTarget::Boundary { application_id }` to `BoundaryMachineId`.
    application_to_boundary: FlatFnvMap<u32, BoundaryMachineId>,
    /// Flat FNV-1a lookup from `PreparedCallTarget::Selection { request_id }` to resolved target.
    selection_to_call: FlatFnvMap<u32, ResolvedSideTableCall>,
    /// Sparse FNV map from 1-based `TypeId` to `CallableContractId`.
    type_to_callable_contract: FlatFnvMap<u32, CallableContractId>,
    /// Flat FNV-1a lookup from `(MachineId, CallableContractId)` to `MachineDescriptorId`.
    machine_to_descriptor: FlatFnvMap<(u64, u64), MachineDescriptorId>,
    /// Flat FNV-1a lookup from `CallableContractId` to its authored `StateSignatureHandle`.
    pub(super) contract_signatures: FlatFnvMap<u64, syntax_trees::item::StateSignatureHandle>,
    /// Each member of a source overload set shares its declared group symbol.
    boundary_groups: Vec<(BoundaryMachineId, SymbolId)>,
    boundary_group_by_id: FlatFnvMap<u64, SymbolId>,
    pub(super) lowered_requirements: Vec<super::LoweredRequirement>,
    /// Installed requests never participate in name or overload fallback.
    pub(super) build_requests: Vec<(BoundaryMachineId, SymbolId, BuildRequestOperation)>,
    pub(super) build_protocols: Vec<(
        BoundaryMachineId,
        terminal_check_tables::program::BuildProtocolOperation,
    )>,
    /// Recorded Build `StatementNode::RootBinding` entries.
    pub root_bindings: Vec<SideTableRootBinding>,
    /// Lowered Build selection payloads indexed by `DesignatedOperands::selection_index`.
    pub build_entry_span: Option<source_text::SourceSpan>,
    pub build_selections: Vec<terminal_check_tables::program::LoweredBuildSelection>,
    /// Installed declaration queries are inaccessible to spelling-based lookup.
    pub(super) description_boundaries: Vec<(
        language_core::build_operations::BuildOperation,
        BoundaryMachineId,
    )>,
    /// Callable contracts and machine descriptors for dynamic `CallTarget::Selected`.
    pub callables: CallableNamespace,
    /// Boundary machine declarations for `CallTarget::Boundary`.
    pub numeric_boundaries: Vec<(
        BoundaryMachineId,
        language_core::float_operations::FloatDeclaration,
    )>,
    pub boundaries: BoundaryNamespace,
    /// Dense map from 1-based `SpecId` (`spec_id - 1`) to lowered `MachineId`.
    pub(super) spec_to_machine: Vec<Option<MachineId>>,
    /// Sparse FNV map from 1-based `SymbolId` to source `ItemHandle`.
    symbol_to_item: FlatFnvMap<u32, ItemHandle>,
    /// Immutable prelude fallback for `symbol_to_item` (zero-copy when snapshotted).
    prelude_symbol_to_item: Option<&'a FlatFnvMap<u32, ItemHandle>>,
    /// Sparse FNV map from 1-based `SymbolId` to conformance member location.
    symbol_to_conformance_member: FlatFnvMap<u32, (ItemHandle, usize)>,
    /// Immutable prelude fallback for `symbol_to_conformance_member` (zero-copy when snapshotted).
    prelude_symbol_to_conformance_member: Option<&'a FlatFnvMap<u32, (ItemHandle, usize)>>,
    /// Contract lowering also visits members without a prepared symbol or plan.
    /// Keep the first enclosing declaration for each member name span.
    pub(super) member_parameters: std::borrow::Cow<
        'a,
        [(
            (usize, usize, usize),
            arena::HandleSpan<syntax_trees::item::TypeParameter>,
        )],
    >,
    /// Sparse FNV map from 1-based `TypeId` to synthesized `StructuralTypeId`
    /// (for arrays, slices, strings, tuples, and generic data instances).
    type_to_record: FlatFnvMap<u32, StructuralTypeId>,
    /// Concrete applications, including substitutions that have no dedicated TypeId.
    pub(super) data_instances: DataInstanceTable,
    /// Small flat cache of `StorageShape::PrimitiveScalar` element types for arrays/slices.
    scalar_element_records: Vec<(ScalarType, StructuralTypeId)>,
    /// Stored reference descriptors by access mode, then by referent record ID.
    reference_records: [IdTable<StructuralTypeId, Option<StructuralTypeId>>; 4],
    /// Open-addressed index for derived structural shapes (views, arrays, atomics, scalars).
    pub(super) derived_records: DerivedRecordIndex,
    /// Synthesized tuple record IDs for O(tuples) deduplication instead of scanning all records.
    pub(super) tuple_records: Vec<StructuralTypeId>,
    /// Shared canonical `RecordType` for `str` and `@[u8]` (`BorrowedView { access: Some(SharedBorrow) }`).
    shared_byte_view_record: Option<StructuralTypeId>,
    /// Flat lookup from declared domain `(symbol_id, name, item_handle)`.
    pub(super) domain_items: Vec<(u32, &'a str, ItemHandle)>,
    pub(super) domain_slots_by_name_hash: FlatFnvMap<u64, (usize, usize)>,
    pub(super) domain_name_edges: Vec<(usize, Option<usize>)>,
    domain_name_by_symbol: FlatFnvMap<u32, &'a str>,
    pub(super) data_type_by_symbol: FlatFnvMap<u32, TypeId>,
    pub(super) trait_by_state_signature: FlatFnvMap<(u32, u32), ItemHandle>,
    pub(super) prelude_trait_by_state_signature: Option<&'a FlatFnvMap<(u32, u32), ItemHandle>>,
    pub(super) root_machine_by_source_name: FlatFnvMap<(u32, u64), ItemHandle>,
    pub(super) prelude_root_machine_by_source_name: Option<&'a FlatFnvMap<(u32, u64), ItemHandle>>,
    pub(super) nominal: Vec<crate::qualifications::NominalApplication>,
    nominal_indices: NominalIndexTable,
    pub(super) boundary_method: Option<syntax_trees::item::StateSignatureHandle>,
    pub(super) scalar_applications: Vec<crate::qualifications::ScalarApplication>,
    pub(super) clause_calls: Vec<(MachineId, terminal_check_tables::program::ClauseCall)>,
    /// Deferred `size_of::<T>()` / `align_of::<T>()` layout observations emitted as
    /// `ScalarApplication::LayoutObservation` rows on `TerminalModule`.
    pub(super) layout_observations: Vec<ScalarAppEntry>,
    /// Issued domains appearing in lowered types and casts. Contract-only
    /// occurrences are collected from the completed signatures.
    pub(super) issued_domains: Vec<(crate::body::DomainInstance, Option<crate::body::ValueType>)>,
    pub(super) generic_access_domains: Vec<(
        u32,
        std::sync::Arc<[CanonicalGenericArg]>,
        std::sync::Arc<str>,
        std::sync::Arc<[std::sync::Arc<str>]>,
    )>,
    pub(super) content_projectors: Vec<(SymbolId, SymbolId, &'a Machine)>,
    pub(super) sources: Option<&'a source_symbol_table::source_inputs::SourceMap>,
    nominal_source_owners: FlatFnvMap<usize, super::declarations::NominalSourceOwner>,
    pub(super) views: Vec<crate::read::access_views::ReadAccessView>,
    pub(super) access_lifecycles: Vec<crate::read::access_views::ReadAccessLifecycle>,
    /// Active data applications use the same keys as completed layouts.
    active_layouts: ActiveLayoutStack,
    /// Enclosing specialization type arguments for each active data materialization,
    /// so compound arguments like `Outer<@T>` resolve `T` in their lexical scope.
    pub(in crate::side_table_lowering) outer_spec_type_args: OuterSpecTypeArgsStack,
    expanding_aliases: Vec<u32>,
    /// Flat lookup from callable `TypeId` raw value to authored `StateSignatureHandle`.
    type_to_callable_signature: Vec<(u32, StateSignatureHandle)>,
    /// Monotonic field ID counter for synthesized records/tuples/generic instances.
    pub next_field_id: u32,
    /// Monotonic case ID counter for synthesized sum instances.
    pub next_case_id: u32,
    /// Dense map from `StructuralTypeId` to record/sum field & case metadata.
    pub record_metadata: IdTable<StructuralTypeId, LoweredRecordMetadata>,
    /// Lowered `RecordType` table ready for `elaboration::lower_generic`.
    pub records: IdTable<StructuralTypeId, RecordType>,
    /// Sparse diagnostic-only authored `requires` clause indices per data type.
    pub data_type_requires_origins: Vec<(StructuralTypeId, Vec<Option<usize>>)>,
    pub package_schemas: Vec<terminal_psi::TerminalPackageSchema>,
    pub(super) opaque_representations: Vec<(
        StructuralTypeId,
        StructuralTypeId,
        application_identity::opaque_representations::SelectedOpaqueApplication,
    )>,
    pub field_openings: crate::read::field_openings::FieldOpenings,
    /// Ordered list of machines/states/specializations to lower.
    pub machine_plans: Vec<LoweredMachinePlan>,
    plan_slots_by_source: FlatFnvMap<MachineSource, (usize, usize)>,
    /// Entry states with an operator spelling, in the same precedence order as machine_plans.
    operator_plans: Vec<(language_core::OperatorSpelling, usize)>,
    /// Plan slots that can implement a trait issuer, in publication order.
    pub(super) trait_issuer_plans: Vec<usize>,
    pub erased_private_machines: Vec<u32>,
    erased_private_machine_set: FlatFnvMap<u32, ()>,
    /// Resolved generic slots for which Build selected a provider explicitly.
    pub(super) selected_generic_members: Vec<SymbolId>,
    pub(super) selected_provider_methods: Vec<SelectedProviderMethod>,
    pub(super) qualified_arguments: Vec<(MachineId, usize, ValueType)>,
    /// Flat lookup from `ItemHandle` to lowered `MachineId` (covers nested machines inside
    /// `ConformanceMember` blocks where Stage 02 does not assign a non-zero `item_symbol`).
    item_to_machine: FlatFnvMap<DeclarationItem, MachineId>,
    /// Interned service names indexed by 1-based `ServiceId`.
    pub(super) service_aliases: Vec<(SymbolId, semantic_vocabulary::ServiceId)>,
    pub(super) service_keys: Vec<ServiceKey>,
    /// Nominal trait records retain their declaration across generic instantiations.
    trait_records: Vec<(StructuralTypeId, SymbolId, std::sync::Arc<str>)>,
    /// Builtin generic `Atomic<T>`, `u<N>`, and `i<N>` owner symbols.
    builtin_generic_symbols: Vec<(u32, BuiltinGenericSymbolKind)>,
    /// Active existential `some T` witness records `(param_index, witness_record_id)` while
    /// materializing a `DataDefinition` with `TypeParameterKind::SomeType` binders.
    pub(super) active_some_witnesses: Vec<(usize, StructuralTypeId)>,
    /// Synthetic witness records for unused primary-file pure-type generic machines
    /// checked for linear ownership obligations.
    pub(super) template_witness_params: Vec<(MachineId, usize, StructuralTypeId)>,
    /// Persistent existential `some T` witness records keyed by `(owner_symbol, param_index)`.
    some_witnesses_by_owner: Vec<(u32, usize, StructuralTypeId)>,
    /// Closed core shifts whose exact obligations are checked at the caller.
    pub(super) exact_shifts: Vec<(SpecId, crate::body::Strict, [crate::body::ValueType; 2])>,
    /// Specialized generic `boundary trait` call-site bindings `(caller_scope, call_expr_slot, boundary_id)`.
    pub(super) collection_contracts:
        Vec<(BoundaryCallSiteScope, u32, crate::body::CollectionContract)>,
    call_site_to_boundary: FlatFnvMap<BoundaryCallSite, BoundaryMachineId>,
    /// Concrete specializations of generic `boundary trait` methods registered in Pass 3e.
    pub(super) activation_applications: Vec<(BoundaryMachineId, ActivationApplicationArgs)>,
    pub(super) delegated_boundaries: Vec<super::contracts::DelegatedBoundaryRecord>,
    pub(super) last_boundary_delegation: Option<super::contracts::BoundaryDelegationEvaluation>,
    pub(super) disambiguated_boundaries: Vec<(BoundaryMachineId, std::sync::Arc<str>)>,
    pub(crate) specialized_boundary_methods: Vec<SpecializedBoundaryMethod>,
    pub(crate) deferred_boundary_refusal: Option<terminal_check_tables::Refusal>,
    /// Synthetic specializations for generic provider conformance members planned in Pass 4.
    pub(crate) synthetic_conformance_specs: Vec<SyntheticConformanceSpec>,
    /// Active `const` generic parameter overrides `(param_index, value)` while lowering a
    /// specialized generic `boundary trait` signature whose const argument was inferred.
    pub(crate) active_const_overrides: Vec<(usize, u64)>,
    pub(crate) evaluated_const_u64_args: Vec<u64>,
    /// Active machine's generic type parameters while lowering its signature (before
    /// `machine_plans.push`).
    pub(crate) active_type_parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
    pub(crate) active_machine_type_parameters:
        Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
    pub(super) active_spec_type_arg_refs: Vec<TypeReferenceHandle>,
    /// Declaration-owned `(parameter symbol, value)` const bindings while expanding a generic
    /// `Item::TypeAlias` whose RHS computes a `FixedArrayExtent::Expression`.
    active_alias_const_params: Vec<(SymbolId, u64)>,
    /// Data records declared with `access <Policy>` declaring consumer or
    /// automatic cleanup rules, waiting for machine signatures to finish.
    pub(crate) pending_cleanups: Vec<PendingRecordCleanup>,
    /// Lowered logical theorem parameters attached to machines with theorem-typed value binders.
    pub(crate) theorem_parameters: Vec<terminal_psi::TheoremParameter>,
    /// Mapping `(machine_id, type_param_index, param_name, proof_position)` for theorem parameters.
    pub(crate) theorem_param_bindings: Vec<(MachineId, usize, std::sync::Arc<str>, u32)>,
    /// Pre-evaluated `TypeReferenceNode::ConstExpression` arguments appearing inside
    /// trait parent clauses, extracted before frontend body arenas are released.
    pre_evaluated_parent_const_args: Vec<(
        syntax_trees::expression::ExpressionHandle,
        services_and_symbols::EvaluatedConstArg,
    )>,
    /// Prepared Build-selected provider entries for matching applied generic schemas and
    /// supplying extra conformance type parameters not present on the boundary trait.
    pub(crate) prepared_provider_selections: &'a [super::PreparedProviderSelection],
}

#[derive(Clone)]
pub(crate) struct PendingRecordCleanup {
    pub record: StructuralTypeId,
    pub auto_cleanup: Option<(SymbolId, source_text::SourceSpan)>,
    pub consumer_symbols: std::sync::Arc<[SymbolId]>,
    pub policy_span: source_text::SourceSpan,
}

impl RecordType {
    pub(super) fn structural(
        identity: std::sync::Arc<str>,
        multiplicity: StructuralMultiplicity,
        shape: StorageShape,
    ) -> Self {
        Self {
            declaration_identity: crate::body::RecordIdentity::Structural,
            multiplicity,
            cleanup: None,
            identity,
            shape,
            requires: std::sync::Arc::from([]),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: std::sync::Arc::from([]),
        }
    }
}

/// Owned post-body state of [`SideTableContext`] with zero borrows into
/// frozen syntax or Stages 02–04 side-tables so the driver can release body
/// arenas before [`crate::elaboration::lower_side_table_program`] allocates
/// `TerminalModule` and `CheckTables`.
pub(in crate::side_table_lowering) struct DetachedSideTableContext {
    pub(super) checked_numeric: Vec<super::CheckedNumericImplementation>,
    pub(super) callback_bound_violations: Vec<(
        MachineId,
        Option<source_text::SourceSpan>,
        std::sync::Arc<str>,
    )>,
    pub(super) open_callback_binders: Vec<(
        symbol_resolved_trees::side_table::SymbolId,
        MachineId,
        Signature,
    )>,
    pub(super) boundary_display_names: Vec<(BoundaryMachineId, std::sync::Arc<str>)>,
    pub(super) finite_contracts: Vec<(StructuralTypeId, u64, CallableContractId)>,
    pub(super) erased_structural_fields:
        FlatFnvMap<u64, std::sync::Arc<[semantic_vocabulary::StructuralFieldId]>>,
    pub(super) layout_storage_records: Vec<LoweredLayoutStorageRecord>,
    pub(super) deferred_const_initializers: Vec<(u32, ItemHandle, usize)>,
    pub(super) qualified_record_bases: Vec<(StructuralTypeId, StructuralTypeId)>,
    pub(super) explicit_entry_spec: Option<SpecId>,
    pub(super) publication: terminal_codec::TerminalPublication,
    pub(super) indexed: crate::read::IndexedDeclarations,
    pub(super) callback_dependencies: super::declarations::CallbackDependencies,
    symbol_to_record: FlatFnvMap<u32, Option<StructuralTypeId>>,
    symbol_to_machine: FlatFnvMap<u32, MachineId>,
    pub(super) enclosing_parameters:
        FlatFnvMap<usize, arena::HandleSpan<syntax_trees::item::TypeParameter>>,
    conformance_method_symbol_to_machine: FlatFnvMap<u32, MachineId>,
    symbol_to_boundary: FlatFnvMap<u32, BoundaryMachineId>,
    application_to_boundary: FlatFnvMap<u32, BoundaryMachineId>,
    selection_to_call: FlatFnvMap<u32, ResolvedSideTableCall>,
    type_to_callable_contract: FlatFnvMap<u32, CallableContractId>,
    machine_to_descriptor: FlatFnvMap<(u64, u64), MachineDescriptorId>,
    pub(super) contract_signatures: FlatFnvMap<u64, syntax_trees::item::StateSignatureHandle>,
    boundary_groups: Vec<(BoundaryMachineId, SymbolId)>,
    boundary_group_by_id: FlatFnvMap<u64, SymbolId>,
    pub(super) lowered_requirements: Vec<super::LoweredRequirement>,
    pub(super) build_requests: Vec<(BoundaryMachineId, SymbolId, BuildRequestOperation)>,
    pub(super) build_protocols: Vec<(
        BoundaryMachineId,
        terminal_check_tables::program::BuildProtocolOperation,
    )>,
    pub root_bindings: Vec<SideTableRootBinding>,
    pub build_entry_span: Option<source_text::SourceSpan>,
    pub build_selections: Vec<terminal_check_tables::program::LoweredBuildSelection>,
    pub(super) description_boundaries: Vec<(
        language_core::build_operations::BuildOperation,
        BoundaryMachineId,
    )>,
    pub callables: CallableNamespace,
    pub numeric_boundaries: Vec<(
        BoundaryMachineId,
        language_core::float_operations::FloatDeclaration,
    )>,
    pub boundaries: BoundaryNamespace,
    pub(super) spec_to_machine: Vec<Option<MachineId>>,
    symbol_to_item: FlatFnvMap<u32, ItemHandle>,
    symbol_to_conformance_member: FlatFnvMap<u32, (ItemHandle, usize)>,
    member_parameters: Vec<(
        (usize, usize, usize),
        arena::HandleSpan<syntax_trees::item::TypeParameter>,
    )>,
    type_to_record: FlatFnvMap<u32, StructuralTypeId>,
    pub(super) data_instances: DataInstanceTable,
    scalar_element_records: Vec<(ScalarType, StructuralTypeId)>,
    reference_records: [IdTable<StructuralTypeId, Option<StructuralTypeId>>; 4],
    pub(super) derived_records: DerivedRecordIndex,
    pub(super) tuple_records: Vec<StructuralTypeId>,
    shared_byte_view_record: Option<StructuralTypeId>,
    pub(super) data_type_by_symbol: FlatFnvMap<u32, TypeId>,
    pub(super) trait_by_state_signature: FlatFnvMap<(u32, u32), ItemHandle>,
    pub(super) root_machine_by_source_name: FlatFnvMap<(u32, u64), ItemHandle>,
    pub(super) nominal: Vec<crate::qualifications::NominalApplication>,
    nominal_indices: NominalIndexTable,
    pub(super) boundary_method: Option<syntax_trees::item::StateSignatureHandle>,
    pub(super) scalar_applications: Vec<crate::qualifications::ScalarApplication>,
    pub(super) clause_calls: Vec<(MachineId, terminal_check_tables::program::ClauseCall)>,
    pub(super) layout_observations: Vec<ScalarAppEntry>,
    pub(super) issued_domains: Vec<(crate::body::DomainInstance, Option<crate::body::ValueType>)>,
    pub(super) generic_access_domains: Vec<(
        u32,
        std::sync::Arc<[CanonicalGenericArg]>,
        std::sync::Arc<str>,
        std::sync::Arc<[std::sync::Arc<str>]>,
    )>,
    nominal_source_owners: FlatFnvMap<usize, super::declarations::NominalSourceOwner>,
    pub(super) views: Vec<crate::read::access_views::ReadAccessView>,
    pub(super) access_lifecycles: Vec<crate::read::access_views::ReadAccessLifecycle>,
    type_to_callable_signature: Vec<(u32, StateSignatureHandle)>,
    pub next_field_id: u32,
    pub next_case_id: u32,
    pub record_metadata: IdTable<StructuralTypeId, LoweredRecordMetadata>,
    pub records: IdTable<StructuralTypeId, RecordType>,
    pub data_type_requires_origins: Vec<(StructuralTypeId, Vec<Option<usize>>)>,
    pub package_schemas: Vec<terminal_psi::TerminalPackageSchema>,
    pub(super) opaque_representations: Vec<(
        StructuralTypeId,
        StructuralTypeId,
        application_identity::opaque_representations::SelectedOpaqueApplication,
    )>,
    pub field_openings: crate::read::field_openings::FieldOpenings,
    pub machine_plans: Vec<LoweredMachinePlan>,
    plan_slots_by_source: FlatFnvMap<MachineSource, (usize, usize)>,
    operator_plans: Vec<(language_core::OperatorSpelling, usize)>,
    pub(super) trait_issuer_plans: Vec<usize>,
    pub erased_private_machines: Vec<u32>,
    erased_private_machine_set: FlatFnvMap<u32, ()>,
    pub(super) selected_generic_members: Vec<SymbolId>,
    pub(super) selected_provider_methods: Vec<SelectedProviderMethod>,
    pub(super) qualified_arguments: Vec<(MachineId, usize, ValueType)>,
    item_to_machine: FlatFnvMap<DeclarationItem, MachineId>,
    pub(super) service_aliases: Vec<(SymbolId, semantic_vocabulary::ServiceId)>,
    pub(super) service_keys: Vec<ServiceKey>,
    trait_records: Vec<(StructuralTypeId, SymbolId, std::sync::Arc<str>)>,
    builtin_generic_symbols: Vec<(u32, BuiltinGenericSymbolKind)>,
    pub(super) template_witness_params: Vec<(MachineId, usize, StructuralTypeId)>,
    some_witnesses_by_owner: Vec<(u32, usize, StructuralTypeId)>,
    pub(super) exact_shifts: Vec<(SpecId, crate::body::Strict, [crate::body::ValueType; 2])>,
    pub(super) collection_contracts:
        Vec<(BoundaryCallSiteScope, u32, crate::body::CollectionContract)>,
    call_site_to_boundary: FlatFnvMap<BoundaryCallSite, BoundaryMachineId>,
    pub(super) activation_applications: Vec<(BoundaryMachineId, ActivationApplicationArgs)>,
    pub(super) delegated_boundaries: Vec<super::contracts::DelegatedBoundaryRecord>,
    pub(super) last_boundary_delegation: Option<super::contracts::BoundaryDelegationEvaluation>,
    pub(super) disambiguated_boundaries: Vec<(BoundaryMachineId, std::sync::Arc<str>)>,
    pub(crate) specialized_boundary_methods: Vec<SpecializedBoundaryMethod>,
    pub(crate) deferred_boundary_refusal: Option<terminal_check_tables::Refusal>,
    pub(crate) synthetic_conformance_specs: Vec<SyntheticConformanceSpec>,
    pub(crate) pending_cleanups: Vec<PendingRecordCleanup>,
    pub(crate) theorem_parameters: Vec<terminal_psi::TheoremParameter>,
    pub(crate) theorem_param_bindings: Vec<(MachineId, usize, std::sync::Arc<str>, u32)>,
    pre_evaluated_parent_const_args: Vec<(
        syntax_trees::expression::ExpressionHandle,
        services_and_symbols::EvaluatedConstArg,
    )>,
}

impl<'a> SideTableContext<'a> {
    /// Drops all borrowed frontend references and body-lowering-only scratch
    /// caches, returning the owned state needed by program elaboration and
    /// post-lowering publication.
    pub(in crate::side_table_lowering) fn into_detached(mut self) -> DetachedSideTableContext {
        self.pre_evaluate_trait_parent_const_args();
        let Self {
            checked_numeric,
            structural_laws: _,
            machine_contract_ranges: _,
            machine_contract_texts: _,
            callback_bound_violations,
            open_callback_binders,
            boundary_requires_ranges: _,
            boundary_requires: _,
            boundary_display_names,
            finite_contracts,
            erased_structural_fields,
            layout_storage_records,
            deferred_const_initializers,
            qualified_record_bases,
            explicit_entry_spec,
            publication,
            target: _,
            indexed,
            syntax: _,
            local_aliases: _,
            dense_index: _,
            resolved: _,
            typed: _,
            prepared: _,
            expression_const_slots: _,
            callback_dependencies,
            defaults: _,
            symbol_to_record,
            symbol_to_machine,
            enclosing_parameters,
            prelude_enclosing_parameters: _,
            conformance_method_symbol_to_machine,
            symbol_to_boundary,
            application_to_boundary,
            selection_to_call,
            type_to_callable_contract,
            machine_to_descriptor,
            contract_signatures,
            boundary_groups,
            boundary_group_by_id,
            lowered_requirements,
            build_requests,
            build_protocols,
            root_bindings,
            build_entry_span,
            build_selections,
            description_boundaries,
            callables,
            numeric_boundaries,
            boundaries,
            spec_to_machine,
            symbol_to_item,
            prelude_symbol_to_item: _,
            symbol_to_conformance_member,
            prelude_symbol_to_conformance_member: _,
            member_parameters,
            type_to_record,
            data_instances,
            scalar_element_records,
            reference_records,
            derived_records,
            tuple_records,
            shared_byte_view_record,
            domain_items: _,
            domain_slots_by_name_hash: _,
            domain_name_edges: _,
            domain_name_by_symbol: _,
            data_type_by_symbol,
            trait_by_state_signature,
            prelude_trait_by_state_signature: _,
            root_machine_by_source_name,
            prelude_root_machine_by_source_name: _,
            nominal,
            nominal_indices,
            boundary_method,
            scalar_applications,
            clause_calls,
            layout_observations,
            issued_domains,
            generic_access_domains,
            content_projectors: _,
            sources: _,
            nominal_source_owners,
            views,
            access_lifecycles,
            active_layouts: _,
            outer_spec_type_args: _,
            expanding_aliases: _,
            type_to_callable_signature,
            next_field_id,
            next_case_id,
            record_metadata,
            records,
            data_type_requires_origins,
            package_schemas,
            opaque_representations,
            field_openings,
            machine_plans,
            plan_slots_by_source,
            operator_plans,
            trait_issuer_plans,
            erased_private_machines,
            erased_private_machine_set,
            selected_generic_members,
            selected_provider_methods,
            qualified_arguments,
            item_to_machine,
            service_aliases,
            service_keys,
            trait_records,
            builtin_generic_symbols,
            active_some_witnesses: _,
            template_witness_params,
            some_witnesses_by_owner,
            exact_shifts,
            collection_contracts,
            call_site_to_boundary,
            activation_applications,
            delegated_boundaries,
            last_boundary_delegation,
            disambiguated_boundaries,
            specialized_boundary_methods,
            deferred_boundary_refusal,
            synthetic_conformance_specs,
            active_const_overrides: _,
            evaluated_const_u64_args: _,
            active_type_parameters: _,
            active_machine_type_parameters: _,
            active_spec_type_arg_refs: _,
            active_alias_const_params: _,
            pending_cleanups,
            theorem_parameters,
            theorem_param_bindings,
            pre_evaluated_parent_const_args,
            prepared_provider_selections: _,
        } = self;
        let member_parameters = match member_parameters {
            std::borrow::Cow::Owned(entries) => entries,
            std::borrow::Cow::Borrowed(_) => Vec::new(),
        };
        DetachedSideTableContext {
            checked_numeric,
            callback_bound_violations,
            open_callback_binders,
            boundary_display_names,
            finite_contracts,
            erased_structural_fields,
            layout_storage_records,
            deferred_const_initializers,
            qualified_record_bases,
            explicit_entry_spec,
            publication,
            indexed,
            callback_dependencies,
            symbol_to_record,
            symbol_to_machine,
            enclosing_parameters,
            conformance_method_symbol_to_machine,
            symbol_to_boundary,
            application_to_boundary,
            selection_to_call,
            type_to_callable_contract,
            machine_to_descriptor,
            contract_signatures,
            boundary_groups,
            boundary_group_by_id,
            lowered_requirements,
            build_requests,
            build_protocols,
            root_bindings,
            build_entry_span,
            build_selections,
            description_boundaries,
            callables,
            numeric_boundaries,
            boundaries,
            spec_to_machine,
            symbol_to_item,
            symbol_to_conformance_member,
            member_parameters,
            type_to_record,
            data_instances,
            scalar_element_records,
            reference_records,
            derived_records,
            tuple_records,
            shared_byte_view_record,
            data_type_by_symbol,
            trait_by_state_signature,
            root_machine_by_source_name,
            nominal,
            nominal_indices,
            boundary_method,
            scalar_applications,
            clause_calls,
            layout_observations,
            issued_domains,
            generic_access_domains,
            nominal_source_owners,
            views,
            access_lifecycles,
            type_to_callable_signature,
            next_field_id,
            next_case_id,
            record_metadata,
            records,
            data_type_requires_origins,
            package_schemas,
            opaque_representations,
            field_openings,
            machine_plans,
            plan_slots_by_source,
            operator_plans,
            trait_issuer_plans,
            erased_private_machines,
            erased_private_machine_set,
            selected_generic_members,
            selected_provider_methods,
            qualified_arguments,
            item_to_machine,
            service_aliases,
            service_keys,
            trait_records,
            builtin_generic_symbols,
            template_witness_params,
            some_witnesses_by_owner,
            exact_shifts,
            collection_contracts,
            call_site_to_boundary,
            activation_applications,
            delegated_boundaries,
            last_boundary_delegation,
            disambiguated_boundaries,
            specialized_boundary_methods,
            deferred_boundary_refusal,
            synthetic_conformance_specs,
            pending_cleanups,
            theorem_parameters,
            theorem_param_bindings,
            pre_evaluated_parent_const_args,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::side_table_lowering) fn from_detached(
        detached: DetachedSideTableContext,
        syntax: &'a SyntaxTrees,
        dense_index: &'a DenseSyntaxIndex,
        resolved: &'a ResolvedSideTable,
        typed: &'a TypedSideTable,
        prepared: &'a PreparedSideTable,
        sources: Option<&'a source_symbol_table::source_inputs::SourceMap>,
        target: super::SideTableTarget<'a>,
        prepared_provider_selections: &'a [super::PreparedProviderSelection],
        prelude_snapshot: Option<&'a super::BuildPreludeDeclarations>,
        defaults: &'a [TraitDefault],
    ) -> Self {
        let DetachedSideTableContext {
            checked_numeric,
            callback_bound_violations,
            open_callback_binders,
            boundary_display_names,
            finite_contracts,
            erased_structural_fields,
            layout_storage_records,
            deferred_const_initializers,
            qualified_record_bases,
            explicit_entry_spec,
            publication,
            indexed,
            callback_dependencies,
            symbol_to_record,
            symbol_to_machine,
            enclosing_parameters,
            conformance_method_symbol_to_machine,
            symbol_to_boundary,
            application_to_boundary,
            selection_to_call,
            type_to_callable_contract,
            machine_to_descriptor,
            contract_signatures,
            boundary_groups,
            boundary_group_by_id,
            lowered_requirements,
            build_requests,
            build_protocols,
            root_bindings,
            build_entry_span,
            build_selections,
            description_boundaries,
            callables,
            numeric_boundaries,
            boundaries,
            spec_to_machine,
            symbol_to_item,
            symbol_to_conformance_member,
            member_parameters,
            type_to_record,
            data_instances,
            scalar_element_records,
            reference_records,
            derived_records,
            tuple_records,
            shared_byte_view_record,
            data_type_by_symbol,
            trait_by_state_signature,
            root_machine_by_source_name,
            nominal,
            nominal_indices,
            boundary_method,
            scalar_applications,
            clause_calls,
            layout_observations,
            issued_domains,
            generic_access_domains,
            nominal_source_owners,
            views,
            access_lifecycles,
            type_to_callable_signature,
            next_field_id,
            next_case_id,
            record_metadata,
            records,
            data_type_requires_origins,
            package_schemas,
            opaque_representations,
            field_openings,
            machine_plans,
            plan_slots_by_source,
            operator_plans,
            trait_issuer_plans,
            erased_private_machines,
            erased_private_machine_set,
            selected_generic_members,
            selected_provider_methods,
            qualified_arguments,
            item_to_machine,
            service_aliases,
            service_keys,
            trait_records,
            builtin_generic_symbols,
            template_witness_params,
            some_witnesses_by_owner,
            exact_shifts,
            collection_contracts,
            call_site_to_boundary,
            activation_applications,
            delegated_boundaries,
            last_boundary_delegation,
            disambiguated_boundaries,
            specialized_boundary_methods,
            deferred_boundary_refusal,
            synthetic_conformance_specs,
            pending_cleanups,
            theorem_parameters,
            theorem_param_bindings,
            pre_evaluated_parent_const_args,
        } = detached;
        let (
            defaults,
            prelude_symbol_to_item,
            prelude_symbol_to_conformance_member,
            prelude_enclosing_parameters,
            prelude_trait_by_state_signature,
            prelude_root_machine_by_source_name,
            member_parameters,
        ) = if let Some(snapshot) = prelude_snapshot {
            (
                snapshot.defaults.as_ref(),
                Some(&snapshot.symbol_item_map),
                Some(&snapshot.conformance_member_map),
                Some(&snapshot.enclosing_parameter_map),
                Some(&snapshot.trait_by_state_signature_map),
                Some(&snapshot.root_machine_by_source_name_map),
                std::borrow::Cow::Borrowed(snapshot.member_parameters.as_ref()),
            )
        } else {
            (
                defaults,
                None,
                None,
                None,
                None,
                None,
                std::borrow::Cow::Owned(member_parameters),
            )
        };
        let mut context = Self {
            checked_numeric,
            structural_laws: Vec::new(),
            machine_contract_ranges: FlatFnvMap::new(),
            machine_contract_texts: Vec::new(),
            callback_bound_violations,
            open_callback_binders,
            boundary_requires_ranges: FlatFnvMap::new(),
            boundary_requires: Vec::new(),
            boundary_display_names,
            finite_contracts,
            erased_structural_fields,
            layout_storage_records,
            deferred_const_initializers,
            qualified_record_bases,
            explicit_entry_spec,
            publication,
            target,
            indexed,
            syntax,
            local_aliases: std::sync::Arc::from([]),
            dense_index,
            resolved,
            typed,
            prepared,
            expression_const_slots: std::sync::Arc::from([]),
            callback_dependencies,
            defaults,
            symbol_to_record,
            symbol_to_machine,
            enclosing_parameters,
            prelude_enclosing_parameters,
            conformance_method_symbol_to_machine,
            symbol_to_boundary,
            application_to_boundary,
            selection_to_call,
            type_to_callable_contract,
            machine_to_descriptor,
            contract_signatures,
            boundary_groups,
            boundary_group_by_id,
            lowered_requirements,
            build_requests,
            build_protocols,
            root_bindings,
            build_entry_span,
            build_selections,
            description_boundaries,
            callables,
            numeric_boundaries,
            boundaries,
            spec_to_machine,
            symbol_to_item,
            prelude_symbol_to_item,
            symbol_to_conformance_member,
            prelude_symbol_to_conformance_member,
            member_parameters,
            type_to_record,
            data_instances,
            scalar_element_records,
            reference_records,
            derived_records,
            tuple_records,
            shared_byte_view_record,
            domain_items: Vec::new(),
            domain_slots_by_name_hash: FlatFnvMap::new(),
            domain_name_edges: Vec::new(),
            domain_name_by_symbol: FlatFnvMap::new(),
            data_type_by_symbol,
            trait_by_state_signature,
            prelude_trait_by_state_signature,
            root_machine_by_source_name,
            prelude_root_machine_by_source_name,
            nominal,
            nominal_indices,
            boundary_method,
            scalar_applications,
            clause_calls,
            layout_observations,
            issued_domains,
            generic_access_domains,
            content_projectors: Vec::new(),
            sources: None,
            nominal_source_owners,
            views,
            access_lifecycles,
            active_layouts: ActiveLayoutStack::default(),
            outer_spec_type_args: OuterSpecTypeArgsStack::default(),
            expanding_aliases: Vec::new(),
            type_to_callable_signature,
            next_field_id,
            next_case_id,
            record_metadata,
            records,
            data_type_requires_origins,
            package_schemas,
            opaque_representations,
            field_openings,
            machine_plans,
            plan_slots_by_source,
            operator_plans,
            trait_issuer_plans,
            erased_private_machines,
            erased_private_machine_set,
            selected_generic_members,
            selected_provider_methods,
            qualified_arguments,
            item_to_machine,
            service_aliases,
            service_keys,
            trait_records,
            builtin_generic_symbols,
            active_some_witnesses: Vec::new(),
            template_witness_params,
            some_witnesses_by_owner,
            exact_shifts,
            collection_contracts,
            call_site_to_boundary,
            activation_applications,
            delegated_boundaries,
            last_boundary_delegation,
            disambiguated_boundaries,
            specialized_boundary_methods,
            deferred_boundary_refusal,
            synthetic_conformance_specs,
            active_const_overrides: Vec::new(),
            evaluated_const_u64_args: Vec::new(),
            active_type_parameters: None,
            active_machine_type_parameters: None,
            active_spec_type_arg_refs: Vec::new(),
            active_alias_const_params: Vec::new(),
            pending_cleanups,
            theorem_parameters,
            theorem_param_bindings,
            pre_evaluated_parent_const_args,
            prepared_provider_selections,
        };
        context.bind_contract_sources(sources);
        context
    }

    pub(in super::super) fn push_derived_record(&mut self, record: RecordType) -> StructuralTypeId {
        let key = DerivedRecordKey::from_shape_and_multiplicity(&record.shape, record.multiplicity);
        let record_id = self.records.push(record);
        self.record_metadata.push(LoweredRecordMetadata::default());
        if let Some(key) = key {
            self.derived_records.insert_if_absent(key, record_id);
        }
        record_id
    }

    pub(super) fn local_alias_targets(
        &self,
        name: &syntax_trees::identifier::Identifier,
    ) -> impl Iterator<Item = TypeReferenceHandle> + '_ {
        let key = (name.source_span().source_id.0, name.as_str(self.syntax));
        let start = self
            .local_aliases
            .partition_point(|&(candidate, _)| candidate < key);
        let matches = &self.local_aliases[start..];
        let count = matches.partition_point(|&(candidate, _)| candidate == key);
        matches[..count].iter().map(|&(_, target)| target)
    }

    pub(super) fn alias_target(
        &self,
        reference: TypeReferenceHandle,
        name: &syntax_trees::identifier::Identifier,
    ) -> Option<TypeReferenceHandle> {
        if let Some(symbol) = self.resolved.type_symbol(self.dense_index, reference)
            && let Some(handle) = self.item_for_symbol(symbol.raw())
            && let Item::TypeAlias(alias) = self.syntax.items.item(handle)
            && alias.type_parameters.is_empty()
        {
            if alias.expansion.is_valid() {
                return Some(alias.expansion);
            }
            if alias.authored_expansion.is_valid() {
                return Some(alias.authored_expansion);
            }
        }
        self.local_alias_targets(name).next()
    }

    pub(crate) fn new(
        syntax: &'a SyntaxTrees,
        dense_index: &'a DenseSyntaxIndex,
        resolved: &'a ResolvedSideTable,
        typed: &'a TypedSideTable,
        prepared: &'a PreparedSideTable,
    ) -> Self {
        let mut member_parameters = Vec::new();
        let mut local_aliases = Vec::new();
        for item in syntax.root_items() {
            if let Item::TypeAlias(alias) = item
                && alias.type_parameters.is_empty()
            {
                let target = if alias.expansion.is_valid() {
                    alias.expansion
                } else {
                    alias.authored_expansion
                };
                if target.is_valid() {
                    let key = (
                        alias.name.source_span().source_id.0,
                        alias.name.as_str(syntax),
                    );
                    local_aliases.push((key, target));
                }
            }
            let Item::Conformance(conformance) = item else {
                continue;
            };
            for member in syntax.items.conformance_members(conformance.members) {
                let machine = match member {
                    syntax_trees::item::ConformanceMember::Machine(machine)
                    | syntax_trees::item::ConformanceMember::TraitDefault { machine, .. }
                    | syntax_trees::item::ConformanceMember::Synthesized(machine) => machine,
                    syntax_trees::item::ConformanceMember::Selection { .. } => continue,
                };
                let name = machine.name.source_span();
                member_parameters.push((
                    (name.source_id.0, name.span.start, name.span.end),
                    conformance.type_parameters,
                ));
            }
        }
        local_aliases.sort_by_key(|&(key, _)| key);
        member_parameters.sort_by_key(|&(span, _)| span);
        member_parameters.dedup_by_key(|row| row.0);
        Self::with_prescanned(
            syntax,
            dense_index,
            resolved,
            typed,
            prepared,
            std::borrow::Cow::Owned(member_parameters),
            local_aliases,
        )
    }

    pub(super) fn from_prelude_snapshot(
        syntax: &'a SyntaxTrees,
        dense_index: &'a DenseSyntaxIndex,
        resolved: &'a ResolvedSideTable,
        typed: &'a TypedSideTable,
        prepared: &'a PreparedSideTable,
        snapshot: &'a super::prelude_declarations::BuildPreludeDeclarations,
    ) -> Self {
        let mut local_aliases = Vec::with_capacity(snapshot.local_alias_items.len());
        for &item_handle in snapshot.local_alias_items.iter() {
            if let Item::TypeAlias(alias) = syntax.items.item(item_handle) {
                let target = if alias.expansion.is_valid() {
                    alias.expansion
                } else {
                    alias.authored_expansion
                };
                if target.is_valid() {
                    let key = (
                        alias.name.source_span().source_id.0,
                        alias.name.as_str(syntax),
                    );
                    local_aliases.push((key, target));
                }
            }
        }
        if local_aliases.len() > 1 && local_aliases.windows(2).any(|pair| pair[0].0 > pair[1].0) {
            local_aliases.sort_by_key(|&(key, _)| key);
        }
        let mut context = Self::with_prescanned(
            syntax,
            dense_index,
            resolved,
            typed,
            prepared,
            std::borrow::Cow::Borrowed(&snapshot.member_parameters),
            local_aliases,
        );
        context.defaults = &snapshot.defaults;
        context.prelude_symbol_to_item = Some(&snapshot.symbol_item_map);
        context.prelude_symbol_to_conformance_member = Some(&snapshot.conformance_member_map);
        context.prelude_enclosing_parameters = Some(&snapshot.enclosing_parameter_map);
        context.prelude_trait_by_state_signature = Some(&snapshot.trait_by_state_signature_map);
        context.prelude_root_machine_by_source_name =
            Some(&snapshot.root_machine_by_source_name_map);
        context
    }

    fn with_prescanned(
        syntax: &'a SyntaxTrees,
        dense_index: &'a DenseSyntaxIndex,
        resolved: &'a ResolvedSideTable,
        typed: &'a TypedSideTable,
        prepared: &'a PreparedSideTable,
        member_parameters: std::borrow::Cow<
            'a,
            [(
                (usize, usize, usize),
                arena::HandleSpan<syntax_trees::item::TypeParameter>,
            )],
        >,
        local_aliases: Vec<((usize, &'a str), syntax_trees::types::TypeReferenceHandle)>,
    ) -> Self {
        let mut data_type_by_symbol = FlatFnvMap::new();
        for (index, row) in typed.type_pool.rows.iter().enumerate() {
            if matches!(
                row.kind,
                typed_trees::side_table::TypeKind::Data
                    | typed_trees::side_table::TypeKind::GenericInstance
            ) && !data_type_by_symbol.contains_key(row.data_first)
            {
                data_type_by_symbol.insert(row.data_first, TypeId::from_zero_based(index));
            }
        }
        Self {
            member_parameters,
            local_aliases: std::sync::Arc::from(local_aliases),
            finite_contracts: Vec::new(),
            erased_structural_fields: FlatFnvMap::new(),
            layout_storage_records: Vec::new(),
            deferred_const_initializers: Vec::new(),
            qualified_record_bases: Vec::new(),
            explicit_entry_spec: None,
            callback_dependencies: Default::default(),
            structural_laws: Vec::new(),
            machine_contract_ranges: FlatFnvMap::new(),
            machine_contract_texts: Vec::new(),
            callback_bound_violations: Vec::new(),
            open_callback_binders: Vec::new(),
            boundary_requires_ranges: FlatFnvMap::new(),
            boundary_requires: Vec::new(),
            boundary_display_names: Vec::new(),
            publication: terminal_codec::TerminalPublication::Portable,
            target: super::SideTableTarget::default(),
            indexed: Default::default(),
            syntax,
            dense_index,
            resolved,
            typed,
            prepared,
            expression_const_slots: if prepared.expression_consts.is_empty() {
                std::sync::Arc::from([])
            } else {
                let mut max_slot = 0usize;
                for entry in &prepared.expression_consts {
                    max_slot = max_slot.max(entry.expression_slot as usize);
                }
                let table_len = max_slot
                    .saturating_add(1)
                    .min(dense_index.expressions.len());
                let mut slots = vec![0u32; table_len];
                for (entry_index, entry) in prepared.expression_consts.iter().enumerate() {
                    if let Some(cell) = slots.get_mut(entry.expression_slot as usize) {
                        *cell = u32::try_from(entry_index + 1)
                            .expect("expression_consts index fits u32");
                    }
                }
                std::sync::Arc::from(slots)
            },
            defaults: &[],
            symbol_to_record: FlatFnvMap::new(),
            symbol_to_machine: FlatFnvMap::new(),
            enclosing_parameters: FlatFnvMap::new(),
            prelude_enclosing_parameters: None,
            conformance_method_symbol_to_machine: FlatFnvMap::new(),
            symbol_to_boundary: FlatFnvMap::new(),
            application_to_boundary: FlatFnvMap::new(),
            selection_to_call: FlatFnvMap::new(),
            type_to_callable_contract: FlatFnvMap::new(),
            machine_to_descriptor: FlatFnvMap::new(),
            contract_signatures: FlatFnvMap::new(),
            boundary_groups: Vec::new(),
            boundary_group_by_id: FlatFnvMap::new(),
            lowered_requirements: Vec::new(),
            build_requests: Vec::new(),
            build_protocols: Vec::new(),
            root_bindings: Vec::new(),
            build_entry_span: None,
            build_selections: Vec::new(),
            description_boundaries: Vec::new(),
            callables: CallableNamespace::default(),
            numeric_boundaries: Vec::new(),
            checked_numeric: Vec::new(),
            boundaries: BoundaryNamespace::default(),
            spec_to_machine: vec![None; prepared.specialization_count()],
            symbol_to_item: FlatFnvMap::new(),
            prelude_symbol_to_item: None,
            symbol_to_conformance_member: FlatFnvMap::new(),
            prelude_symbol_to_conformance_member: None,
            type_to_record: FlatFnvMap::new(),
            data_instances: DataInstanceTable::default(),
            scalar_element_records: Vec::new(),
            reference_records: Default::default(),
            derived_records: DerivedRecordIndex::default(),
            tuple_records: Vec::new(),
            shared_byte_view_record: None,
            domain_items: Vec::new(),
            domain_slots_by_name_hash: FlatFnvMap::new(),
            domain_name_edges: Vec::new(),
            domain_name_by_symbol: FlatFnvMap::new(),
            data_type_by_symbol,
            trait_by_state_signature: FlatFnvMap::new(),
            prelude_trait_by_state_signature: None,
            root_machine_by_source_name: FlatFnvMap::new(),
            prelude_root_machine_by_source_name: None,
            nominal: Vec::new(),
            nominal_indices: NominalIndexTable::default(),
            boundary_method: None,
            scalar_applications: Vec::new(),
            clause_calls: Vec::new(),
            layout_observations: Vec::new(),
            issued_domains: Vec::new(),
            generic_access_domains: Vec::new(),
            content_projectors: Vec::new(),
            sources: None,
            nominal_source_owners: FlatFnvMap::default(),
            views: Vec::new(),
            access_lifecycles: Vec::new(),
            active_layouts: ActiveLayoutStack::default(),
            outer_spec_type_args: OuterSpecTypeArgsStack::default(),
            expanding_aliases: Vec::new(),
            type_to_callable_signature: Vec::new(),
            next_field_id: 1,
            next_case_id: 1,
            record_metadata: IdTable::default(),
            package_schemas: Vec::new(),
            opaque_representations: Vec::new(),
            field_openings: Default::default(),
            records: IdTable::default(),
            data_type_requires_origins: Vec::new(),
            machine_plans: Vec::new(),
            plan_slots_by_source: FlatFnvMap::new(),
            operator_plans: Vec::new(),
            trait_issuer_plans: Vec::new(),
            erased_private_machines: Vec::new(),
            erased_private_machine_set: FlatFnvMap::new(),
            qualified_arguments: Vec::new(),
            item_to_machine: FlatFnvMap::new(),
            service_aliases: Vec::new(),
            service_keys: Vec::new(),
            trait_records: Vec::new(),
            builtin_generic_symbols: Vec::new(),
            active_some_witnesses: Vec::new(),
            template_witness_params: Vec::new(),
            some_witnesses_by_owner: Vec::new(),
            exact_shifts: Vec::new(),
            collection_contracts: Vec::new(),
            call_site_to_boundary: FlatFnvMap::new(),
            activation_applications: Vec::new(),
            delegated_boundaries: Vec::new(),
            last_boundary_delegation: None,
            disambiguated_boundaries: Vec::new(),
            specialized_boundary_methods: Vec::new(),
            deferred_boundary_refusal: None,
            synthetic_conformance_specs: Vec::new(),
            selected_generic_members: Vec::new(),
            selected_provider_methods: Vec::new(),
            active_const_overrides: Vec::new(),
            evaluated_const_u64_args: Vec::new(),
            active_type_parameters: None,
            active_machine_type_parameters: None,
            active_spec_type_arg_refs: Vec::new(),
            active_alias_const_params: Vec::new(),
            pending_cleanups: Vec::new(),
            theorem_parameters: Vec::new(),
            theorem_param_bindings: Vec::new(),
            pre_evaluated_parent_const_args: Vec::new(),
            prepared_provider_selections: &[],
        }
    }

    pub(super) fn machine_contract_ranges_len(&self) -> usize {
        self.machine_contract_ranges.len()
    }

    pub(super) fn set_machine_contract_texts(
        &mut self,
        machine_id: MachineId,
        requires: Vec<crate::ClauseText>,
        ensures: Vec<crate::ClauseText>,
    ) {
        if requires.is_empty() && ensures.is_empty() {
            return;
        }
        let req_start =
            u32::try_from(self.machine_contract_texts.len()).expect("contract text pool fits u32");
        self.machine_contract_texts.extend(requires);
        let req_end =
            u32::try_from(self.machine_contract_texts.len()).expect("contract text pool fits u32");
        self.machine_contract_texts.extend(ensures);
        let ens_end =
            u32::try_from(self.machine_contract_texts.len()).expect("contract text pool fits u32");
        self.machine_contract_ranges.insert(
            arena::NumericId::get(machine_id),
            (machine_id, req_start, req_end, ens_end),
        );
    }

    pub(super) fn clone_machine_contract_texts(
        &self,
        machine_id: MachineId,
    ) -> (Vec<crate::ClauseText>, Vec<crate::ClauseText>) {
        let Some(&(_, req_start, req_end, ens_end)) = self
            .machine_contract_ranges
            .get(arena::NumericId::get(machine_id))
        else {
            return (Vec::new(), Vec::new());
        };
        let rs = req_start as usize;
        let re = req_end as usize;
        let ee = ens_end as usize;
        (
            self.machine_contract_texts[rs..re].to_vec(),
            self.machine_contract_texts[re..ee].to_vec(),
        )
    }

    pub(crate) fn lookup_parameter_carrier_read_only(
        &self,
        machine_id: MachineId,
        type_reference: TypeReferenceHandle,
        type_id: TypeId,
        spec_type_arguments: &[u32],
        active_type_parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
        active_spec_type_arg_refs: &[TypeReferenceHandle],
    ) -> Checked<Option<Option<ValueType>>> {
        if self.slice_reference_access(type_id) != Some(language_core::ReferenceAccess::Mutable) {
            return self.lookup_type_for_reference_read_only(
                machine_id,
                type_reference,
                type_id,
                spec_type_arguments,
                active_type_parameters,
                active_spec_type_arg_refs,
            );
        }
        let inner = self
            .typed
            .type_pool
            .row(type_id)
            .and_then(|row| TypeId::new(row.data_first))
            .ok_or_else(|| Unserved::Type("missing slice referent").at_machine(machine_id))?;
        let Some(mut carrier) = self.lookup_type_for_reference_read_only(
            machine_id,
            type_reference,
            inner,
            spec_type_arguments,
            active_type_parameters,
            active_spec_type_arg_refs,
        )?
        else {
            return Ok(None);
        };
        if let Some(ValueType::Record(record_id, _, _)) = &mut carrier
            && let Some(record) = self.records.get(*record_id)
            && matches!(record.shape, StorageShape::ElementView { access: None, .. })
            && record.multiplicity == StructuralMultiplicity::Linear
        {
            let identity = format!("borrowed#{}", record.identity);
            let Some(existing) = self
                .records
                .iter()
                .find_map(|(id, row)| (row.identity.as_ref() == identity.as_str()).then_some(id))
            else {
                return Ok(None);
            };
            *record_id = existing;
        }
        Ok(Some(carrier))
    }

    pub(super) fn take_machine_contract_texts(
        &mut self,
        machine_id: MachineId,
    ) -> (Vec<crate::ClauseText>, Vec<crate::ClauseText>) {
        let Some(&mut (_, ref mut req_start, ref mut req_end, ref mut ens_end)) = self
            .machine_contract_ranges
            .get_mut(arena::NumericId::get(machine_id))
        else {
            return (Vec::new(), Vec::new());
        };
        let rs = *req_start as usize;
        let re = *req_end as usize;
        let ee = *ens_end as usize;
        *req_start = 0;
        *req_end = 0;
        *ens_end = 0;
        (
            self.machine_contract_texts[rs..re].to_vec(),
            self.machine_contract_texts[re..ee].to_vec(),
        )
    }

    pub(super) fn set_boundary_requires(
        &mut self,
        boundary_id: BoundaryMachineId,
        formals: impl IntoIterator<Item = std::sync::Arc<str>>,
        clauses: Vec<crate::ClauseText>,
    ) {
        let start =
            u32::try_from(self.boundary_requires.len()).expect("boundary requires pool fits u32");
        self.boundary_requires
            .extend(formals.into_iter().map(BoundaryRequireItem::Formal));
        self.boundary_requires
            .extend(clauses.into_iter().map(BoundaryRequireItem::Clause));
        let end =
            u32::try_from(self.boundary_requires.len()).expect("boundary requires pool fits u32");
        self.boundary_requires_ranges
            .insert(boundary_id.get(), (start, end));
    }

    pub(super) fn boundary_requires_for(
        &self,
        boundary_id: BoundaryMachineId,
    ) -> Option<&[BoundaryRequireItem]> {
        let &(start, end) = self.boundary_requires_ranges.get(boundary_id.get())?;
        Some(&self.boundary_requires[start as usize..end as usize])
    }

    pub(super) fn nominal_source(
        &self,
        source: source_text::SourceId,
        name: &str,
        machine: MachineId,
    ) -> Checked<super::declarations::NominalSource> {
        self.nominal_source_owners
            .get(source.0)
            .map(|owner| owner.declaration(name))
            .ok_or_else(|| {
                Unserved::Type("missing nominal declaration source owner").at_machine(machine)
            })
    }

    pub(super) fn bind_contract_sources(
        &mut self,
        sources: Option<&'a source_symbol_table::source_inputs::SourceMap>,
    ) {
        self.sources = sources;
        // Only the selected source map supplies nominal owners. A source
        // without a usable owner is diagnosed at the requesting declaration.
        self.nominal_source_owners.clear();
        if let Some(sources) = sources {
            for file in sources.selected_files() {
                if let Some(owner) = super::declarations::NominalSourceOwner::resolve(sources, file)
                {
                    self.nominal_source_owners.insert(file.source_id.0, owner);
                }
            }
        }
        for &item in &self.syntax.roots.items {
            if let Item::Machine(machine) = self.syntax.items.item(item)
                && super::contracts::content::is_projection(self, machine)
                && let Some(symbol) = self.resolved.item_symbol(self.dense_index, item)
                && let Some(owner) = self.resolved.attached_owner(symbol)
            {
                self.content_projectors.push((symbol, owner, machine));
            }
        }
    }

    pub(super) fn record_erased_private_machine(&mut self, symbol_id: u32) {
        if self
            .erased_private_machine_set
            .insert(symbol_id, ())
            .is_none()
        {
            self.erased_private_machines.push(symbol_id);
        }
    }

    pub(super) fn push_machine_plan(&mut self, mut plan: LoweredMachinePlan) {
        let slot = self.machine_plans.len();
        plan.next_slot_for_source = None;
        if let Some((_, last_slot)) = self.plan_slots_by_source.get_mut(plan.source) {
            self.machine_plans[*last_slot].next_slot_for_source = Some(slot);
            *last_slot = slot;
        } else {
            self.plan_slots_by_source.insert(plan.source, (slot, slot));
        }
        if let Some(declaration) = self.machine_decl(plan.source) {
            if plan.state_index == 0 {
                if let Some(spelling) = declaration.spelling {
                    self.operator_plans.push((spelling, slot));
                }
                let candidate = match plan.source {
                    MachineSource::Item(_) => !declaration.satisfies.is_empty(),
                    MachineSource::TraitDefault { .. }
                    | MachineSource::ConformanceMember { .. } => true,
                };
                if candidate {
                    self.trait_issuer_plans.push(slot);
                }
            }
        } else {
            // Preserve issuer's refusal on a missing declaration, even for a
            // non-entry state. No policy may silently skip a malformed plan.
            self.trait_issuer_plans.push(slot);
        }
        self.machine_plans.push(plan);
    }

    pub(super) fn first_machine_for_source(&self, source: MachineSource) -> Option<MachineId> {
        let &(first_slot, _) = self.plan_slots_by_source.get(source)?;
        self.machine_plans
            .get(first_slot)
            .map(|plan| plan.machine_id)
    }

    pub(super) fn plans_for_source(
        &self,
        source: MachineSource,
    ) -> impl Iterator<Item = &LoweredMachinePlan> {
        let mut next = self
            .plan_slots_by_source
            .get(source)
            .map(|&(first_slot, _)| first_slot);
        std::iter::from_fn(move || {
            let slot = next?;
            let plan = self.machine_plans.get(slot)?;
            next = plan.next_slot_for_source;
            Some(plan)
        })
    }

    pub(super) fn machine_plan(&self, machine: MachineId) -> Option<&LoweredMachinePlan> {
        // Plans are appended in signature order. Synthetic machines can lack a plan.
        let slot = self
            .machine_plans
            .binary_search_by_key(&machine, |plan| plan.machine_id)
            .ok()?;
        self.machine_plans.get(slot)
    }

    pub(crate) fn plan_type_args(&self, plan: &LoweredMachinePlan) -> &[u32] {
        if let Some(spec_id) = plan.spec_id {
            self.prepared.specialization_type_args(spec_id)
        } else if let Some(synth_idx) = plan.synthetic_spec {
            self.synthetic_conformance_specs
                .get(synth_idx)
                .map_or(&[], |spec| spec.type_args.as_ref())
        } else {
            &[]
        }
    }

    /// Both static declaration IDs and forwarded descriptors must implement the bound.
    pub(super) fn service_implementation(
        &self,
        argument: u32,
        bound: TypeReferenceHandle,
    ) -> Option<ItemHandle> {
        if let Some(symbol) = prepared_source::side_table::decode_spec_symbol(argument) {
            let implementation = SymbolId::new(symbol)?;
            let required = self.resolved.type_symbol(self.dense_index, bound)?;
            if !self
                .resolved
                .has_static_conformance(implementation, required)
            {
                return None;
            }
            return self.item_for_symbol(symbol);
        }
        let descriptor = TypeId::new(argument)?;
        let row = self.typed.type_pool.row(descriptor)?;
        if row.kind != TypeKind::Data {
            return None;
        }
        let implementation = SymbolId::new(row.data_first)?;
        let required = self.resolved.type_symbol(self.dense_index, bound)?;
        if self
            .typed
            .symbol_type(implementation.zero_based_index() as u32)
            != Some(descriptor)
            || !self
                .resolved
                .has_static_conformance(implementation, required)
        {
            return None;
        }
        self.item_for_symbol(implementation.raw())
    }

    pub(crate) fn plan_const_overrides(&self, plan: &LoweredMachinePlan) -> &[(usize, u64)] {
        if let Some(synth_idx) = plan.synthetic_spec {
            self.synthetic_conformance_specs
                .get(synth_idx)
                .map_or(&[], |spec| spec.const_overrides.as_ref())
        } else {
            &[]
        }
    }

    pub(crate) fn plan_type_arg_refs(
        &self,
        plan: Option<LoweredMachinePlan>,
    ) -> Vec<TypeReferenceHandle> {
        let mut refs = plan
            .and_then(|entry| entry.spec_id)
            .map(|spec_id| self.spec_type_arg_refs_for(Some(spec_id)))
            .unwrap_or_default();
        if let Some(synth_idx) = plan.and_then(|entry| entry.synthetic_spec)
            && let Some(synth) = self.synthetic_conformance_specs.get(synth_idx)
            && !synth.type_arg_refs.is_empty()
        {
            if refs.len() < synth.type_arg_refs.len() {
                refs.resize(synth.type_arg_refs.len(), TypeReferenceHandle::invalid());
            }
            for (slot, &handle) in synth.type_arg_refs.iter().enumerate() {
                if handle.is_valid() {
                    refs[slot] = handle;
                }
            }
        }
        refs
    }

    pub(crate) fn call_site_boundary_count(&self) -> usize {
        self.call_site_to_boundary.len()
    }

    pub(crate) fn bind_call_site_boundary(
        &mut self,
        scope: BoundaryCallSiteScope,
        expression_slot: u32,
        boundary_id: BoundaryMachineId,
    ) {
        let site = BoundaryCallSite {
            scope,
            expression_slot,
        };
        // The first binding of a call site is the selected one.
        if !self.call_site_to_boundary.contains_key(site) {
            self.call_site_to_boundary.insert(site, boundary_id);
        }
    }

    pub(crate) fn boundary_for_call_site(
        &self,
        scope: BoundaryCallSiteScope,
        call_expression: ExpressionHandle,
    ) -> Option<BoundaryMachineId> {
        let expression_slot = self.dense_index.expression_slot(call_expression)?;
        self.call_site_to_boundary
            .get(BoundaryCallSite {
                scope,
                expression_slot,
            })
            .copied()
    }

    pub(super) fn some_witness_for_owner_param(
        &self,
        owner_symbol: u32,
        parameter_index: usize,
    ) -> Option<StructuralTypeId> {
        self.some_witnesses_by_owner
            .iter()
            .rev()
            .find(|(owner, index, _)| *owner == owner_symbol && *index == parameter_index)
            .map(|(_, _, id)| *id)
    }

    pub(super) fn active_some_witness_for_param(
        &self,
        parameter_index: usize,
    ) -> Option<StructuralTypeId> {
        self.active_some_witnesses
            .iter()
            .rev()
            .find_map(|&(witness_index, record_id)| {
                (witness_index == parameter_index).then_some(record_id)
            })
    }

    fn data_all_type_params_existential(&self, definition: &DataDefinition) -> bool {
        self.syntax
            .items
            .type_parameters(definition.type_parameters)
            .iter()
            .all(|param| matches!(param.kind, syntax_trees::item::TypeParameterKind::SomeType))
    }

    pub(crate) fn register_builtin_generic_symbol(
        &mut self,
        symbol_id: u32,
        kind: BuiltinGenericSymbolKind,
    ) {
        if symbol_id != 0 && !self.builtin_generic_symbols.contains(&(symbol_id, kind)) {
            self.builtin_generic_symbols.push((symbol_id, kind));
        }
    }

    pub(crate) fn register_builtin_atomic_generic_symbol(&mut self, symbol_id: u32) {
        self.register_builtin_generic_symbol(symbol_id, BuiltinGenericSymbolKind::Atomic);
    }

    pub(crate) fn register_builtin_unsigned_width_symbol(&mut self, symbol_id: u32) {
        self.register_builtin_generic_symbol(symbol_id, BuiltinGenericSymbolKind::UnsignedWidth);
    }

    pub(crate) fn register_builtin_signed_width_symbol(&mut self, symbol_id: u32) {
        self.register_builtin_generic_symbol(symbol_id, BuiltinGenericSymbolKind::SignedWidth);
    }

    #[inline]
    pub(crate) fn is_builtin_atomic_generic_symbol(&self, symbol_id: u32) -> bool {
        self.builtin_generic_symbols
            .contains(&(symbol_id, BuiltinGenericSymbolKind::Atomic))
    }

    #[inline]
    pub(crate) fn is_builtin_unsigned_width_symbol(&self, symbol_id: u32) -> bool {
        self.builtin_generic_symbols
            .contains(&(symbol_id, BuiltinGenericSymbolKind::UnsignedWidth))
    }

    #[inline]
    pub(crate) fn is_builtin_signed_width_symbol(&self, symbol_id: u32) -> bool {
        self.builtin_generic_symbols
            .contains(&(symbol_id, BuiltinGenericSymbolKind::SignedWidth))
    }

    pub(super) fn register_preindexed_builtin_atomic_record(
        &mut self,
        symbol_id: u32,
        name: &str,
        cell: semantic_vocabulary::AtomicCellType,
    ) {
        if symbol_id == 0
            || self.record_for_symbol(symbol_id).is_some()
            || self.item_for_symbol(symbol_id).is_some()
        {
            return;
        }
        let record_id = self.push_derived_record(RecordType::structural(
            std::sync::Arc::from(name),
            terminal_psi::StructuralMultiplicity::Affine,
            crate::body::StorageShape::AtomicCell(cell, crate::body::Qualification::NONE),
        ));
        self.bind_symbol_record(symbol_id, record_id);
    }

    pub(super) fn take_symbol_item_map(&mut self) -> FlatFnvMap<u32, ItemHandle> {
        std::mem::take(&mut self.symbol_to_item)
    }

    pub(super) fn take_conformance_member_map(&mut self) -> FlatFnvMap<u32, (ItemHandle, usize)> {
        std::mem::take(&mut self.symbol_to_conformance_member)
    }

    pub(super) fn take_enclosing_parameter_map(
        &mut self,
    ) -> FlatFnvMap<usize, arena::HandleSpan<syntax_trees::item::TypeParameter>> {
        std::mem::take(&mut self.enclosing_parameters)
    }

    pub(super) fn take_trait_by_state_signature_map(
        &mut self,
    ) -> FlatFnvMap<(u32, u32), ItemHandle> {
        std::mem::take(&mut self.trait_by_state_signature)
    }

    pub(super) fn take_root_machine_by_source_name_map(
        &mut self,
    ) -> FlatFnvMap<(u32, u64), ItemHandle> {
        std::mem::take(&mut self.root_machine_by_source_name)
    }

    pub(super) fn export_callable_signature_bindings(&self) -> Vec<(u32, StateSignatureHandle)> {
        self.type_to_callable_signature.clone()
    }

    pub(super) fn export_builtin_generic_symbols(&self) -> Vec<(u32, BuiltinGenericSymbolKind)> {
        self.builtin_generic_symbols.clone()
    }

    pub(super) fn intern_state_snapshot(
        &self,
    ) -> super::prelude_declarations::SideTableInternSnapshot {
        use std::sync::Arc;
        super::prelude_declarations::SideTableInternSnapshot {
            records: self.records.clone(),
            record_metadata: self.record_metadata.clone(),
            next_field_id: self.next_field_id,
            next_case_id: self.next_case_id,
            type_to_record: self.type_to_record.clone(),
            data_instances: self.data_instances.clone(),
            scalar_element_records: Arc::from(self.scalar_element_records.as_slice()),
            reference_records: self.reference_records.clone(),
            derived_records: self.derived_records.clone(),
            tuple_records: Arc::from(self.tuple_records.as_slice()),
            shared_byte_view_record: self.shared_byte_view_record,
            symbol_to_record: self.symbol_to_record.clone(),
            scalar_applications: Arc::from(self.scalar_applications.as_slice()),
            nominal: Arc::from(self.nominal.as_slice()),
            nominal_indices: self.nominal_indices.clone(),
            data_type_requires_origins: self
                .data_type_requires_origins
                .iter()
                .map(|(id, origins)| (*id, Arc::from(origins.as_slice())))
                .collect(),
            pending_cleanups: Arc::from(self.pending_cleanups.as_slice()),
            issued_domains: Arc::from(self.issued_domains.as_slice()),
            generic_access_domains: Arc::from(self.generic_access_domains.as_slice()),
            trait_records: Arc::from(self.trait_records.as_slice()),
            service_keys: Arc::from(self.service_keys.as_slice()),
            service_aliases: Arc::from(self.service_aliases.as_slice()),
            layout_observations: Arc::from(self.layout_observations.as_slice()),
            qualified_record_bases: Arc::from(self.qualified_record_bases.as_slice()),
            boundaries: self.boundaries.clone(),
            disambiguated_boundaries: Arc::from(self.disambiguated_boundaries.as_slice()),
            build_requests: Arc::from(self.build_requests.as_slice()),
            build_protocols: Arc::from(self.build_protocols.as_slice()),
            description_boundaries: Arc::from(self.description_boundaries.as_slice()),
            boundary_requires_ranges: self.boundary_requires_ranges.clone(),
            boundary_requires: Arc::from(self.boundary_requires.as_slice()),
            boundary_display_names: Arc::from(self.boundary_display_names.as_slice()),
            lowered_requirements: Arc::from(self.lowered_requirements.as_slice()),
            selected_generic_members: Arc::from(self.selected_generic_members.as_slice()),
            symbol_to_boundary: self.symbol_to_boundary.clone(),
            application_to_boundary: self.application_to_boundary.clone(),
            boundary_groups: Arc::from(self.boundary_groups.as_slice()),
            boundary_group_by_id: self.boundary_group_by_id.clone(),
        }
    }

    pub(super) fn restore_intern_state(
        &mut self,
        snap: &super::prelude_declarations::SideTableInternSnapshot,
    ) {
        fn restore_vec<T: Clone>(dst: &mut Vec<T>, src: &[T]) {
            dst.clear();
            dst.extend_from_slice(src);
        }

        self.records.clone_from(&snap.records);
        self.record_metadata.clone_from(&snap.record_metadata);
        self.next_field_id = snap.next_field_id;
        self.next_case_id = snap.next_case_id;
        self.type_to_record.clone_from(&snap.type_to_record);
        self.data_instances.clone_from(&snap.data_instances);
        restore_vec(
            &mut self.scalar_element_records,
            &snap.scalar_element_records,
        );
        self.reference_records.clone_from(&snap.reference_records);
        self.derived_records.clone_from(&snap.derived_records);
        restore_vec(&mut self.tuple_records, &snap.tuple_records);
        self.shared_byte_view_record = snap.shared_byte_view_record;
        self.symbol_to_record.clone_from(&snap.symbol_to_record);
        restore_vec(&mut self.scalar_applications, &snap.scalar_applications);
        restore_vec(&mut self.nominal, &snap.nominal);
        self.nominal_indices.clone_from(&snap.nominal_indices);
        self.data_type_requires_origins.clear();
        self.data_type_requires_origins.extend(
            snap.data_type_requires_origins
                .iter()
                .map(|(id, origins)| (*id, origins.to_vec())),
        );
        restore_vec(&mut self.pending_cleanups, &snap.pending_cleanups);
        restore_vec(&mut self.issued_domains, &snap.issued_domains);
        restore_vec(
            &mut self.generic_access_domains,
            &snap.generic_access_domains,
        );
        restore_vec(&mut self.trait_records, &snap.trait_records);
        restore_vec(&mut self.service_keys, &snap.service_keys);
        restore_vec(&mut self.service_aliases, &snap.service_aliases);
        restore_vec(&mut self.layout_observations, &snap.layout_observations);
        restore_vec(
            &mut self.qualified_record_bases,
            &snap.qualified_record_bases,
        );
        self.boundaries.clone_from(&snap.boundaries);
        restore_vec(
            &mut self.disambiguated_boundaries,
            &snap.disambiguated_boundaries,
        );
        restore_vec(&mut self.build_requests, &snap.build_requests);
        restore_vec(&mut self.build_protocols, &snap.build_protocols);
        restore_vec(
            &mut self.description_boundaries,
            &snap.description_boundaries,
        );
        self.boundary_requires_ranges
            .clone_from(&snap.boundary_requires_ranges);
        restore_vec(&mut self.boundary_requires, &snap.boundary_requires);
        restore_vec(
            &mut self.boundary_display_names,
            &snap.boundary_display_names,
        );
        restore_vec(&mut self.lowered_requirements, &snap.lowered_requirements);
        restore_vec(
            &mut self.selected_generic_members,
            &snap.selected_generic_members,
        );
        self.symbol_to_boundary.clone_from(&snap.symbol_to_boundary);
        self.application_to_boundary
            .clone_from(&snap.application_to_boundary);
        restore_vec(&mut self.boundary_groups, &snap.boundary_groups);
        self.boundary_group_by_id
            .clone_from(&snap.boundary_group_by_id);
    }

    pub(super) fn populate_elaboration_boundary_diagnostics(
        &self,
        elaboration: &mut crate::Elaboration,
    ) {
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

    pub(super) fn pass3c_pre_state_matches(
        &self,
        pre: &super::prelude_declarations::InternPreKey,
    ) -> bool {
        self.boundaries.rows.is_empty()
            && self.disambiguated_boundaries.is_empty()
            && self.build_requests.is_empty()
            && self.build_protocols.is_empty()
            && self.description_boundaries.is_empty()
            && self.boundary_requires.is_empty()
            && self.boundary_display_names.is_empty()
            && self.lowered_requirements.is_empty()
            && self.selected_generic_members.is_empty()
            && self.symbol_to_boundary.is_empty()
            && self.application_to_boundary.is_empty()
            && self.boundary_groups.is_empty()
            && self.boundary_group_by_id.is_empty()
            && self.service_keys.is_empty()
            && self.service_aliases.is_empty()
            && self.next_field_id == pre.next_field_id
            && self.next_case_id == pre.next_case_id
            && self.shared_byte_view_record == pre.shared_byte_view_record
            && self.records.len() == pre.records.len()
            && self
                .records
                .iter()
                .map(|(_, record)| record)
                .zip(pre.records.iter())
                .all(|(current, previous)| current == previous)
            && self.scalar_applications.as_slice() == &*pre.scalar_applications
            && self.nominal.as_slice() == &*pre.nominal
            && self.data_type_requires_origins.len() == pre.data_type_requires_origins.len()
            && self
                .data_type_requires_origins
                .iter()
                .zip(pre.data_type_requires_origins.iter())
                .all(|((cur_id, cur_origins), (pre_id, pre_origins))| {
                    cur_id == pre_id && cur_origins.as_slice() == &**pre_origins
                })
            && self.scalar_element_records.as_slice() == &*pre.scalar_element_records
            && self.tuple_records.as_slice() == &*pre.tuple_records
    }

    pub(super) fn intern_pre_key(&self) -> super::prelude_declarations::InternPreKey {
        use std::sync::Arc;
        super::prelude_declarations::InternPreKey {
            next_field_id: self.next_field_id,
            next_case_id: self.next_case_id,
            shared_byte_view_record: self.shared_byte_view_record,
            records: self
                .records
                .iter()
                .map(|(_, record)| record.clone())
                .collect(),
            boundaries: self
                .boundaries
                .rows
                .iter()
                .map(|(_, boundary)| boundary.clone())
                .collect(),
            service_keys: Arc::from(self.service_keys.as_slice()),
            scalar_applications: Arc::from(self.scalar_applications.as_slice()),
            nominal: Arc::from(self.nominal.as_slice()),
            data_type_requires_origins: self
                .data_type_requires_origins
                .iter()
                .map(|(id, origins)| (*id, Arc::from(origins.as_slice())))
                .collect(),
            scalar_element_records: Arc::from(self.scalar_element_records.as_slice()),
            tuple_records: Arc::from(self.tuple_records.as_slice()),
        }
    }

    pub(super) fn tail_pre_state_matches(
        &self,
        pre: &super::prelude_declarations::InternPreKey,
    ) -> bool {
        self.next_field_id == pre.next_field_id
            && self.next_case_id == pre.next_case_id
            && self.shared_byte_view_record == pre.shared_byte_view_record
            && self.records.len() == pre.records.len()
            && self
                .records
                .iter()
                .map(|(_, record)| record)
                .zip(pre.records.iter())
                .all(|(current, previous)| current == previous)
            && self.boundaries.rows.len() == pre.boundaries.len()
            && self
                .boundaries
                .rows
                .iter()
                .map(|(_, boundary)| boundary)
                .zip(pre.boundaries.iter())
                .all(|(current, previous)| current == previous)
            && self.service_keys.as_slice() == &*pre.service_keys
            && self.scalar_applications.as_slice() == &*pre.scalar_applications
            && self.nominal.as_slice() == &*pre.nominal
            && self.data_type_requires_origins.len() == pre.data_type_requires_origins.len()
            && self
                .data_type_requires_origins
                .iter()
                .zip(pre.data_type_requires_origins.iter())
                .all(|((cur_id, cur_origins), (pre_id, pre_origins))| {
                    cur_id == pre_id && cur_origins.as_slice() == &**pre_origins
                })
            && self.scalar_element_records.as_slice() == &*pre.scalar_element_records
            && self.tuple_records.as_slice() == &*pre.tuple_records
    }

    pub(super) fn tail_binding_snapshot(
        &self,
        _spec_count_before: usize,
        plans_before: usize,
        item_to_machine_before: usize,
        operator_plans_before: usize,
        trait_issuer_plans_before: usize,
        exact_shifts_before: usize,
        erased_before: usize,
        contract_texts_before: usize,
        symbol_to_machine_before: &FlatFnvMap<u32, MachineId>,
        conformance_sym_before: &FlatFnvMap<u32, MachineId>,
    ) -> super::prelude_declarations::TailBindingSnapshot {
        use std::sync::Arc;
        let plans: Arc<[_]> = Arc::from(&self.machine_plans[plans_before..]);
        let spec_key_of = |spec_id: SpecId| -> (u32, Arc<[u32]>) {
            let entry = self.prepared.specs[spec_id.zero_based_index()];
            let arguments = Arc::from(self.prepared.specialization_type_args(spec_id));
            (entry.declaration_symbol_id, arguments)
        };
        let plan_spec_keys: Arc<[Option<(u32, Arc<[u32]>)>]> = plans
            .iter()
            .map(|plan| plan.spec_id.map(spec_key_of))
            .collect();
        let first_tail_id = plans
            .first()
            .map(|plan| plan.machine_id.get())
            .unwrap_or(u64::MAX);
        let mut all_spec_keys = Vec::new();
        for (slot, entry) in self.spec_to_machine.iter().enumerate() {
            if let Some(machine_id) = entry
                && machine_id.get() >= first_tail_id
            {
                let spec_id = SpecId::from_zero_based(slot);
                all_spec_keys.push((spec_key_of(spec_id), *machine_id));
            }
        }
        let mut new_symbol_bindings = Vec::new();
        for &(symbol, machine_id) in self.symbol_to_machine.iter() {
            if symbol_to_machine_before.get(symbol).copied() != Some(machine_id) {
                new_symbol_bindings.push((symbol, machine_id));
            }
        }
        let mut new_conformance_bindings = Vec::new();
        for &(symbol, machine_id) in self.conformance_method_symbol_to_machine.iter() {
            if conformance_sym_before.get(symbol).copied() != Some(machine_id) {
                new_conformance_bindings.push((symbol, machine_id));
            }
        }
        let mut contract_texts = Vec::new();
        for &(_, (machine_id, req_start, req_end, ens_end)) in
            &self.machine_contract_ranges.as_entries()[contract_texts_before..]
        {
            for clause in &self.machine_contract_texts[req_start as usize..req_end as usize] {
                contract_texts.push((machine_id, false, clause.clone()));
            }
            for clause in &self.machine_contract_texts[req_end as usize..ens_end as usize] {
                contract_texts.push((machine_id, true, clause.clone()));
            }
        }
        super::prelude_declarations::TailBindingSnapshot {
            plans,
            plan_spec_keys,
            all_spec_keys: Arc::from(all_spec_keys),
            symbol_bindings: Arc::from(new_symbol_bindings),
            conformance_bindings: Arc::from(new_conformance_bindings),
            item_to_machine: self.item_to_machine.as_entries()[item_to_machine_before..]
                .iter()
                .map(|&(DeclarationItem(item), machine_id)| (item, machine_id))
                .collect(),
            operator_plans: Arc::from(&self.operator_plans[operator_plans_before..]),
            trait_issuer_plans: Arc::from(&self.trait_issuer_plans[trait_issuer_plans_before..]),
            exact_shifts: Arc::from(&self.exact_shifts[exact_shifts_before..]),
            erased_private_machines: Arc::from(&self.erased_private_machines[erased_before..]),
            contract_texts: Arc::from(contract_texts),
        }
    }

    pub(super) fn restore_tail_bindings_resolved(
        &mut self,
        snap: &super::prelude_declarations::TailBindingSnapshot,
        resolved_plan_specs: &[Option<SpecId>],
        resolved_extra_specs: &[(SpecId, MachineId)],
    ) {
        for (plan_index, &plan) in snap.plans.iter().enumerate() {
            let mut remapped = plan;
            remapped.spec_id = resolved_plan_specs[plan_index];
            if let Some(live_spec) = remapped.spec_id {
                self.bind_spec_machine(live_spec, remapped.machine_id);
            }
            self.push_machine_plan(remapped);
        }
        for &(live_spec, machine_id) in resolved_extra_specs {
            self.bind_spec_machine(live_spec, machine_id);
        }
        for &(sym, machine_id) in snap.symbol_bindings.iter() {
            self.bind_symbol_machine(sym, machine_id);
        }
        for &(sym, machine_id) in snap.conformance_bindings.iter() {
            self.bind_symbol_machine(sym, machine_id);
        }
        for &(item, machine_id) in snap.item_to_machine.iter() {
            self.bind_item_machine(item, machine_id);
        }
        self.operator_plans.extend_from_slice(&snap.operator_plans);
        self.trait_issuer_plans
            .extend_from_slice(&snap.trait_issuer_plans);
        self.exact_shifts.extend_from_slice(&snap.exact_shifts);
        for &erased in snap.erased_private_machines.iter() {
            self.record_erased_private_machine(erased);
        }
        for group in snap.contract_texts.chunk_by(|a, b| a.0 == b.0) {
            let machine_id = group[0].0;
            let mut requires = Vec::new();
            let mut ensures = Vec::new();
            for (_, is_ensures, clause) in group {
                if *is_ensures {
                    ensures.push(clause.clone());
                } else {
                    requires.push(clause.clone());
                }
            }
            self.set_machine_contract_texts(machine_id, requires, ensures);
        }
    }

    pub(super) fn clone_symbol_to_machine(&self) -> FlatFnvMap<u32, MachineId> {
        self.symbol_to_machine.clone()
    }

    pub(super) fn item_to_machine_len(&self) -> usize {
        self.item_to_machine.len()
    }

    pub(super) fn operator_plans_len(&self) -> usize {
        self.operator_plans.len()
    }

    pub(super) fn clone_conformance_symbol_to_machine(&self) -> FlatFnvMap<u32, MachineId> {
        self.conformance_method_symbol_to_machine.clone()
    }
    pub(super) fn restore_prelude_pass1_bindings(
        &mut self,
        snapshot: &super::prelude_declarations::BuildPreludeDeclarations,
    ) {
        for &(symbol_id, handle) in snapshot.domain_bindings.iter() {
            if let Item::Domain(domain_def) = self.syntax.items.item(handle) {
                let name = domain_def.name.as_str(self.syntax);
                self.bind_domain(symbol_id, name, handle);
            }
        }
        for &(raw_type_id, signature) in snapshot.callable_signature_bindings.iter() {
            if let Some(type_id) = typed_trees::side_table::TypeId::new(raw_type_id) {
                self.bind_callable_signature(type_id, signature);
            }
        }
    }
}

pub(super) fn float_constant(
    literal: &numeric_literals::FloatLiteral,
    expected: Option<ScalarType>,
) -> (IeeeFloatFormat, semantic_vocabulary::IeeeFloatValue) {
    use numeric_literals::FloatFormat;
    use semantic_vocabulary::IeeeFloatValue;
    let format = match literal.landing() {
        Some(FloatFormat::F32) => IeeeFloatFormat::Binary32,
        Some(FloatFormat::F64) => IeeeFloatFormat::Binary64,
        None => match expected {
            Some(ScalarType::IeeeFloat(format)) => format,
            _ => IeeeFloatFormat::Binary64,
        },
    };
    let value = match format {
        IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(literal.f32_bits()),
        IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(literal.value_f64().to_bits()),
    };
    (format, value)
}

#[test]
fn materialized_float_keeps_its_declared_width_without_a_text_suffix() {
    let literal = numeric_literals::FloatLiteral::parse("1.25f32").unwrap();
    assert_eq!(
        float_constant(
            &literal,
            Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64))
        )
        .0,
        IeeeFloatFormat::Binary32
    );
    let unqualified = numeric_literals::FloatLiteral::parse("1.25").unwrap();
    assert_eq!(
        float_constant(
            &unqualified,
            Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32))
        )
        .0,
        IeeeFloatFormat::Binary32
    );
}

#[test]
fn literal_specialization_requires_the_declared_owner() {
    let syntax = syntax_trees::SyntaxTrees::new(source_text::SourceId(1));
    let dense = syntax.dense_index();
    let resolved = ResolvedSideTable::from_dense_index(&dense);
    let typed = TypedSideTable::default();
    let prepared = PreparedSideTable::new();
    let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let source = StructuralTypeId::new(1).unwrap();
    let unrelated = StructuralTypeId::new(2).unwrap();
    let application = StructuralTypeId::new(3).unwrap();
    context.bind_symbol_record(1, source);
    context.bind_symbol_record(2, unrelated);
    context
        .data_instances
        .push(1, [CanonicalGenericArg::Raw(42)], application);
    assert!(context.specializes_literal(source, application));
    assert!(!context.specializes_literal(unrelated, application));
    assert!(!context.specializes_literal(application, source));
}

#[test]
fn flat_context_pools_preserve_spans_and_nested_scopes() {
    let mut instances = DataInstanceTable::default();
    let rec_a = StructuralTypeId::new(10).unwrap();
    let rec_b = StructuralTypeId::new(11).unwrap();
    let rec_c = StructuralTypeId::new(12).unwrap();

    let mut active = ActiveLayoutStack::default();
    active.push(
        1,
        vec![
            CanonicalGenericArg::Raw(5),
            CanonicalGenericArg::ConstU64(8),
        ],
    );
    assert!(active.contains(
        1,
        &[
            CanonicalGenericArg::Raw(5),
            CanonicalGenericArg::ConstU64(8)
        ]
    ));
    assert!(!active.contains(1, &[CanonicalGenericArg::Raw(5)]));

    // Nested push followed by error rollback truncates without recording.
    active.push(2, vec![CanonicalGenericArg::Raw(9)]);
    assert!(active.contains(2, &[CanonicalGenericArg::Raw(9)]));
    active.pop_into(&mut instances, None);
    assert!(!active.contains(2, &[CanonicalGenericArg::Raw(9)]));
    assert_eq!(instances.find_by_record(rec_b), None);

    // Successful pop transfers args directly into DataInstanceTable.
    active.pop_into(&mut instances, Some(rec_a));
    assert!(active.frames.is_empty());
    assert!(active.args.is_empty());
    assert_eq!(
        instances.find_by_owner_args(
            1,
            &[
                CanonicalGenericArg::Raw(5),
                CanonicalGenericArg::ConstU64(8)
            ]
        ),
        Some(rec_a)
    );
    assert_eq!(
        instances.find_by_record(rec_a),
        Some((
            1,
            &[
                CanonicalGenericArg::Raw(5),
                CanonicalGenericArg::ConstU64(8)
            ][..]
        ))
    );

    // Empty active layout does not record into DataInstanceTable.
    active.push(3, Vec::new());
    active.pop_into(&mut instances, Some(rec_c));
    assert_eq!(instances.find_by_record(rec_c), None);

    // NominalIndexTable preserves distinct spans.
    let mut nominal = NominalIndexTable::default();
    nominal.push(vec![CanonicalGenericArg::Raw(1)]);
    nominal.push(vec![
        CanonicalGenericArg::Raw(2),
        CanonicalGenericArg::ConstU64(3),
    ]);
    assert_eq!(nominal.get(0), &[CanonicalGenericArg::Raw(1)]);
    assert_eq!(
        nominal.get(1),
        &[
            CanonicalGenericArg::Raw(2),
            CanonicalGenericArg::ConstU64(3)
        ]
    );

    // OuterSpecTypeArgsStack preserves masked frame slices across nested pushes/pops.
    let mut outer = OuterSpecTypeArgsStack::default();
    outer.push(&[10, 20], None);
    outer.push(&[30, 40, 50], None);
    let saved = outer.pop_frame_span().unwrap();
    assert_eq!(outer.slice(saved.0), &[30, 40, 50]);
    // Nested push/pop while `saved` is masked must leave `saved` intact.
    outer.push(&[60, 70, 80, 90, 100, 110, 120, 130, 140], None);
    let inner = outer.pop_frame_span().unwrap();
    assert_eq!(
        outer.slice(inner.0),
        &[60, 70, 80, 90, 100, 110, 120, 130, 140]
    );
    outer.restore_frame_span(inner);
    outer.pop();
    assert_eq!(outer.slice(saved.0), &[30, 40, 50]);
    outer.restore_frame_span(saved);
    outer.pop();
    let base = outer.pop_frame_span().unwrap();
    assert_eq!(outer.slice(base.0), &[10, 20]);
    outer.restore_frame_span(base);
    outer.pop();
    assert!(outer.spans.is_empty());
    assert!(outer.frame_params.is_empty());
    assert!(outer.values.is_empty());
}
