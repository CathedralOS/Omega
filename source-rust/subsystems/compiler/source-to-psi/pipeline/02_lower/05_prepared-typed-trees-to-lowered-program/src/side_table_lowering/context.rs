//! Read-only context and dense lookup tables for Stage 05 additive side-table lowering.
//!
//! All symbol, specialization, record, type, and machine lookups use flat dense `Vec`
//! tables indexed by 1-based `u32` IDs (zero `HashMap`/`BTreeMap`).

use arena::{FlatFnvMap, FlatStrFnvMap, IdTable, fnv1a_mix_u32, fnv1a_mix_u64};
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
use terminal_check_tables::program::BuildRequestOperation;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{ArrayExtent, ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity};
use typed_trees::side_table::{FixedArrayExtent, TypeId, TypeKind, TypedSideTable};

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
use crate::{Unserved, refuse};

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
    pub slot_path: String,
    pub implementation_path: String,
    pub span: source_text::SourceSpan,
}

/// Flat CSR storage of sum-case payload field names indexed by case ordinal.
#[derive(Debug, Clone, Default)]
pub(crate) struct CaseFieldNames {
    names: Vec<String>,
    offsets: Vec<u32>,
}

impl CaseFieldNames {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn push_field(&mut self, name: String) {
        if self.offsets.is_empty() {
            self.offsets.push(0);
        }
        self.names.push(name);
    }

    pub(crate) fn finish_case(&mut self) {
        if self.offsets.is_empty() {
            self.offsets.push(0);
        }
        let end = u32::try_from(self.names.len()).expect("case field name pool fits in u32");
        self.offsets.push(end);
    }

    pub(crate) fn push_case(&mut self, fields: impl IntoIterator<Item = String>) {
        if self.offsets.is_empty() {
            self.offsets.push(0);
        }
        self.names.extend(fields);
        let end = u32::try_from(self.names.len()).expect("case field name pool fits in u32");
        self.offsets.push(end);
    }

    pub(crate) fn get(&self, case_index: usize) -> Option<&[String]> {
        let start = *self.offsets.get(case_index)? as usize;
        let end = *self.offsets.get(case_index + 1)? as usize;
        Some(&self.names[start..end])
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &[String]> {
        let case_count = self.offsets.len().saturating_sub(1);
        (0..case_count).map(|case_index| {
            let start = self.offsets[case_index] as usize;
            let end = self.offsets[case_index + 1] as usize;
            &self.names[start..end]
        })
    }
}

impl std::ops::Index<usize> for CaseFieldNames {
    type Output = [String];

    fn index(&self, case_index: usize) -> &Self::Output {
        self.get(case_index)
            .expect("case field index out of bounds")
    }
}

/// Metadata for a lowered record or sum declaration, keyed by `StructuralTypeId`.
#[derive(Debug, Clone)]
pub(crate) struct LoweredRecordMetadata {
    pub owner: Option<SymbolId>,
    pub field_names: Vec<String>,
    pub case_names: Vec<String>,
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
pub(super) enum ServiceKey {
    Declaration(SymbolId),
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
pub(super) enum IntrinsicService {
    MachineControl,
    PortIo,
}

impl IntrinsicService {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::MachineControl => "MachineControl",
            Self::PortIo => "PortIo",
        }
    }
}

/// Concrete specialization of a generic `boundary trait` method recorded during Pass 3e.
#[derive(Debug, Clone)]
pub(crate) struct SpecializedBoundaryMethod {
    pub requirement: super::BoundaryRequirement,
    pub boundary_id: BoundaryMachineId,
    pub type_args: Vec<u32>,
    pub const_overrides: Vec<(usize, u64)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BoundaryCallSiteScope {
    Unspecialized,
    Spec(SpecId),
    SyntheticConformance(usize),
}

impl BoundaryCallSiteScope {
    pub(crate) fn active_spec(self) -> Option<SpecId> {
        match self {
            Self::Spec(spec_id) => Some(spec_id),
            Self::Unspecialized | Self::SyntheticConformance(_) => None,
        }
    }

    pub(crate) fn sort_key(self) -> (u8, usize) {
        match self {
            Self::Unspecialized => (0, 0),
            Self::Spec(spec_id) => (1, spec_id.zero_based_index()),
            Self::SyntheticConformance(index) => (2, index),
        }
    }
}

/// Synthetic specialization arguments for a generic Build-selected provider conformance member
/// or a generic `CallingPolicy` conformance `plan` machine.
#[derive(Debug, Clone)]
pub(crate) struct SyntheticConformanceSpec {
    pub type_args: Vec<u32>,
    pub const_overrides: Vec<(usize, u64)>,
    pub boundary_id: Option<BoundaryMachineId>,
    pub calling_policy_owner_trait: Option<u32>,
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
    for call in &typed.trait_default_calls {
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
                conformance_bounds: signature.conformance_bounds.clone(),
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
                contracts: signature.contracts,
                nested_machines: body.nested_machines,
                ..Machine::default()
            },
            state: syntax_trees::item::State {
                assembly_target_requirement: body.assembly_target_requirement,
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
}

/// Canonical structural identity for a generic data type argument, normalizing
/// equivalent constant encodings and recursively substituting active specialization
/// arguments inside nested `GenericInstance` arguments (e.g. `Choice<'storage, N>`).
#[derive(Debug, Clone, PartialEq, Eq)]
enum CanonicalGenericArg {
    ValueIndex,
    Raw(u32),
    ConstU64(u64),
    GenericInstance {
        owner_symbol: u32,
        args: Vec<CanonicalGenericArg>,
    },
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
        CanonicalGenericArg::ValueIndex => fnv1a_mix_u32(hash, 1),
        CanonicalGenericArg::Raw(raw) => fnv1a_mix_u32(fnv1a_mix_u32(hash, 2), *raw),
        CanonicalGenericArg::ConstU64(value) => fnv1a_mix_u64(fnv1a_mix_u32(hash, 3), *value),
        CanonicalGenericArg::GenericInstance { owner_symbol, args } => {
            hash = fnv1a_mix_u32(fnv1a_mix_u32(hash, 4), *owner_symbol);
            hash = fnv1a_mix_u32(hash, args.len() as u32);
            for nested in args {
                hash = hash_canonical_generic_arg(hash, nested);
            }
            hash
        }
    }
}

fn hash_owner_args(owner: u32, args: &[CanonicalGenericArg]) -> u64 {
    const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    let mut hash = fnv1a_mix_u32(fnv1a_mix_u32(OFFSET, owner), args.len() as u32);
    for arg in args {
        hash = hash_canonical_generic_arg(hash, arg);
    }
    hash
}

/// Flat CSR storage for materialized generic data instances with O(1) FNV-1a indices.
#[derive(Debug, Default)]
struct DataInstanceTable {
    entries: Vec<DataInstanceEntry>,
    args: Vec<CanonicalGenericArg>,
    by_record: FlatFnvMap<u64, usize>,
    /// Power-of-two open-addressed probe table storing `entry_index + 1`, or `0` for empty.
    owner_args_buckets: Vec<u32>,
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
            let entry_args = &self.args[start..start + entry.args_len as usize];
            let mut slot = (hash_owner_args(entry.owner, entry_args) as usize) & mask;
            while buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            buckets[slot] = (entry_index + 1) as u32;
        }
        self.owner_args_buckets = buckets;
    }

    fn push(
        &mut self,
        owner: u32,
        args: impl IntoIterator<Item = CanonicalGenericArg>,
        record: StructuralTypeId,
    ) {
        let start = u32::try_from(self.args.len()).expect("data instance arg pool overflow");
        self.args.extend(args);
        let len = u32::try_from(self.args.len() - start as usize)
            .expect("data instance arg span overflow");
        let entry_index = self.entries.len();
        self.entries.push(DataInstanceEntry {
            owner,
            args_start: start,
            args_len: len,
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
            let entry_args = &self.args[start as usize..start as usize + len as usize];
            let mut slot = (hash_owner_args(owner, entry_args) as usize) & mask;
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
        args: &[CanonicalGenericArg],
    ) -> Option<StructuralTypeId> {
        if self.owner_args_buckets.is_empty() {
            return None;
        }
        let mask = self.owner_args_buckets.len() - 1;
        let mut slot = (hash_owner_args(owner, args) as usize) & mask;
        loop {
            let encoded = self.owner_args_buckets[slot];
            if encoded == 0 {
                return None;
            }
            let entry = &self.entries[(encoded - 1) as usize];
            if entry.owner == owner && self.entry_args(entry) == args {
                return Some(entry.record);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn find_by_record(&self, record: StructuralTypeId) -> Option<(u32, &[CanonicalGenericArg])> {
        let &entry_index = self.by_record.get(record.get())?;
        let entry = &self.entries[entry_index];
        Some((entry.owner, self.entry_args(entry)))
    }

    fn iter_owner_records(&self) -> impl Iterator<Item = (u32, StructuralTypeId)> + '_ {
        self.entries.iter().map(|entry| (entry.owner, entry.record))
    }
}

/// Flat CSR storage for nominal domain application index arguments.
#[derive(Debug, Default)]
struct NominalIndexTable {
    spans: Vec<(u32, u32)>,
    args: Vec<CanonicalGenericArg>,
}

impl NominalIndexTable {
    fn push(&mut self, args: Vec<CanonicalGenericArg>) {
        let start = u32::try_from(self.args.len()).expect("nominal index arg pool overflow");
        let len = u32::try_from(args.len()).expect("nominal index arg span overflow");
        self.args.extend(args);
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
    frames: Vec<ActiveLayoutFrame>,
    args: Vec<CanonicalGenericArg>,
}

impl ActiveLayoutStack {
    fn contains(&self, owner: u32, args: &[CanonicalGenericArg]) -> bool {
        self.frames.iter().any(|frame| {
            let start = frame.args_start as usize;
            frame.owner == owner && &self.args[start..start + frame.args_len as usize] == args
        })
    }

    fn push(&mut self, owner: u32, args: Vec<CanonicalGenericArg>) {
        let start = u32::try_from(self.args.len()).expect("active layout arg pool overflow");
        let len = u32::try_from(args.len()).expect("active layout arg span overflow");
        self.args.extend(args);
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
struct OuterSpecTypeArgsStack {
    spans: Vec<(u32, u32)>,
    values: Vec<u32>,
}

impl OuterSpecTypeArgsStack {
    fn push(&mut self, spec_type_args: &[u32]) {
        let start = u32::try_from(self.values.len()).expect("outer spec arg pool overflow");
        let len = u32::try_from(spec_type_args.len()).expect("outer spec arg span overflow");
        self.values.extend_from_slice(spec_type_args);
        self.spans.push((start, len));
    }

    fn pop(&mut self) {
        if let Some((start, _)) = self.spans.pop() {
            self.values.truncate(start as usize);
        }
    }

    fn pop_frame_span(&mut self) -> Option<(u32, u32)> {
        self.spans.pop()
    }

    fn restore_frame_span(&mut self, span: (u32, u32)) {
        self.spans.push(span);
    }

    fn slice(&self, span: (u32, u32)) -> &[u32] {
        let start = span.0 as usize;
        &self.values[start..start + span.1 as usize]
    }
}

/// Shared lowering context spanning frozen syntax trees, Stage 02–04 side-tables,
/// and Stage 05 dense declaration/specialization/type index maps.
#[derive(Debug, Clone)]
pub(super) struct LoweredLayoutStorageRecord {
    pub record_id: StructuralTypeId,
    pub schema_record_id: StructuralTypeId,
    pub value_symbol_id: u32,
    pub policy_symbol_id: u32,
    pub policy_const_args: Vec<u64>,
    pub field_pairs: Vec<(StructuralFieldId, StructuralFieldId)>,
}

pub(crate) struct SideTableContext<'a> {
    pub(super) structural_laws: Vec<(&'a Machine, u32, MachineId, u32)>,
    pub(super) machine_contract_texts:
        Vec<Option<(Vec<crate::ClauseText>, Vec<crate::ClauseText>)>>,
    pub(super) callback_bound_violations: Vec<(MachineId, Option<source_text::SourceSpan>, String)>,
    pub(super) boundary_display_names: Vec<(BoundaryMachineId, String)>,
    pub(super) finite_contracts: Vec<(StructuralTypeId, Vec<(u64, CallableContractId)>)>,
    pub(super) layout_storage_records: Vec<LoweredLayoutStorageRecord>,
    pub(super) explicit_entry_spec: Option<SpecId>,
    pub(super) target: super::SideTableTarget<'a>,
    pub(super) indexed: crate::read::IndexedDeclarations,
    pub syntax: &'a SyntaxTrees,
    pub dense_index: &'a DenseSyntaxIndex,
    pub resolved: &'a ResolvedSideTable,
    pub typed: &'a TypedSideTable,
    pub prepared: &'a PreparedSideTable,
    pub(super) defaults: &'a [TraitDefault],

    /// Dense map from 1-based `SymbolId` (`symbol_id - 1`) to lowered `StructuralTypeId`.
    symbol_to_record: Vec<Option<StructuralTypeId>>,
    /// Dense map from 1-based `SymbolId` (`symbol_id - 1`) to monomorphic `MachineId`.
    symbol_to_machine: Vec<Option<MachineId>>,
    conformance_method_symbol_to_machine: FlatFnvMap<u32, MachineId>,
    /// Dense map from 1-based `SymbolId` (`symbol_id - 1`) to `BoundaryMachineId`.
    symbol_to_boundary: Vec<Option<BoundaryMachineId>>,
    /// Flat FNV-1a lookup from `PreparedCallTarget::Boundary { application_id }` to `BoundaryMachineId`.
    application_to_boundary: FlatFnvMap<u32, BoundaryMachineId>,
    /// Flat FNV-1a lookup from `PreparedCallTarget::Selection { request_id }` to resolved target.
    selection_to_call: FlatFnvMap<u32, ResolvedSideTableCall>,
    /// Dense map from 1-based `TypeId` (`type_id - 1`) to `CallableContractId`.
    type_to_callable_contract: Vec<Option<CallableContractId>>,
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
    /// Dense map from 1-based `SymbolId` (`symbol_id - 1`) to source `ItemHandle`.
    symbol_to_item: Vec<Option<ItemHandle>>,
    /// Dense map from 1-based `SymbolId` (`symbol_id - 1`) to conformance member location.
    symbol_to_conformance_member: Vec<Option<(ItemHandle, usize)>>,
    /// Dense map from 1-based `TypeId` (`type_id - 1`) to synthesized `StructuralTypeId`
    /// (for arrays, slices, strings, tuples, and generic data instances).
    type_to_record: Vec<Option<StructuralTypeId>>,
    /// Concrete applications, including substitutions that have no dedicated TypeId.
    data_instances: DataInstanceTable,
    /// Small flat cache of `StorageShape::PrimitiveScalar` element types for arrays/slices.
    scalar_element_records: Vec<(ScalarType, StructuralTypeId)>,
    /// Shared canonical `RecordType` for `str` and `@[u8]` (`BorrowedView { access: Some(SharedBorrow) }`).
    shared_byte_view_record: Option<StructuralTypeId>,
    /// Flat lookup from declared domain `(symbol_id, name, item_handle)`.
    pub(super) domain_items: Vec<(u32, &'a str, ItemHandle)>,
    domain_name_by_symbol: FlatFnvMap<u32, &'a str>,
    pub(super) nominal: Vec<crate::qualifications::NominalApplication>,
    nominal_indices: NominalIndexTable,
    pub(super) boundary_method: Option<syntax_trees::item::StateSignatureHandle>,
    pub(super) scalar_applications: Vec<crate::qualifications::ScalarApplication>,
    /// Deferred `size_of::<T>()` / `align_of::<T>()` layout observations emitted as
    /// `ScalarApplication::LayoutObservation` rows on `TerminalModule`.
    pub(super) layout_observations: Vec<(StructuralTypeId, terminal_psi::LayoutMeasurement)>,
    /// Issued domains appearing in lowered types and casts. Contract-only
    /// occurrences are collected from the completed signatures.
    pub(super) issued_domains: Vec<(crate::body::DomainInstance, Option<crate::body::ValueType>)>,
    pub(super) content_projectors: Vec<(SymbolId, SymbolId, &'a Machine)>,
    pub(super) sources: Option<&'a source_symbol_table::source_inputs::SourceMap>,
    pub(super) views: Vec<crate::read::access_views::ReadAccessView>,
    /// Flat FNV-1a lookup from `Item::Const` name to unique `ItemHandle` (`None` = ambiguous).
    const_items: FlatStrFnvMap<'a, Option<ItemHandle>>,
    /// Active data applications use the same keys as completed layouts.
    active_layouts: ActiveLayoutStack,
    /// Enclosing specialization type arguments for each active data materialization,
    /// so compound arguments like `Outer<@T>` resolve `T` in their lexical scope.
    outer_spec_type_args: OuterSpecTypeArgsStack,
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
    pub package_schemas: Vec<terminal_psi::TerminalPackageSchema>,
    pub(super) opaque_representations: Vec<(
        StructuralTypeId,
        StructuralTypeId,
        application_identity::opaque_representations::SelectedOpaqueApplication,
    )>,
    pub field_openings: crate::read::field_openings::FieldOpenings,
    /// Ordered list of machines/states/specializations to lower.
    pub machine_plans: Vec<LoweredMachinePlan>,
    pub(super) selected_provider_methods: Vec<SelectedProviderMethod>,
    pub(super) qualified_arguments: Vec<(MachineId, usize, ValueType)>,
    /// Flat lookup from `ItemHandle` to lowered `MachineId` (covers nested machines inside
    /// `ConformanceMember` blocks where Stage 02 does not assign a non-zero `item_symbol`).
    item_to_machine: Vec<(ItemHandle, MachineId)>,
    /// Interned service names indexed by 1-based `ServiceId`.
    pub(super) service_keys: Vec<ServiceKey>,
    /// Nominal trait records materialized from non-boundary, non-generic `Item::Trait`.
    trait_records: Vec<(StructuralTypeId, String)>,
    /// Builtin generic `Atomic<T>` owner symbols (no user `Item::Data`).
    builtin_atomic_generic_symbols: Vec<u32>,
    /// Builtin generic unsigned fixed-width `u<N>` owner symbols.
    builtin_unsigned_width_symbols: Vec<u32>,
    /// Builtin generic signed fixed-width `i<N>` owner symbols.
    builtin_signed_width_symbols: Vec<u32>,
    /// Active existential `some T` witness records `(param_index, witness_record_id)` while
    /// materializing a `DataDefinition` with `TypeParameterKind::SomeType` binders.
    active_some_witnesses: Vec<(usize, StructuralTypeId)>,
    /// Persistent existential `some T` witness records keyed by `(owner_symbol, param_index)`.
    some_witnesses_by_owner: Vec<(u32, usize, StructuralTypeId)>,
    /// Specialized generic `boundary trait` call-site bindings `(caller_scope, call_expr_slot, boundary_id)`.
    call_site_to_boundary: Vec<(BoundaryCallSiteScope, u32, BoundaryMachineId)>,
    /// Concrete specializations of generic `boundary trait` methods registered in Pass 3e.
    pub(crate) specialized_boundary_methods: Vec<SpecializedBoundaryMethod>,
    /// Synthetic specializations for generic provider conformance members planned in Pass 4.
    pub(crate) synthetic_conformance_specs: Vec<SyntheticConformanceSpec>,
    /// Active `const` generic parameter overrides `(param_index, value)` while lowering a
    /// specialized generic `boundary trait` signature whose const argument was inferred.
    pub(crate) active_const_overrides: Vec<(usize, u64)>,
    /// Active machine's generic type parameters while lowering its signature (before
    /// `machine_plans.push`).
    pub(crate) active_type_parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
    /// Declaration-owned `(parameter symbol, value)` const bindings while expanding a generic
    /// `Item::TypeAlias` whose RHS computes a `FixedArrayExtent::Expression`.
    active_alias_const_params: Vec<(SymbolId, u64)>,
    /// Data records declared with `dropped by <cleanup>` waiting for machine signatures to finish.
    pub(crate) pending_cleanups: Vec<(StructuralTypeId, SymbolId, source_text::SourceSpan)>,
    /// Lowered logical theorem parameters attached to machines with theorem-typed value binders.
    pub(crate) theorem_parameters: Vec<terminal_psi::TheoremParameter>,
    /// Mapping `(machine_id, type_param_index, param_name, proof_position)` for theorem parameters.
    pub(crate) theorem_param_bindings: Vec<(MachineId, usize, String, u32)>,
}

impl<'a> SideTableContext<'a> {
    pub(crate) fn new(
        syntax: &'a SyntaxTrees,
        dense_index: &'a DenseSyntaxIndex,
        resolved: &'a ResolvedSideTable,
        typed: &'a TypedSideTable,
        prepared: &'a PreparedSideTable,
    ) -> Self {
        let initial_symbol_capacity = typed.symbol_types.len().max(64);
        let initial_type_capacity = typed.type_pool.rows.len().max(32);
        Self {
            finite_contracts: Vec::new(),
            layout_storage_records: Vec::new(),
            explicit_entry_spec: None,
            structural_laws: Vec::new(),
            machine_contract_texts: Vec::new(),
            callback_bound_violations: Vec::new(),
            boundary_display_names: Vec::new(),
            target: super::SideTableTarget::default(),
            indexed: Default::default(),
            syntax,
            dense_index,
            resolved,
            typed,
            prepared,
            defaults: &[],
            symbol_to_record: vec![None; initial_symbol_capacity],
            symbol_to_machine: vec![None; initial_symbol_capacity],
            conformance_method_symbol_to_machine: FlatFnvMap::new(),
            symbol_to_boundary: vec![None; initial_symbol_capacity],
            application_to_boundary: FlatFnvMap::new(),
            selection_to_call: FlatFnvMap::new(),
            type_to_callable_contract: vec![None; initial_type_capacity],
            machine_to_descriptor: FlatFnvMap::new(),
            contract_signatures: FlatFnvMap::new(),
            boundary_groups: Vec::new(),
            boundary_group_by_id: FlatFnvMap::new(),
            lowered_requirements: Vec::new(),
            build_requests: Vec::new(),
            build_protocols: Vec::new(),
            root_bindings: Vec::new(),
            build_selections: Vec::new(),
            description_boundaries: Vec::new(),
            callables: CallableNamespace::default(),
            numeric_boundaries: Vec::new(),
            boundaries: BoundaryNamespace::default(),
            spec_to_machine: vec![None; prepared.specialization_count()],
            symbol_to_item: vec![None; initial_symbol_capacity],
            symbol_to_conformance_member: vec![None; initial_symbol_capacity],
            type_to_record: vec![None; initial_type_capacity],
            data_instances: DataInstanceTable::default(),
            scalar_element_records: Vec::new(),
            shared_byte_view_record: None,
            domain_items: Vec::new(),
            domain_name_by_symbol: FlatFnvMap::new(),
            nominal: Vec::new(),
            nominal_indices: NominalIndexTable::default(),
            boundary_method: None,
            scalar_applications: Vec::new(),
            layout_observations: Vec::new(),
            issued_domains: Vec::new(),
            content_projectors: Vec::new(),
            sources: None,
            views: Vec::new(),
            const_items: FlatStrFnvMap::new(),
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
            machine_plans: Vec::new(),
            qualified_arguments: Vec::new(),
            item_to_machine: Vec::new(),
            service_keys: Vec::new(),
            trait_records: Vec::new(),
            builtin_atomic_generic_symbols: Vec::new(),
            builtin_unsigned_width_symbols: Vec::new(),
            builtin_signed_width_symbols: Vec::new(),
            active_some_witnesses: Vec::new(),
            some_witnesses_by_owner: Vec::new(),
            call_site_to_boundary: Vec::new(),
            specialized_boundary_methods: Vec::new(),
            synthetic_conformance_specs: Vec::new(),
            selected_provider_methods: Vec::new(),
            active_const_overrides: Vec::new(),
            active_type_parameters: None,
            active_alias_const_params: Vec::new(),
            pending_cleanups: Vec::new(),
            theorem_parameters: Vec::new(),
            theorem_param_bindings: Vec::new(),
        }
    }

    pub(super) fn set_machine_contract_texts(
        &mut self,
        machine_id: MachineId,
        requires: Vec<crate::ClauseText>,
        ensures: Vec<crate::ClauseText>,
    ) {
        let index = arena::NumericId::get(machine_id) as usize;
        if self.machine_contract_texts.len() <= index {
            self.machine_contract_texts.resize(index + 1, None);
        }
        self.machine_contract_texts[index] = Some((requires, ensures));
    }

    pub(super) fn take_machine_contract_texts(
        &mut self,
        machine_id: MachineId,
    ) -> (Vec<crate::ClauseText>, Vec<crate::ClauseText>) {
        self.machine_contract_texts
            .get_mut(arena::NumericId::get(machine_id) as usize)
            .and_then(Option::take)
            .unwrap_or_default()
    }

    pub(super) fn bind_contract_sources(
        &mut self,
        sources: Option<&'a source_symbol_table::source_inputs::SourceMap>,
    ) {
        self.sources = sources;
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

    pub(crate) fn plan_type_args(&self, plan: &LoweredMachinePlan) -> &[u32] {
        if let Some(spec_id) = plan.spec_id {
            self.prepared.specialization_type_args(spec_id)
        } else if let Some(synth_idx) = plan.synthetic_spec {
            self.synthetic_conformance_specs
                .get(synth_idx)
                .map_or(&[], |spec| spec.type_args.as_slice())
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
                .map_or(&[], |spec| spec.const_overrides.as_slice())
        } else {
            &[]
        }
    }

    pub(crate) fn call_site_boundary_count(&self) -> usize {
        self.call_site_to_boundary.len()
    }

    pub(crate) fn bind_call_site_boundary(
        &mut self,
        scope: BoundaryCallSiteScope,
        expr_slot: u32,
        boundary_id: BoundaryMachineId,
    ) {
        if self
            .call_site_to_boundary
            .iter()
            .any(|&(entry_scope, entry_slot, _)| entry_scope == scope && entry_slot == expr_slot)
        {
            return;
        }
        self.call_site_to_boundary
            .push((scope, expr_slot, boundary_id));
    }

    pub(crate) fn boundary_for_call_site(
        &self,
        scope: BoundaryCallSiteScope,
        call_expression: ExpressionHandle,
    ) -> Option<BoundaryMachineId> {
        let expr_slot = self.dense_index.expression_slot(call_expression)?;
        self.call_site_to_boundary
            .iter()
            .find_map(|&(entry_scope, entry_slot, boundary_id)| {
                (entry_scope == scope && entry_slot == expr_slot).then_some(boundary_id)
            })
    }

    fn some_witness_for_owner_param(
        &self,
        owner_symbol: u32,
        param_index: usize,
    ) -> Option<StructuralTypeId> {
        self.some_witnesses_by_owner
            .iter()
            .rev()
            .find(|(owner, index, _)| *owner == owner_symbol && *index == param_index)
            .map(|(_, _, id)| *id)
    }

    fn active_some_witness_for_param(&self, param_index: usize) -> Option<StructuralTypeId> {
        self.active_some_witnesses
            .iter()
            .rev()
            .find_map(|&(idx, record_id)| (idx == param_index).then_some(record_id))
    }

    fn data_all_type_params_existential(&self, definition: &DataDefinition) -> bool {
        self.syntax
            .items
            .type_parameters(definition.type_parameters)
            .iter()
            .all(|param| matches!(param.kind, syntax_trees::item::TypeParameterKind::SomeType))
    }

    pub(crate) fn register_builtin_atomic_generic_symbol(&mut self, symbol_id: u32) {
        if symbol_id != 0 && !self.builtin_atomic_generic_symbols.contains(&symbol_id) {
            self.builtin_atomic_generic_symbols.push(symbol_id);
        }
    }

    pub(crate) fn register_builtin_unsigned_width_symbol(&mut self, symbol_id: u32) {
        if symbol_id != 0 && !self.builtin_unsigned_width_symbols.contains(&symbol_id) {
            self.builtin_unsigned_width_symbols.push(symbol_id);
        }
    }

    pub(crate) fn register_builtin_signed_width_symbol(&mut self, symbol_id: u32) {
        if symbol_id != 0 && !self.builtin_signed_width_symbols.contains(&symbol_id) {
            self.builtin_signed_width_symbols.push(symbol_id);
        }
    }

    pub(super) fn resolve_raw_const_arg_u64(&self, raw_arg: u32) -> Option<u64> {
        if let Some(const_id) = prepared_source::side_table::decode_spec_const_value(raw_arg) {
            return match self.prepared.const_value(const_id)? {
                PreparedConstValue::Uint(v) => Some(v),
                PreparedConstValue::Int(v) if v >= 0 => Some(v as u64),
                _ => None,
            };
        }
        let arg_ty = TypeId::new(raw_arg)?;
        self.resolve_const_type_arg_u64(arg_ty)
    }

    fn canonicalize_generic_arg(
        &self,
        raw_arg: u32,
        spec_type_args: &[u32],
        depth: u8,
    ) -> (CanonicalGenericArg, bool) {
        if depth > 8 {
            return (CanonicalGenericArg::Raw(raw_arg), false);
        }
        if let Some(const_value) = self.resolve_raw_const_arg_u64(raw_arg) {
            return (CanonicalGenericArg::ConstU64(const_value), false);
        }
        if let Some(arg_type) = TypeId::new(raw_arg)
            && let Some(arg_row) = self.typed.type_pool.row(arg_type)
        {
            match arg_row.kind {
                TypeKind::GenericParam => {
                    if let Some(&concrete_raw) = spec_type_args.get(arg_row.data_second as usize)
                        && concrete_raw != raw_arg
                    {
                        let (canonical, _) =
                            self.canonicalize_generic_arg(concrete_raw, &[], depth + 1);
                        return (canonical, true);
                    }
                }
                TypeKind::GenericInstance => {
                    let owner_symbol = arg_row.data_first;
                    let nested_raw = self
                        .typed
                        .type_pool
                        .arguments_slice(arg_row.data_second, arg_row.data_third);
                    let mut nested_args = Vec::with_capacity(nested_raw.len());
                    let mut substituted_any = false;
                    for &nested_arg in nested_raw {
                        let (canonical, substituted) =
                            self.canonicalize_generic_arg(nested_arg, spec_type_args, depth + 1);
                        nested_args.push(canonical);
                        substituted_any |= substituted;
                    }
                    return (
                        CanonicalGenericArg::GenericInstance {
                            owner_symbol,
                            args: nested_args,
                        },
                        substituted_any,
                    );
                }
                _ => {}
            }
        }
        (CanonicalGenericArg::Raw(raw_arg), false)
    }

    fn canonicalize_generic_args(
        &self,
        raw_args: &[u32],
        spec_type_args: &[u32],
    ) -> (Vec<CanonicalGenericArg>, bool) {
        let mut canonical = Vec::with_capacity(raw_args.len());
        let mut substituted_any = false;
        for &raw_arg in raw_args {
            let (arg, substituted) = self.canonicalize_generic_arg(raw_arg, spec_type_args, 0);
            canonical.push(arg);
            substituted_any |= substituted;
        }
        (canonical, substituted_any)
    }

    pub(crate) fn resolve_const_type_arg_u64(&self, arg_ty: TypeId) -> Option<u64> {
        if let Some(length) = self.typed.type_pool.const_u64_value(arg_ty) {
            return Some(length);
        }
        let row = self.typed.type_pool.row(arg_ty)?;
        match row.kind {
            TypeKind::ConstInteger => {
                Some(u64::from(row.data_second) | (u64::from(row.data_third) << 32))
            }
            TypeKind::Data => {
                let symbol_id = row.data_first;
                if let Some(val) = self.prepared.symbol_const_value(symbol_id) {
                    return match val {
                        PreparedConstValue::Uint(v) => Some(v),
                        PreparedConstValue::Int(v) if v >= 0 => Some(v as u64),
                        _ => None,
                    };
                }
                if let Some(item_handle) = self.item_for_symbol(symbol_id)
                    && let Item::Const(const_def) = self.syntax.items.item(item_handle)
                    && let syntax_trees::expression::ExpressionNode::Integer(lit) =
                        self.syntax.expressions.expression(const_def.value())
                {
                    return lit.value_u64();
                }
                None
            }
            _ => None,
        }
    }

    pub(crate) fn evaluate_const_u64_expression(
        &self,
        expr_handle: syntax_trees::expression::ExpressionHandle,
        use_alias_const_params: bool,
        depth: usize,
    ) -> Option<u64> {
        if depth >= 16 {
            return None;
        }
        let from_prepared = |val: PreparedConstValue| match val {
            PreparedConstValue::Uint(length) => Some(length),
            PreparedConstValue::Int(length) if length >= 0 => Some(length as u64),
            _ => None,
        };
        if let Some(expr_slot) = self.dense_index.expression_slot(expr_handle)
            && let Some(val) = self
                .prepared
                .expression_const_value(expr_slot)
                .and_then(from_prepared)
        {
            return Some(val);
        }
        match self.syntax.expressions.expression(expr_handle) {
            syntax_trees::expression::ExpressionNode::Integer(lit) => lit.value_u64(),
            syntax_trees::expression::ExpressionNode::Name { .. } => {
                let symbol = self
                    .resolved
                    .expression_symbol(self.dense_index, expr_handle)?;
                if let Some(value) = self.prepared.symbol_const_value(symbol.raw()) {
                    return from_prepared(value);
                }
                if let Some(item) = self.item_for_symbol(symbol.raw())
                    && let Item::Const(constant) = self.syntax.items.item(item)
                {
                    return self.evaluate_const_u64_expression(constant.value(), false, depth + 1);
                }
                if use_alias_const_params {
                    return self
                        .active_alias_const_params
                        .iter()
                        .find_map(|&(parameter, value)| (parameter == symbol).then_some(value));
                }
                None
            }
            syntax_trees::expression::ExpressionNode::Binary(binary) => {
                let lhs = self.evaluate_const_u64_expression(
                    binary.left,
                    use_alias_const_params,
                    depth + 1,
                )?;
                let rhs = self.evaluate_const_u64_expression(
                    binary.right,
                    use_alias_const_params,
                    depth + 1,
                )?;
                match binary.operator {
                    syntax_trees::expression::BinaryOperator::Add => lhs.checked_add(rhs),
                    syntax_trees::expression::BinaryOperator::Subtract => lhs.checked_sub(rhs),
                    syntax_trees::expression::BinaryOperator::Multiply => lhs.checked_mul(rhs),
                    syntax_trees::expression::BinaryOperator::Divide => lhs.checked_div(rhs),
                    syntax_trees::expression::BinaryOperator::Modulo => lhs.checked_rem(rhs),
                    syntax_trees::expression::BinaryOperator::BitwiseAnd => Some(lhs & rhs),
                    syntax_trees::expression::BinaryOperator::BitwiseOr => Some(lhs | rhs),
                    syntax_trees::expression::BinaryOperator::BitwiseXor => Some(lhs ^ rhs),
                    syntax_trees::expression::BinaryOperator::ShiftLeft => {
                        u32::try_from(rhs).ok().and_then(|s| lhs.checked_shl(s))
                    }
                    syntax_trees::expression::BinaryOperator::ShiftRight => {
                        u32::try_from(rhs).ok().and_then(|s| lhs.checked_shr(s))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(crate) fn trait_name_for_record(&self, record_id: StructuralTypeId) -> Option<&str> {
        self.trait_records
            .iter()
            .find(|(entry_id, _)| *entry_id == record_id)
            .map(|(_, name)| name.as_str())
    }

    pub(super) fn conformance_owner(&self, handle: ItemHandle) -> Option<SymbolId> {
        self.resolved
            .conformance_trait(self.resolved.item_symbol(self.dense_index, handle)?)
    }

    pub(super) fn trait_satisfies(&self, supplied: SymbolId, required: SymbolId) -> bool {
        if supplied == required {
            return true;
        }
        let mut pending = vec![(supplied, required)];
        let mut cursor = 0;
        while let Some(&(implementation, requirement)) = pending.get(cursor) {
            cursor += 1;
            if implementation == requirement {
                return true;
            }
            if let Some(definition) = self.trait_definition(implementation) {
                let parents = self
                    .syntax
                    .type_references
                    .type_reference_handles(definition.parents);
                for parent in parents.iter().copied().chain(definition.refines) {
                    if let Some(symbol) = self.resolved.type_symbol(self.dense_index, parent)
                        && !pending.contains(&(symbol, requirement))
                    {
                        pending.push((symbol, requirement));
                    }
                }
            }
            if let Some(base) = self
                .trait_definition(requirement)
                .and_then(|definition| definition.refines)
                && let Some(symbol) = self.resolved.type_symbol(self.dense_index, base)
                && !pending.contains(&(implementation, symbol))
            {
                pending.push((implementation, symbol));
            }
        }
        false
    }

    pub(super) fn conformance_satisfies_trait(
        &self,
        handle: ItemHandle,
        required: SymbolId,
    ) -> bool {
        self.conformance_owner(handle)
            .is_some_and(|owner| self.trait_satisfies(owner, required))
    }

    pub(super) fn boundary_requirement(
        &self,
        conformance: ItemHandle,
        method: &str,
    ) -> Option<super::BoundaryRequirement> {
        let owner = self.conformance_owner(conformance)?;
        let mut visited = Vec::new();
        let mut found = None;
        self.find_boundary_requirement_in_trait(owner, method, &mut visited, &mut found)?;
        found
    }

    fn find_boundary_requirement_in_trait(
        &self,
        owner: SymbolId,
        method: &str,
        visited: &mut Vec<SymbolId>,
        found: &mut Option<super::BoundaryRequirement>,
    ) -> Option<()> {
        if visited.contains(&owner) {
            return Some(());
        }
        visited.push(owner);
        let item = self.item_for_symbol(owner.raw())?;
        let Item::Trait(definition) = self.syntax.items.item(item) else {
            return None;
        };
        if !definition.is_boundary {
            return None;
        }
        for &handle in self.syntax.items.state_signatures(definition.machines) {
            if self
                .syntax
                .items
                .state_signature(handle)
                .name
                .as_str(self.syntax)
                == method
            {
                let candidate = super::BoundaryRequirement {
                    owner,
                    signature: handle,
                };
                match found {
                    None => *found = Some(candidate),
                    Some(existing) if *existing == candidate => {}
                    Some(_) => return None,
                }
            }
        }
        for &parent in self
            .syntax
            .type_references
            .type_reference_handles(definition.parents)
        {
            let Some(parent_symbol) = self.resolved.type_symbol(self.dense_index, parent) else {
                continue;
            };
            let Some(parent_item) = self.item_for_symbol(parent_symbol.raw()) else {
                continue;
            };
            let Item::Trait(parent_def) = self.syntax.items.item(parent_item) else {
                continue;
            };
            if !parent_def.is_boundary || parent_def.name.as_str(self.syntax) == "Calling" {
                continue;
            }
            self.find_boundary_requirement_in_trait(parent_symbol, method, visited, found)?;
        }
        Some(())
    }

    pub(super) fn boundary_service(&self, reference: TypeReferenceHandle) -> Option<SymbolId> {
        let symbol = self.resolved.type_symbol(self.dense_index, reference)?;
        let item = self.item_for_symbol(symbol.raw())?;
        match self.syntax.items.item(item) {
            syntax_trees::item::Item::Trait(definition)
                if definition.is_boundary && definition.type_parameters.is_empty() =>
            {
                Some(symbol)
            }
            _ => None,
        }
    }

    pub(super) fn intern_service_key(&mut self, key: ServiceKey) -> semantic_vocabulary::ServiceId {
        let position = self
            .service_keys
            .iter()
            .position(|entry| *entry == key)
            .unwrap_or_else(|| {
                self.service_keys.push(key);
                self.service_keys.len() - 1
            });
        semantic_vocabulary::ServiceId::new((position + 1) as u64).expect("nonzero service id")
    }

    pub(crate) fn lower_service_reaches(
        &mut self,
        reaches: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Vec<semantic_vocabulary::ServiceId> {
        let handles: Vec<TypeReferenceHandle> = self
            .syntax
            .type_references
            .type_reference_handles(reaches)
            .to_vec();
        let mut services = Vec::with_capacity(handles.len());
        for handle in handles {
            if let Some(owner) = self.resolved.type_symbol(self.dense_index, handle) {
                // Only the resolved builtin grants the intrinsic assembly authority.
                if self.resolved.intrinsic(owner.raw())
                    == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::MachineControl)
                {
                    services.push(self.intern_service_key(ServiceKey::Intrinsic(
                        IntrinsicService::MachineControl,
                    )));
                    continue;
                }
                let mut stack = vec![owner];
                let mut depth = 0usize;
                while let Some(sym) = stack.pop()
                    && depth < 16
                {
                    depth += 1;
                    services.push(self.intern_service_key(ServiceKey::Declaration(sym)));
                    if let Some(item) = self.item_for_symbol(sym.raw())
                        && let syntax_trees::item::Item::Trait(trait_def) =
                            self.syntax.items.item(item)
                        && trait_def.is_boundary
                    {
                        let parent_refs: Vec<_> = self
                            .syntax
                            .type_references
                            .type_reference_handles(trait_def.parents)
                            .to_vec();
                        for parent_ref in parent_refs {
                            if let Some(parent_sym) =
                                self.resolved.type_symbol(self.dense_index, parent_ref)
                            {
                                stack.push(parent_sym);
                            }
                        }
                    }
                }
            } else {
                // An unbound term must not grant authority to any declared service.
                services.push(self.intern_service_key(ServiceKey::Unresolved(handle)));
            }
        }
        services.sort_unstable();
        services.dedup();
        services
    }

    pub(super) fn authored_invocations(
        &mut self,
        invokes: arena::HandleSpan<TypeReferenceHandle>,
        parameters: arena::HandleSpan<syntax_trees::item::StateParameterHandle>,
    ) -> Option<AuthoredInvocations> {
        let syntax = self.syntax;
        let mut entries = AuthoredInvocations::default();
        for &reference in syntax.type_references.type_reference_handles(invokes) {
            if let syntax_trees::types::TypeReferenceNode::Named(name) =
                syntax.type_references.type_reference(reference)
            {
                let mut position = 0u32;
                let mut matched = false;
                for &handle in syntax.items.state_parameters(parameters) {
                    let parameter = syntax.items.state_parameter(handle);
                    let runtime = parameter.relevance == language_core::BindingRelevance::Relevant;
                    if parameter.name.as_str(syntax) == name.as_str(syntax) {
                        if !runtime {
                            return None;
                        }
                        entries.parameters.push(position);
                        matched = true;
                        break;
                    }
                    position = position.checked_add(u32::from(runtime))?;
                }
                if matched {
                    continue;
                }
            }
            let owner = self.boundary_service(reference)?;
            entries
                .services
                .push(self.intern_service_key(ServiceKey::Declaration(owner)));
        }
        entries.parameters.sort_unstable();
        entries.parameters.dedup();
        entries.services.sort_unstable();
        entries.services.dedup();
        Some(entries)
    }

    pub(crate) fn lower_service_invokes(
        &mut self,
        invokes: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Vec<semantic_vocabulary::ServiceId> {
        let handles: Vec<TypeReferenceHandle> = self
            .syntax
            .type_references
            .type_reference_handles(invokes)
            .to_vec();
        let mut services = Vec::with_capacity(handles.len());
        for handle in handles {
            if let Some(owner) = self.boundary_service(handle) {
                services.push(self.intern_service_key(ServiceKey::Declaration(owner)));
            }
        }
        services.sort_unstable();
        services.dedup();
        services
    }

    #[inline]
    fn ensure_symbol_slot(&mut self, symbol_id: u32) -> Option<usize> {
        if symbol_id == 0
            || prepared_source::side_table::decode_conformance_method_symbol(symbol_id).is_some()
        {
            return None;
        }
        let slot_index = (symbol_id - 1) as usize;
        if self.symbol_to_record.len() <= slot_index {
            let new_len = slot_index + 1;
            self.symbol_to_record.resize(new_len, None);
            self.symbol_to_machine.resize(new_len, None);
            self.symbol_to_boundary.resize(new_len, None);
            self.symbol_to_item.resize(new_len, None);
            self.symbol_to_conformance_member.resize(new_len, None);
        }
        Some(slot_index)
    }

    pub(crate) fn bind_symbol_item(&mut self, symbol_id: u32, item_handle: ItemHandle) {
        if let Some(slot_index) = self.ensure_symbol_slot(symbol_id) {
            self.symbol_to_item[slot_index] = Some(item_handle);
        }
    }

    #[inline]
    pub(crate) fn item_for_symbol(&self, symbol_id: u32) -> Option<ItemHandle> {
        if symbol_id == 0 {
            return None;
        }
        self.symbol_to_item
            .get((symbol_id - 1) as usize)
            .copied()
            .flatten()
    }

    pub(crate) fn bind_conformance_member(
        &mut self,
        symbol_id: u32,
        conformance_item: ItemHandle,
        member_index: usize,
    ) {
        if let Some(slot_index) = self.ensure_symbol_slot(symbol_id) {
            self.symbol_to_conformance_member[slot_index] = Some((conformance_item, member_index));
        }
    }

    pub(crate) fn machine_source_for_symbol(&self, symbol_id: u32) -> Option<MachineSource> {
        if let Some((conformance_symbol_id, member_index)) =
            prepared_source::side_table::decode_conformance_method_symbol(symbol_id)
        {
            let conformance_item = self.item_for_symbol(conformance_symbol_id)?;
            if let Some(index) = self
                .defaults
                .iter()
                .position(|entry| entry.symbol == symbol_id)
            {
                return Some(MachineSource::TraitDefault {
                    conformance_item,
                    index,
                });
            }
            if let Item::Conformance(conformance) = self.syntax.items.item(conformance_item)
                && member_index
                    < self
                        .syntax
                        .items
                        .conformance_members(conformance.members)
                        .len()
            {
                return Some(MachineSource::ConformanceMember {
                    conformance_item,
                    member_index,
                });
            }
            return None;
        }
        if let Some(item_handle) = self.item_for_symbol(symbol_id)
            && matches!(self.syntax.items.item(item_handle), Item::Machine(_))
        {
            return Some(MachineSource::Item(item_handle));
        }
        if symbol_id == 0 {
            return None;
        }
        self.symbol_to_conformance_member
            .get((symbol_id - 1) as usize)
            .copied()
            .flatten()
            .map(
                |(conformance_item, member_index)| MachineSource::ConformanceMember {
                    conformance_item,
                    member_index,
                },
            )
    }

    pub(super) fn machine_state(
        &self,
        source: MachineSource,
        index: usize,
    ) -> Option<&'a syntax_trees::item::State> {
        if let MachineSource::TraitDefault {
            index: default_index,
            ..
        } = source
        {
            return (index == 0).then(|| &self.defaults[default_index].state);
        }
        let machine = self.machine_decl(source)?;
        let handle = *self.syntax.items.state_handles(machine.states).get(index)?;
        Some(self.syntax.items.state(handle))
    }

    pub(crate) fn machine_decl(&self, source: MachineSource) -> Option<&'a Machine> {
        match source {
            MachineSource::TraitDefault { index, .. } => Some(&self.defaults.get(index)?.machine),
            MachineSource::Item(item_handle) => match self.syntax.items.item(item_handle) {
                Item::Machine(machine_decl) => Some(machine_decl),
                _ => None,
            },
            MachineSource::ConformanceMember {
                conformance_item,
                member_index,
            } => {
                let Item::Conformance(conformance) = self.syntax.items.item(conformance_item)
                else {
                    return None;
                };
                let members = self.syntax.items.conformance_members(conformance.members);
                match members.get(member_index)? {
                    ConformanceMember::Machine(machine_decl)
                    | ConformanceMember::TraitDefault {
                        machine: machine_decl,
                        ..
                    }
                    | ConformanceMember::Synthesized(machine_decl) => Some(machine_decl),
                    ConformanceMember::Selection { .. } => None,
                }
            }
        }
    }

    pub(crate) fn bind_symbol_record(&mut self, symbol_id: u32, record_id: StructuralTypeId) {
        if let Some(slot_index) = self.ensure_symbol_slot(symbol_id) {
            self.symbol_to_record[slot_index] = Some(record_id);
        }
    }

    pub(crate) fn unbind_record(&mut self, symbol_id: u32) {
        if symbol_id == 0 {
            return;
        }
        if let Some(slot) = self.symbol_to_record.get_mut((symbol_id - 1) as usize) {
            *slot = None;
        }
    }

    #[inline]
    pub(crate) fn record_for_symbol(&self, symbol_id: u32) -> Option<StructuralTypeId> {
        if symbol_id == 0 {
            return None;
        }
        self.symbol_to_record
            .get((symbol_id - 1) as usize)
            .copied()
            .flatten()
    }

    pub(crate) fn bind_symbol_machine(&mut self, symbol_id: u32, machine_id: MachineId) {
        if prepared_source::side_table::decode_conformance_method_symbol(symbol_id).is_some() {
            self.conformance_method_symbol_to_machine
                .insert(symbol_id, machine_id);
            return;
        }
        if let Some(slot_index) = self.ensure_symbol_slot(symbol_id) {
            self.symbol_to_machine[slot_index] = Some(machine_id);
        }
    }

    pub(crate) fn bind_item_machine(&mut self, item_handle: ItemHandle, machine_id: MachineId) {
        if let Some((_, existing)) = self
            .item_to_machine
            .iter_mut()
            .find(|(handle, _)| *handle == item_handle)
        {
            *existing = machine_id;
        } else {
            self.item_to_machine.push((item_handle, machine_id));
        }
    }

    pub(crate) fn machine_for_item_handle(&self, item_handle: ItemHandle) -> Option<MachineId> {
        self.item_to_machine
            .iter()
            .find_map(|&(handle, machine_id)| (handle == item_handle).then_some(machine_id))
    }

    pub(super) fn static_machine_source(&self, argument: u32) -> Option<MachineSource> {
        let symbol =
            if let Some(target) = prepared_source::side_table::decode_spec_callable(argument) {
                self.prepared.specialization(target)?.declaration_symbol_id
            } else {
                prepared_source::side_table::decode_spec_symbol(argument)?
            };
        let target = SymbolId::new(symbol)
            .and_then(|member| self.resolved.selected_machine(member))
            .map_or(symbol, SymbolId::raw);
        self.machine_source_for_symbol(target)
    }

    pub(super) fn trait_definition(
        &self,
        symbol: SymbolId,
    ) -> Option<&'a syntax_trees::item::TraitDefinition> {
        let Item::Trait(definition) = self.syntax.items.item(self.item_for_symbol(symbol.raw())?)
        else {
            return None;
        };
        Some(definition)
    }

    pub(super) fn static_conformance(&self, argument: u32) -> Option<ItemHandle> {
        let symbol = prepared_source::side_table::decode_spec_symbol(argument).or_else(|| {
            let row = self.typed.type_pool.row(TypeId::new(argument)?)?;
            (row.kind == TypeKind::Data).then_some(row.data_first)
        })?;
        let item = self.item_for_symbol(symbol)?;
        matches!(self.syntax.items.item(item), Item::Conformance(_)).then_some(item)
    }

    pub(super) fn callback_machine(&self, argument: u32, spec_args: &[u32]) -> Option<MachineId> {
        if let Some(target) = prepared_source::side_table::decode_spec_callable(argument) {
            return self.machine_for_spec(target);
        }
        let source = self.static_machine_source(argument)?;
        let candidates: Vec<&LoweredMachinePlan> = self
            .machine_plans
            .iter()
            .filter(|plan| plan.state_index == 0 && plan.source == source)
            .collect();
        if candidates.len() == 1 {
            return Some(candidates[0].machine_id);
        }
        let enclosing_non_cb_args: Vec<u32> = spec_args
            .iter()
            .copied()
            .filter(|&arg| (arg & 0x4000_0000) == 0)
            .collect();
        candidates
            .iter()
            .find(|plan| {
                plan.spec_id.is_some_and(|plan_spec| {
                    self.prepared.specialization_type_args(plan_spec)
                        == enclosing_non_cb_args.as_slice()
                })
            })
            .map(|plan| plan.machine_id)
    }

    pub(crate) fn register_boundary(
        &mut self,
        symbol_id: u32,
        application_id: Option<u32>,
        name: String,
        signature: Signature,
        origin: BoundaryOrigin,
    ) -> BoundaryMachineId {
        let boundary_id = self.allocate_boundary(&name, signature, origin);
        if let Some(slot_index) = self.ensure_symbol_slot(symbol_id) {
            self.symbol_to_boundary[slot_index] = Some(boundary_id);
        }
        if let Some(app_id) = application_id
            && !self.application_to_boundary.contains_key(app_id)
        {
            self.application_to_boundary.insert(app_id, boundary_id);
        }
        if let Some(member) = SymbolId::new(symbol_id)
            && let Some(overload) = self.resolved.machine_overload(member)
        {
            self.boundary_groups.push((boundary_id, overload.group));
            if !self.boundary_group_by_id.contains_key(boundary_id.get()) {
                self.boundary_group_by_id
                    .insert(boundary_id.get(), overload.group);
            }
        }
        boundary_id
    }

    pub(super) fn allocate_boundary(
        &mut self,
        name: &str,
        signature: Signature,
        origin: BoundaryOrigin,
    ) -> BoundaryMachineId {
        let suspends = signature.operational.suspension.unwrap_or(false);
        let blocks = signature.operational.blocking.unwrap_or(false);
        let envelope = SourceEnvelope {
            service_reach: Vec::new(),
            invocations: Vec::new(),
            suspends,
            blocks,
            termination: terminal_psi::TerminalCallableTermination::NotGuaranteed,
        };
        // Result-dispatched overloads have the same lookup name and carrier.
        // Keep the arithmetic policy in the callable identity on the wire.
        let mut declaration = BoundaryDeclarationSource::for_side_table_boundary(name, &signature);
        declaration.origin = origin;
        if let Some(policy) = signature
            .result
            .and_then(|result| result.qualification().policy)
        {
            declaration.callable = format!("{name} in {policy:?}");
        }
        self.boundaries.rows.push(BoundarySource {
            source: symbols::SymbolHandle::invalid(),
            kind: BoundaryRequirementKind::Machine,
            signature,
            envelope,
            completion: BoundaryCompletion::NormalReturn,
            owning_service: None,
            declaration,
            accessor: None,
            result_lifetime_inputs: None,
            execution: None,
        })
    }

    // An inherited body's lexical author is the trait, even when a
    // conformance in another module selects the default.
    fn reflection_caller_source_id(&self, source: MachineSource) -> Option<source_text::SourceId> {
        match source {
            MachineSource::Item(_) | MachineSource::TraitDefault { .. } => {
                Some(self.machine_decl(source)?.name.source_span().source_id)
            }
            MachineSource::ConformanceMember {
                conformance_item, ..
            } => {
                let Item::Conformance(conformance) = self.syntax.items.item(conformance_item)
                else {
                    return None;
                };
                Some(conformance.trait_name.source_span().source_id)
            }
        }
    }

    /// Enforce lexical author visibility for `|reflect|::schema::<T>()`:
    /// inspecting a private `data` declaration from a different source module
    /// than the lexical author of the `schema::<T>()` call must be refused
    /// (`wiki/spec/language/reflection.md#access-owner-and-delegation`).
    pub(crate) fn check_reflect_schema_visibility(
        &self,
        caller_machine_id: MachineId,
        caller_source: MachineSource,
        callee_machine_id: MachineId,
        origin: crate::SourceOrigin,
    ) -> terminal_check_tables::Checked<()> {
        let Some(callee_plan) = self
            .machine_plans
            .iter()
            .find(|plan| plan.machine_id == callee_machine_id)
        else {
            return Ok(());
        };
        let MachineSource::Item(callee_item) = callee_plan.source else {
            return Ok(());
        };
        let syntax_trees::item::Item::Machine(callee_decl) = self.syntax.items.item(callee_item)
        else {
            return Ok(());
        };
        if callee_decl.name.as_str(self.syntax) != "schema" {
            return Ok(());
        }
        let callee_source_id = callee_decl.name.source_span().source_id;
        let is_reflect_module = self.syntax.root_items().any(|item| {
            matches!(
                item,
                syntax_trees::item::Item::Data(def)
                    if def.name.source_span().source_id == callee_source_id
                        && def.name.as_str(self.syntax) == "TypeSchema"
            )
        });
        if !is_reflect_module {
            return Ok(());
        }
        let Some(spec_id) = callee_plan.spec_id else {
            return Ok(());
        };
        let type_args = self.prepared.specialization_type_args(spec_id);
        let Some(&raw_selected) = type_args.first() else {
            return Ok(());
        };
        let Some(selected_ty) = typed_trees::side_table::TypeId::new(raw_selected) else {
            return Ok(());
        };
        let carrier = self.typed.type_pool.peel_references(selected_ty);
        let Some(row) = self.typed.type_pool.row(carrier) else {
            return Ok(());
        };
        if !matches!(
            row.kind,
            typed_trees::side_table::TypeKind::Data
                | typed_trees::side_table::TypeKind::GenericInstance
        ) {
            return Ok(());
        }
        let Some(data_item) = self.item_for_symbol(row.data_first) else {
            return Ok(());
        };
        let syntax_trees::item::Item::Data(data_def) = self.syntax.items.item(data_item) else {
            return Ok(());
        };
        if data_def.is_public {
            return Ok(());
        }
        let caller_source_id = self.reflection_caller_source_id(caller_source);
        if Some(data_def.name.source_span().source_id) != caller_source_id {
            return Err(crate::reject(
                caller_machine_id,
                origin,
                "cannot reflect a private type outside its lexical author's scope",
            ));
        }
        Ok(())
    }

    #[inline]
    /// Synthesizes the canonical `schema_reflection::SemanticSchemaGraph::runtime_image()`
    /// bytes for a specialized `|reflect|::schema::<T>()` call.
    pub(crate) fn build_reflect_schema_bytes(
        &self,
        caller_source: MachineSource,
        callee_machine_id: MachineId,
    ) -> Option<Vec<u8>> {
        use schema_reflection::{
            CaseDescription, DeclarationDescription, FieldDescription, SchemaNode,
            SchemaNodeHandle, SchemaQueryAuthority, SchemaShape, SemanticSchemaGraph,
            TypeParameterDescription,
        };
        let callee_plan = self
            .machine_plans
            .iter()
            .find(|plan| plan.machine_id == callee_machine_id)?;
        let MachineSource::Item(callee_item) = callee_plan.source else {
            return None;
        };
        let syntax_trees::item::Item::Machine(callee_decl) = self.syntax.items.item(callee_item)
        else {
            return None;
        };
        if callee_decl.name.as_str(self.syntax) != "schema" {
            return None;
        }
        let callee_source_id = callee_decl.name.source_span().source_id;
        let is_reflect_module = self.syntax.root_items().any(|item| {
            matches!(
                item,
                syntax_trees::item::Item::Data(def)
                    if def.name.source_span().source_id == callee_source_id
                        && def.name.as_str(self.syntax) == "TypeSchema"
            )
        });
        if !is_reflect_module {
            return None;
        }
        let spec_id = callee_plan.spec_id?;
        let type_args = self.prepared.specialization_type_args(spec_id);
        let &raw_selected = type_args.first()?;
        let selected_ty = typed_trees::side_table::TypeId::new(raw_selected)?;
        let carrier = self.typed.type_pool.peel_references(selected_ty);
        let row = self.typed.type_pool.row(carrier)?;
        if !matches!(
            row.kind,
            typed_trees::side_table::TypeKind::Data
                | typed_trees::side_table::TypeKind::GenericInstance
        ) {
            return None;
        }
        let data_item = self.item_for_symbol(row.data_first)?;
        let syntax_trees::item::Item::Data(data_def) = self.syntax.items.item(data_item) else {
            return None;
        };

        let caller_source_id = self.reflection_caller_source_id(caller_source);
        let data_source_id = data_def.name.source_span().source_id;
        let data_name = data_def.name.as_str(self.syntax).to_owned();
        let owner_identity = format!("source:{data_source_id:?}::data::{data_name}");
        let requester_identity = caller_source_id
            .map(|sid| format!("source:{sid:?}"))
            .unwrap_or_else(|| "source:0".to_owned());
        let authority = if caller_source_id == Some(data_source_id) {
            SchemaQueryAuthority::OwningScope { requester_identity }
        } else {
            SchemaQueryAuthority::ForeignScope { requester_identity }
        };

        // Node index 0 is always `SchemaNode::Invalid`; index 1 is the root Declaration.
        let mut nodes: Vec<SchemaNode> = Vec::new();
        nodes.push(SchemaNode::Invalid);
        let root_handle = SchemaNodeHandle::from_index(1);
        nodes.push(SchemaNode::Invalid); // Placeholder replaced with root Declaration below.

        let mut member_handles: Vec<SchemaNodeHandle> = Vec::new();
        let mut retired_identities: Vec<u64> = Vec::new();
        let mut has_fields = false;
        let mut has_cases = false;
        let mut field_position: u32 = 0;
        let mut case_position: u32 = 0;

        for member in self.syntax.items.data_members(data_def.members) {
            match member {
                syntax_trees::item::DataMember::Field(field) => {
                    has_fields = true;
                    let field_name = field.name.as_str(self.syntax).to_owned();
                    let handle = SchemaNodeHandle::from_index(nodes.len() as u32);
                    let qualified_type = self.format_schema_type_reference(field.type_reference);
                    nodes.push(SchemaNode::Field(FieldDescription {
                        member_identity: format!(
                            "{owner_identity}::field::{field_name}#{field_position}"
                        ),
                        name: field_name,
                        declaration_position: field_position,
                        stable_number: field.identity,
                        erased: field.relevance == language_core::BindingRelevance::Erased,
                        qualified_type,
                        nominal_references: Vec::new(),
                        owner_case: SchemaNodeHandle::INVALID,
                    }));
                    member_handles.push(handle);
                    field_position += 1;
                }
                syntax_trees::item::DataMember::Variant(variant) => {
                    has_cases = true;
                    let case_name = variant.name.as_str(self.syntax).to_owned();
                    let case_handle = SchemaNodeHandle::from_index(nodes.len() as u32);
                    let case_identity =
                        format!("{owner_identity}::case::{case_name}#{case_position}");
                    nodes.push(SchemaNode::Invalid); // Placeholder for Case node.
                    let mut payload_handles: Vec<SchemaNodeHandle> = Vec::new();
                    for (payload_index, payload_field) in self
                        .syntax
                        .items
                        .data_payload_fields(variant.payload)
                        .iter()
                        .enumerate()
                    {
                        let payload_name = payload_field.name.as_str(self.syntax).to_owned();
                        let payload_handle = SchemaNodeHandle::from_index(nodes.len() as u32);
                        let qualified_type =
                            self.format_schema_type_reference(payload_field.type_reference);
                        nodes.push(SchemaNode::Field(FieldDescription {
                            member_identity: format!(
                                "{case_identity}::payload::{payload_name}#{payload_index}"
                            ),
                            name: payload_name,
                            declaration_position: payload_index as u32,
                            stable_number: payload_field.identity,
                            erased: payload_field.relevance
                                == language_core::BindingRelevance::Erased,
                            qualified_type,
                            nominal_references: Vec::new(),
                            owner_case: case_handle,
                        }));
                        payload_handles.push(payload_handle);
                    }
                    nodes[case_handle.index()] = SchemaNode::Case(CaseDescription {
                        member_identity: case_identity,
                        name: case_name,
                        declaration_position: case_position,
                        stable_number: variant.identity,
                        payload_fields: payload_handles,
                        retired_payload_identities: variant.retired_payload_identities.clone(),
                    });
                    member_handles.push(case_handle);
                    case_position += 1;
                }
                syntax_trees::item::DataMember::Retired(number) => {
                    retired_identities.push(*number);
                }
            }
        }

        let shape = match (has_fields, has_cases) {
            (true, true) => SchemaShape::Mixed,
            (true, false) => SchemaShape::Record,
            (false, true) => SchemaShape::Sum,
            (false, false) => SchemaShape::Empty,
        };
        let supply = match data_def.supply_mode {
            language_core::DataSupplyMode::CheckedShape => "checked_shape",
            language_core::DataSupplyMode::BoundaryOpaque => "boundary_opaque",
        }
        .to_owned();
        let multiplicity = match data_def.properties.multiplicity {
            language_core::Multiplicity::Unrestricted => "copy",
            language_core::Multiplicity::Affine => "affine",
            language_core::Multiplicity::Linear => "linear",
        }
        .to_owned();
        let type_parameters: Vec<TypeParameterDescription> = self
            .syntax
            .items
            .type_parameters(data_def.type_parameters)
            .iter()
            .map(|param| TypeParameterDescription {
                name: param.name.as_str(self.syntax).to_owned(),
                kind: match param.kind {
                    syntax_trees::item::TypeParameterKind::Type => "type",
                    syntax_trees::item::TypeParameterKind::Implementation => "implementation",
                    syntax_trees::item::TypeParameterKind::Const { .. } => "const",
                    syntax_trees::item::TypeParameterKind::Value { .. } => "value",
                    _ => "other",
                },
                type_identity: None,
                bounds: String::new(),
            })
            .collect();
        let lifetime_parameters: Vec<String> = data_def
            .lifetime_parameters
            .iter()
            .map(|ident| ident.as_str(self.syntax).to_owned())
            .collect();

        nodes[root_handle.index()] = SchemaNode::Declaration(DeclarationDescription {
            owner_identity: owner_identity.clone(),
            identity_is_hermetic: true,
            name: data_name,
            shape,
            supply,
            multiplicity,
            type_parameters,
            lifetime_parameters,
            application_identity: Some(owner_identity),
            parameter_references: Vec::new(),
            members: member_handles,
            retired_identities,
        });

        let graph = SemanticSchemaGraph::from_nodes(
            nodes,
            root_handle,
            authority,
            b"side-table-v1".to_vec(),
        )
        .ok()?;
        Some(graph.runtime_image())
    }

    pub(super) fn format_schema_type_reference(&self, type_ref: TypeReferenceHandle) -> String {
        use syntax_trees::types::TypeReferenceNode;
        if !type_ref.is_valid() {
            return String::new();
        }
        match self.syntax.type_references.type_reference(type_ref) {
            TypeReferenceNode::Named(name) => name.as_str(self.syntax).to_owned(),
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } => {
                let base = base_name.as_str(self.syntax).to_owned();
                let args = self
                    .syntax
                    .type_references
                    .type_reference_handles(*arguments);
                if args.is_empty() {
                    base
                } else {
                    let formatted: Vec<String> = args
                        .iter()
                        .map(|&arg| self.format_schema_type_reference(arg))
                        .collect();
                    format!("{base}<{}>", formatted.join(", "))
                }
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let base_str = self.format_schema_type_reference(*base_type);
                let domain_names: Vec<String> = self
                    .syntax
                    .type_references
                    .constraints(*constraints)
                    .iter()
                    .map(|constraint| constraint.name.as_str(self.syntax).to_owned())
                    .collect();
                if domain_names.is_empty() {
                    base_str
                } else {
                    format!("{base_str} in {}", domain_names.join(" + "))
                }
            }
            TypeReferenceNode::Reference {
                access, referee, ..
            } => {
                let prefix = match access {
                    language_core::ReferenceAccess::Shared => "@",
                    language_core::ReferenceAccess::Mutable => "@mutable ",
                    language_core::ReferenceAccess::WriteOnly => "@write ",
                };
                format!("{prefix}{}", self.format_schema_type_reference(*referee))
            }
            TypeReferenceNode::Slice { element_type, .. } => {
                format!("[{}]", self.format_schema_type_reference(*element_type))
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
                ..
            } => {
                format!(
                    "[{}; {length:?}]",
                    self.format_schema_type_reference(*element_type)
                )
            }
            TypeReferenceNode::Unit => "()".to_owned(),
            other => format!("{other:?}"),
        }
    }

    pub(super) fn bind_boundary_member(&mut self, member: SymbolId, boundary: BoundaryMachineId) {
        if let Some(index) = self.ensure_symbol_slot(member.raw()) {
            self.symbol_to_boundary[index] = Some(boundary);
        }
    }

    pub(crate) fn boundary_for_symbol(&self, symbol_id: u32) -> Option<BoundaryMachineId> {
        if symbol_id == 0 {
            return None;
        }
        self.symbol_to_boundary
            .get((symbol_id - 1) as usize)
            .copied()
            .flatten()
    }

    pub(crate) fn boundary_for_application(
        &self,
        application_id: u32,
    ) -> Option<BoundaryMachineId> {
        self.application_to_boundary
            .get(application_id)
            .copied()
            // Stage 04 also records the callee symbol for a bodyless machine.
            // A symbol's numeric value grants no access to a boundary row.
            .or_else(|| self.boundary_for_symbol(application_id))
    }

    #[cfg(test)]
    pub(crate) fn boundary_for_name(&self, name: &str) -> Option<BoundaryMachineId> {
        let mut matching = self
            .boundaries
            .rows
            .iter()
            .filter(|(_, row)| row.declaration.callable == name);
        let first = matching.next()?.0;
        matching.next().is_none().then_some(first)
    }
    pub(crate) fn select_boundary_overload(
        &self,
        current: BoundaryMachineId,
        expected_result: Option<ValueType>,
    ) -> BoundaryMachineId {
        expected_result
            .and_then(|expected| self.rebind_boundary_overload(current, expected))
            .unwrap_or(current)
    }
    pub(crate) fn rebind_boundary_overload(
        &self,
        current: BoundaryMachineId,
        target_result: ValueType,
    ) -> Option<BoundaryMachineId> {
        let row = self.boundaries.row(current)?;
        if row.signature.result == Some(target_result) {
            return Some(current);
        }
        let group = self.boundary_group_by_id.get(current.get()).copied()?;
        let mut siblings = self
            .boundary_groups
            .iter()
            .filter_map(|&(candidate, owner)| {
                if owner != group {
                    return None;
                }
                let sibling = self.boundaries.row(candidate)?;
                (sibling.signature.parameters == row.signature.parameters
                    && sibling.signature.result == Some(target_result))
                .then_some(candidate)
            });
        let selected = siblings.next()?;
        siblings.next().is_none().then_some(selected)
    }
    pub(super) fn numeric_conversion(
        &self,
        operation: language_core::float_operations::FloatDeclaration,
        source: ScalarType,
        target: ScalarType,
    ) -> Option<BoundaryMachineId> {
        let mut candidates = self
            .numeric_boundaries
            .iter()
            .filter_map(|&(boundary, declared)| {
                if declared != operation {
                    return None;
                }
                let row = self.boundaries.row(boundary)?;
                (row.kind == BoundaryRequirementKind::Machine
                    && row.signature.parameters.len() == 1
                    && row.signature.parameters[0].scalar() == Some(source)
                    && row.signature.result.and_then(ValueType::scalar) == Some(target))
                .then_some(boundary)
            });
        let selected = candidates.next()?;
        candidates.next().is_none().then_some(selected)
    }

    pub(crate) fn intern_float_binary_boundary(
        &mut self,
        operation: language_core::float_operations::FloatDeclaration,
        format: IeeeFloatFormat,
        is_comparison: bool,
    ) -> BoundaryMachineId {
        let float_ty = ValueType::plain(ScalarType::IeeeFloat(format));
        let name = operation.name;
        if let Some(&(existing, _)) = self.numeric_boundaries.iter().find(|(id, candidate)| {
            *candidate == operation
                && self
                    .boundaries
                    .row(*id)
                    .is_some_and(|row| row.signature.parameters == [float_ty, float_ty])
        }) {
            return existing;
        }
        let result_ty = if is_comparison {
            ValueType::plain(ScalarType::Boolean)
        } else {
            float_ty
        };
        let signature = Signature {
            operational: OperationalCeilings {
                suspension: Some(false),
                blocking: Some(false),
                must_suspend: false,
                must_block: false,
                must_crash: false,
            },
            parameters: vec![float_ty, float_ty],
            erased: Vec::new(),
            borrowed: Vec::new(),
            result: Some(result_ty),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            crashes: CrashCeiling::DeclaredNone,
            reaches: Ceiling::Authored(Vec::new()),
            invokes: Ceiling::Authored(Vec::new()),
            termination: Termination::Promised,
            ranking: None,
        };
        let envelope = SourceEnvelope {
            service_reach: Vec::new(),
            invocations: Vec::new(),
            suspends: false,
            blocks: false,
            termination: terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
        };
        let mut declaration = BoundaryDeclarationSource::for_side_table_boundary(name, &signature);
        declaration.origin = BoundaryOrigin::FloatOperator;
        let boundary_id = self.boundaries.rows.push(BoundarySource {
            source: symbols::SymbolHandle::invalid(),
            kind: BoundaryRequirementKind::Machine,
            signature,
            envelope,
            completion: BoundaryCompletion::NormalReturn,
            owning_service: None,
            declaration,
            accessor: None,
            result_lifetime_inputs: None,
            execution: None,
        });
        self.numeric_boundaries.push((boundary_id, operation));
        boundary_id
    }

    pub(crate) fn intern_collection_view_record(
        &mut self,
        element: StructuralTypeId,
        qualification: Qualification,
        access: StructuralAccess,
    ) -> StructuralTypeId {
        let is_plain_u8 = qualification.is_none()
            && self.records.get(element).is_some_and(|rec| {
                matches!(
                    rec.shape,
                    StorageShape::PrimitiveScalar {
                        scalar_type: ScalarType::Integer(int_ty),
                        qualification: elem_qual,
                    } if elem_qual.is_none()
                        && int_ty.sign() == IntegerSign::Unsigned
                        && int_ty.bits() == Some(8)
                )
            });
        if is_plain_u8 && access == StructuralAccess::SharedBorrow {
            if let Some(shared_id) = self.shared_byte_view_record {
                return shared_id;
            }
            let id = self.records.push(RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "str".to_owned(),
                shape: StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::SharedBorrow),
                }),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            });
            self.record_metadata.push(LoweredRecordMetadata {
                owner: None,
                field_names: Vec::new(),
                case_names: Vec::new(),
                case_field_names: CaseFieldNames::new(),
            });
            self.shared_byte_view_record = Some(id);
            return id;
        }
        let target_shape = if is_plain_u8 {
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(access),
            })
        } else {
            StorageShape::ElementView {
                element,
                qualification,
                access: Some(access),
            }
        };
        for (existing_id, rec) in self.records.iter() {
            if rec.shape == target_shape {
                return existing_id;
            }
        }
        let record_id = self.records.push(RecordType {
            multiplicity: match access {
                StructuralAccess::SharedBorrow => StructuralMultiplicity::Unrestricted,
                StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow
                | StructuralAccess::Owned => StructuralMultiplicity::Affine,
            },
            cleanup: None,
            identity: format!("view#{access:?}#{}", element.get()),
            shape: target_shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            owner: None,
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: CaseFieldNames::new(),
        });
        record_id
    }

    pub(crate) fn intern_fixed_array_record(
        &mut self,
        element: StructuralTypeId,
        qualification: Qualification,
        length: u64,
        multiplicity: StructuralMultiplicity,
    ) -> StructuralTypeId {
        for (existing_id, record) in self.records.iter() {
            if let StorageShape::FixedArray {
                element: existing_elem,
                qualification: existing_qual,
                length: ArrayExtent::Literal(existing_len),
            } = record.shape
                && existing_elem == element
                && existing_qual == qualification
                && existing_len == length
            {
                return existing_id;
            }
        }
        let record_id = self.records.push(RecordType {
            multiplicity,
            cleanup: None,
            identity: format!("[#{}; {length}]", element.get()),
            shape: StorageShape::FixedArray {
                element,
                qualification,
                length: ArrayExtent::Literal(length),
            },
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            owner: None,
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: CaseFieldNames::new(),
        });
        record_id
    }

    pub(crate) fn intern_bounded_owned_bytes_record(&mut self, capacity: u64) -> StructuralTypeId {
        let target_shape =
            StorageShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity });
        for (existing_id, record) in self.records.iter() {
            if record.shape == target_shape && record.multiplicity == StructuralMultiplicity::Affine
            {
                return existing_id;
            }
        }
        let record_id = self.records.push(RecordType {
            multiplicity: StructuralMultiplicity::Affine,
            cleanup: None,
            identity: format!("activation_backing#{capacity}"),
            shape: target_shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            owner: None,
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: CaseFieldNames::new(),
        });
        record_id
    }

    pub(crate) fn intern_reference_record(
        &mut self,
        machine_id: MachineId,
        referent: ValueType,
        access: StructuralAccess,
    ) -> Checked<StructuralTypeId> {
        let referent_record_id = match referent {
            ValueType::Record(record_id, _, _) => record_id,
            ValueType::Scalar(scalar_type, qual) => {
                self.intern_scalar_element_record(scalar_type, qual)
            }
            ValueType::Rigid(_) => {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("stored reference to rigid type"),
                ));
            }
        };
        for (existing_id, record) in self.records.iter() {
            if record.shape
                == (StorageShape::Reference {
                    referent: referent_record_id,
                    access,
                })
            {
                return Ok(existing_id);
            }
        }
        let multiplicity = match access {
            StructuralAccess::SharedBorrow => StructuralMultiplicity::Unrestricted,
            StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
            | StructuralAccess::Owned => StructuralMultiplicity::Affine,
        };
        let record_id = self.records.push(RecordType {
            multiplicity,
            cleanup: None,
            identity: format!("@{access:?}#{referent_record_id:?}"),
            shape: StorageShape::Reference {
                referent: referent_record_id,
                access,
            },
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            owner: None,
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: CaseFieldNames::new(),
        });
        Ok(record_id)
    }

    pub(crate) fn intern_callable_contract(
        &mut self,
        identity: String,
        signature: Signature,
        requires_origins: Vec<Option<usize>>,
    ) -> CallableContractId {
        if let Some((existing_id, existing)) =
            self.callables.contracts.iter_mut().find(|(_, contract)| {
                contract.requirement.is_none() && contract.signature == signature
            })
        {
            // Equivalent signatures may group their authored clauses differently.
            // Only report source positions shared by every spelling of this contract.
            for (prior, incoming) in existing.requires_origins.iter_mut().zip(requires_origins) {
                if *prior != incoming {
                    *prior = None;
                }
            }
            return existing_id;
        }
        let [suspends, blocks] = signature.operational.published([false; 2]);
        self.callables.contracts.push(CallableContract {
            identity,
            requires_origins,
            requirement: None,
            signature,
            envelope: SourceEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends,
                blocks,
                termination: terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
        })
    }

    pub(crate) fn intern_machine_descriptor(
        &mut self,
        machine: MachineId,
        contract: CallableContractId,
        application: String,
        requirement: Option<String>,
    ) -> MachineDescriptorId {
        if let Some(&existing) = self
            .machine_to_descriptor
            .get((machine.get(), contract.get()))
        {
            return existing;
        }
        let descriptor = self.callables.record_selection(MachineSelection {
            contract,
            machine,
            application,
            conformance: None,
            requirement,
        });
        let _ = self.callables.bind_machine_envelope(
            machine,
            SourceEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
        );
        self.machine_to_descriptor
            .insert((machine.get(), contract.get()), descriptor);
        descriptor
    }

    fn bind_type_callable_contract(&mut self, type_id: TypeId, contract_id: CallableContractId) {
        let slot_index = (type_id.raw() - 1) as usize;
        if self.type_to_callable_contract.len() <= slot_index {
            self.type_to_callable_contract.resize(slot_index + 1, None);
        }
        self.type_to_callable_contract[slot_index] = Some(contract_id);
    }

    fn callable_contract_for_type(&self, type_id: TypeId) -> Option<CallableContractId> {
        self.type_to_callable_contract
            .get((type_id.raw() - 1) as usize)
            .copied()
            .flatten()
    }

    /// Only a call resolved to the admitted declaration can use its primitive.
    /// In particular a same-named boundary must still demand its provider.
    pub(super) fn core_observation(
        &self,
        machine: MachineId,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Checked<Option<symbol_resolved_trees::side_table::CoreObservation>> {
        let Some(symbol) = self.resolved.expression_symbol(self.dense_index, handle) else {
            return Ok(None);
        };
        let Some(operation) = self.resolved.core_observation(symbol) else {
            return Ok(None);
        };
        let acknowledgement = call.operational_acknowledgement;
        if call.receiver.is_valid()
            || !call.callee.is_valid()
            || self
                .resolved
                .expression_symbol(self.dense_index, call.callee)
                != Some(symbol)
            || self
                .dense_index
                .expression_slot(handle)
                .and_then(|slot| self.typed.call_target_for_expression(slot))
                .is_some_and(|target| target != symbol.raw())
            || !call.machine_arguments.is_empty()
            || !call.evidence_arguments.is_empty()
            || acknowledgement.suspend_modality.is_guaranteed()
            || acknowledgement.block_modality.is_guaranteed()
        {
            return Err(refuse(
                machine,
                Construct::Machine,
                Unserved::Call("invalid sealed observation call"),
            ));
        }
        Ok(Some(operation))
    }

    /// The sealed query has no waiting effects. Check the authored claim
    /// before replacing the call with a pure expression or proposition.
    pub(super) fn cpu_feature_query(
        &self,
        machine: MachineId,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Checked<Option<language_core::cpu_features::CpuFeature>> {
        let Some(symbol_resolved_trees::side_table::CallRouteKind::CpuSupports(feature)) = self
            .resolved
            .call_route_for_expression(self.dense_index, handle)
            .map(|route| route.kind)
        else {
            return Ok(None);
        };
        let acknowledgement = call.operational_acknowledgement;
        if acknowledgement.suspend_modality.is_guaranteed()
            || acknowledgement.block_modality.is_guaranteed()
        {
            return Err(refuse(
                machine,
                Construct::Machine,
                Unserved::Expression("CPU feature queries never suspend or block"),
            ));
        }
        Ok(Some(feature))
    }

    pub(crate) fn resolve_call_target(
        &self,
        current_source: MachineSource,
        call_site_scope: BoundaryCallSiteScope,
        call_expression: ExpressionHandle,
        callee_expression: ExpressionHandle,
        expected_result: Option<ValueType>,
    ) -> Option<ResolvedSideTableCall> {
        let active_spec = call_site_scope.active_spec();
        // A constant can be used by many caller specializations. Its own
        // application is fixed and must not fall back to another instance.
        if let Some(slot) = self.dense_index.expression_slot(call_expression)
            && let Some(target) = self.prepared.initializer_target(slot)
        {
            return self
                .machine_for_spec(target)
                .map(ResolvedSideTableCall::Machine);
        }
        // Build authority requires the resolved member and the checked target
        // to agree. Keep it separate from qualified-name and overload lookup.
        if !self.build_requests.is_empty()
            && let Some(member) = self
                .resolved
                .expression_symbol(self.dense_index, call_expression)
            && let Some(&(boundary, _, _)) = self
                .build_requests
                .iter()
                .find(|(_, symbol, _)| *symbol == member)
        {
            let slot = self.dense_index.expression_slot(call_expression)?;
            return (self.typed.call_target_for_expression(slot) == Some(member.raw())
                && self.effective_expression_symbol(active_spec, call_expression) == Some(member)
                && matches!(
                    self.syntax.expressions.expression(call_expression),
                    syntax_trees::expression::ExpressionNode::Call(_)
                ))
            .then_some(ResolvedSideTableCall::Boundary(boundary));
        }
        if let Some(call_slot) = self.dense_index.expression_slot(call_expression)
            && let Some(spec_id) = active_spec
            && let Some(local_index) = self.prepared.local_expression_index(spec_id, call_slot)
            && let Some(closed_target) = self.prepared.closed_call_target(spec_id, local_index)
        {
            match closed_target {
                PreparedCallTarget::Boundary { application_id } => {
                    if let Some(boundary_id) = self.boundary_for_application(application_id) {
                        return Some(ResolvedSideTableCall::Boundary(
                            self.select_boundary_overload(boundary_id, expected_result),
                        ));
                    }
                }
                PreparedCallTarget::Selection { request_id } => {
                    if let Some(&resolved) = self.selection_to_call.get(request_id) {
                        return Some(resolved);
                    }
                }
                _ => {}
            }
        }
        if !self
            .dense_index
            .expression_slot(call_expression)
            .and_then(|slot| {
                let spec_id = active_spec?;
                let local_index = self.prepared.local_expression_index(spec_id, slot)?;
                self.prepared.closed_call_target(spec_id, local_index)
            })
            .is_some_and(|target| {
                matches!(
                    target,
                    PreparedCallTarget::Machine { .. } | PreparedCallTarget::Provider { .. }
                )
            })
            && let Some(boundary_id) = self.boundary_for_call_site(call_site_scope, call_expression)
        {
            return Some(ResolvedSideTableCall::Boundary(boundary_id));
        }
        // Prefer Stage 03's exact resolved boundary symbol before name-based lookup so overloaded
        // boundaries (e.g. `I32::from_f64` for Exact vs Saturating vs Trapping) pick the exact
        // overload chosen by the type checker.
        if let Some(call_slot) = self.dense_index.expression_slot(call_expression)
            && let Some(target_symbol) = self.typed.call_target_for_expression(call_slot)
            && let Some(boundary_id) = self.boundary_for_symbol(target_symbol)
        {
            return Some(ResolvedSideTableCall::Boundary(
                self.select_boundary_overload(boundary_id, expected_result),
            ));
        }
        if let Some(symbol) = self
            .effective_expression_symbol(active_spec, call_expression)
            .or_else(|| {
                callee_expression
                    .is_valid()
                    .then(|| self.effective_expression_symbol(active_spec, callee_expression))
                    .flatten()
            })
            && let Some(boundary_id) = self.boundary_for_symbol(symbol.raw())
        {
            return Some(ResolvedSideTableCall::Boundary(
                self.select_boundary_overload(boundary_id, expected_result),
            ));
        }
        if let Some(machine_id) = self.resolve_call_machine(
            current_source,
            active_spec,
            call_expression,
            callee_expression,
        ) {
            return Some(ResolvedSideTableCall::Machine(machine_id));
        }
        if let Some(boundary_id) = self.boundary_for_call_site(call_site_scope, call_expression) {
            return Some(ResolvedSideTableCall::Boundary(boundary_id));
        }
        None
    }

    #[inline]
    pub(crate) fn machine_for_symbol(&self, symbol_id: u32) -> Option<MachineId> {
        if symbol_id == 0 {
            return None;
        }
        if prepared_source::side_table::decode_conformance_method_symbol(symbol_id).is_some() {
            return self
                .conformance_method_symbol_to_machine
                .get(symbol_id)
                .copied();
        }
        self.symbol_to_machine
            .get((symbol_id - 1) as usize)
            .copied()
            .flatten()
    }

    pub(crate) fn bind_spec_machine(&mut self, spec_id: SpecId, machine_id: MachineId) {
        let slot_index = spec_id.zero_based_index();
        if self.spec_to_machine.len() <= slot_index {
            self.spec_to_machine.resize(slot_index + 1, None);
        }
        self.spec_to_machine[slot_index] = Some(machine_id);
    }

    #[inline]
    pub(crate) fn machine_for_spec(&self, spec_id: SpecId) -> Option<MachineId> {
        self.spec_to_machine
            .get(spec_id.zero_based_index())
            .copied()
            .flatten()
    }

    pub(crate) fn state_machine_for(
        &self,
        source: MachineSource,
        spec_id: Option<SpecId>,
        symbol: SymbolId,
    ) -> Option<MachineId> {
        let machine = self.machine_decl(source)?;
        let states = self.syntax.items.state_handles(machine.states);
        let state = self
            .resolved
            .state_symbols
            .iter()
            .find_map(|&(state, candidate)| (candidate == symbol).then_some(state))?;
        let index = states.iter().position(|&candidate| candidate == state)?;
        self.machine_plans
            .iter()
            .find(|plan| {
                plan.source == source && plan.spec_id == spec_id && plan.state_index == index
            })
            .map(|plan| plan.machine_id)
    }

    pub(super) fn selected_machine_id(&self, symbol: SymbolId) -> Option<MachineId> {
        let selected = self.resolved.selected_machine(symbol).unwrap_or(symbol);
        self.machine_for_symbol(selected.raw())
            .or_else(|| self.machine_for_item_handle(self.item_for_symbol(selected.raw())?))
    }

    fn nominal_index_label(&self, index: &CanonicalGenericArg) -> Option<String> {
        let (symbol, nested) = match index {
            CanonicalGenericArg::Raw(raw) => {
                let ty = TypeId::new(*raw)?;
                let row = self.typed.type_pool.row(ty)?;
                match row.kind {
                    TypeKind::Data => (row.data_first, None),
                    TypeKind::Int => {
                        return self.integer_type(ty).map(|integer| format!("{integer:?}"));
                    }
                    TypeKind::Bool => return Some("bool".to_owned()),
                    _ => return None,
                }
            }
            CanonicalGenericArg::GenericInstance { owner_symbol, args } => {
                (*owner_symbol, Some(args))
            }
            CanonicalGenericArg::ConstU64(_) | CanonicalGenericArg::ValueIndex => return None,
        };
        let Item::Data(data) = self.syntax.items.item(self.item_for_symbol(symbol)?) else {
            return None;
        };
        let mut label = data.name.as_str(self.syntax).to_owned();
        if let Some(args) = nested {
            let labels = args
                .iter()
                .map(|argument| self.nominal_index_label(argument))
                .collect::<Option<Vec<_>>>()?;
            label.push_str(&format!("<{}>", labels.join(",")));
        }
        Some(label)
    }

    /// A marker on a record is a declared qualification, even when there is
    /// no arithmetic predicate to expand. Use the same application for a cast,
    /// a field, and a specialized formal or result.
    pub(super) fn nominal_instance(
        &mut self,
        machine: MachineId,
        carrier: StructuralTypeId,
        domain: SymbolId,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
        specialization: &[u32],
    ) -> Checked<Option<crate::body::DomainInstance>> {
        let syntax = self.syntax;
        let invalid = || {
            refuse(
                machine,
                Construct::Machine,
                Unserved::Type("unresolved nominal domain application"),
            )
        };
        let symbol = domain.raw();
        let handle = self.item_for_symbol(symbol).ok_or_else(invalid)?;
        let Item::Domain(definition) = syntax.items.item(handle) else {
            return Err(invalid());
        };
        // Issuance and the other constituents of a mixed alias are
        // materialized together by access::application_for_definition.
        if (super::access::needs_membership(self, definition) || definition.alias.is_some())
            && !super::access::declared_domains(self, machine, definition)?.is_empty()
        {
            return Ok(None);
        }
        if !definition.facts.is_empty()
            || syntax
                .items
                .type_parameters(definition.type_parameters)
                .iter()
                .any(|param| !matches!(param.kind, syntax_trees::item::TypeParameterKind::Type))
        {
            return Ok(None);
        }
        if definition.access_policy.is_some()
            || definition.classification.is_some()
            || definition.predicate_presence != language_core::DomainPredicatePresence::Absent
            || definition.cleanup_selection.is_some()
            || definition.alias.is_some()
        {
            return Err(invalid());
        }
        let subject = self
            .type_reference_type(definition.target_type)
            .ok_or_else(invalid)?;
        let subject_row = self.typed.type_pool.row(subject).ok_or_else(invalid)?;
        let effective_carrier = match self.records.get(carrier).map(|record| &record.shape) {
            Some(StorageShape::Reference { referent, .. }) => *referent,
            _ => carrier,
        };
        if subject_row.kind != TypeKind::Data
            || self.record_for_symbol(subject_row.data_first) != Some(effective_carrier)
        {
            return Err(invalid());
        }
        let indices = syntax.type_references.type_reference_handles(arguments);
        if indices.len()
            != syntax
                .type_references
                .type_reference_handles(definition.index_arguments)
                .len()
        {
            return Err(invalid());
        }
        let mut arguments = Vec::with_capacity(indices.len());
        for &reference in indices {
            let argument = self.type_reference_type(reference).ok_or_else(invalid)?;
            // The trait receiver and its method each have a zero-based binder.
            let bindings = if let Some(handle) = self.boundary_method
                && let syntax_trees::types::TypeReferenceNode::Named(name) =
                    syntax.type_references.type_reference(reference)
                && self.typed.type_pool.kind(argument) == Some(TypeKind::GenericParam)
                && let parameters = syntax
                    .items
                    .type_parameters(syntax.items.state_signature(handle).type_parameters)
                && parameters
                    .iter()
                    .any(|param| param.name.as_str(syntax) == name.as_str(syntax))
            {
                specialization
                    .get(
                        specialization
                            .len()
                            .checked_sub(parameters.len())
                            .ok_or_else(invalid)?..,
                    )
                    .ok_or_else(invalid)?
            } else {
                specialization
            };
            let (canonical, _) = self.canonicalize_generic_arg(argument.raw(), bindings, 0);
            arguments.push(canonical);
        }
        let declaration = symbols::SymbolHandle::from_parts(symbol, 1);
        if let Some(position) = self.nominal.iter().enumerate().position(|(position, row)| {
            row.instance.declaration == declaration
                && row.carrier == carrier
                && self.nominal_indices.get(position) == arguments.as_slice()
        }) {
            return Ok(Some(self.nominal[position].instance));
        }
        let identity = u32::try_from(self.nominal.len() + 1).map_err(|_| invalid())?;
        let instance = crate::body::DomainInstance {
            declaration,
            identity: semantic_vocabulary::SemanticDomainId(identity),
        };
        let subject = self
            .records
            .get(carrier)
            .ok_or_else(invalid)?
            .identity
            .clone();
        let labels = arguments
            .iter()
            .map(|index| self.nominal_index_label(index))
            .collect::<Option<Vec<_>>>()
            .ok_or_else(invalid)?;
        let label = format!(
            "{subject}::{}<{}>",
            definition.name.as_str(syntax),
            labels.join(",")
        );
        if self.nominal.iter().any(|row| row.identity == label) {
            return Err(invalid());
        }
        self.nominal
            .push(crate::qualifications::NominalApplication {
                instance,
                carrier,
                identity: label,
                subject,
            });
        self.nominal_indices.push(arguments);
        Ok(Some(instance))
    }

    pub(super) fn data_type_for_symbol(&self, symbol: SymbolId) -> Option<TypeId> {
        self.typed
            .type_pool
            .rows
            .iter()
            .position(|row| {
                matches!(
                    row.kind,
                    typed_trees::side_table::TypeKind::Data
                        | typed_trees::side_table::TypeKind::GenericInstance
                ) && row.data_first == symbol.raw()
            })
            .map(TypeId::from_zero_based)
    }

    pub(crate) fn bind_domain(&mut self, symbol_id: u32, name: &'a str, item_handle: ItemHandle) {
        self.domain_items.push((symbol_id, name, item_handle));
        if symbol_id != 0 && !self.domain_name_by_symbol.contains_key(symbol_id) {
            self.domain_name_by_symbol.insert(symbol_id, name);
        }
    }

    pub(crate) fn bind_const_item(&mut self, name: &'a str, item_handle: ItemHandle) {
        match self.const_items.get_mut(0, name) {
            None => {
                self.const_items.insert(0, name, Some(item_handle));
            }
            Some(slot) => {
                *slot = None;
            }
        }
    }

    pub(crate) fn const_item_by_name(&self, name: &str) -> Option<ItemHandle> {
        self.const_items.get(0, name).copied().flatten()
    }

    pub(crate) fn domain_name_for_symbol(&self, symbol_id: u32) -> Option<&str> {
        if symbol_id == 0 {
            return None;
        }
        self.domain_name_by_symbol.get(symbol_id).copied()
    }

    pub(super) fn qualified_domain_name(&self, symbol: u32, carrier: &str) -> String {
        let name = self.domain_name_for_symbol(symbol).unwrap_or("<unknown>");
        if name.contains("::") {
            name.to_owned()
        } else {
            format!("{carrier}::{name}")
        }
    }

    pub(crate) fn format_domain_set(
        &self,
        domains: crate::body::DomainSet,
        carrier_fallback: &str,
    ) -> String {
        domains
            .members()
            .map(|domain| {
                if let Some(position) = self.nominal.iter().position(|row| row.instance == domain) {
                    let name = self
                        .domain_name_for_symbol(domain.declaration.arena_index())
                        .unwrap_or("<unknown>");
                    let qualified = if name.contains("::") {
                        name.to_owned()
                    } else {
                        format!("{carrier_fallback}::{name}")
                    };
                    let labels: Vec<String> = self
                        .nominal_indices
                        .get(position)
                        .iter()
                        .filter_map(|index| self.nominal_index_label(index))
                        .collect();
                    if labels.is_empty() {
                        format!("`{qualified}`")
                    } else {
                        format!("`{qualified}` at ({})", labels.join(", "))
                    }
                } else {
                    let name = self
                        .domain_name_for_symbol(domain.identity.0)
                        .or_else(|| self.domain_name_for_symbol(domain.declaration.arena_index()))
                        .unwrap_or("<unknown>");
                    if name.contains("::") {
                        format!("`{name}`")
                    } else {
                        format!("`{carrier_fallback}::{name}`")
                    }
                }
            })
            .collect::<Vec<_>>()
            .join(" and ")
    }

    pub(super) fn direct_boundary_call_error(&self, machine_id: MachineId) -> Option<String> {
        let plan = self
            .machine_plans
            .get(usize::try_from(machine_id.get() - 1).ok()?)
            .filter(|plan| plan.machine_id == machine_id && plan.state_index == 0)?;
        let item = plan.source.conformance()?;
        let Item::Conformance(conformance) = self.syntax.items.item(item) else {
            return None;
        };
        let method = self.machine_decl(plan.source)?.name.as_str(self.syntax);
        let requirement = self.boundary_requirement(item, method)?;
        let Item::Trait(boundary) = self
            .syntax
            .items
            .item(self.item_for_symbol(requirement.owner.raw())?)
        else {
            return None;
        };
        let owner = boundary.name.as_str(self.syntax);
        let provider = conformance
            .alias
            .as_ref()
            .unwrap_or(&conformance.trait_name)
            .as_str(self.syntax);
        Some(format!(
            "a boundary conformer is callable only through its provider slot: call `{owner}::{method}` instead of `{provider}::{method}`"
        ))
    }

    pub(super) fn constraint_definition(
        &self,
        mut reference: TypeReferenceHandle,
        ordinal: usize,
    ) -> Option<&'a DomainDefinition> {
        use syntax_trees::types::TypeReferenceNode;
        while reference.is_valid() {
            match self.syntax.type_references.type_reference(reference) {
                TypeReferenceNode::Reference { referee, .. } => reference = *referee,
                TypeReferenceNode::Constrained {
                    constraints,
                    base_type,
                } => {
                    if let Some(symbol) =
                        self.resolved
                            .constraint_domain(self.dense_index, reference, ordinal)
                    {
                        let Item::Domain(domain) =
                            self.syntax.items.item(self.item_for_symbol(symbol.raw())?)
                        else {
                            return None;
                        };
                        return Some(domain);
                    }
                    let constraint = self
                        .syntax
                        .type_references
                        .constraints(*constraints)
                        .get(ordinal)?;
                    let target = self
                        .type_reference_type(*base_type)
                        .or_else(|| self.type_reference_type(reference));
                    let raw_name = constraint.name.as_str(self.syntax);
                    let lookup_name = raw_name
                        .strip_prefix('|')
                        .and_then(|rest| rest.split_once("|::").map(|(_, tail)| tail))
                        .unwrap_or(raw_name);
                    return self.domain_for_type(lookup_name, target);
                }
                _ => return None,
            }
        }
        None
    }

    /// When the same domain member is declared on different carriers, only the
    /// subject's structural type can select its declaration.
    pub(super) fn domain_for_subject(
        &self,
        name: &str,
        subject: ExpressionHandle,
    ) -> Option<&'a DomainDefinition> {
        self.domain_for_type(name, self.effective_expression_type(None, subject))
    }

    pub(crate) fn domain_definition_by_name(&self, name: &str) -> Option<&'a DomainDefinition> {
        self.domain_for_type(name, None)
    }

    pub(super) fn domain_for_type(
        &self,
        name: &str,
        carrier: Option<TypeId>,
    ) -> Option<&'a DomainDefinition> {
        let mut candidates = self
            .domain_items
            .iter()
            .filter_map(|(symbol, declared, handle)| {
                if *declared != name && !self.resolved.domain_named(*symbol, name) {
                    return None;
                }
                let Item::Domain(definition) = self.syntax.items.item(*handle) else {
                    return None;
                };
                Some(definition)
            });
        let first = candidates.next()?;
        if candidates.clone().next().is_none() {
            return Some(first);
        }
        let mut subject = carrier?;
        while let Some(row) = self.typed.type_pool.row(subject)
            && matches!(row.kind, TypeKind::Reference | TypeKind::PolicyInteger)
        {
            subject = TypeId::new(row.data_first)?;
        }
        let mut matching = std::iter::once(first)
            .chain(candidates)
            .filter(|definition| self.type_reference_type(definition.target_type) == Some(subject));
        let selected = matching.next()?;
        matching.next().is_none().then_some(selected)
    }

    pub(crate) fn is_declared_domain_name(&self, name: &str) -> bool {
        self.domain_definition_by_name(name).is_some()
    }

    pub(super) fn value_parameter(
        &self,
        record: StructuralTypeId,
        ordinal: usize,
    ) -> Option<&'a syntax_trees::item::TypeParameter> {
        let owner = self.record_metadata_for(record)?.owner?;
        let Item::Data(declaration) = self.syntax.items.item(self.item_for_symbol(owner.raw())?)
        else {
            return None;
        };
        let parameter = self
            .syntax
            .items
            .type_parameters(declaration.type_parameters)
            .get(ordinal)?;
        matches!(
            parameter.kind,
            syntax_trees::item::TypeParameterKind::Value { .. }
        )
        .then_some(parameter)
    }

    pub(super) fn proof_symbol(&self, span: source_text::SourceSpan) -> Option<SymbolId> {
        let mut matches = self
            .resolved
            .proof_memberships
            .iter()
            .filter_map(|&(position, symbol)| (position == span).then_some(symbol));
        let selected = matches.next()?;
        matches.all(|symbol| symbol == selected).then_some(selected)
    }

    pub(super) fn case_index(
        &self,
        record: StructuralTypeId,
        symbol: Option<SymbolId>,
        local_member: &str,
    ) -> Option<usize> {
        let metadata = self.record_metadata_for(record)?;
        if let Some(symbol) = symbol {
            let (owner, ordinal) = self.resolved.variant_owner(symbol)?;
            return (metadata.owner == Some(owner)
                && (ordinal as usize) < metadata.case_names.len())
            .then_some(ordinal as usize);
        }
        // A receiver-relative field has no global symbol. Resolve only its exact
        // spelling in the already selected record, never a qualified path tail.
        metadata
            .case_names
            .iter()
            .position(|name| name == local_member)
    }

    pub(crate) fn bind_callable_signature(
        &mut self,
        type_id: TypeId,
        sig_handle: StateSignatureHandle,
    ) {
        self.type_to_callable_signature
            .push((type_id.raw(), sig_handle));
    }

    // The expression naming a family can be specialized. Resolve the
    // declaration from the selected family record on the error path.
    pub(super) fn family_signature(
        &self,
        record: StructuralTypeId,
    ) -> Option<StateSignatureHandle> {
        self.type_to_callable_signature
            .iter()
            .find_map(|&(raw, signature)| {
                (self.record_for_type(TypeId::new(raw)?) == Some(record)).then_some(signature)
            })
    }

    pub(crate) fn callable_signature_for_type(
        &self,
        type_id: TypeId,
    ) -> Option<StateSignatureHandle> {
        self.type_to_callable_signature
            .iter()
            .find_map(|&(raw_id, sig_handle)| (raw_id == type_id.raw()).then_some(sig_handle))
    }

    #[inline]
    pub(crate) fn record_metadata_for(
        &self,
        record_id: StructuralTypeId,
    ) -> Option<&LoweredRecordMetadata> {
        self.record_metadata.get(record_id)
    }

    fn bind_type_record(&mut self, type_id: TypeId, record_id: StructuralTypeId) {
        let slot_index = (type_id.raw() - 1) as usize;
        if self.type_to_record.len() <= slot_index {
            self.type_to_record.resize(slot_index + 1, None);
        }
        self.type_to_record[slot_index] = Some(record_id);
    }

    pub(super) fn record_for_type(&self, type_id: TypeId) -> Option<StructuralTypeId> {
        self.type_to_record
            .get((type_id.raw() - 1) as usize)
            .copied()
            .flatten()
    }

    pub(crate) fn allocate_field_id(&mut self) -> StructuralFieldId {
        let field_id =
            StructuralFieldId::new(u64::from(self.next_field_id)).expect("field id nonzero");
        self.next_field_id = self
            .next_field_id
            .checked_add(1)
            .expect("field id overflow");
        field_id
    }

    pub(crate) fn allocate_case_id(&mut self) -> StructuralCaseId {
        let case_id = StructuralCaseId::new(u64::from(self.next_case_id)).expect("case id nonzero");
        self.next_case_id = self.next_case_id.checked_add(1).expect("case id overflow");
        case_id
    }

    fn scalar_identity(&self, scalar: ScalarType, qualification: Qualification) -> String {
        let mut identity = format!("{scalar:?}");
        if let Some(policy) = qualification.policy {
            identity.push_str(&format!(" in {policy:?}"));
        }
        for domain in qualification.domains.members() {
            identity.push_str(" in ");
            identity.push_str(&self.scalar_applications[domain.identity.0 as usize - 1].label());
        }
        identity
    }

    /// Returns the primitive storage home identity for a scalar value.
    /// Policy-qualified scalars (`Wrapping`, `Saturating`, `Trapping`) use
    /// their policy-qualified `PrimitiveScalar` storage home, whereas plain
    /// and domain-only scalars share the base scalar home so domains attach
    /// to the parameter or place.
    pub(crate) fn scalar_home_identity(
        &self,
        scalar: ScalarType,
        qualification: Qualification,
    ) -> String {
        if qualification.policy.is_some() {
            self.scalar_identity(scalar, qualification)
        } else {
            format!("{scalar:?}")
        }
    }

    /// Interns a `ScalarApplication::LayoutObservation` for `(subject, measurement)`
    /// and returns its 1-based `ScalarApplicationId`.
    pub(super) fn intern_layout_observation(
        &mut self,
        machine_id: MachineId,
        subject: StructuralTypeId,
        measurement: terminal_psi::LayoutMeasurement,
    ) -> Checked<semantic_vocabulary::ScalarApplicationId> {
        if let Some(existing_index) =
            self.layout_observations
                .iter()
                .position(|&(existing_subject, existing_measurement)| {
                    existing_subject == subject && existing_measurement == measurement
                })
        {
            return u64::try_from(existing_index + 1)
                .ok()
                .and_then(semantic_vocabulary::ScalarApplicationId::new)
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Call("scalar application identity overflow"),
                    )
                });
        }
        self.layout_observations.push((subject, measurement));
        u64::try_from(self.layout_observations.len())
            .ok()
            .and_then(semantic_vocabulary::ScalarApplicationId::new)
            .ok_or_else(|| {
                refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Call("scalar application identity overflow"),
                )
            })
    }

    /// Lowers a resolved non-generic data, type-alias, or trait symbol to its `ValueType`.
    pub(super) fn lower_named_type_symbol(
        &mut self,
        machine_id: MachineId,
        symbol_raw: u32,
        type_id: Option<TypeId>,
    ) -> Checked<Option<ValueType>> {
        if let Some(record_id) = self.record_for_symbol(symbol_raw) {
            return Ok(Some(ValueType::Record(
                record_id,
                Qualification::NONE,
                Regions::NONE,
            )));
        }
        let Some(item_handle) = self.item_for_symbol(symbol_raw) else {
            return Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("data declaration not lowered to RecordType"),
            ));
        };
        match self.syntax.items.item(item_handle).clone() {
            Item::Data(definition)
                if definition.type_parameters.is_empty()
                    || self.data_all_type_params_existential(&definition) =>
            {
                let record_id = self.materialize_data_record(
                    machine_id,
                    symbol_raw,
                    &definition,
                    &[],
                    &[],
                    type_id,
                )?;
                self.bind_symbol_record(symbol_raw, record_id);
                Ok(Some(ValueType::Record(
                    record_id,
                    Qualification::NONE,
                    Regions::NONE,
                )))
            }
            Item::TypeAlias(alias) if alias.type_parameters.is_empty() => {
                if self.expanding_aliases.contains(&symbol_raw) {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("recursive type alias cannot be lowered on side-table path"),
                    ));
                }
                let target_ref = if alias.expansion.is_valid() {
                    alias.expansion
                } else {
                    alias.authored_expansion
                };
                let target_ty = self.type_reference_type(target_ref).ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("type alias expansion missing TypeId"),
                    )
                })?;
                self.expanding_aliases.push(symbol_raw);
                let result = self.lower_type_for_reference(machine_id, target_ref, target_ty, &[]);
                self.expanding_aliases.pop();
                result
            }
            Item::Trait(trait_def)
                if !trait_def.is_boundary && trait_def.type_parameters.is_empty() =>
            {
                let record_id = self.materialize_trait_record(machine_id, &trait_def, type_id)?;
                self.bind_symbol_record(symbol_raw, record_id);
                Ok(Some(ValueType::Record(
                    record_id,
                    Qualification::NONE,
                    Regions::NONE,
                )))
            }
            _ => Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("data declaration not lowered to RecordType"),
            )),
        }
    }

    /// Interns a `StorageShape::PrimitiveScalar` element record for arrays or slices of scalars.
    pub(crate) fn intern_scalar_element_record(
        &mut self,
        scalar_type: ScalarType,
        qualification: Qualification,
    ) -> StructuralTypeId {
        if qualification.is_none()
            && let Some(&(_, existing_id)) = self
                .scalar_element_records
                .iter()
                .find(|(existing_scalar, _)| *existing_scalar == scalar_type)
        {
            return existing_id;
        }
        if !qualification.is_none() {
            for (existing_id, rec) in self.records.iter() {
                if rec.shape
                    == (StorageShape::PrimitiveScalar {
                        scalar_type,
                        qualification,
                    })
                {
                    return existing_id;
                }
            }
        }
        let record_id = self.records.push(RecordType {
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: self.scalar_identity(scalar_type, qualification),
            shape: StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            },
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            owner: None,
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: CaseFieldNames::new(),
        });
        if qualification.is_none() {
            self.scalar_element_records.push((scalar_type, record_id));
        }
        record_id
    }

    /// Resolves an expression's effective `TypeId`, preferring the active specialization's
    /// per-spec dense slice over the monomorphic `TypedSideTable::expr_types` slot.
    pub(crate) fn effective_expression_type(
        &self,
        active_spec: Option<SpecId>,
        expression: ExpressionHandle,
    ) -> Option<TypeId> {
        let expression_slot = self.dense_index.expression_slot(expression)?;
        if let Some(spec_id) = active_spec
            && let Some(local_index) = self
                .prepared
                .local_expression_index(spec_id, expression_slot)
            && let Some(raw_type_id) = self.prepared.specialized_type(spec_id, local_index)
            && let Some(type_id) = TypeId::new(raw_type_id)
        {
            return Some(type_id);
        }
        self.typed.expression_type(expression_slot)
    }

    /// Resolves an expression's effective `SymbolId`, preferring the active specialization's
    /// per-spec dense slice over `ResolvedSideTable::expr_syms`.
    pub(crate) fn effective_expression_symbol(
        &self,
        active_spec: Option<SpecId>,
        expression: ExpressionHandle,
    ) -> Option<SymbolId> {
        let expression_slot = self.dense_index.expression_slot(expression)?;
        if let Some(spec_id) = active_spec
            && let Some(local_index) = self
                .prepared
                .local_expression_index(spec_id, expression_slot)
            && let Some(raw_symbol_id) = self.prepared.specialized_symbol(spec_id, local_index)
            && let Some(symbol_id) = SymbolId::new(raw_symbol_id)
        {
            return Some(symbol_id);
        }
        self.resolved
            .expression_symbol(self.dense_index, expression)
    }

    /// Resolves an expression's Stage 04 folded constant value, checking per-specialization
    /// constants first, then monomorphic `expression_consts`.
    pub(crate) fn effective_expression_const(
        &self,
        active_spec: Option<SpecId>,
        expression: ExpressionHandle,
    ) -> Option<PreparedConstValue> {
        let expression_slot = self.dense_index.expression_slot(expression)?;
        if let Some(spec_id) = active_spec
            && let Some(local_index) = self
                .prepared
                .local_expression_index(spec_id, expression_slot)
            && let Some(const_value) = self.prepared.specialized_const_value(spec_id, local_index)
        {
            return Some(const_value);
        }
        self.prepared.expression_const_value(expression_slot)
    }

    /// Resolves a call site's target `MachineId`, consulting:
    /// 1. `PreparedSideTable::closed_call_target` for `(active_spec, local_expression_index)`
    ///    (both `Machine` and `Provider` targets),
    /// 2. `TypedSideTable::call_target_for_expression`,
    /// 3. `ResolvedSideTable::expression_symbol` on the call or callee expression,
    /// 4. Sibling state in the current machine (for multi-state transitions),
    /// 5. Conformance/trait method fallback by target identifier name.
    pub(crate) fn resolve_call_machine(
        &self,
        current_source: MachineSource,
        active_spec: Option<SpecId>,
        call_expression: ExpressionHandle,
        callee_expression: ExpressionHandle,
    ) -> Option<MachineId> {
        if let Some(call_slot) = self.dense_index.expression_slot(call_expression) {
            if let Some(spec_id) = active_spec
                && let Some(local_index) = self.prepared.local_expression_index(spec_id, call_slot)
                && let Some(closed_target) = self.prepared.closed_call_target(spec_id, local_index)
            {
                match closed_target {
                    PreparedCallTarget::Machine { spec_id: target } => {
                        if let Some(machine_id) = self.machine_for_spec(target) {
                            return Some(machine_id);
                        }
                    }
                    PreparedCallTarget::Provider { binding_index } => {
                        if let Some(binding) =
                            self.prepared.provider_bindings.get(binding_index as usize)
                        {
                            if let Some(provider_spec) = binding.specialization
                                && let Some(machine_id) = self.machine_for_spec(provider_spec)
                            {
                                return Some(machine_id);
                            }
                            if let Some(machine_id) =
                                self.machine_for_symbol(binding.provider_symbol_id)
                            {
                                return Some(machine_id);
                            }
                        }
                    }
                    PreparedCallTarget::Missing
                    | PreparedCallTarget::Boundary { .. }
                    | PreparedCallTarget::Selection { .. } => {}
                }
            }
            if let Some(target_symbol) = self.typed.call_target_for_expression(call_slot) {
                if let Some(target_spec) =
                    self.prepared.find_monomorphic_specialization(target_symbol)
                    && let Some(machine_id) = self.machine_for_spec(target_spec)
                {
                    return Some(machine_id);
                }
                if let Some(machine_id) = self.machine_for_symbol(target_symbol) {
                    return Some(machine_id);
                }
            }
        }
        if let Some(symbol) = self
            .effective_expression_symbol(active_spec, call_expression)
            .or_else(|| {
                callee_expression
                    .is_valid()
                    .then(|| self.effective_expression_symbol(active_spec, callee_expression))
                    .flatten()
            })
        {
            if let Some(target_spec) = self.prepared.find_monomorphic_specialization(symbol.raw())
                && let Some(machine_id) = self.machine_for_spec(target_spec)
            {
                return Some(machine_id);
            }
            return self
                .selected_machine_id(symbol)
                .or_else(|| self.state_machine_for(current_source, active_spec, symbol));
        }
        None
    }

    /// Looks up a local declaration statement's type from `TypedSideTable::local_types`
    /// or its explicit type annotation (`type_ref_types`).
    pub(crate) fn local_statement_type(
        &self,
        statement: StatementHandle,
        type_reference: TypeReferenceHandle,
    ) -> Option<TypeId> {
        if let Some(statement_slot) = self.dense_index.statement_slot(statement)
            && let Some(type_id) = self.typed.local_type(statement_slot)
        {
            return Some(type_id);
        }
        self.type_reference_type(type_reference)
    }

    /// Looks up a `TypeReferenceHandle`'s interned `TypeId`.
    pub(crate) fn type_reference_type(
        &self,
        type_reference: TypeReferenceHandle,
    ) -> Option<TypeId> {
        if !type_reference.is_valid() {
            return None;
        }
        let slot = self.dense_index.type_reference_slot(type_reference)?;
        self.typed.type_reference_type(slot)
    }

    /// Extracts an authored arithmetic policy (`Wrapping`, `Saturating`, `Truncating`)
    /// from a `syntax_trees::types::TypeReferenceNode::Constrained` annotation (e.g. `u64 in |numeric_policy|::Wrapping`).
    pub(crate) fn policy_for_type_reference(
        &self,
        type_reference: TypeReferenceHandle,
    ) -> Option<crate::body::Policy> {
        if !type_reference.is_valid() {
            return None;
        }
        let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
            self.syntax.type_references.type_reference(type_reference)
        else {
            return None;
        };
        self.syntax
            .type_references
            .constraints(*constraints)
            .iter()
            .enumerate()
            .find_map(|(ordinal, _)| self.policy_for_constraint(type_reference, ordinal))
    }

    /// Returns the first non-policy semantic domain leaf name on a `syntax_trees::types::TypeReferenceNode::Constrained`
    /// (unwrapping `Reference`), e.g. `"Marked"` for `f64 in Marked`.
    pub(super) fn policy_for_symbol(&self, symbol: u32) -> Option<Policy> {
        use symbol_resolved_trees::side_table::IntrinsicDeclaration as Intrinsic;
        match self.resolved.intrinsic(symbol)? {
            Intrinsic::Wrapping => Some(Policy::Wrapping),
            Intrinsic::Saturating => Some(Policy::Saturating),
            Intrinsic::Trapping => Some(Policy::Trapping),
            _ => None,
        }
    }

    pub(super) fn policy_for_constraint(
        &self,
        reference: TypeReferenceHandle,
        ordinal: usize,
    ) -> Option<Policy> {
        let domain = self.constraint_definition(reference, ordinal)?;
        self.policy_for_symbol(super::access::domain_symbol(self, domain)?)
    }

    pub(super) fn semantic_domain_for_expression(
        &self,
        handle: ExpressionHandle,
    ) -> Option<SymbolId> {
        let symbol = self.resolved.expression_symbol(self.dense_index, handle)?;
        matches!(
            self.syntax.items.item(self.item_for_symbol(symbol.raw())?),
            Item::Domain(_)
        )
        .then_some(symbol)
        .filter(|domain| self.policy_for_symbol(domain.raw()).is_none())
    }

    pub(crate) fn semantic_domain_for_type_reference(
        &self,
        mut type_reference: TypeReferenceHandle,
    ) -> Option<SymbolId> {
        while type_reference.is_valid() {
            match self.syntax.type_references.type_reference(type_reference) {
                syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
                    type_reference = *referee;
                }
                syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } => {
                    return self
                        .syntax
                        .type_references
                        .constraints(*constraints)
                        .iter()
                        .enumerate()
                        .find_map(|(ordinal, _)| {
                            let domain = self.constraint_definition(type_reference, ordinal)?;
                            let symbol = super::access::domain_symbol(self, domain)?;
                            self.policy_for_symbol(symbol)
                                .is_none()
                                .then(|| SymbolId::new(symbol))
                                .flatten()
                        });
                }
                _ => return None,
            }
        }
        None
    }

    pub(crate) fn resolve_operator_machine(
        &self,
        current_machine_id: MachineId,
        operator: syntax_trees::expression::BinaryOperator,
        left_ty: ValueType,
        right_ty: ValueType,
        left_domain: Option<SymbolId>,
        right_domain: Option<SymbolId>,
        signatures: &IdTable<MachineId, Signature>,
    ) -> Option<MachineId> {
        use language_core::OperatorSpelling;
        use syntax_trees::expression::BinaryOperator;
        let expected_spelling = match operator {
            BinaryOperator::Add => OperatorSpelling::Add,
            BinaryOperator::Subtract => OperatorSpelling::Subtract,
            BinaryOperator::Multiply => OperatorSpelling::Multiply,
            BinaryOperator::Divide => OperatorSpelling::Divide,
            BinaryOperator::Modulo => OperatorSpelling::Modulo,
            BinaryOperator::Equal => OperatorSpelling::Equal,
            BinaryOperator::NotEqual => OperatorSpelling::NotEqual,
            BinaryOperator::Less => OperatorSpelling::Less,
            BinaryOperator::LessOrEqual => OperatorSpelling::LessEqual,
            BinaryOperator::Greater => OperatorSpelling::Greater,
            BinaryOperator::GreaterOrEqual => OperatorSpelling::GreaterEqual,
            BinaryOperator::BitwiseAnd => OperatorSpelling::BitAnd,
            BinaryOperator::BitwiseOr => OperatorSpelling::BitOr,
            BinaryOperator::BitwiseXor => OperatorSpelling::BitXor,
            BinaryOperator::ShiftLeft => OperatorSpelling::ShiftLeft,
            BinaryOperator::ShiftRight => OperatorSpelling::ShiftRight,
            _ => return None,
        };
        for plan in &self.machine_plans {
            if plan.state_index != 0 || plan.machine_id == current_machine_id {
                continue;
            }
            let Some(decl) = self.machine_decl(plan.source) else {
                continue;
            };
            if decl.spelling != Some(expected_spelling) {
                continue;
            }
            let Some(sig) = signatures.get(plan.machine_id) else {
                continue;
            };
            if sig.parameters.len() != 2
                || sig.parameters[0].erased() != left_ty.erased()
                || sig.parameters[1].erased() != right_ty.erased()
            {
                continue;
            }
            let states = self.syntax.items.state_handles(decl.states);
            let Some(&first_state) = states.first() else {
                continue;
            };
            let params = self
                .syntax
                .items
                .state_parameters(self.syntax.items.state(first_state).parameters);
            if params.len() != 2 {
                continue;
            }
            let param0_dom = self.semantic_domain_for_type_reference(
                self.syntax.items.state_parameter(params[0]).type_reference,
            );
            let param1_dom = self.semantic_domain_for_type_reference(
                self.syntax.items.state_parameter(params[1]).type_reference,
            );
            if param0_dom.is_some() || param1_dom.is_some() {
                if param0_dom == left_domain && param1_dom == right_domain {
                    return Some(plan.machine_id);
                }
            } else if matches!(left_ty, ValueType::Record(..)) {
                return Some(plan.machine_id);
            }
        }
        None
    }

    // Array and slice TypeIds identify carriers. Lower constrained elements from
    // their authored references so domain memberships survive alongside policies.
    fn type_reference_has_nested_constraint(&self, type_reference: TypeReferenceHandle) -> bool {
        if !type_reference.is_valid() {
            return false;
        }
        match self.syntax.type_references.type_reference(type_reference) {
            syntax_trees::types::TypeReferenceNode::Constrained { .. } => true,
            syntax_trees::types::TypeReferenceNode::FixedArray { element_type, .. }
            | syntax_trees::types::TypeReferenceNode::Slice { element_type } => {
                self.type_reference_has_nested_constraint(*element_type)
            }
            syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
                self.type_reference_has_nested_constraint(*referee)
            }
            _ => false,
        }
    }

    /// Lowers a `TypeId` alongside its authored `TypeReferenceHandle`, preserving
    /// `syntax_trees::types::TypeReferenceNode::Constrained` arithmetic policies on scalars and nested fixed arrays
    /// (such as `[[i32 in |numeric_policy|::Wrapping; 3]; 3]`).
    pub(crate) fn effective_machine_type_parameters(
        &self,
        decl: &Machine,
    ) -> arena::HandleSpan<syntax_trees::item::TypeParameter> {
        if !decl.type_parameters.is_empty() {
            return decl.type_parameters;
        }
        let target_span = decl.name.source_span();
        fn find_enclosing(
            syntax: &SyntaxTrees,
            machine: &Machine,
            target_span: source_text::SourceSpan,
        ) -> Option<arena::HandleSpan<syntax_trees::item::TypeParameter>> {
            for nested in machine.nested_machines.handles() {
                if let Item::Machine(child) = syntax.items.item(nested) {
                    if child.name.source_span() == target_span {
                        return Some(machine.type_parameters);
                    }
                    if let Some(found) = find_enclosing(syntax, child, target_span) {
                        return if !found.is_empty() {
                            Some(found)
                        } else {
                            Some(machine.type_parameters)
                        };
                    }
                }
            }
            None
        }
        self.syntax
            .roots
            .items
            .iter()
            .find_map(|&root_handle| {
                let Item::Machine(root_m) = self.syntax.items.item(root_handle) else {
                    return None;
                };
                if root_m.type_parameters.is_empty() {
                    return None;
                }
                find_enclosing(self.syntax, root_m, target_span)
            })
            .unwrap_or(decl.type_parameters)
    }

    pub(crate) fn qualified_scalar_carrier_record(
        &mut self,
        machine_id: MachineId,
        base_id: StructuralTypeId,
        scalar: ScalarType,
        qualification: Qualification,
    ) -> Checked<StructuralTypeId> {
        if qualification.is_none() {
            return Ok(base_id);
        }
        let Some(base) = self.records.get(base_id).cloned() else {
            return Ok(base_id);
        };
        let qualified_identity = format!(
            "{}[{}]",
            base.identity,
            self.scalar_identity(scalar, qualification)
        );
        if let Some((existing_id, _)) = self
            .records
            .iter()
            .find(|(_, row)| row.identity == qualified_identity)
        {
            return Ok(existing_id);
        }
        let plain = ValueType::plain(scalar);
        let qualified = ValueType::Scalar(scalar, qualification);
        let root_place = crate::body::self_place().expect("self place nonzero");
        let domain_clauses: Vec<semantic_vocabulary::Proposition> = qualification
            .domains
            .members()
            .filter_map(|domain| {
                self.scalar_applications
                    .iter()
                    .find(|app| app.instance == domain)
            })
            .flat_map(|app| app.clauses.iter().cloned())
            .collect();
        let field_predicates = |case_id: Option<StructuralCaseId>,
                                field_id: StructuralFieldId|
         -> Vec<semantic_vocabulary::Proposition> {
            let path = match case_id {
                None => vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                    field_id,
                )],
                Some(case) => vec![
                    semantic_vocabulary::CanonicalStructuralPathSegment::Case(case),
                    semantic_vocabulary::CanonicalStructuralPathSegment::Field(field_id),
                ],
            };
            let field_term = match scalar {
                ScalarType::Integer(scalar_type) => semantic_vocabulary::ScalarTerm::IntegerField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: root_place,
                    path,
                    scalar_type,
                },
                ScalarType::Boolean => semantic_vocabulary::ScalarTerm::BooleanField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: root_place,
                    path,
                },
                _ => return Vec::new(),
            };
            struct FieldSubject {
                subject: semantic_vocabulary::ValueId,
                term: semantic_vocabulary::ScalarTerm,
            }
            impl terminal_semantics::substitution::clauses::ClauseBindings for FieldSubject {
                type Error = &'static str;
                fn value(
                    &mut self,
                    id: semantic_vocabulary::ValueId,
                    scalar_type: ScalarType,
                ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
                    if id != self.subject || scalar_type != self.term.scalar_type() {
                        return Err("unexpected scalar subject in domain clause");
                    }
                    Ok(self.term.clone())
                }
                fn field(
                    &mut self,
                    _: semantic_vocabulary::ContentPlaceVersion,
                    _: semantic_vocabulary::PlaceId,
                    _: &[semantic_vocabulary::CanonicalStructuralPathSegment],
                    _: ScalarType,
                ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
                    Err("unexpected field in scalar domain clause")
                }
            }
            let subject = semantic_vocabulary::ValueId::new(1).expect("subject value id");
            let mut result = Vec::with_capacity(domain_clauses.len());
            for clause in &domain_clauses {
                if let Ok(substituted) =
                    terminal_semantics::substitution::clauses::substitute_clause(
                        clause,
                        &mut FieldSubject {
                            subject,
                            term: field_term.clone(),
                        },
                    )
                    && substituted != semantic_vocabulary::Proposition::Truth
                {
                    result.push(substituted);
                }
            }
            result
        };
        let mut extra_requires = Vec::new();
        let shape = match base.shape {
            StorageShape::Sum(cases) => {
                let mut new_cases: Vec<crate::body::CaseType> = cases
                    .into_iter()
                    .map(|mut case| {
                        case.id = self.allocate_case_id();
                        for field in &mut case.fields {
                            field.id = self.allocate_field_id();
                            if field.value_type == plain {
                                field.value_type = qualified;
                            }
                        }
                        case
                    })
                    .collect();
                if !domain_clauses.is_empty() {
                    let in_case =
                        |case_id| semantic_vocabulary::Proposition::StructuralCaseMembership {
                            subject: semantic_vocabulary::StructuralCaseSubject::new(
                                root_place,
                                Vec::new(),
                            ),
                            case: case_id,
                        };
                    for (current_ordinal, case) in new_cases.iter().enumerate() {
                        let mut owed = Vec::new();
                        for field in &case.fields {
                            if field.value_type == qualified {
                                owed.extend(field_predicates(Some(case.id), field.id));
                            }
                        }
                        if owed.is_empty() {
                            continue;
                        }
                        owed.push(in_case(case.id));
                        let mut disjuncts = Vec::with_capacity(new_cases.len());
                        disjuncts.push(crate::canonical::conjunction(owed, machine_id)?);
                        for (other_ordinal, other_case) in new_cases.iter().enumerate() {
                            if other_ordinal != current_ordinal {
                                disjuncts.push(in_case(other_case.id));
                            }
                        }
                        extra_requires.push(if disjuncts.len() == 1 {
                            disjuncts.remove(0)
                        } else {
                            crate::canonical::disjunction(disjuncts, machine_id)?
                        });
                    }
                }
                new_cases.shrink_to_fit();
                StorageShape::Sum(new_cases)
            }
            StorageShape::Record(fields) => {
                let new_fields: Vec<crate::body::RecordField> = fields
                    .into_iter()
                    .map(|mut field| {
                        field.id = self.allocate_field_id();
                        if field.value_type == plain {
                            field.value_type = qualified;
                            if !domain_clauses.is_empty() {
                                extra_requires.extend(field_predicates(None, field.id));
                            }
                        }
                        field
                    })
                    .collect();
                StorageShape::Record(new_fields)
            }
            other => other,
        };
        let mut requires = base.requires;
        requires.extend(extra_requires);
        let id = self.records.push(RecordType {
            identity: qualified_identity,
            shape,
            requires,
            ..base
        });
        let meta = self
            .record_metadata
            .get(base_id)
            .cloned()
            .unwrap_or_else(|| LoweredRecordMetadata {
                owner: None,
                field_names: Vec::new(),
                case_names: Vec::new(),
                case_field_names: CaseFieldNames::new(),
            });
        self.record_metadata.push(meta);
        Ok(id)
    }

    fn type_reference_has_constrained_descendant(&self, handle: TypeReferenceHandle) -> bool {
        if !handle.is_valid() {
            return false;
        }
        match self.syntax.type_references.type_reference(handle) {
            syntax_trees::types::TypeReferenceNode::Constrained { .. } => true,
            syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } => self
                .syntax
                .type_references
                .type_reference_handles(*arguments)
                .iter()
                .any(|&arg| self.type_reference_has_constrained_descendant(arg)),
            syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
                self.type_reference_has_constrained_descendant(*referee)
            }
            syntax_trees::types::TypeReferenceNode::Slice { element_type }
            | syntax_trees::types::TypeReferenceNode::FixedArray { element_type, .. } => {
                self.type_reference_has_constrained_descendant(*element_type)
            }
            _ => false,
        }
    }

    fn value_type_qualification_key(&self, ty: ValueType) -> String {
        match ty {
            ValueType::Record(record_id, qualification, _) => {
                let mut key = format!("r{record_id:?}");
                if !qualification.domains.is_empty() {
                    key.push('[');
                    for (idx, domain) in qualification.domains.members().enumerate() {
                        if idx > 0 {
                            key.push('&');
                        }
                        key.push_str(&format!("d{:?}:{}", domain.declaration, domain.identity.0));
                    }
                    key.push(']');
                }
                key
            }
            ValueType::Scalar(scalar, qualification) => {
                format!("s{}", self.scalar_identity(scalar, qualification))
            }
            ValueType::Rigid(rigid) => format!("g{}", rigid.0),
        }
    }

    fn qualify_generic_data_record(
        &mut self,
        machine_id: MachineId,
        base_id: StructuralTypeId,
        definition: &DataDefinition,
        arg_refs: &[TypeReferenceHandle],
        instance_args: &[u32],
        spec_type_args: &[u32],
    ) -> Checked<StructuralTypeId> {
        if arg_refs.len() != instance_args.len()
            || !arg_refs
                .iter()
                .any(|&arg| self.type_reference_has_constrained_descendant(arg))
        {
            return Ok(base_id);
        }
        let mut lowered_args = Vec::with_capacity(arg_refs.len());
        for (&arg_ref, &raw_arg) in arg_refs.iter().zip(instance_args.iter()) {
            let lowered = if let Some(arg_type_id) = TypeId::new(raw_arg) {
                self.lower_type_for_reference(machine_id, arg_ref, arg_type_id, spec_type_args)?
            } else {
                None
            };
            lowered_args.push(lowered);
        }
        let Some(base) = self.records.get(base_id).cloned() else {
            return Ok(base_id);
        };
        let tparam_names: Vec<String> = self
            .syntax
            .items
            .type_parameters(definition.type_parameters)
            .iter()
            .map(|parameter| parameter.name.as_str(self.syntax).to_owned())
            .collect();
        let members: Vec<DataMember> = self.syntax.items.data_members(definition.members).to_vec();
        let param_index_for_type_ref = |type_ref: TypeReferenceHandle| -> Option<usize> {
            if !type_ref.is_valid() {
                return None;
            }
            let syntax_trees::types::TypeReferenceNode::Named(name) =
                self.syntax.type_references.type_reference(type_ref)
            else {
                return None;
            };
            let name_str = name.as_str(self.syntax);
            tparam_names.iter().position(|param| param == name_str)
        };
        let mut changed_keys = Vec::new();
        let mut changed = false;
        let shape = match base.shape.clone() {
            StorageShape::Sum(cases) => {
                let variant_members: Vec<_> = members
                    .iter()
                    .filter_map(|member| match member {
                        DataMember::Variant(variant) => Some(variant),
                        _ => None,
                    })
                    .collect();
                let mut new_cases = Vec::with_capacity(cases.len());
                for (case_idx, mut case) in cases.into_iter().enumerate() {
                    let payload_refs: Vec<TypeReferenceHandle> = variant_members
                        .get(case_idx)
                        .map(|variant| {
                            self.syntax
                                .items
                                .data_payload_fields(variant.payload)
                                .iter()
                                .filter(|f| f.relevance != language_core::BindingRelevance::Erased)
                                .map(|f| f.type_reference)
                                .collect()
                        })
                        .unwrap_or_default();
                    for (field_idx, field) in case.fields.iter_mut().enumerate() {
                        if let Some(&type_ref) = payload_refs.get(field_idx)
                            && let Some(tp_idx) = param_index_for_type_ref(type_ref)
                            && let Some(Some(qual_ty)) = lowered_args.get(tp_idx)
                            && *qual_ty != field.value_type
                        {
                            field.value_type = *qual_ty;
                            changed = true;
                            changed_keys.push((tp_idx, *qual_ty));
                        }
                    }
                    new_cases.push(case);
                }
                StorageShape::Sum(new_cases)
            }
            StorageShape::Record(fields) => {
                let field_refs: Vec<TypeReferenceHandle> = members
                    .iter()
                    .filter_map(|member| match member {
                        DataMember::Field(field)
                            if field.relevance != language_core::BindingRelevance::Erased =>
                        {
                            Some(field.type_reference)
                        }
                        _ => None,
                    })
                    .collect();
                let mut new_fields = Vec::with_capacity(fields.len());
                for (field_idx, mut field) in fields.into_iter().enumerate() {
                    if let Some(&type_ref) = field_refs.get(field_idx)
                        && let Some(tp_idx) = param_index_for_type_ref(type_ref)
                        && let Some(Some(qual_ty)) = lowered_args.get(tp_idx)
                        && *qual_ty != field.value_type
                    {
                        field.value_type = *qual_ty;
                        changed = true;
                        changed_keys.push((tp_idx, *qual_ty));
                    }
                    new_fields.push(field);
                }
                StorageShape::Record(new_fields)
            }
            other => other,
        };
        if !changed {
            return Ok(base_id);
        }
        changed_keys.sort_by_key(|(idx, _)| *idx);
        changed_keys.dedup();
        let suffix: Vec<String> = changed_keys
            .iter()
            .map(|(idx, ty)| format!("{idx}={}", self.value_type_qualification_key(*ty)))
            .collect();
        let qualified_identity = format!("{}[qual:{}]", base.identity, suffix.join(","));
        if let Some((existing_id, _)) = self
            .records
            .iter()
            .find(|(_, row)| row.identity == qualified_identity)
        {
            return Ok(existing_id);
        }
        let shape = match shape {
            StorageShape::Sum(cases) => StorageShape::Sum(
                cases
                    .into_iter()
                    .map(|mut case| {
                        case.id = self.allocate_case_id();
                        for field in &mut case.fields {
                            field.id = self.allocate_field_id();
                        }
                        case
                    })
                    .collect(),
            ),
            StorageShape::Record(fields) => StorageShape::Record(
                fields
                    .into_iter()
                    .map(|mut field| {
                        field.id = self.allocate_field_id();
                        field
                    })
                    .collect(),
            ),
            other => other,
        };
        let id = self.records.push(RecordType {
            identity: qualified_identity,
            shape,
            ..base
        });
        let meta = self
            .record_metadata
            .get(base_id)
            .cloned()
            .unwrap_or_else(|| LoweredRecordMetadata {
                owner: None,
                field_names: Vec::new(),
                case_names: Vec::new(),
                case_field_names: CaseFieldNames::default(),
            });
        self.record_metadata.push(meta);
        Ok(id)
    }

    fn atomic_record(
        &mut self,
        machine_id: MachineId,
        scalar: ScalarType,
        qualification: Qualification,
    ) -> Checked<StructuralTypeId> {
        let Some(cell) = semantic_vocabulary::AtomicCellType::from_scalar(scalar) else {
            return Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("Atomic<T> scalar carrier is not atomic-supported"),
            ));
        };
        let shape = StorageShape::AtomicCell(cell, qualification);
        let record_id = if let Some((existing_id, _)) =
            self.records.iter().find(|(_, row)| row.shape == shape)
        {
            existing_id
        } else {
            let id = self.records.push(RecordType {
                multiplicity: StructuralMultiplicity::Affine,
                cleanup: None,
                identity: format!("Atomic<{}>", self.scalar_identity(scalar, qualification)),
                shape,
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            });
            self.record_metadata.push(LoweredRecordMetadata {
                owner: None,
                field_names: Vec::new(),
                case_names: Vec::new(),
                case_field_names: CaseFieldNames::new(),
            });
            id
        };
        Ok(record_id)
    }

    pub(super) fn literal_arguments(
        &self,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Option<Vec<u64>> {
        self.syntax
            .type_references
            .type_reference_handles(arguments)
            .iter()
            .map(|&argument| {
                if let syntax_trees::types::TypeReferenceNode::ConstExpression(expression) =
                    self.syntax.type_references.type_reference(argument)
                {
                    return self.evaluate_const_u64_expression(*expression, true, 0);
                }
                self.resolve_const_type_arg_u64(self.type_reference_type(argument)?)
            })
            .collect()
    }

    pub(super) fn resident_qualification(
        &mut self,
        machine: MachineId,
        scalar: ScalarType,
        resident: TypeReferenceHandle,
        spec_type_args: &[u32],
    ) -> Checked<Qualification> {
        let mut qualification = Qualification::NONE;
        if !resident.is_valid() {
            return Ok(qualification);
        }
        let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
            *self.syntax.type_references.type_reference(resident)
        else {
            return Ok(qualification);
        };
        let unsupported = || {
            refuse(
                machine,
                Construct::Machine,
                Unserved::Type("unresolved atomic resident domain application"),
            )
        };
        for (ordinal, constraint) in self
            .syntax
            .type_references
            .constraints(constraints)
            .iter()
            .enumerate()
        {
            let name = constraint.name.as_str(self.syntax);
            if let Some(policy) = self.policy_for_constraint(resident, ordinal) {
                if qualification.policy.replace(policy).is_some() {
                    return Err(unsupported());
                }
                continue;
            }
            let definition = self
                .constraint_definition(resident, ordinal)
                .ok_or_else(unsupported)?;
            let symbol = super::access::domain_symbol(self, definition).ok_or_else(unsupported)?;
            if definition.access_policy.is_some()
                || definition.alias.is_some()
                || definition.cleanup_selection.is_some()
                || self
                    .type_reference_type(definition.target_type)
                    .and_then(|ty| {
                        if ty == TypeId::BOOL {
                            Some(ScalarType::Boolean)
                        } else {
                            self.integer_type(ty).map(ScalarType::Integer)
                        }
                    })
                    != Some(scalar)
            {
                return Err(unsupported());
            }
            let arguments = self
                .literal_arguments(constraint.arguments)
                .ok_or_else(unsupported)?;
            let declaration = symbols::SymbolHandle::from_arena_index(symbol - 1);
            let instance = if let Some(application) =
                self.scalar_applications.iter().find(|application| {
                    application.instance.declaration == declaration
                        && application.arguments == arguments
                        && application.carrier == scalar
                }) {
                application.instance
            } else {
                let parameters = self
                    .syntax
                    .items
                    .type_parameters(definition.type_parameters);
                if parameters.len() != arguments.len() {
                    return Err(unsupported());
                }
                let mut bindings = Vec::new();
                for (parameter, &value) in parameters.iter().zip(&arguments) {
                    let syntax_trees::item::TypeParameterKind::Const { type_reference } =
                        parameter.kind
                    else {
                        return Err(unsupported());
                    };
                    let integer = self
                        .type_reference_type(type_reference)
                        .and_then(|ty| self.integer_type(ty))
                        .ok_or_else(unsupported)?;
                    let term = semantic_vocabulary::ScalarTerm::integer_literal(
                        integer,
                        bignum::BigInt::from(value),
                    )
                    .map_err(|_| unsupported())?;
                    bindings.push((
                        parameter.name.as_str(self.syntax).to_owned(),
                        term,
                        ScalarType::Integer(integer),
                    ));
                }
                let clauses = super::contracts::lower_domain_entry_clauses(
                    self,
                    machine,
                    spec_type_args,
                    definition,
                    scalar,
                    bindings,
                )?;
                if clauses.is_empty() {
                    return Err(unsupported());
                }
                let ordinal =
                    u32::try_from(self.scalar_applications.len() + 1).map_err(|_| unsupported())?;
                let instance = crate::body::DomainInstance {
                    declaration,
                    identity: semantic_vocabulary::SemanticDomainId(ordinal),
                };
                self.scalar_applications
                    .push(crate::qualifications::ScalarApplication {
                        instance,
                        name: name.to_owned(),
                        arguments,
                        carrier: scalar,
                        clauses,
                    });
                instance
            };
            qualification.domains = qualification
                .domains
                .with(instance)
                .ok_or_else(unsupported)?;
        }
        Ok(qualification)
    }

    pub(crate) fn lower_type_for_reference(
        &mut self,
        machine_id: MachineId,
        type_reference: TypeReferenceHandle,
        type_id: TypeId,
        spec_type_args: &[u32],
    ) -> Checked<Option<ValueType>> {
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Reference { referee, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::Reference
            && let Some(inner_type_id) = TypeId::new(row.data_first)
            && !self
                .typed
                .type_pool
                .row(inner_type_id)
                .is_some_and(|inner| inner.kind == TypeKind::Slice)
        {
            return self.lower_type_for_reference(
                machine_id,
                referee,
                inner_type_id,
                spec_type_args,
            );
        }
        if let Some(view) = super::views::placed(self, machine_id, type_reference)? {
            return Ok(Some(ValueType::record(view)));
        }
        if type_reference.is_valid()
            && !self.scalar_applications.is_empty()
            && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && self
                .syntax
                .type_references
                .constraints(constraints)
                .iter()
                .any(|constraint| {
                    self.scalar_applications
                        .iter()
                        .any(|application| application.name == constraint.name.as_str(self.syntax))
                })
            && let Some(ValueType::Scalar(scalar, _)) =
                self.lower_type(machine_id, type_id, spec_type_args)?
        {
            let qualification =
                self.resident_qualification(machine_id, scalar, type_reference, spec_type_args)?;
            return Ok(Some(ValueType::Scalar(scalar, qualification)));
        }
        // The type pool interns constrained arguments by carrier. Recover the exact
        // resident from this reference before consulting the carrier-only cache.
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
            && self
                .builtin_atomic_generic_symbols
                .contains(&row.data_first)
            && let &[resident] = self
                .syntax
                .type_references
                .type_reference_handles(arguments)
            && matches!(
                self.syntax.type_references.type_reference(resident),
                syntax_trees::types::TypeReferenceNode::Constrained { .. }
            )
        {
            let Some(inner) = self.type_reference_type(resident) else {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("atomic resident has no type"),
                ));
            };
            let Some(ValueType::Scalar(scalar, _)) =
                self.lower_type(machine_id, inner, spec_type_args)?
            else {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("atomic resident is not scalar"),
                ));
            };
            let qualification =
                self.resident_qualification(machine_id, scalar, resident, spec_type_args)?;
            return Ok(Some(ValueType::record(self.atomic_record(
                machine_id,
                scalar,
                qualification,
            )?)));
        }
        // Recover constrained scalar generic arguments on generic data records
        // (e.g. `AtomicCompareExchangeOutcome<u32 in AtMost<100>>`) before
        // falling through to the carrier-only `TypeId` cache.
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
            && !self
                .builtin_atomic_generic_symbols
                .contains(&row.data_first)
            && let &[resident] = self
                .syntax
                .type_references
                .type_reference_handles(arguments)
            && matches!(
                self.syntax.type_references.type_reference(resident),
                syntax_trees::types::TypeReferenceNode::Constrained { .. }
            )
            && let Some(inner) = self.type_reference_type(resident)
            && let Some(ValueType::Scalar(scalar, _)) =
                self.lower_type(machine_id, inner, spec_type_args)?
            && let Some(ValueType::Record(base_id, qual, mult)) =
                self.lower_type(machine_id, type_id, spec_type_args)?
        {
            let qualification =
                self.resident_qualification(machine_id, scalar, resident, spec_type_args)?;
            let qualified_id =
                self.qualified_scalar_carrier_record(machine_id, base_id, scalar, qualification)?;
            return Ok(Some(ValueType::Record(qualified_id, qual, mult)));
        }
        if type_reference.is_valid()
            && !spec_type_args.is_empty()
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
        {
            let owner_symbol = row.data_first;
            let arg_refs: Vec<TypeReferenceHandle> = self
                .syntax
                .type_references
                .type_reference_handles(arguments)
                .to_vec();
            let raw_instance_args: Vec<u32> = self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .to_vec();
            let tparams_span = self
                .active_type_parameters
                .filter(|span| !span.is_empty())
                .or_else(|| {
                    let plan = self
                        .machine_plans
                        .iter()
                        .find(|plan| plan.machine_id == machine_id)?;
                    let machine_span = self
                        .machine_decl(plan.source)
                        .map(|decl| self.effective_machine_type_parameters(decl))
                        .filter(|span| !span.is_empty());
                    machine_span.or_else(|| match plan.source {
                        MachineSource::ConformanceMember {
                            conformance_item, ..
                        } => match self.syntax.items.item(conformance_item) {
                            Item::Conformance(conf) if !conf.type_parameters.is_empty() => {
                                Some(conf.type_parameters)
                            }
                            _ => None,
                        },
                        _ => None,
                    })
                });
            if arg_refs.len() == raw_instance_args.len() {
                let machine_tparams = tparams_span
                    .map(|span| self.syntax.items.type_parameters(span))
                    .unwrap_or(&[]);
                let mut instance_args = Vec::with_capacity(raw_instance_args.len());
                let mut substituted_any = false;
                for (&arg_ref, &raw_arg) in arg_refs.iter().zip(raw_instance_args.iter()) {
                    let argument_symbol = match self.syntax.type_references.type_reference(arg_ref)
                    {
                        syntax_trees::types::TypeReferenceNode::Named(_) => {
                            self.resolved.type_symbol(self.dense_index, arg_ref)
                        }
                        syntax_trees::types::TypeReferenceNode::ConstExpression(expression)
                            if matches!(
                                self.syntax.expressions.expression(*expression),
                                syntax_trees::expression::ExpressionNode::Name { .. }
                            ) =>
                        {
                            self.resolved
                                .expression_symbol(self.dense_index, *expression)
                        }
                        _ => None,
                    };
                    if let Some(symbol) = argument_symbol
                        && let Some(tp_index) = machine_tparams.iter().position(|parameter| {
                            self.resolved.parameter_symbol(parameter.name.source_span())
                                == Some(symbol)
                        })
                        && let Some(&concrete_raw) = spec_type_args.get(tp_index)
                    {
                        instance_args.push(concrete_raw);
                        substituted_any = true;
                    } else if let Some(arg_type) = TypeId::new(raw_arg)
                        && let Some(arg_row) = self.typed.type_pool.row(arg_type)
                        && arg_row.kind == TypeKind::GenericParam
                        && let Some(&concrete_raw) =
                            spec_type_args.get(arg_row.data_second as usize)
                    {
                        instance_args.push(concrete_raw);
                        substituted_any = true;
                    } else {
                        instance_args.push(raw_arg);
                    }
                }
                if (substituted_any
                    || arg_refs
                        .iter()
                        .any(|&arg| self.type_reference_has_constrained_descendant(arg)))
                    && let Some(item_handle) = self.item_for_symbol(owner_symbol)
                    && let Item::Data(definition) = self.syntax.items.item(item_handle).clone()
                {
                    let record_id = if substituted_any {
                        self.materialize_data_record(
                            machine_id,
                            owner_symbol,
                            &definition,
                            &instance_args,
                            spec_type_args,
                            None,
                        )?
                    } else if let Some(ValueType::Record(base_id, _, _)) =
                        self.lower_type(machine_id, type_id, spec_type_args)?
                    {
                        base_id
                    } else {
                        self.materialize_data_record(
                            machine_id,
                            owner_symbol,
                            &definition,
                            &instance_args,
                            spec_type_args,
                            None,
                        )?
                    };
                    let qualified_id = self.qualify_generic_data_record(
                        machine_id,
                        record_id,
                        &definition,
                        &arg_refs,
                        &instance_args,
                        spec_type_args,
                    )?;
                    return Ok(Some(ValueType::record(qualified_id)));
                }
            }
        }
        if type_reference.is_valid()
            && spec_type_args.is_empty()
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
            && !self
                .builtin_atomic_generic_symbols
                .contains(&row.data_first)
        {
            let owner_symbol = row.data_first;
            let arg_refs: Vec<TypeReferenceHandle> = self
                .syntax
                .type_references
                .type_reference_handles(arguments)
                .to_vec();
            let raw_instance_args: Vec<u32> = self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .to_vec();
            if arg_refs.len() == raw_instance_args.len()
                && arg_refs
                    .iter()
                    .any(|&arg| self.type_reference_has_constrained_descendant(arg))
                && let Some(item_handle) = self.item_for_symbol(owner_symbol)
                && let Item::Data(definition) = self.syntax.items.item(item_handle).clone()
                && let Some(ValueType::Record(base_id, qual, mult)) =
                    self.lower_type(machine_id, type_id, spec_type_args)?
            {
                let qualified_id = self.qualify_generic_data_record(
                    machine_id,
                    base_id,
                    &definition,
                    &arg_refs,
                    &raw_instance_args,
                    spec_type_args,
                )?;
                return Ok(Some(ValueType::Record(qualified_id, qual, mult)));
            }
        }
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::FixedArray {
                element_type,
                ref length,
            } = *self.syntax.type_references.type_reference(type_reference)
            && (self.type_reference_has_nested_constraint(element_type)
                || matches!(
                    length,
                    syntax_trees::types::FixedArrayLength::ConstParameter(_)
                ))
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::Array
        {
            return self.lower_fixed_array(
                machine_id,
                type_id,
                row.data_first,
                Some(element_type),
                spec_type_args,
            );
        }
        if type_reference.is_valid() {
            let slice_with_constraint =
                match *self.syntax.type_references.type_reference(type_reference) {
                    syntax_trees::types::TypeReferenceNode::Reference {
                        access, referee, ..
                    } => {
                        if let syntax_trees::types::TypeReferenceNode::Slice { element_type } =
                            *self.syntax.type_references.type_reference(referee)
                            && self.type_reference_has_nested_constraint(element_type)
                            && let Some(row) = self.typed.type_pool.row(type_id)
                        {
                            if row.kind == TypeKind::Reference
                                && let Some(inner_type_id) = TypeId::new(row.data_first)
                                && let Some(inner_row) = self.typed.type_pool.row(inner_type_id)
                                && inner_row.kind == TypeKind::Slice
                                && let Some(element_type_id) = TypeId::new(inner_row.data_first)
                            {
                                let structural_access = match access {
                                    language_core::ReferenceAccess::Shared => {
                                        StructuralAccess::SharedBorrow
                                    }
                                    language_core::ReferenceAccess::Mutable => {
                                        StructuralAccess::MutableBorrow
                                    }
                                    language_core::ReferenceAccess::WriteOnly => {
                                        StructuralAccess::WriteOnlyBorrow
                                    }
                                };
                                Some((element_type, element_type_id, Some(structural_access)))
                            } else if row.kind == TypeKind::Slice
                                && let Some(element_type_id) = TypeId::new(row.data_first)
                            {
                                Some((element_type, element_type_id, None))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    syntax_trees::types::TypeReferenceNode::Slice { element_type } => {
                        if self.type_reference_has_nested_constraint(element_type)
                            && let Some(row) = self.typed.type_pool.row(type_id)
                            && row.kind == TypeKind::Slice
                            && let Some(element_type_id) = TypeId::new(row.data_first)
                        {
                            Some((element_type, element_type_id, None))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
            if let Some((element_type, element_type_id, access)) = slice_with_constraint {
                let element_value = self
                    .lower_type_for_reference(
                        machine_id,
                        element_type,
                        element_type_id,
                        spec_type_args,
                    )?
                    .ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("unit element type in slice"),
                        )
                    })?;
                let (element_record_id, qualification) = match element_value {
                    ValueType::Scalar(scalar_type, qual) => (
                        self.intern_scalar_element_record(scalar_type, qual),
                        Qualification::NONE,
                    ),
                    ValueType::Record(record_id, qual, _) => (record_id, qual),
                    ValueType::Rigid(_) => {
                        return Err(refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("rigid element type in slice"),
                        ));
                    }
                };
                if let Some(structural_access) = access {
                    let record_id = self.intern_collection_view_record(
                        element_record_id,
                        qualification,
                        structural_access,
                    );
                    return Ok(Some(ValueType::record(record_id)));
                }
                let shape = StorageShape::ElementView {
                    element: element_record_id,
                    qualification,
                    access: None,
                };
                for (existing_id, rec) in self.records.iter() {
                    if rec.shape == shape {
                        return Ok(Some(ValueType::record(existing_id)));
                    }
                }
                let record_id = self.records.push(RecordType {
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    cleanup: None,
                    identity: format!("slice#elem#{}", element_record_id.get()),
                    shape,
                    requires: Vec::new(),
                    authored_layout: None,
                    has_erased_lifetimes: false,
                    erased: Vec::new(),
                });
                self.record_metadata.push(LoweredRecordMetadata {
                    owner: None,
                    field_names: Vec::new(),
                    case_names: Vec::new(),
                    case_field_names: CaseFieldNames::new(),
                });
                return Ok(Some(ValueType::record(record_id)));
            }
        }
        let base = self.lower_type(machine_id, type_id, spec_type_args)?;
        let base = base
            .map(|ty| super::access::qualify(self, machine_id, type_reference, ty))
            .transpose()?;
        if let Some(ValueType::Record(carrier, mut qualification, regions)) = base
            && type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                self.syntax.type_references.type_reference(type_reference)
        {
            for (ordinal, constraint) in self
                .syntax
                .type_references
                .constraints(*constraints)
                .iter()
                .enumerate()
            {
                if let Some(definition) = self.constraint_definition(type_reference, ordinal)
                    && let Some(domain) =
                        super::access::domain_symbol(self, definition).and_then(SymbolId::new)
                    && let Some(instance) = self.nominal_instance(
                        machine_id,
                        carrier,
                        domain,
                        constraint.arguments,
                        spec_type_args,
                    )?
                {
                    qualification.domains =
                        qualification.domains.with(instance).ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("invalid nominal domain set"),
                            )
                        })?;
                }
            }
            return Ok(Some(ValueType::Record(carrier, qualification, regions)));
        }
        if let (Some(ty), Some(policy)) = (base, self.policy_for_type_reference(type_reference)) {
            Ok(ty.qualified(Qualification::of_policy(policy)).or(Some(ty)))
        } else {
            Ok(base)
        }
    }

    pub(super) fn integer_type(&self, type_id: TypeId) -> Option<IntegerType> {
        let row = self.typed.type_pool.row(type_id)?;
        if row.kind != TypeKind::Int {
            return None;
        }
        match type_id {
            TypeId::ADDRESS => Some(self.target.address_type),
            TypeId::ISIZE => IntegerType::new(IntegerSign::Signed, 64).ok(),
            _ if row.data_second == 0 && row.data_third == 1 => {
                let sign = if row.data_first != 0 {
                    IntegerSign::Signed
                } else {
                    IntegerSign::Unsigned
                };
                Some(IntegerType::unbounded(sign))
            }
            _ => {
                let sign = if row.data_first != 0 {
                    IntegerSign::Signed
                } else {
                    IntegerSign::Unsigned
                };
                let bits = u16::try_from(row.data_second).ok()?;
                IntegerType::new(sign, bits).ok()
            }
        }
    }

    /// Lowers a canonical `TypeId` from `TypedSideTable::type_pool` to a Stage 05 `Option<ValueType>`
    /// (`None` for `Unit`/`Never`, `Some(ValueType)` for scalars, records, sums, arrays, slices,
    /// strings, tuples, and instantiated generic data types).
    fn lower_callable_row(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        spec_type_args: &[u32],
    ) -> Checked<CallableContractId> {
        let row = self.typed.type_pool.row(type_id).expect("machine type");
        let raw_params: Vec<u32> = self
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .to_vec();
        let sig_param_refs: Vec<TypeReferenceHandle> =
            if let Some(sig_handle) = self.callable_signature_for_type(type_id) {
                let state_sig = self.syntax.items.state_signature(sig_handle);
                self.syntax
                    .items
                    .state_parameters(state_sig.parameters)
                    .iter()
                    .map(|&handle| self.syntax.items.state_parameter(handle))
                    .filter(|param| param.relevance != language_core::BindingRelevance::Erased)
                    .map(|param| param.type_reference)
                    .collect()
            } else {
                Vec::new()
            };
        let sig_return_ref = self
            .callable_signature_for_type(type_id)
            .map(|sig_handle| self.syntax.items.state_signature(sig_handle).return_type)
            .filter(|reference| reference.is_valid());
        let mut parameters = Vec::with_capacity(raw_params.len());
        let mut borrowed = Vec::new();
        for (raw_index, raw_param_id) in raw_params.into_iter().enumerate() {
            if let Some(param_type_id) = TypeId::new(raw_param_id) {
                let carrier_type_id = self.parameter_carrier_type(param_type_id);
                let lowered = if let Some(&param_type_ref) = sig_param_refs.get(raw_index)
                    && param_type_ref.is_valid()
                {
                    self.lower_type_for_reference(
                        machine_id,
                        param_type_ref,
                        carrier_type_id,
                        spec_type_args,
                    )?
                } else {
                    self.lower_type(machine_id, carrier_type_id, spec_type_args)?
                };
                if let Some(value_type) = lowered {
                    let position = parameters.len();
                    if let Some((access, referent)) = self.borrowed_parameter_info(param_type_id) {
                        let home = if referent == BorrowedReferent::Slice {
                            None
                        } else {
                            match value_type {
                                ValueType::Scalar(scalar, qualification) => {
                                    if qualification.policy.is_some() {
                                        self.intern_scalar_element_record(scalar, qualification);
                                    }
                                    Some(self.scalar_home_identity(scalar, qualification))
                                }
                                ValueType::Record(..) | ValueType::Rigid(_) => None,
                            }
                        };
                        borrowed.push(Borrowed {
                            position,
                            proof_fields: Vec::new(),
                            access,
                            referent,
                            regions: Regions::NONE,
                            home,
                        });
                    }
                    parameters.push(value_type);
                }
            }
        }
        let result = if let Some(ret_type_id) = TypeId::new(row.data_third) {
            if let Some(return_type_ref) = sig_return_ref {
                self.lower_type_for_reference(
                    machine_id,
                    return_type_ref,
                    ret_type_id,
                    spec_type_args,
                )?
            } else {
                self.lower_type(machine_id, ret_type_id, spec_type_args)?
            }
        } else {
            None
        };
        if let Some(sig_handle) = self.callable_signature_for_type(type_id) {
            let tparam_span = self
                .syntax
                .items
                .state_signature(sig_handle)
                .type_parameters;
            let value_type_refs: Vec<TypeReferenceHandle> = self
                .syntax
                .items
                .type_parameters(tparam_span)
                .iter()
                .filter_map(|tparam| match tparam.kind {
                    syntax_trees::item::TypeParameterKind::Value { type_reference } => {
                        Some(type_reference)
                    }
                    _ => None,
                })
                .collect();
            for value_type_ref in value_type_refs {
                let Some(val_ty_id) = self.type_reference_type(value_type_ref) else {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type(
                            "callable value type parameter missing TypeId in TypedSideTable",
                        ),
                    ));
                };
                if let Some(lowered_val_ty) =
                    self.lower_type(machine_id, val_ty_id, spec_type_args)?
                {
                    parameters.push(lowered_val_ty);
                }
            }
        }
        let mut contract_sig = Signature {
            operational: OperationalCeilings {
                suspension: Some(false),
                blocking: Some(false),
                must_suspend: false,
                must_block: false,
                must_crash: false,
            },
            parameters,
            erased: Vec::new(),
            borrowed,
            result,
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            crashes: CrashCeiling::Authored(Vec::new()),
            reaches: Ceiling::Authored(Vec::new()),
            invokes: Ceiling::Authored(Vec::new()),
            termination: Termination::Promised,
            ranking: None,
        };
        let mut requires_origins = Vec::new();
        if let Some(sig_handle) = self.callable_signature_for_type(type_id) {
            let state_sig = self.syntax.items.state_signature(sig_handle);
            contract_sig.operational.suspension = Some(state_sig.suspends);
            contract_sig.operational.blocking = Some(state_sig.blocks);
            contract_sig.operational.must_suspend = state_sig.suspend_modality.is_guaranteed();
            contract_sig.operational.must_block = state_sig.block_modality.is_guaranteed();
            let reaches_span = state_sig.service_reaches;
            let invokes_span = state_sig.invokes;
            contract_sig.operational.suspension = Some(state_sig.suspends);
            contract_sig.operational.blocking = Some(state_sig.blocks);
            if !reaches_span.is_empty() {
                contract_sig.reaches = Ceiling::Authored(self.lower_service_reaches(reaches_span));
            }
            if !invokes_span.is_empty() {
                contract_sig.invokes = Ceiling::Authored(self.lower_service_invokes(invokes_span));
            }
            requires_origins = super::contracts::lower_state_signature_contracts(
                self,
                machine_id,
                spec_type_args,
                sig_handle,
                &mut contract_sig,
            )?;
        }
        let mut lifetime_inputs = Vec::new();
        if let Some(handle) = self.callable_signature_for_type(type_id) {
            let signature = self.syntax.items.state_signature(handle);
            let mut result_lifetimes = Vec::new();
            super::declarations::written_lifetimes(
                self.syntax,
                signature.return_type,
                &mut result_lifetimes,
            );
            if !result_lifetimes.is_empty() {
                let mut lane = 0u32;
                let mut runtime_position = 0usize;
                let mut param_lifetimes = Vec::new();
                for &parameter_handle in self.syntax.items.state_parameters(signature.parameters) {
                    let parameter = self.syntax.items.state_parameter(parameter_handle);
                    if parameter.relevance == language_core::BindingRelevance::Erased {
                        continue;
                    }
                    if contract_sig.is_place(runtime_position) {
                        param_lifetimes.clear();
                        super::declarations::written_lifetimes(
                            self.syntax,
                            parameter.type_reference,
                            &mut param_lifetimes,
                        );
                        if param_lifetimes
                            .iter()
                            .any(|name| result_lifetimes.contains(name))
                        {
                            lifetime_inputs.push(lane);
                        }
                        lane += 1;
                    }
                    runtime_position += 1;
                }
            }
        }
        let contract_id = self.intern_callable_contract(
            format!("callable#{}", type_id.raw()),
            contract_sig,
            requires_origins,
        );
        if let Some(sig_handle) = self.callable_signature_for_type(type_id)
            && !self.contract_signatures.contains_key(contract_id.get())
        {
            self.contract_signatures
                .insert(contract_id.get(), sig_handle);
        }
        if !lifetime_inputs.is_empty() {
            self.callables
                .stored_result_sources
                .push((contract_id, lifetime_inputs));
        }
        Ok(contract_id)
    }
    pub(crate) fn lower_type(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        spec_type_args: &[u32],
    ) -> Checked<Option<ValueType>> {
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("unknown type id in TypedSideTable::type_pool"),
            ));
        };
        match row.kind {
            TypeKind::Unit | TypeKind::Never => Ok(None),
            TypeKind::Bool => Ok(Some(ValueType::plain(ScalarType::Boolean))),
            TypeKind::Int => {
                let scalar = self.integer_type(type_id).ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("unsupported integer carrier in TypePool"),
                    )
                })?;
                Ok(Some(ValueType::plain(ScalarType::Integer(scalar))))
            }
            TypeKind::Float => {
                let format = match type_id {
                    TypeId::F32 => IeeeFloatFormat::Binary32,
                    TypeId::F64 => IeeeFloatFormat::Binary64,
                    _ if row.data_first == 32 => IeeeFloatFormat::Binary32,
                    _ if row.data_first == 64 => IeeeFloatFormat::Binary64,
                    _ => {
                        return Err(refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("unsupported float format in TypePool"),
                        ));
                    }
                };
                Ok(Some(ValueType::plain(ScalarType::IeeeFloat(format))))
            }
            TypeKind::UntypedInt => {
                let default_u64 = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
                Ok(Some(ValueType::plain(ScalarType::Integer(default_u64))))
            }
            TypeKind::UntypedFloat => Ok(Some(ValueType::plain(ScalarType::IeeeFloat(
                IeeeFloatFormat::Binary64,
            )))),
            TypeKind::ConstInteger => {
                let carrier_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("missing carrier for ConstInteger"),
                    )
                })?;
                self.lower_type(machine_id, carrier_type_id, spec_type_args)
            }
            TypeKind::PolicyInteger => {
                let carrier_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("missing carrier for PolicyInteger"),
                    )
                })?;
                let base_value = self.lower_type(machine_id, carrier_type_id, spec_type_args)?;
                let policy = self.policy_for_symbol(row.data_second);
                if let (Some(base), Some(policy)) = (base_value, policy) {
                    Ok(base.qualified(Qualification::of_policy(policy)))
                } else {
                    Ok(base_value)
                }
            }
            TypeKind::GenericParam => {
                if let Some(&raw_arg) = spec_type_args.get(row.data_second as usize) {
                    if (raw_arg & 0xC000_0000) != 0 {
                        return Ok(None);
                    }
                    if let Some(arg_type) = TypeId::new(raw_arg) {
                        if let Some(arg_row) = self.typed.type_pool.row(arg_type)
                            && arg_row.kind == TypeKind::GenericParam
                            && let Some(witness_id) =
                                self.active_some_witness_for_param(arg_row.data_second as usize)
                        {
                            return Ok(Some(ValueType::record(witness_id)));
                        }
                        const INLINE_OUTER_SPEC_ARGS: usize = 8;
                        let saved_span = self.outer_spec_type_args.pop_frame_span();
                        let lowered = match saved_span {
                            Some(span) => {
                                let len = span.1 as usize;
                                if len <= INLINE_OUTER_SPEC_ARGS {
                                    let mut inline = [0u32; INLINE_OUTER_SPEC_ARGS];
                                    inline[..len]
                                        .copy_from_slice(self.outer_spec_type_args.slice(span));
                                    self.lower_type(machine_id, arg_type, &inline[..len])
                                } else {
                                    let enclosing = self.outer_spec_type_args.slice(span).to_vec();
                                    self.lower_type(machine_id, arg_type, &enclosing)
                                }
                            }
                            None => self.lower_type(machine_id, arg_type, &[]),
                        };
                        if let Some(span) = saved_span {
                            self.outer_spec_type_args.restore_frame_span(span);
                        }
                        return lowered;
                    }
                }
                if let Some(witness_id) = self
                    .active_some_witness_for_param(row.data_second as usize)
                    .or_else(|| {
                        self.some_witness_for_owner_param(row.data_first, row.data_second as usize)
                    })
                {
                    return Ok(Some(ValueType::record(witness_id)));
                }
                Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("uninstantiated GenericParam on side-table path"),
                ))
            }
            TypeKind::Data => {
                if let Some(record_id) = self.record_for_symbol(row.data_first) {
                    return Ok(Some(ValueType::Record(
                        record_id,
                        Qualification::NONE,
                        Regions::NONE,
                    )));
                }
                let Some(item_handle) = self.item_for_symbol(row.data_first) else {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("data declaration not lowered to RecordType"),
                    ));
                };
                match self.syntax.items.item(item_handle).clone() {
                    Item::Data(definition)
                        if definition.type_parameters.is_empty()
                            || self.data_all_type_params_existential(&definition) =>
                    {
                        let record_id = self.materialize_data_record(
                            machine_id,
                            row.data_first,
                            &definition,
                            &[],
                            &[],
                            Some(type_id),
                        )?;
                        self.bind_symbol_record(row.data_first, record_id);
                        Ok(Some(ValueType::Record(
                            record_id,
                            Qualification::NONE,
                            Regions::NONE,
                        )))
                    }
                    Item::TypeAlias(alias) if alias.type_parameters.is_empty() => {
                        if self.expanding_aliases.contains(&row.data_first) {
                            return Err(refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type(
                                    "recursive type alias cannot be lowered on side-table path",
                                ),
                            ));
                        }
                        let target_ref = if alias.expansion.is_valid() {
                            alias.expansion
                        } else {
                            alias.authored_expansion
                        };
                        let target_ty = self.type_reference_type(target_ref).ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("type alias expansion missing TypeId"),
                            )
                        })?;
                        self.expanding_aliases.push(row.data_first);
                        let result =
                            self.lower_type_for_reference(machine_id, target_ref, target_ty, &[]);
                        self.expanding_aliases.pop();
                        result
                    }
                    Item::Trait(trait_def)
                        if !trait_def.is_boundary && trait_def.type_parameters.is_empty() =>
                    {
                        let record_id =
                            self.materialize_trait_record(machine_id, &trait_def, Some(type_id))?;
                        self.bind_symbol_record(row.data_first, record_id);
                        Ok(Some(ValueType::Record(
                            record_id,
                            Qualification::NONE,
                            Regions::NONE,
                        )))
                    }
                    _ => Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("data declaration not lowered to RecordType"),
                    )),
                }
            }
            TypeKind::GenericInstance => {
                let owner_symbol = row.data_first;
                let raw_instance_args: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .to_vec();
                let mut instance_args = Vec::with_capacity(raw_instance_args.len());
                let (_, mut substituted_any) =
                    self.canonicalize_generic_args(&raw_instance_args, spec_type_args);
                for raw_arg in raw_instance_args {
                    if let Some(arg_type) = TypeId::new(raw_arg)
                        && let Some(arg_row) = self.typed.type_pool.row(arg_type)
                        && arg_row.kind == TypeKind::GenericParam
                        && let Some(&concrete_raw) =
                            spec_type_args.get(arg_row.data_second as usize)
                    {
                        instance_args.push(concrete_raw);
                        substituted_any = true;
                    } else {
                        instance_args.push(raw_arg);
                    }
                }
                if !substituted_any && let Some(existing_id) = self.record_for_type(type_id) {
                    return Ok(Some(ValueType::record(existing_id)));
                }
                if self.builtin_atomic_generic_symbols.contains(&owner_symbol)
                    && instance_args.len() == 1
                {
                    let inner_type_id = TypeId::new(instance_args[0]).ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("Atomic<T> missing inner TypeId"),
                        )
                    })?;
                    let lowered_inner = self
                        .lower_type(machine_id, inner_type_id, spec_type_args)?
                        .ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("Atomic<T> cannot wrap unit type"),
                            )
                        })?;
                    let ValueType::Scalar(scalar, qualification) = lowered_inner else {
                        return Err(refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("Atomic<T> requires a supported scalar carrier"),
                        ));
                    };
                    let record_id = self.atomic_record(machine_id, scalar, qualification)?;
                    if !substituted_any {
                        self.bind_type_record(type_id, record_id);
                    }
                    return Ok(Some(ValueType::record(record_id)));
                }
                let is_unsigned_width = self.builtin_unsigned_width_symbols.contains(&owner_symbol);
                let is_signed_width = self.builtin_signed_width_symbols.contains(&owner_symbol);
                if (is_unsigned_width || is_signed_width) && instance_args.len() == 1 {
                    let width_bits = TypeId::new(instance_args[0])
                        .and_then(|arg_ty| self.resolve_const_type_arg_u64(arg_ty))
                        .or_else(|| {
                            spec_type_args.iter().find_map(|&raw_arg| {
                                if let Some(const_id) =
                                    prepared_source::side_table::decode_spec_const_value(raw_arg)
                                {
                                    return match self.prepared.const_value(const_id)? {
                                        PreparedConstValue::Uint(bits) => Some(bits),
                                        PreparedConstValue::Int(bits) if bits >= 0 => {
                                            Some(bits as u64)
                                        }
                                        _ => None,
                                    };
                                }
                                let arg_ty = TypeId::new(raw_arg)?;
                                self.resolve_const_type_arg_u64(arg_ty)
                            })
                        })
                        .or_else(|| self.active_const_overrides.first().map(|&(_, value)| value))
                        .and_then(|bits| u16::try_from(bits).ok())
                        .ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("fixed-width integer type missing concrete width"),
                            )
                        })?;
                    let sign = if is_signed_width {
                        IntegerSign::Signed
                    } else {
                        IntegerSign::Unsigned
                    };
                    let Ok(int_ty) = IntegerType::new(sign, width_bits) else {
                        return Err(refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("fixed-width integer type has invalid bit width"),
                        ));
                    };
                    return Ok(Some(ValueType::plain(ScalarType::Integer(int_ty))));
                }
                let Some(item_handle) = self.item_for_symbol(owner_symbol) else {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("generic data declaration missing ItemHandle"),
                    ));
                };
                match self.syntax.items.item(item_handle).clone() {
                    Item::Data(definition) => {
                        let cache_key = (!substituted_any).then_some(type_id);
                        let record_id = self.materialize_data_record(
                            machine_id,
                            owner_symbol,
                            &definition,
                            &instance_args,
                            spec_type_args,
                            cache_key,
                        )?;
                        Ok(Some(ValueType::record(record_id)))
                    }
                    Item::TypeAlias(alias) => {
                        if self.expanding_aliases.contains(&owner_symbol) {
                            return Err(refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type(
                                    "recursive generic type alias cannot be lowered on side-table path",
                                ),
                            ));
                        }
                        let target_ref = if alias.expansion.is_valid() {
                            alias.expansion
                        } else {
                            alias.authored_expansion
                        };
                        let target_ty = self.type_reference_type(target_ref).ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("generic type alias expansion missing TypeId"),
                            )
                        })?;
                        let mut alias_const_params = Vec::new();
                        for (param_index, param) in self
                            .syntax
                            .items
                            .type_parameters(alias.type_parameters)
                            .iter()
                            .enumerate()
                        {
                            if matches!(
                                param.kind,
                                syntax_trees::item::TypeParameterKind::Const { .. }
                                    | syntax_trees::item::TypeParameterKind::Value { .. }
                            ) && let Some(&raw_arg) = instance_args.get(param_index)
                                && let Some(value) = self.resolve_raw_const_arg_u64(raw_arg)
                                && let Some(parameter) =
                                    self.resolved.parameter_symbol(param.name.source_span())
                            {
                                alias_const_params.push((parameter, value));
                            }
                        }
                        let saved_alias_const_params = std::mem::replace(
                            &mut self.active_alias_const_params,
                            alias_const_params,
                        );
                        self.expanding_aliases.push(owner_symbol);
                        let result = self.lower_type_for_reference(
                            machine_id,
                            target_ref,
                            target_ty,
                            &instance_args,
                        );
                        self.expanding_aliases.pop();
                        self.active_alias_const_params = saved_alias_const_params;
                        result
                    }
                    _ => Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("generic instance owner is not Item::Data"),
                    )),
                }
            }
            TypeKind::Str => {
                if let Some(existing_id) = self.record_for_type(type_id) {
                    return Ok(Some(ValueType::record(existing_id)));
                }
                let record_id = if let Some(shared_id) = self.shared_byte_view_record {
                    shared_id
                } else {
                    let id = self.records.push(RecordType {
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        cleanup: None,
                        identity: "str".to_owned(),
                        shape: StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                            access: Some(StructuralAccess::SharedBorrow),
                        }),
                        requires: Vec::new(),
                        authored_layout: None,
                        has_erased_lifetimes: false,
                        erased: Vec::new(),
                    });
                    self.record_metadata.push(LoweredRecordMetadata {
                        owner: None,
                        field_names: Vec::new(),
                        case_names: Vec::new(),
                        case_field_names: CaseFieldNames::new(),
                    });
                    self.shared_byte_view_record = Some(id);
                    id
                };
                self.bind_type_record(type_id, record_id);
                Ok(Some(ValueType::record(record_id)))
            }
            TypeKind::Array => {
                self.lower_fixed_array(machine_id, type_id, row.data_first, None, spec_type_args)
            }
            TypeKind::Slice => {
                self.lower_slice_type(machine_id, type_id, row.data_first, None, spec_type_args)
            }
            TypeKind::Tuple => {
                if let Some(existing_id) = self.record_for_type(type_id) {
                    return Ok(Some(ValueType::record(existing_id)));
                }
                let element_raw_ids: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_first, row.data_second)
                    .to_vec();
                if element_raw_ids.is_empty() {
                    return Ok(None);
                }
                let mut fields = Vec::with_capacity(element_raw_ids.len());
                let mut field_names = Vec::with_capacity(element_raw_ids.len());
                for (index, raw_element_id) in element_raw_ids.into_iter().enumerate() {
                    let element_type_id = TypeId::new(raw_element_id).ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("tuple element missing TypeId"),
                        )
                    })?;
                    let value_type = self
                        .lower_type(machine_id, element_type_id, spec_type_args)?
                        .ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("unit element in tuple type"),
                            )
                        })?;
                    let field_id = self.allocate_field_id();
                    let field_name = index.to_string();
                    field_names.push(field_name.clone());
                    fields.push(RecordField {
                        id: field_id,
                        identity: field_name,
                        value_type,
                        byte_predicates: ByteSequencePredicateSet::EMPTY,
                    });
                }
                let record_id = self.records.push(RecordType {
                    multiplicity: StructuralMultiplicity::Affine,
                    cleanup: None,
                    identity: format!("tuple#{}", type_id.raw()),
                    shape: StorageShape::Record(fields),
                    requires: Vec::new(),
                    authored_layout: None,
                    has_erased_lifetimes: false,
                    erased: Vec::new(),
                });
                self.record_metadata.push(LoweredRecordMetadata {
                    owner: None,
                    field_names,
                    case_names: Vec::new(),
                    case_field_names: CaseFieldNames::new(),
                });
                self.bind_type_record(type_id, record_id);
                Ok(Some(ValueType::record(record_id)))
            }
            TypeKind::Reference => {
                let inner_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("reference type missing referent"),
                    )
                })?;
                let access = if row.data_second == typed_trees::side_table::REFERENCE_ACCESS_MUTABLE
                {
                    StructuralAccess::MutableBorrow
                } else {
                    StructuralAccess::SharedBorrow
                };
                if let Some(inner_row) = self.typed.type_pool.row(inner_type_id)
                    && inner_row.kind == TypeKind::Slice
                {
                    return self.lower_slice_type(
                        machine_id,
                        type_id,
                        inner_row.data_first,
                        Some(access),
                        spec_type_args,
                    );
                }
                self.lower_type(machine_id, inner_type_id, spec_type_args)
            }
            TypeKind::Machine => {
                if let Some(contract_id) = self.callable_contract_for_type(type_id) {
                    return Ok(Some(ValueType::plain(ScalarType::Callable(contract_id))));
                }
                if let Some(existing) = self.record_for_type(type_id) {
                    return Ok(Some(ValueType::record(existing)));
                }
                let rows: Vec<_> = self
                    .prepared
                    .finite_callable_rows
                    .iter()
                    .filter_map(|&(raw, value, argument)| {
                        (raw == type_id.raw()).then_some((value, argument))
                    })
                    .collect();
                if !rows.is_empty() {
                    let mut fields = Vec::with_capacity(rows.len());
                    let mut field_names = Vec::with_capacity(rows.len());
                    let mut contracts = Vec::with_capacity(rows.len());
                    for (value, argument) in rows {
                        let contract = self.lower_callable_row(machine_id, type_id, &[argument])?;
                        contracts.push((value, contract));
                        field_names.push(value.to_string());
                        fields.push(RecordField {
                            id: self.allocate_field_id(),
                            identity: format!("row_{value}"),
                            value_type: ValueType::plain(ScalarType::Callable(contract)),
                            byte_predicates: ByteSequencePredicateSet::EMPTY,
                        });
                    }
                    let record_id = self.records.push(RecordType {
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        cleanup: None,
                        identity: format!("family#{}", type_id.raw()),
                        shape: StorageShape::Record(fields),
                        requires: Vec::new(),
                        authored_layout: None,
                        has_erased_lifetimes: false,
                        erased: Vec::new(),
                    });
                    self.record_metadata.push(LoweredRecordMetadata {
                        owner: None,
                        field_names,
                        case_names: Vec::new(),
                        case_field_names: CaseFieldNames::new(),
                    });
                    self.finite_contracts.push((record_id, contracts));
                    self.bind_type_record(type_id, record_id);
                    return Ok(Some(ValueType::record(record_id)));
                }
                let contract_id = self.lower_callable_row(machine_id, type_id, spec_type_args)?;
                self.bind_type_callable_contract(type_id, contract_id);
                Ok(Some(ValueType::plain(ScalarType::Callable(contract_id))))
            }
            _ => Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("unlowered TypePool kind on side-table path"),
            )),
        }
    }

    // Boundary specializations store receiver arguments before method arguments.
    pub(super) fn boundary_extent_index(
        &self,
        signature: syntax_trees::item::StateSignatureHandle,
        symbol: SymbolId,
        argument_count: usize,
    ) -> Option<usize> {
        let parameters = self
            .syntax
            .items
            .type_parameters(self.syntax.items.state_signature(signature).type_parameters);
        let receiver_count = argument_count.checked_sub(parameters.len())?;
        if let Some(index) = parameters.iter().position(|parameter| {
            self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
        }) {
            return Some(receiver_count + index);
        }
        if receiver_count == 0 {
            return None;
        }
        let member = self.resolved.boundary_member(signature)?;
        let (owner, _) = self.resolved.trait_method(member)?;
        let Item::Trait(definition) = self.syntax.root_item(self.item_for_symbol(owner.raw())?)
        else {
            return None;
        };
        let receiver = self
            .syntax
            .items
            .type_parameters(definition.type_parameters);
        if receiver.len() != receiver_count {
            return None;
        }
        receiver.iter().position(|parameter| {
            self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
        })
    }

    pub(super) fn extent_for_symbol(
        &self,
        machine_id: MachineId,
        symbol: SymbolId,
        spec_type_args: &[u32],
    ) -> Option<u64> {
        if let Some(value) = self.prepared.symbol_const_value(symbol.raw()) {
            return match value {
                PreparedConstValue::Uint(length) => Some(length),
                PreparedConstValue::Int(length) => u64::try_from(length).ok(),
                _ => None,
            };
        }
        let index = if let Some(signature) = self.boundary_method {
            self.boundary_extent_index(signature, symbol, spec_type_args.len())?
        } else {
            let parameters = self.active_type_parameters.or_else(|| {
                let plan = self
                    .machine_plans
                    .iter()
                    .find(|plan| plan.machine_id == machine_id)?;
                Some(self.effective_machine_type_parameters(self.machine_decl(plan.source)?))
            })?;
            self.syntax
                .items
                .type_parameters(parameters)
                .iter()
                .position(|parameter| {
                    self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
                })?
        };
        spec_type_args
            .get(index)
            .and_then(|&argument| self.resolve_raw_const_arg_u64(argument))
            .or_else(|| {
                self.active_const_overrides
                    .iter()
                    .find_map(|&(slot, value)| (slot == index).then_some(value))
            })
    }

    // A canonical array TypeId omits the element's authored arithmetic policy.
    // Keep that reference through extent specialization and out of the TypeId-only cache.
    fn lower_fixed_array(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        element_type: u32,
        element_reference: Option<TypeReferenceHandle>,
        spec_type_args: &[u32],
    ) -> Checked<Option<ValueType>> {
        if element_reference.is_none()
            && spec_type_args.is_empty()
            && let Some(existing_id) = self.record_for_type(type_id)
        {
            return Ok(Some(ValueType::record(existing_id)));
        }
        let element_type_id = TypeId::new(element_type).ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("array type missing element TypeId"),
            )
        })?;
        let extent_value = match self.typed.type_pool.array_extent(type_id) {
            FixedArrayExtent::Literal(length) => length,
            FixedArrayExtent::ConstParameter { symbol_slot } => {
                let resolved_const = SymbolId::new(symbol_slot)
                    .and_then(|symbol| self.extent_for_symbol(machine_id, symbol, spec_type_args));
                resolved_const.ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("unresolved const-parameter array extent"),
                    )
                })?
            }
            FixedArrayExtent::Expression {
                expression_slot, ..
            } => {
                let resolved_expr = self
                    .prepared
                    .expression_const_value(expression_slot)
                    .and_then(|value| match value {
                        PreparedConstValue::Uint(length) => Some(length),
                        PreparedConstValue::Int(length) => u64::try_from(length).ok(),
                        _ => None,
                    })
                    .or_else(|| {
                        let handle = self
                            .dense_index
                            .expressions
                            .handle_at(expression_slot as usize)?;
                        self.evaluate_const_u64_expression(handle, true, 0)
                    });
                resolved_expr.ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("array extent missing or symbolic on side-table path"),
                    )
                })?
            }
            _ => {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("array extent missing or symbolic on side-table path"),
                ));
            }
        };
        let element_value = match element_reference {
            Some(reference) => self.lower_type_for_reference(
                machine_id,
                reference,
                element_type_id,
                spec_type_args,
            )?,
            None => self.lower_type(machine_id, element_type_id, spec_type_args)?,
        }
        .ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("unit element type in fixed array"),
            )
        })?;
        let element_value = if let Some(reference) = element_reference {
            self.stored_field_type(machine_id, reference, element_type_id, element_value)?
        } else if let Some(access) = self.reference_access(element_type_id) {
            let descriptor = self.intern_reference_record(
                machine_id,
                element_value,
                crate::lower::places::borrowed_access(access),
            )?;
            ValueType::record(descriptor)
        } else {
            element_value
        };
        let (element_record_id, qualification, array_multiplicity) = match element_value {
            ValueType::Scalar(scalar_type, qual) => (
                self.intern_scalar_element_record(scalar_type, qual),
                Qualification::NONE,
                StructuralMultiplicity::Unrestricted,
            ),
            ValueType::Record(record_id, qual, _) => {
                let elem_mult = self
                    .records
                    .get(record_id)
                    .map(|row| row.multiplicity)
                    .unwrap_or(StructuralMultiplicity::Affine);
                (record_id, qual, elem_mult)
            }
            ValueType::Rigid(_) => {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("rigid element type in fixed array"),
                ));
            }
        };
        let record_id = self.intern_fixed_array_record(
            element_record_id,
            qualification,
            extent_value,
            array_multiplicity,
        );
        if element_reference.is_none() && spec_type_args.is_empty() {
            self.bind_type_record(type_id, record_id);
        }
        Ok(Some(ValueType::record(record_id)))
    }

    fn lower_slice_type(
        &mut self,
        machine_id: MachineId,
        cache_type_id: TypeId,
        element_raw_id: u32,
        access: Option<StructuralAccess>,
        spec_type_args: &[u32],
    ) -> Checked<Option<ValueType>> {
        if let Some(existing_id) = self.record_for_type(cache_type_id) {
            return Ok(Some(ValueType::record(existing_id)));
        }
        let element_type_id = TypeId::new(element_raw_id).ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("slice type missing element TypeId"),
            )
        })?;
        let element_value = self
            .lower_type(machine_id, element_type_id, spec_type_args)?
            .ok_or_else(|| {
                refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("unit element type in slice"),
                )
            })?;
        let is_plain_u8 = matches!(
            element_value,
            ValueType::Scalar(ScalarType::Integer(int_type), qual)
                if qual.is_none()
                    && int_type.sign() == IntegerSign::Unsigned
                    && int_type.bits() == Some(8)
        );
        if is_plain_u8 && access == Some(StructuralAccess::SharedBorrow) {
            let record_id = if let Some(shared_id) = self.shared_byte_view_record {
                shared_id
            } else {
                let id = self.records.push(RecordType {
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    cleanup: None,
                    identity: "str".to_owned(),
                    shape: StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                        access: Some(StructuralAccess::SharedBorrow),
                    }),
                    requires: Vec::new(),
                    authored_layout: None,
                    has_erased_lifetimes: false,
                    erased: Vec::new(),
                });
                self.record_metadata.push(LoweredRecordMetadata {
                    owner: None,
                    field_names: Vec::new(),
                    case_names: Vec::new(),
                    case_field_names: CaseFieldNames::new(),
                });
                self.shared_byte_view_record = Some(id);
                id
            };
            self.bind_type_record(cache_type_id, record_id);
            return Ok(Some(ValueType::record(record_id)));
        }
        let shape = if is_plain_u8 {
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access })
        } else {
            let (element_record_id, qualification) = match element_value {
                ValueType::Scalar(scalar_type, qual) => (
                    self.intern_scalar_element_record(scalar_type, qual),
                    Qualification::NONE,
                ),
                ValueType::Record(record_id, qual, _) => (record_id, qual),
                ValueType::Rigid(_) => {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("rigid element type in slice"),
                    ));
                }
            };
            StorageShape::ElementView {
                element: element_record_id,
                qualification,
                access,
            }
        };
        let multiplicity = match access {
            Some(StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow) => {
                StructuralMultiplicity::Affine
            }
            _ => StructuralMultiplicity::Unrestricted,
        };
        let record_id = self.records.push(RecordType {
            multiplicity,
            cleanup: None,
            identity: format!("slice#{}", cache_type_id.raw()),
            shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            owner: None,
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: CaseFieldNames::new(),
        });
        self.bind_type_record(cache_type_id, record_id);
        Ok(Some(ValueType::record(record_id)))
    }

    // LayoutStorage<Value, Policy> preserves the ownership of Value. Keep
    // the application's own identity and obtain permissions from its value.
    fn layout_storage_multiplicity(
        &mut self,
        machine: MachineId,
        arguments: &[u32],
        spec_type_args: &[u32],
    ) -> Checked<StructuralMultiplicity> {
        let unknown = || {
            refuse(
                machine,
                Construct::Machine,
                Unserved::Type("layout storage without a concrete value type"),
            )
        };
        let &[value, _policy] = arguments else {
            return Err(unknown());
        };
        let value = TypeId::new(value).ok_or_else(unknown)?;
        // Ordinary reference lowering returns the referent for a borrowed
        // parameter. Here the stored value is the permission itself.
        if let Some(access) = self.reference_access(value) {
            return Ok(match access {
                language_core::ReferenceAccess::Shared => StructuralMultiplicity::Unrestricted,
                language_core::ReferenceAccess::Mutable
                | language_core::ReferenceAccess::WriteOnly => StructuralMultiplicity::Affine,
            });
        }
        match self.lower_type(machine, value, spec_type_args)? {
            Some(ValueType::Scalar(..)) => Ok(StructuralMultiplicity::Unrestricted),
            Some(ValueType::Record(record, ..)) => self
                .records
                .get(record)
                .map(|declaration| declaration.multiplicity)
                .ok_or_else(unknown),
            Some(ValueType::Rigid(_)) | None => Err(unknown()),
        }
    }

    /// Both eager declarations and on-demand instantiations use the resolved
    /// owner. The spelling alone can denote unrelated data in different files.
    pub(crate) fn declare_data_record(
        &mut self,
        machine_id: MachineId,
        owner_symbol: u32,
        definition: &DataDefinition,
        type_args: &[u32],
        spec_type_args: &[u32],
    ) -> Checked<StructuralTypeId> {
        let base_name = format!("{}@{owner_symbol}", definition.name.as_str(self.syntax));
        let multiplicity = if self
            .resolved
            .layout_storage_symbols
            .iter()
            .any(|symbol| symbol.raw() == owner_symbol)
        {
            self.layout_storage_multiplicity(machine_id, type_args, spec_type_args)?
        } else {
            source_multiplicity(definition.properties.multiplicity)
        };
        let record_name = if type_args.is_empty() {
            base_name
        } else {
            let formatted_args: Vec<String> = type_args
                .iter()
                .map(|&raw_arg| {
                    if let Some(const_val) = self.resolve_raw_const_arg_u64(raw_arg) {
                        const_val.to_string()
                    } else {
                        format!("#{raw_arg}")
                    }
                })
                .collect();
            format!("{base_name}<{}>", formatted_args.join(", "))
        };
        if self
            .resolved
            .layout_storage_symbols
            .iter()
            .any(|symbol| symbol.raw() == owner_symbol)
            && let &[value_raw, policy_raw] = type_args
            && let Some(value_ty) = TypeId::new(value_raw)
            && let Some(ValueType::Record(schema_record_id, _, _)) =
                self.lower_type(machine_id, value_ty, spec_type_args)?
            && let (Some(schema_record), Some(schema_meta)) = (
                self.records.get(schema_record_id).cloned(),
                self.record_metadata_for(schema_record_id).cloned(),
            )
        {
            let mut field_pairs = Vec::new();
            let shape = match schema_record.shape {
                StorageShape::Record(fields) => {
                    let mut new_fields = Vec::with_capacity(fields.len());
                    for mut field in fields {
                        let old_id = field.id;
                        let new_id = self.allocate_field_id();
                        field.id = new_id;
                        field_pairs.push((new_id, old_id));
                        new_fields.push(field);
                    }
                    StorageShape::Record(new_fields)
                }
                StorageShape::Sum(cases) => {
                    let mut new_cases = Vec::with_capacity(cases.len());
                    for mut case_ty in cases {
                        case_ty.id = self.allocate_case_id();
                        for field in &mut case_ty.fields {
                            let old_id = field.id;
                            let new_id = self.allocate_field_id();
                            field.id = new_id;
                            field_pairs.push((new_id, old_id));
                        }
                        new_cases.push(case_ty);
                    }
                    StorageShape::Sum(new_cases)
                }
                other => other,
            };
            let mut erased = Vec::with_capacity(schema_record.erased.len());
            for mut ef in schema_record.erased {
                ef.id = self.allocate_field_id();
                erased.push(ef);
            }
            let value_symbol_id = self
                .typed
                .type_pool
                .row(value_ty)
                .map_or(0, |row| row.data_first);
            let (policy_symbol_id, policy_const_args) = TypeId::new(policy_raw)
                .and_then(|pt| self.typed.type_pool.row(pt))
                .map(|prow| {
                    let consts = if prow.kind == TypeKind::GenericInstance {
                        self.typed
                            .type_pool
                            .arguments_slice(prow.data_second, prow.data_third)
                            .iter()
                            .filter_map(|&raw| self.resolve_raw_const_arg_u64(raw))
                            .collect()
                    } else {
                        Vec::new()
                    };
                    (prow.data_first, consts)
                })
                .unwrap_or((0, Vec::new()));
            let is_overlay = self.prepared.fixed_layouts.iter().any(|entry| {
                entry.value_symbol_id == value_symbol_id
                    && entry.policy_symbol_id == policy_symbol_id
                    && entry.policy_const_args == policy_const_args
                    && entry.is_overlay
            });
            let record_id = self.records.push(RecordType {
                multiplicity,
                cleanup: None,
                identity: record_name,
                shape,
                requires: Vec::new(),
                authored_layout: Some(if is_overlay {
                    crate::body::AuthoredLayout::Overlay
                } else {
                    crate::body::AuthoredLayout::SeparateFields
                }),
                has_erased_lifetimes: schema_record.has_erased_lifetimes,
                erased,
            });
            self.record_metadata.push(LoweredRecordMetadata {
                owner: SymbolId::new(owner_symbol),
                field_names: schema_meta.field_names,
                case_names: schema_meta.case_names,
                case_field_names: schema_meta.case_field_names,
            });
            self.layout_storage_records
                .push(LoweredLayoutStorageRecord {
                    record_id,
                    schema_record_id,
                    value_symbol_id,
                    policy_symbol_id,
                    policy_const_args,
                    field_pairs,
                });
            return Ok(record_id);
        }
        let prev_witnesses_len = self.active_some_witnesses.len();
        let type_params: Vec<syntax_trees::item::TypeParameter> = self
            .syntax
            .items
            .type_parameters(definition.type_parameters)
            .to_vec();
        for (param_index, param) in type_params.iter().enumerate() {
            if matches!(param.kind, syntax_trees::item::TypeParameterKind::SomeType) {
                let witness_identity = format!("{record_name}::{}", param.name.as_str(self.syntax));
                let witness_id = self.records.push(RecordType {
                    multiplicity: StructuralMultiplicity::Linear,
                    cleanup: None,
                    identity: witness_identity,
                    shape: StorageShape::Opaque,
                    requires: Vec::new(),
                    authored_layout: None,
                    has_erased_lifetimes: false,
                    erased: Vec::new(),
                });
                self.record_metadata.push(LoweredRecordMetadata {
                    owner: None,
                    field_names: Vec::new(),
                    case_names: Vec::new(),
                    case_field_names: CaseFieldNames::new(),
                });
                self.active_some_witnesses.push((param_index, witness_id));
                self.some_witnesses_by_owner
                    .push((owner_symbol, param_index, witness_id));
            }
        }
        let prev_active_tparams = self.active_type_parameters;
        if !definition.type_parameters.is_empty() {
            self.active_type_parameters = Some(definition.type_parameters);
        }
        let mut erased = Vec::new();
        let mut selected_opaque_carrier: Option<(
            StructuralTypeId,
            application_identity::opaque_representations::SelectedOpaqueApplication,
        )> = None;
        let is_core_activation_claim = definition.supply_mode
            == language_core::DataSupplyMode::BoundaryOpaque
            && definition.name.as_str(self.syntax) == "ActivationClaim"
            && self
                .sources
                .and_then(|sources| sources.get(definition.name.source_span().source_id))
                .is_some_and(|file| {
                    file.origin == source_admission::SourceOrigin::Toolchain
                        && file
                            .path
                            .to_string_lossy()
                            .replace('\\', "/")
                            .ends_with("concurrency/activation.omg")
                });
        let shape_result = if is_core_activation_claim {
            Ok((
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }),
                Vec::new(),
                Vec::new(),
                CaseFieldNames::new(),
            ))
        } else if definition.supply_mode == language_core::DataSupplyMode::BoundaryOpaque {
            self.lower_opaque_data_shape(
                machine_id,
                owner_symbol,
                type_args,
                &mut erased,
                &mut selected_opaque_carrier,
            )
        } else {
            self.lower_data_shape(machine_id, definition, type_args, &mut erased)
        };
        self.active_type_parameters = prev_active_tparams;
        let witnesses: Vec<_> = self
            .active_some_witnesses
            .drain(prev_witnesses_len..)
            .map(|(_, witness)| witness)
            .collect();
        let (shape, field_names, case_names, case_field_names) = shape_result?;
        if let StorageShape::Record(fields) = &shape {
            for (ordinal, parameter) in type_params.iter().enumerate() {
                let syntax_trees::item::TypeParameterKind::Value { type_reference } =
                    parameter.kind
                else {
                    continue;
                };
                let name = parameter.name.as_str(self.syntax);
                let mut field = self.erased_scalar_field(
                    machine_id,
                    format!("value_index::{name}"),
                    type_reference,
                    type_args,
                    None,
                    fields.len() + erased.len(),
                )?;
                field.value_parameter = Some(ordinal);
                erased.push(field);
            }
        }
        let record_id = self.records.push(RecordType {
            multiplicity,
            cleanup: None,
            identity: record_name,
            shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: self.data_has_erased_lifetimes(definition),
            erased,
        });
        if let Some((carrier_id, application)) = selected_opaque_carrier {
            self.opaque_representations
                .push((record_id, carrier_id, application));
        }
        if !witnesses.is_empty() {
            self.package_schemas
                .push(terminal_psi::TerminalPackageSchema {
                    record: record_id,
                    witnesses,
                });
        }
        self.record_metadata.push(LoweredRecordMetadata {
            owner: SymbolId::new(owner_symbol),
            field_names,
            case_names,
            case_field_names,
        });
        if let Some(selection) = definition.cleanup_selection.as_deref() {
            let span = selection
                .path
                .last()
                .map_or(definition.name.source_span(), |member| member.source_span());
            let symbol = self.resolved.static_machine_argument(span).ok_or_else(|| {
                crate::reject(
                    machine_id,
                    crate::SourceOrigin::of(span),
                    "cleanup must resolve to a machine declaration",
                )
            })?;
            self.pending_cleanups.push((record_id, symbol, span));
        }
        Ok(record_id)
    }

    /// A literal inferred at an unapplied declaration can acquire its contextual
    /// application. Two closed applications never coerce by matching field layout.
    pub(super) fn specializes_literal(
        &self,
        source: StructuralTypeId,
        destination: StructuralTypeId,
    ) -> bool {
        if self
            .data_instances
            .iter_owner_records()
            .any(|(owner, record)| {
                record == destination && self.record_for_symbol(owner) == Some(source)
            })
        {
            return true;
        }
        if let Some(owner) = self
            .record_metadata_for(destination)
            .and_then(|meta| meta.owner)
            && self.record_for_symbol(owner.raw()) == Some(source)
        {
            return true;
        }
        self.layout_storage_records.iter().any(|row| {
            row.record_id == destination
                && (row.schema_record_id == source
                    || self
                        .data_instances
                        .iter_owner_records()
                        .any(|(owner, record)| {
                            record == row.schema_record_id
                                && self.record_for_symbol(owner) == Some(source)
                        }))
        })
    }

    pub(super) fn conflicting_applications(
        &self,
        actual: StructuralTypeId,
        expected: StructuralTypeId,
    ) -> bool {
        matches!(
            (
                self.data_instances.find_by_record(actual),
                self.data_instances.find_by_record(expected),
            ),
            (Some((left, arguments)), Some((right, parameters)))
                if left == right && arguments != parameters
        )
    }

    pub(super) fn const_argument_mismatch(
        &self,
        expected: ValueType,
        actual: ValueType,
    ) -> Option<String> {
        let (ValueType::Record(required, ..), ValueType::Record(supplied, ..)) = (expected, actual)
        else {
            return None;
        };
        let (owner, parameters) = self.data_instances.find_by_record(required)?;
        let (other, arguments) = self.data_instances.find_by_record(supplied)?;
        if owner != other {
            return None;
        }
        let Item::Data(definition) = self.syntax.items.item(self.item_for_symbol(owner)?) else {
            return None;
        };
        let name = definition.name.as_str(self.syntax);
        let declarations = self
            .syntax
            .items
            .type_parameters(definition.type_parameters);
        for ((parameter, required), supplied) in declarations.iter().zip(parameters).zip(arguments)
        {
            if let (
                CanonicalGenericArg::ConstU64(required),
                CanonicalGenericArg::ConstU64(supplied),
            ) = (required, supplied)
                && required != supplied
            {
                let parameter = parameter.name.as_str(self.syntax);
                return Some(format!(
                    "the parameter requires `{name}` with `{parameter} = {required}` but this value supplies {supplied}"
                ));
            }
        }
        None
    }

    pub(super) fn materialize_data_record(
        &mut self,
        machine_id: MachineId,
        owner_symbol: u32,
        definition: &DataDefinition,
        type_args: &[u32],
        spec_type_args: &[u32],
        cache_type_id: Option<TypeId>,
    ) -> Checked<StructuralTypeId> {
        let (mut canonical_args, _) = self.canonicalize_generic_args(type_args, spec_type_args);
        // Value indices travel as erased witnesses. The names of the caller and
        // callee slots that carry them do not distinguish the storage layout.
        for (argument, parameter) in canonical_args.iter_mut().zip(
            self.syntax
                .items
                .type_parameters(definition.type_parameters),
        ) {
            if matches!(
                parameter.kind,
                syntax_trees::item::TypeParameterKind::Value { .. }
            ) {
                *argument = CanonicalGenericArg::ValueIndex;
            }
        }
        if !canonical_args.is_empty()
            && let Some(id) = self
                .data_instances
                .find_by_owner_args(owner_symbol, &canonical_args)
        {
            if let Some(type_id) = cache_type_id {
                self.bind_type_record(type_id, id);
            }
            return Ok(id);
        }
        // A field of T can use the same wrapper with an unrelated argument.
        // Only a return to the same unfinished layout closes a cycle.
        if self.active_layouts.contains(owner_symbol, &canonical_args) {
            let reason = if canonical_args.is_empty() {
                "recursive data declaration cannot be lowered to RecordType"
            } else {
                "recursive generic data declaration cannot be lowered to RecordType"
            };
            return Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type(reason),
            ));
        }
        self.active_layouts.push(owner_symbol, canonical_args);
        self.outer_spec_type_args.push(spec_type_args);
        let result: Checked<_> = (|| {
            let record_id = self.declare_data_record(
                machine_id,
                owner_symbol,
                definition,
                type_args,
                spec_type_args,
            )?;
            if let Some(type_id) = cache_type_id {
                self.bind_type_record(type_id, record_id);
            }
            let data_requires = if self
                .resolved
                .layout_storage_symbols
                .iter()
                .any(|symbol| symbol.raw() == owner_symbol)
                && let Some(&value_raw) = type_args.first()
                && let Some(value_ty) = TypeId::new(value_raw)
                && let Some(value_row) = self.typed.type_pool.row(value_ty)
                && let Some(value_item) = self.item_for_symbol(value_row.data_first)
                && let syntax_trees::item::Item::Data(value_def) =
                    self.syntax.items.item(value_item)
            {
                let value_args: Vec<u32> = if value_row.kind == TypeKind::GenericInstance {
                    self.typed
                        .type_pool
                        .arguments_slice(value_row.data_second, value_row.data_third)
                        .to_vec()
                } else {
                    Vec::new()
                };
                super::contracts::lower_data_requires(
                    self,
                    machine_id,
                    record_id,
                    value_def,
                    &value_args,
                )?
            } else {
                super::contracts::lower_data_requires(
                    self, machine_id, record_id, definition, type_args,
                )?
            };
            if let Some(record_row) = self.records.get_mut(record_id) {
                record_row.requires = data_requires;
            }
            Ok(record_id)
        })();
        self.outer_spec_type_args.pop();
        match result {
            Ok(record_id) => {
                self.active_layouts
                    .pop_into(&mut self.data_instances, Some(record_id));
                Ok(record_id)
            }
            Err(error) => {
                self.active_layouts.pop_into(&mut self.data_instances, None);
                Err(error)
            }
        }
    }

    pub(crate) fn materialize_trait_record(
        &mut self,
        machine_id: MachineId,
        trait_def: &syntax_trees::item::TraitDefinition,
        cache_type_id: Option<TypeId>,
    ) -> Checked<StructuralTypeId> {
        let trait_name = trait_def.name.as_str(self.syntax).to_owned();
        let sig_handles: Vec<StateSignatureHandle> = self
            .syntax
            .items
            .state_signatures(trait_def.machines)
            .to_vec();
        let mut fields = Vec::with_capacity(sig_handles.len());
        let mut field_names = Vec::with_capacity(sig_handles.len());

        for sig_handle in sig_handles {
            let state_sig = self.syntax.items.state_signature(sig_handle);
            let method_name = state_sig.name.as_str(self.syntax).to_owned();
            if !state_sig.type_parameters.is_empty() {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("generic trait machine field cannot be lowered to RecordType"),
                ));
            }
            let param_handles: Vec<syntax_trees::item::StateParameterHandle> = self
                .syntax
                .items
                .state_parameters(state_sig.parameters)
                .to_vec();
            let mut parameters = Vec::with_capacity(param_handles.len());
            let mut borrowed = Vec::new();
            for param_handle in param_handles {
                let param = self.syntax.items.state_parameter(param_handle);
                if param.relevance == language_core::BindingRelevance::Erased {
                    continue;
                }
                let param_type_id =
                    self.type_reference_type(param.type_reference)
                        .ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("trait machine parameter missing TypeId"),
                            )
                        })?;
                let carrier_type_id = self.parameter_carrier_type(param_type_id);
                if let Some(value_type) = self.lower_type_for_reference(
                    machine_id,
                    param.type_reference,
                    carrier_type_id,
                    &[],
                )? {
                    let position = parameters.len();
                    if let Some((access, referent)) = self.borrowed_parameter_info(param_type_id) {
                        let home = if referent == BorrowedReferent::Slice {
                            None
                        } else {
                            match value_type {
                                ValueType::Scalar(scalar, qualification) => {
                                    if qualification.policy.is_some() {
                                        self.intern_scalar_element_record(scalar, qualification);
                                    }
                                    Some(self.scalar_home_identity(scalar, qualification))
                                }
                                ValueType::Record(..) | ValueType::Rigid(_) => None,
                            }
                        };
                        borrowed.push(Borrowed {
                            position,
                            proof_fields: Vec::new(),
                            access,
                            referent,
                            regions: Regions::NONE,
                            home,
                        });
                    }
                    parameters.push(value_type);
                }
            }
            let result = if state_sig.return_type.is_valid() {
                let ret_type_id =
                    self.type_reference_type(state_sig.return_type)
                        .ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("trait machine return type missing TypeId"),
                            )
                        })?;
                self.lower_type_for_reference(machine_id, state_sig.return_type, ret_type_id, &[])?
            } else {
                None
            };
            let reaches_span = self
                .syntax
                .items
                .state_signature(sig_handle)
                .service_reaches;
            let reaches = if !reaches_span.is_empty() {
                Ceiling::Authored(self.lower_service_reaches(reaches_span))
            } else {
                Ceiling::Authored(Vec::new())
            };
            let mut contract_sig = Signature {
                operational: OperationalCeilings {
                    suspension: Some(state_sig.suspends),
                    blocking: Some(state_sig.blocks),
                    must_suspend: false,
                    must_block: false,
                    must_crash: false,
                },
                parameters,
                erased: Vec::new(),
                borrowed,
                result,
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                termination_premises: Vec::new(),
                content_ensures: Vec::new(),
                requires: Vec::new(),
                ensures: Vec::new(),
                crashes: CrashCeiling::Authored(Vec::new()),
                reaches,
                invokes: Ceiling::Authored(Vec::new()),
                termination: Termination::Promised,
                ranking: None,
            };
            let requires_origins = super::contracts::lower_state_signature_contracts(
                self,
                machine_id,
                &[],
                sig_handle,
                &mut contract_sig,
            )?;
            let contract_id = self.intern_callable_contract(
                format!("{trait_name}::{method_name}"),
                contract_sig,
                requires_origins,
            );
            let field_id = self.allocate_field_id();
            fields.push(RecordField {
                id: field_id,
                identity: method_name.clone(),
                value_type: ValueType::plain(ScalarType::Callable(contract_id)),
                byte_predicates: ByteSequencePredicateSet::EMPTY,
            });
            field_names.push(method_name);
        }

        let record_id = self.records.push(RecordType {
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: trait_name.clone(),
            shape: StorageShape::Record(fields),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: !trait_def.lifetime_parameters.is_empty(),
            erased: Vec::new(),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            owner: None,
            field_names,
            case_names: Vec::new(),
            case_field_names: CaseFieldNames::new(),
        });
        self.trait_records.push((record_id, trait_name));
        if let Some(type_id) = cache_type_id {
            self.bind_type_record(type_id, record_id);
        }
        Ok(record_id)
    }

    /// Regions of nested implementation arguments are independent of the
    /// enclosing record's storage and of its caller's other lifetime binders.
    pub(super) fn implementation_regions(&self, reference: TypeReferenceHandle) -> Vec<String> {
        let mut regions = Vec::new();
        if reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                self.syntax.type_references.type_reference(reference)
        {
            for &argument in self
                .syntax
                .type_references
                .type_reference_handles(*arguments)
            {
                if let Some(symbol) = self.resolved.type_symbol(self.dense_index, argument)
                    && let Some(handle) = self.item_for_symbol(symbol.raw())
                    && matches!(self.syntax.items.item(handle), Item::Conformance(_))
                {
                    Self::collect_type_reference_lifetimes(self.syntax, argument, &mut regions);
                }
            }
        }
        regions
    }

    fn collect_type_reference_lifetimes(
        syntax: &SyntaxTrees,
        reference: TypeReferenceHandle,
        out: &mut Vec<String>,
    ) {
        match syntax.type_references.type_reference(reference) {
            syntax_trees::types::TypeReferenceNode::Reference {
                referee, lifetime, ..
            } => {
                if let Some(lt) = lifetime {
                    out.push(lt.as_str(syntax).to_owned());
                }
                Self::collect_type_reference_lifetimes(syntax, *referee, out);
            }
            syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } => {
                Self::collect_type_reference_lifetimes(syntax, *base_type, out);
            }
            syntax_trees::types::TypeReferenceNode::FixedArray { element_type, .. }
            | syntax_trees::types::TypeReferenceNode::Slice { element_type } => {
                Self::collect_type_reference_lifetimes(syntax, *element_type, out);
            }
            syntax_trees::types::TypeReferenceNode::Generic {
                lifetime_arguments,
                arguments,
                ..
            } => {
                for lt in lifetime_arguments {
                    out.push(lt.as_str(syntax).to_owned());
                }
                for &arg in syntax.type_references.type_reference_handles(*arguments) {
                    Self::collect_type_reference_lifetimes(syntax, arg, out);
                }
            }
            syntax_trees::types::TypeReferenceNode::StaticSelection(path)
            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(path) => {
                if let Some(app) = path.application.as_deref() {
                    for lt in &app.lifetime_arguments {
                        out.push(lt.as_str(syntax).to_owned());
                    }
                    for arg in &app.arguments {
                        if arg.type_reference != TypeReferenceHandle::default() {
                            Self::collect_type_reference_lifetimes(syntax, arg.type_reference, out);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn data_has_erased_lifetimes(&self, definition: &DataDefinition) -> bool {
        if definition.lifetime_parameters.is_empty() {
            return false;
        }
        let mut used_lifetimes = Vec::new();
        for member in self.syntax.items.data_members(definition.members) {
            match member {
                DataMember::Field(field) => {
                    if field.relevance != language_core::BindingRelevance::Erased {
                        Self::collect_type_reference_lifetimes(
                            self.syntax,
                            field.type_reference,
                            &mut used_lifetimes,
                        );
                    }
                }
                DataMember::Variant(variant) => {
                    for field in self.syntax.items.data_payload_fields(variant.payload) {
                        if field.relevance != language_core::BindingRelevance::Erased {
                            Self::collect_type_reference_lifetimes(
                                self.syntax,
                                field.type_reference,
                                &mut used_lifetimes,
                            );
                        }
                    }
                }
                _ => {}
            }
        }
        definition.lifetime_parameters.iter().any(|param| {
            let name = param.as_str(self.syntax);
            !used_lifetimes.iter().any(|used| used == name)
        })
    }

    fn erased_scalar_field(
        &mut self,
        machine_id: MachineId,
        identity: String,
        reference: TypeReferenceHandle,
        type_args: &[u32],
        case: Option<usize>,
        position: usize,
    ) -> Checked<crate::body::ErasedField> {
        let unsupported = || {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("erased field requires a plain scalar carrier"),
            )
        };
        let type_id = self
            .type_reference_type(reference)
            .ok_or_else(unsupported)?;
        let value_type = self
            .lower_type_for_reference(machine_id, reference, type_id, type_args)?
            .ok_or_else(unsupported)?;
        if !matches!(
            value_type,
            ValueType::Scalar(
                ScalarType::Integer(_) | ScalarType::Boolean,
                Qualification::NONE
            )
        ) {
            return Err(unsupported());
        }
        Ok(crate::body::ErasedField {
            id: self.allocate_field_id(),
            identity,
            type_identity: super::scalar_identity(value_type).ok_or_else(unsupported)?,
            value_type,
            evidence: false,
            value_parameter: None,
            case,
            position,
        })
    }

    fn lower_opaque_data_shape(
        &mut self,
        machine_id: MachineId,
        owner_symbol: u32,
        type_args: &[u32],
        _erased: &mut Vec<crate::body::ErasedField>,
        selected_carrier: &mut Option<(
            StructuralTypeId,
            application_identity::opaque_representations::SelectedOpaqueApplication,
        )>,
    ) -> Checked<(StorageShape, Vec<String>, Vec<String>, CaseFieldNames)> {
        let Some(selection) = type_args
            .is_empty()
            .then(|| {
                self.target
                    .opaque_representations
                    .iter()
                    .find(|row| row.opaque_symbol_id == owner_symbol)
            })
            .flatten()
            .cloned()
        else {
            return Ok((
                StorageShape::Opaque,
                Vec::new(),
                Vec::new(),
                CaseFieldNames::new(),
            ));
        };
        let carrier_id = if let Some(carrier_reference) = selection.carrier_type_reference {
            let carrier_type_id = self.type_reference_type(carrier_reference).ok_or_else(|| {
                refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("opaque carrier missing TypeId in TypedSideTable"),
                )
            })?;
            match self.lower_type_for_reference(
                machine_id,
                carrier_reference,
                carrier_type_id,
                &[],
            )? {
                Some(ValueType::Record(record, ..)) => record,
                _ => {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("opaque carrier did not lower to a structural storage type"),
                    ));
                }
            }
        } else if let Some(existing) = self.record_for_symbol(selection.carrier_symbol_id) {
            existing
        } else {
            let carrier_handle = self
                .item_for_symbol(selection.carrier_symbol_id)
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Declaration("opaque carrier symbol lost its data declaration"),
                    )
                })?;
            let syntax_trees::item::Item::Data(carrier_def) = self.syntax.root_item(carrier_handle)
            else {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Declaration("opaque carrier symbol is not a data declaration"),
                ));
            };
            let record = self.declare_data_record(
                machine_id,
                selection.carrier_symbol_id,
                carrier_def,
                &[],
                &[],
            )?;
            self.bind_symbol_record(selection.carrier_symbol_id, record);
            record
        };
        // Keep `StorageShape::Opaque` during body lowering so guest operations
        // never project or split into carrier fields. The physical carrier shape
        // is attached to `TerminalModule` after `lower_side_table_program`.
        *selected_carrier = Some((carrier_id, selection.application));
        Ok((
            StorageShape::Opaque,
            Vec::new(),
            Vec::new(),
            CaseFieldNames::new(),
        ))
    }

    fn lower_data_shape(
        &mut self,
        machine_id: MachineId,
        definition: &DataDefinition,
        type_args: &[u32],
        erased: &mut Vec<crate::body::ErasedField>,
    ) -> Checked<(StorageShape, Vec<String>, Vec<String>, CaseFieldNames)> {
        let members = self.syntax.items.data_members(definition.members);
        let has_variants = members
            .iter()
            .any(|member| matches!(member, DataMember::Variant(_)));

        if has_variants {
            let mut cases = Vec::new();
            let mut case_names = Vec::new();
            let mut case_field_names = CaseFieldNames::new();

            for member in members {
                let DataMember::Variant(variant) = member else {
                    continue;
                };
                let case_id = self.allocate_case_id();
                let case_name = variant.name.as_str(self.syntax).to_owned();
                let mut payload_fields = Vec::new();

                for (position, field) in self
                    .syntax
                    .items
                    .data_payload_fields(variant.payload)
                    .iter()
                    .enumerate()
                {
                    if field.relevance == language_core::BindingRelevance::Erased {
                        erased.push(self.erased_scalar_field(
                            machine_id,
                            field.name.as_str(self.syntax).to_owned(),
                            field.type_reference,
                            type_args,
                            Some(cases.len()),
                            position,
                        )?);
                        continue;
                    }
                    let field_type_id =
                        self.type_reference_type(field.type_reference)
                            .ok_or_else(|| {
                                refuse(
                                    machine_id,
                                    Construct::Machine,
                                    Unserved::Type(
                                        "sum variant field missing TypeId in TypedSideTable",
                                    ),
                                )
                            })?;
                    let lowered_value = self
                        .lower_type_for_reference(
                            machine_id,
                            field.type_reference,
                            field_type_id,
                            type_args,
                        )?
                        .ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("unit payload field in sum variant"),
                            )
                        })?;
                    let value_type = self.stored_field_type(
                        machine_id,
                        field.type_reference,
                        field_type_id,
                        lowered_value,
                    )?;
                    let field_id = self.allocate_field_id();
                    let field_name = field.name.as_str(self.syntax).to_owned();
                    case_field_names.push_field(field_name.clone());
                    payload_fields.push(RecordField {
                        id: field_id,
                        identity: field_name,
                        value_type,
                        byte_predicates: ByteSequencePredicateSet::EMPTY,
                    });
                }

                case_names.push(case_name.clone());
                case_field_names.finish_case();
                cases.push(CaseType {
                    id: case_id,
                    identity: case_name,
                    fields: payload_fields,
                });
            }

            Ok((
                StorageShape::Sum(cases),
                Vec::new(),
                case_names,
                case_field_names,
            ))
        } else {
            let mut fields = Vec::new();
            let mut field_names = Vec::new();

            for member in members {
                let DataMember::Field(field) = member else {
                    continue;
                };
                if field.relevance == language_core::BindingRelevance::Erased {
                    erased.push(self.erased_scalar_field(
                        machine_id,
                        field.name.as_str(self.syntax).to_owned(),
                        field.type_reference,
                        type_args,
                        None,
                        fields.len() + erased.len(),
                    )?);
                    continue;
                }
                let field_type_id =
                    self.type_reference_type(field.type_reference)
                        .ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("record field missing TypeId in TypedSideTable"),
                            )
                        })?;
                let lowered_value = self
                    .lower_type_for_reference(
                        machine_id,
                        field.type_reference,
                        field_type_id,
                        type_args,
                    )?
                    .ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("unit field in data record"),
                        )
                    })?;
                let value_type = self.stored_field_type(
                    machine_id,
                    field.type_reference,
                    field_type_id,
                    lowered_value,
                )?;
                let field_id = self.allocate_field_id();
                let field_name = field.name.as_str(self.syntax).to_owned();
                field_names.push(field_name.clone());
                fields.push(RecordField {
                    id: field_id,
                    identity: field_name,
                    value_type,
                    byte_predicates: ByteSequencePredicateSet::EMPTY,
                });
            }

            Ok((
                StorageShape::Record(fields),
                field_names,
                Vec::new(),
                CaseFieldNames::new(),
            ))
        }
    }

    fn stored_field_type(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        field_type: TypeId,
        lowered: ValueType,
    ) -> Checked<ValueType> {
        let Some(access) = self.reference_access(field_type) else {
            return Ok(lowered);
        };
        // The type pool groups both exclusive modes together. Keep the
        // declared permission when materializing a reference descriptor.
        let access = match self.syntax.type_references.type_reference(reference) {
            syntax_trees::types::TypeReferenceNode::Reference { access, .. } => *access,
            _ => access,
        };
        let descriptor = self.intern_reference_record(
            machine,
            lowered,
            crate::lower::places::borrowed_access(access),
        )?;
        Ok(ValueType::record(descriptor))
    }

    /// Returns reference access if `type_id` is a `TypeKind::Reference` (and not a slice
    /// view whose access is carried directly on `StorageShape::ByteSequence`/`ElementView`).
    pub(crate) fn reference_access(
        &self,
        type_id: TypeId,
    ) -> Option<language_core::ReferenceAccess> {
        let row = self.typed.type_pool.row(type_id)?;
        if row.kind != TypeKind::Reference {
            return None;
        }
        if let Some(inner_type_id) = TypeId::new(row.data_first)
            && let Some(inner_row) = self.typed.type_pool.row(inner_type_id)
            && inner_row.kind == TypeKind::Slice
        {
            return None;
        }
        if row.data_second == typed_trees::side_table::REFERENCE_ACCESS_MUTABLE {
            Some(language_core::ReferenceAccess::Mutable)
        } else {
            Some(language_core::ReferenceAccess::Shared)
        }
    }

    /// Returns reference access if `type_id` is a `TypeKind::Reference` to a `TypeKind::Slice`.
    pub(crate) fn slice_reference_access(
        &self,
        type_id: TypeId,
    ) -> Option<language_core::ReferenceAccess> {
        let row = self.typed.type_pool.row(type_id)?;
        if row.kind != TypeKind::Reference {
            return None;
        }
        let inner_type_id = TypeId::new(row.data_first)?;
        let inner_row = self.typed.type_pool.row(inner_type_id)?;
        if inner_row.kind != TypeKind::Slice {
            return None;
        }
        if row.data_second == typed_trees::side_table::REFERENCE_ACCESS_MUTABLE {
            Some(language_core::ReferenceAccess::Mutable)
        } else {
            Some(language_core::ReferenceAccess::Shared)
        }
    }

    pub(crate) fn parameter_carrier_type(&self, concrete_type_id: TypeId) -> TypeId {
        if self.slice_reference_access(concrete_type_id)
            == Some(language_core::ReferenceAccess::Mutable)
            && let Some(ref_row) = self.typed.type_pool.row(concrete_type_id)
            && let Some(inner_slice_id) = TypeId::new(ref_row.data_first)
        {
            inner_slice_id
        } else {
            concrete_type_id
        }
    }

    pub(crate) fn borrowed_parameter_info(
        &self,
        type_id: TypeId,
    ) -> Option<(language_core::ReferenceAccess, BorrowedReferent)> {
        self.reference_access(type_id)
            .map(|access| (access, BorrowedReferent::Value))
            .or_else(|| {
                self.slice_reference_access(type_id)
                    .map(|access| (access, BorrowedReferent::Slice))
            })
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
    outer.push(&[10, 20]);
    outer.push(&[30, 40, 50]);
    let saved = outer.pop_frame_span().unwrap();
    assert_eq!(outer.slice(saved), &[30, 40, 50]);
    // Nested push/pop while `saved` is masked must leave `saved` intact.
    outer.push(&[60, 70, 80, 90, 100, 110, 120, 130, 140]);
    let inner = outer.pop_frame_span().unwrap();
    assert_eq!(
        outer.slice(inner),
        &[60, 70, 80, 90, 100, 110, 120, 130, 140]
    );
    outer.restore_frame_span(inner);
    outer.pop();
    assert_eq!(outer.slice(saved), &[30, 40, 50]);
    outer.restore_frame_span(saved);
    outer.pop();
    let base = outer.pop_frame_span().unwrap();
    assert_eq!(outer.slice(base), &[10, 20]);
    outer.restore_frame_span(base);
    outer.pop();
    assert!(outer.spans.is_empty());
    assert!(outer.values.is_empty());
}
