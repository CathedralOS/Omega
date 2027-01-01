// Pre-indexed Stage 05 declaration snapshot for an immutable `BuildPrelude`.
//
// Scope boundary: captures the prelude-prefix outputs of `trait_defaults`,
// `SideTableContext::new` (`member_parameters` and `local_aliases`), Pass 1
// (`index_item_tree` over root items and trait defaults), Pass 1b
// (`preregister_builtin_atomic_records` and `indexed::declare`), Pass 2
// (`positivity::check`, proof-only recursive data fixed point, and
// `quotient_contracts::formation`), and `preregister_resident_generic_scalar_applications`.
//
// Soundness invariant: reused only when the appended compilation's root item
// handles, arena prefix lengths, and intrinsic table match the snapshot prefix
// exactly and every appended root item is `Item::Use` or `Item::Machine` (no
// new `Data`, `Trait`, `Conformance`, `Domain`, `Const`, or `TypeAlias`). Any
// mismatch falls back immediately to the full un-snapshotted Pass 1/1b/2 path.

use arena::FlatFnvMap;
use prepared_source::side_table::PreparedSideTable;
use semantic_vocabulary::{AtomicCellType, MachineId, ScalarType};
use source_text::SourceId;
use symbol_resolved_trees::side_table::{IntrinsicDeclaration, ResolvedSideTable, SymbolId};
use syntax_trees::item::{Item, ItemHandle, StateSignatureHandle, TypeParameter};
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_check_tables::program::BuildRequestOperation;
use typed_trees::side_table::TypedSideTable;

use super::context::{MachineSource, SideTableContext, TraitDefault, trait_defaults};
use super::declarations::{
    collect_prelude_array_extent_machine_symbols, collect_prelude_non_scalar_math_defs,
    data_references_any_symbol, index_item_tree, is_directly_recursive_proof_data,
    positivity_check_prelude, preregister_builtin_atomic_in_type_ref,
};
use crate::read::families::FamilyRecord;

use std::sync::Arc;

/// Pre-indexed metadata for one non-generic method of an immutable prelude boundary trait.
pub(super) struct PreludeBoundaryTraitMethod {
    pub(super) sig_handle: StateSignatureHandle,
    pub(super) member_symbol: Option<SymbolId>,
    pub(super) is_generic_method: bool,
    pub(super) mentions_trait_type_params: bool,
    pub(super) installed_selection: bool,
    pub(super) installed_protocol: Option<terminal_check_tables::program::BuildProtocolOperation>,
    pub(super) installed_request: Option<(SymbolId, BuildRequestOperation)>,
}

/// Pre-indexed metadata for one boundary `Item::Trait` in the immutable Build prelude.
pub(super) struct PreludeBoundaryTrait {
    pub(super) handle: ItemHandle,
    pub(super) owner_symbol: Option<SymbolId>,
    pub(super) source_id: SourceId,
    pub(super) has_overloads: bool,
    pub(super) is_generic_trait: bool,
    pub(super) methods: Arc<[PreludeBoundaryTraitMethod]>,
}

/// Immutable Stage 05 Pass 1 / 1b / 2 declaration snapshot for one `BuildPrelude`.
pub struct BuildPreludeDeclarations {
    prefix_root_handles: Arc<[ItemHandle]>,
    prefix_item_count: usize,
    prefix_type_ref_count: usize,
    prefix_expression_count: usize,
    prefix_intrinsics: Arc<[(SymbolId, IntrinsicDeclaration)]>,
    pub(super) defaults: Arc<[TraitDefault]>,
    pub(super) member_parameters: Arc<[((usize, usize, usize), arena::HandleSpan<TypeParameter>)]>,
    pub(super) local_alias_items: Arc<[ItemHandle]>,
    pub(super) domain_root_items: Arc<[ItemHandle]>,
    pub(super) prelude_boundary_traits: Arc<[PreludeBoundaryTrait]>,
    pub(super) symbol_item_map: FlatFnvMap<u32, ItemHandle>,
    pub(super) conformance_member_map: FlatFnvMap<u32, (ItemHandle, usize)>,
    pub(super) enclosing_parameter_map: FlatFnvMap<usize, arena::HandleSpan<TypeParameter>>,
    pub(super) trait_by_state_signature_map: FlatFnvMap<(u32, u32), ItemHandle>,
    pub(super) root_machine_by_source_name_map: FlatFnvMap<(u32, u64), ItemHandle>,
    pub(super) domain_bindings: Arc<[(u32, ItemHandle)]>,
    pub(super) callable_signature_bindings: Arc<[(u32, StateSignatureHandle)]>,
    pub(super) prefix_root_data_items: Arc<[(u32, ItemHandle)]>,
    pub(super) default_data_items: Arc<[(u32, ItemHandle)]>,
    pub(super) prefix_root_machine_sources: Arc<[(u32, MachineSource)]>,
    pub(super) default_machine_sources: Arc<[(u32, MachineSource)]>,
    pub(super) prefix_root_boundary_items: Arc<[(u32, ItemHandle)]>,
    pub(super) default_boundary_items: Arc<[(u32, ItemHandle)]>,
    pub(super) prefix_root_nested_in_conformance: Arc<[ItemHandle]>,
    pub(super) default_nested_in_conformance: Arc<[ItemHandle]>,
    pub(super) atomic_records: Arc<[(u32, Arc<str>, AtomicCellType)]>,
    pub(super) builtin_generic_symbols: Arc<[(u32, super::context::BuiltinGenericSymbolKind)]>,
    pub(super) indexed_records: Arc<[FamilyRecord]>,
    pub(super) indexed_names: Arc<[Arc<str>]>,
    pub(super) skipped_data_symbols: Arc<[u32]>,
    pub(super) resident_generic_candidates: Arc<[(ScalarType, TypeReferenceHandle)]>,
    pub(super) resident_data_field_candidates: Arc<[(ScalarType, TypeReferenceHandle)]>,
    pub(super) resident_mutable_candidates: Arc<[(ScalarType, TypeReferenceHandle)]>,
    pub(super) prefix_math_def_count: usize,
    pub(super) prefix_non_scalar_math_defs: Arc<[u32]>,
    pub(super) prefix_array_extent_symbols: Arc<[SymbolId]>,
    pub(super) prefix_auto_cleanup_symbols: Arc<[u32]>,
    pub(super) prefix_public_operator_sources: Arc<[MachineSource]>,
    pub(super) prefix_private_operator_sources: Arc<[(SourceId, MachineSource)]>,
    pub(super) prelude_source_ids: Arc<[SourceId]>,
    frozen_pass3c: std::sync::RwLock<Vec<FrozenPass3cSnapshot>>,
    frozen_tail_plans: std::sync::RwLock<Vec<FrozenPreludeTailPlan>>,
}

const MAX_FROZEN_PRELUDE_VARIANTS: usize = 16;

#[derive(Clone)]
pub(super) struct InternPreKey {
    pub(super) next_field_id: u32,
    pub(super) next_case_id: u32,
    pub(super) shared_byte_view_record: Option<semantic_vocabulary::StructuralTypeId>,
    pub(super) records: Arc<[crate::body::RecordType]>,
    pub(super) boundaries: Arc<[crate::declare::boundaries::BoundarySource]>,
    pub(super) service_keys: Arc<[super::context::ServiceKey]>,
    pub(super) scalar_applications: Arc<[crate::qualifications::ScalarApplication]>,
    pub(super) nominal: Arc<[crate::qualifications::NominalApplication]>,
    pub(super) data_type_requires_origins:
        Arc<[(semantic_vocabulary::StructuralTypeId, Arc<[Option<usize>]>)]>,
    pub(super) scalar_element_records: Arc<[(ScalarType, semantic_vocabulary::StructuralTypeId)]>,
    pub(super) tuple_records: Arc<[semantic_vocabulary::StructuralTypeId]>,
}

#[derive(Clone)]
pub(super) struct SideTableInternSnapshot {
    pub(super) records:
        arena::IdTable<semantic_vocabulary::StructuralTypeId, crate::body::RecordType>,
    pub(super) record_metadata: arena::IdTable<
        semantic_vocabulary::StructuralTypeId,
        super::context::LoweredRecordMetadata,
    >,
    pub(super) next_field_id: u32,
    pub(super) next_case_id: u32,
    pub(super) type_to_record: FlatFnvMap<u32, semantic_vocabulary::StructuralTypeId>,
    pub(super) data_instances: super::context::DataInstanceTable,
    pub(super) scalar_element_records: Arc<[(ScalarType, semantic_vocabulary::StructuralTypeId)]>,
    pub(super) reference_records: [arena::IdTable<
        semantic_vocabulary::StructuralTypeId,
        Option<semantic_vocabulary::StructuralTypeId>,
    >; 4],
    pub(super) derived_records: super::context::DerivedRecordIndex,
    pub(super) tuple_records: Arc<[semantic_vocabulary::StructuralTypeId]>,
    pub(super) shared_byte_view_record: Option<semantic_vocabulary::StructuralTypeId>,
    pub(super) symbol_to_record: FlatFnvMap<u32, Option<semantic_vocabulary::StructuralTypeId>>,
    pub(super) scalar_applications: Arc<[crate::qualifications::ScalarApplication]>,
    pub(super) nominal: Arc<[crate::qualifications::NominalApplication]>,
    pub(super) nominal_indices: super::context::NominalIndexTable,
    pub(super) data_type_requires_origins:
        Arc<[(semantic_vocabulary::StructuralTypeId, Arc<[Option<usize>]>)]>,
    pub(super) pending_cleanups: Arc<[super::context::PendingRecordCleanup]>,
    pub(super) issued_domains: Arc<[(crate::body::DomainInstance, Option<crate::body::ValueType>)]>,
    pub(super) generic_access_domains: Arc<
        [(
            u32,
            Arc<[super::context::CanonicalGenericArg]>,
            Arc<str>,
            Arc<[Arc<str>]>,
        )],
    >,
    pub(super) trait_records: Arc<[(semantic_vocabulary::StructuralTypeId, SymbolId, Arc<str>)]>,
    pub(super) service_keys: Arc<[super::context::ServiceKey]>,
    pub(super) service_aliases: Arc<[(SymbolId, semantic_vocabulary::ServiceId)]>,
    pub(super) layout_observations: Arc<[super::context::ScalarAppEntry]>,
    pub(super) qualified_record_bases: Arc<
        [(
            semantic_vocabulary::StructuralTypeId,
            semantic_vocabulary::StructuralTypeId,
        )],
    >,
    pub(super) boundaries: crate::declare::boundaries::BoundaryNamespace,
    pub(super) disambiguated_boundaries: Arc<[(semantic_vocabulary::BoundaryMachineId, Arc<str>)]>,
    pub(super) build_requests: Arc<
        [(
            semantic_vocabulary::BoundaryMachineId,
            SymbolId,
            BuildRequestOperation,
        )],
    >,
    pub(super) build_protocols: Arc<
        [(
            semantic_vocabulary::BoundaryMachineId,
            terminal_check_tables::program::BuildProtocolOperation,
        )],
    >,
    pub(super) description_boundaries: Arc<
        [(
            language_core::build_operations::BuildOperation,
            semantic_vocabulary::BoundaryMachineId,
        )],
    >,
    pub(super) boundary_requires_ranges: FlatFnvMap<u64, (u32, u32)>,
    pub(super) boundary_requires: Arc<[super::context::BoundaryRequireItem]>,
    pub(super) boundary_display_names: Arc<[(semantic_vocabulary::BoundaryMachineId, Arc<str>)]>,
    pub(super) lowered_requirements: Arc<[super::LoweredRequirement]>,
    pub(super) selected_generic_members: Arc<[SymbolId]>,
    pub(super) symbol_to_boundary: FlatFnvMap<u32, semantic_vocabulary::BoundaryMachineId>,
    pub(super) application_to_boundary: FlatFnvMap<u32, semantic_vocabulary::BoundaryMachineId>,
    pub(super) boundary_groups: Arc<[(semantic_vocabulary::BoundaryMachineId, SymbolId)]>,
    pub(super) boundary_group_by_id: FlatFnvMap<u64, SymbolId>,
}

#[derive(PartialEq, Eq)]
pub(super) struct Pass3cFrozenKey {
    pub(super) address_type: semantic_vocabulary::IntegerType,
    pub(super) publication: terminal_codec::TerminalPublication,
    pub(super) has_multiple_sources: bool,
    pub(super) declaration_roots: bool,
    pub(super) selected_methods: Arc<
        [(
            usize,
            usize,
            bool,
            Option<language_core::build_operations::BuildOperation>,
        )],
    >,
    pub(super) skipped_generic_members: Arc<[SymbolId]>,
}

struct FrozenPass3cSnapshot {
    key: Pass3cFrozenKey,
    pre: InternPreKey,
    post: SideTableInternSnapshot,
}

#[derive(Clone)]
pub(super) struct TailBindingSnapshot {
    pub(super) plans: Arc<[super::context::LoweredMachinePlan]>,
    pub(super) plan_spec_keys: Arc<[Option<(u32, Arc<[u32]>)>]>,
    pub(super) all_spec_keys: Arc<[((u32, Arc<[u32]>), MachineId)]>,
    pub(super) symbol_bindings: Arc<[(u32, MachineId)]>,
    pub(super) conformance_bindings: Arc<[(u32, MachineId)]>,
    pub(super) item_to_machine: Arc<[(ItemHandle, MachineId)]>,
    pub(super) operator_plans: Arc<[(language_core::OperatorSpelling, usize)]>,
    pub(super) trait_issuer_plans: Arc<[usize]>,
    pub(super) exact_shifts: Arc<
        [(
            prepared_source::side_table::SpecId,
            crate::body::Strict,
            [crate::body::ValueType; 2],
        )],
    >,
    pub(super) erased_private_machines: Arc<[u32]>,
    pub(super) contract_texts: Arc<[(MachineId, bool, crate::ClauseText)]>,
}

#[derive(PartialEq, Eq, Clone)]
pub(super) struct TailPlanKey {
    pub(super) address_type: semantic_vocabulary::IntegerType,
    pub(super) publication: terminal_codec::TerminalPublication,
    pub(super) first_machine_id: MachineId,
    pub(super) tail_specs: Arc<[(u32, Arc<[u32]>)]>,
    pub(super) extent_symbols: Arc<[SymbolId]>,
    pub(super) has_multiple_sources: bool,
}

pub(crate) struct FrozenPreludeTail {
    pub(crate) first_machine_id: MachineId,
    pub(crate) last_machine_id: MachineId,
    pub(crate) names: Arc<[crate::MachineNames]>,
    pub(crate) calls: Arc<[super::SideTableCallSite]>,
    pub(crate) elaboration: Arc<chi_internal::handoff::FrozenTailElaboration>,
}

struct FrozenPreludeTailPlan {
    key: TailPlanKey,
    pre: InternPreKey,
    post: SideTableInternSnapshot,
    bindings: TailBindingSnapshot,
    signatures: Arc<[crate::body::Signature]>,
    tail: Arc<FrozenPreludeTail>,
}

pub struct PendingTailPlanRecord {
    pub(super) key: TailPlanKey,
    pub(super) pre: InternPreKey,
    pub(super) post: SideTableInternSnapshot,
    pub(super) bindings: TailBindingSnapshot,
    pub(super) signatures: Arc<[crate::body::Signature]>,
    pub(super) first_machine_id: MachineId,
    pub(super) last_machine_id: MachineId,
}

impl BuildPreludeDeclarations {
    /// Pre-indexes an immutable Build prelude prefix for Stage 05 reuse.
    /// Returns `None` if any upstream table is invalid or any Pass 1b/2 check
    /// refuses so the caller fails closed to the full path.
    pub fn prepare(
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        typed: &TypedSideTable,
    ) -> Option<Self> {
        if !resolved.is_ok() || !typed.is_ok() {
            return None;
        }
        let empty_prepared = PreparedSideTable::default();
        let defaults = trait_defaults(syntax, dense_index, resolved, typed);
        let mut context =
            SideTableContext::new(syntax, dense_index, resolved, typed, &empty_prepared);
        context.defaults = &defaults;

        let prefix_root_handles = syntax.root_item_handles().to_vec();
        let prefix_item_count = syntax.items.item_count();
        let prefix_type_ref_count = dense_index.type_references.len();
        let prefix_expression_count = dense_index.expressions.len();
        let prefix_intrinsics = resolved.intrinsics.clone();

        let mut local_alias_items = Vec::new();
        let mut domain_root_items = Vec::new();
        let mut trait_root_items = Vec::new();
        for &item_handle in &prefix_root_handles {
            match syntax.items.item(item_handle) {
                Item::TypeAlias(alias) if alias.type_parameters.is_empty() => {
                    let target = if alias.expansion.is_valid() {
                        alias.expansion
                    } else {
                        alias.authored_expansion
                    };
                    if target.is_valid() {
                        local_alias_items.push(item_handle);
                    }
                }
                Item::Domain(_) => domain_root_items.push(item_handle),
                Item::Trait(_) => trait_root_items.push(item_handle),
                Item::Conformance(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::TypeAlias(_) => {}
            }
        }

        let mut prefix_root_data_items = Vec::new();
        let mut prefix_root_machine_sources = Vec::new();
        let mut prefix_root_boundary_items = Vec::new();
        let mut prefix_root_nested_in_conformance = Vec::new();
        for &item_handle in &prefix_root_handles {
            context.bind_root_machine(item_handle);
            index_item_tree(
                &mut context,
                item_handle,
                None,
                false,
                &mut prefix_root_data_items,
                &mut prefix_root_machine_sources,
                &mut prefix_root_boundary_items,
                &mut prefix_root_nested_in_conformance,
            );
        }

        let mut default_data_items = Vec::new();
        let mut default_machine_sources = Vec::new();
        let mut default_boundary_items = Vec::new();
        let mut default_nested_in_conformance = Vec::new();
        for default in &defaults {
            if let Some(source) = context.machine_source_for_symbol(default.symbol) {
                default_machine_sources.push((default.symbol, source));
                for nested in default.machine.nested_machines.handles() {
                    index_item_tree(
                        &mut context,
                        nested,
                        Some(default.machine.type_parameters),
                        true,
                        &mut default_data_items,
                        &mut default_machine_sources,
                        &mut default_boundary_items,
                        &mut default_nested_in_conformance,
                    );
                }
            }
        }

        // Pass 1b: builtin atomic shorthand records + intrinsic symbols + value-indexed data.
        let mut atomic_records = Vec::new();
        for (_, type_ref) in dense_index.type_references.handles() {
            if let Some((symbol_id, name, cell)) =
                preregister_builtin_atomic_in_type_ref(&mut context, type_ref)
            {
                atomic_records.push((symbol_id, std::sync::Arc::from(name), cell));
            }
        }
        for &(owner, kind) in &resolved.intrinsics {
            match kind {
                IntrinsicDeclaration::Atomic => {
                    context.register_builtin_atomic_generic_symbol(owner.raw());
                }
                IntrinsicDeclaration::Unsigned => {
                    context.register_builtin_unsigned_width_symbol(owner.raw());
                }
                IntrinsicDeclaration::Signed => {
                    context.register_builtin_signed_width_symbol(owner.raw());
                }
                IntrinsicDeclaration::BuildFacet(_)
                | IntrinsicDeclaration::BuildFacetMethod(_)
                | IntrinsicDeclaration::CompositionMode
                | IntrinsicDeclaration::TypeWitness
                | IntrinsicDeclaration::Strict
                | IntrinsicDeclaration::Binary32
                | IntrinsicDeclaration::Binary64
                | IntrinsicDeclaration::Old
                | IntrinsicDeclaration::IntegerBounds
                | IntrinsicDeclaration::IntegerCarrier
                | IntrinsicDeclaration::FixedWidthInteger
                | IntrinsicDeclaration::IntegerQuotient
                | IntrinsicDeclaration::IntegerRemainder
                | IntrinsicDeclaration::Wrapping
                | IntrinsicDeclaration::Saturating
                | IntrinsicDeclaration::Trapping
                | IntrinsicDeclaration::MathematicalInteger
                | IntrinsicDeclaration::Natural
                | IntrinsicDeclaration::NaturalZero
                | IntrinsicDeclaration::NaturalSuccessor
                | IntrinsicDeclaration::FloatMeaning
                | IntrinsicDeclaration::FloatClass
                | IntrinsicDeclaration::FloatProjection32
                | IntrinsicDeclaration::FloatProjection64
                | IntrinsicDeclaration::FloatSemantics
                | IntrinsicDeclaration::FloatComparison
                | IntrinsicDeclaration::Proposition
                | IntrinsicDeclaration::UniverseLevel
                | IntrinsicDeclaration::Identity
                | IntrinsicDeclaration::ProofEmpty
                | IntrinsicDeclaration::ProofAbsurd
                | IntrinsicDeclaration::ProofBoxIntro
                | IntrinsicDeclaration::ProofUnbox
                | IntrinsicDeclaration::ProofOpenBox
                | IntrinsicDeclaration::ProofSquashIntro
                | IntrinsicDeclaration::ProofOpenSquash
                | IntrinsicDeclaration::ProofReflexivity
                | IntrinsicDeclaration::ProofEliminateIdentity
                | IntrinsicDeclaration::ProofMaximumLevel
                | IntrinsicDeclaration::Boolean
                | IntrinsicDeclaration::Accessor
                | IntrinsicDeclaration::LayoutStorage
                | IntrinsicDeclaration::CodeLayout
                | IntrinsicDeclaration::CodeLayoutRecord
                | IntrinsicDeclaration::Predicate
                | IntrinsicDeclaration::Snapshot
                | IntrinsicDeclaration::Remainder
                | IntrinsicDeclaration::Embed
                | IntrinsicDeclaration::AddressBound
                | IntrinsicDeclaration::Extent
                | IntrinsicDeclaration::Address
                | IntrinsicDeclaration::Reflection
                | IntrinsicDeclaration::InspectRecordFields
                | IntrinsicDeclaration::VisitRuntimeFields
                | IntrinsicDeclaration::VisitRuntimeFieldsMut
                | IntrinsicDeclaration::VisitActiveFields
                | IntrinsicDeclaration::VisitActiveFieldsMut
                | IntrinsicDeclaration::FieldInfo
                | IntrinsicDeclaration::CaseInfo
                | IntrinsicDeclaration::AtomicFence
                | IntrinsicDeclaration::AtomicOutcome(_)
                | IntrinsicDeclaration::Quantity
                | IntrinsicDeclaration::IntervalSet
                | IntrinsicDeclaration::MachineControl
                | IntrinsicDeclaration::Resident
                | IntrinsicDeclaration::EachQuantity
                | IntrinsicDeclaration::Each
                | IntrinsicDeclaration::EachAt
                | IntrinsicDeclaration::SparseEach
                | IntrinsicDeclaration::SparseEachAt
                | IntrinsicDeclaration::ActivationClaim
                | IntrinsicDeclaration::BorrowingOpaqueActivation
                | IntrinsicDeclaration::IsMere
                | IntrinsicDeclaration::MereEquivalence
                | IntrinsicDeclaration::QuotientLift
                | IntrinsicDeclaration::UnsafeAtom(_)
                | IntrinsicDeclaration::BuildPlan
                | IntrinsicDeclaration::AssemblyMachineControl
                | IntrinsicDeclaration::AssemblyPortIo
                | IntrinsicDeclaration::AssemblyInterruptControl
                | IntrinsicDeclaration::CryptoRound(_)
                | IntrinsicDeclaration::Secrecy
                | IntrinsicDeclaration::Classified
                | IntrinsicDeclaration::SecretAlias
                | IntrinsicDeclaration::SecretSelect
                | IntrinsicDeclaration::SecretDeclassify
                | IntrinsicDeclaration::DeclassificationService => {}
            }
        }

        let bootstrap_machine = MachineId::new(1)?;
        let mut all_data_items =
            Vec::with_capacity(prefix_root_data_items.len() + default_data_items.len());
        all_data_items.extend_from_slice(&prefix_root_data_items);
        all_data_items.extend_from_slice(&default_data_items);
        for &(symbol, handle) in &all_data_items {
            if let Item::Data(data) = syntax.items.item(handle) {
                super::indexed::declare(&mut context, bootstrap_machine, symbol, data).ok()?;
            }
        }

        // Pass 2: proof-only recursive inductive data fixed point + quotient formation checks.
        let mut skipped_data_symbols: Vec<u32> = Vec::new();
        for &(symbol_id, item_handle) in &all_data_items {
            let Item::Data(definition) = syntax.items.item(item_handle) else {
                continue;
            };
            let recursive_result =
                positivity_check_prelude(&context, bootstrap_machine, symbol_id, definition)
                    .ok()?;
            if !definition.type_parameters.is_empty() {
                continue;
            }
            let has_universe_witness_field = syntax
                .items
                .data_members(definition.members)
                .iter()
                .any(|member| {
                    let syntax_trees::item::DataMember::Field(field) = member else {
                        return false;
                    };
                    context
                        .type_reference_type(field.type_reference)
                        .and_then(|ty| context.typed.type_pool.row(ty))
                        .is_some_and(|row| {
                            row.kind == typed_trees::side_table::TypeKind::GenericInstance
                                && matches!(
                                    context.resolved.intrinsic(row.data_first),
                                    Some(IntrinsicDeclaration::TypeWitness)
                                )
                        })
                });
            if recursive_result
                || is_directly_recursive_proof_data(&context, symbol_id, definition)
                || has_universe_witness_field
            {
                skipped_data_symbols.push(symbol_id);
            }
        }
        loop {
            let before = skipped_data_symbols.len();
            for &(symbol_id, item_handle) in &all_data_items {
                if skipped_data_symbols.contains(&symbol_id) {
                    continue;
                }
                let Item::Data(definition) = syntax.items.item(item_handle) else {
                    continue;
                };
                if !definition.type_parameters.is_empty() {
                    continue;
                }
                if data_references_any_symbol(&context, definition, &skipped_data_symbols) {
                    skipped_data_symbols.push(symbol_id);
                }
            }
            if skipped_data_symbols.len() == before {
                break;
            }
        }
        for &(symbol_id, item_handle) in &all_data_items {
            let Item::Data(definition) = syntax.items.item(item_handle) else {
                continue;
            };
            if let Some(quotient) = &definition.quotient {
                super::structural_laws::quotient_contracts::formation(
                    &context,
                    bootstrap_machine,
                    symbol_id,
                    definition,
                    quotient,
                    &skipped_data_symbols,
                )
                .ok()?;
            }
        }

        let (
            resident_generic_candidates,
            resident_data_field_candidates,
            resident_mutable_candidates,
        ) = context.collect_resident_generic_scalar_candidates(0, 0, 0);

        // Pre-sort `local_alias_items` by `(source_id, name)` so `from_prelude_snapshot`
        // builds `local_aliases` already sorted without re-sorting on every activation.
        local_alias_items.sort_by_key(|&handle| match syntax.items.item(handle) {
            Item::TypeAlias(alias) => (
                alias.name.source_span().source_id.0,
                alias.name.as_str(syntax),
            ),
            _ => (0, ""),
        });

        // Pre-index all prelude boundary traits and their installed Build protocol /
        // BuildRequestOperations descriptors once so Pass 3c never linearly scans
        // `resolved.call_routes` or `resolved.build_prelude_members` per dep build.
        let mut prelude_boundary_traits = Vec::new();
        for &item_handle in &trait_root_items {
            let Item::Trait(trait_def) = syntax.items.item(item_handle) else {
                continue;
            };
            if !trait_def.is_boundary {
                continue;
            }
            let trait_name = trait_def.name.as_str(syntax);
            let owner_symbol = resolved.item_symbol(dense_index, item_handle);
            let source_id = trait_def.name.source_span().source_id;
            let trait_parameters = syntax.items.type_parameters(trait_def.type_parameters);
            let is_generic_trait = !trait_parameters.is_empty();
            let signature_handles = syntax.items.state_signatures(trait_def.machines);
            let has_overloads = signature_handles.len() > 1 && {
                let mut names: Vec<&str> = signature_handles
                    .iter()
                    .map(|&handle| syntax.items.state_signature(handle).name.as_str(syntax))
                    .collect();
                names.sort_unstable();
                names.windows(2).any(|pair| pair[0] == pair[1])
            };
            let mut methods = Vec::with_capacity(signature_handles.len());
            for &sig_handle in signature_handles {
                let state_signature = syntax.items.state_signature(sig_handle);
                let is_generic_method = !state_signature.type_parameters.is_empty();
                let mentions_trait_type_params = is_generic_trait
                    && super::declarations::state_signature_mentions_type_params_prelude(
                        syntax,
                        state_signature,
                        trait_parameters,
                    );
                let method_name = state_signature.name.as_str(syntax);
                let member_symbol = resolved.boundary_member(sig_handle);
                let installed_selection = trait_name
                    == language_core::build_protocol::SELECTION_PROTOCOL
                    && resolved
                        .build_prelude_members
                        .iter()
                        .any(|&(signature, _)| signature == sig_handle);
                let is_build_prelude_member = resolved
                    .build_prelude_members
                    .iter()
                    .any(|&(signature, _)| signature == sig_handle);
                let installed_protocol = if is_build_prelude_member {
                    terminal_check_tables::program::BuildProtocolOperation::installed(
                        trait_name,
                        method_name,
                    )
                } else {
                    None
                };
                let installed_request = if trait_name == "BuildRequestOperations"
                    && let Some(&(_, symbol)) = resolved
                        .build_prelude_members
                        .iter()
                        .find(|(signature, _)| *signature == sig_handle)
                {
                    let operation = super::build_ops::request_operation(method_name)?;
                    Some((symbol, operation))
                } else {
                    None
                };
                methods.push(PreludeBoundaryTraitMethod {
                    sig_handle,
                    member_symbol,
                    is_generic_method,
                    mentions_trait_type_params,
                    installed_selection,
                    installed_protocol,
                    installed_request,
                });
            }
            prelude_boundary_traits.push(PreludeBoundaryTrait {
                handle: item_handle,
                owner_symbol,
                source_id,
                has_overloads,
                is_generic_trait,
                methods: Arc::from(methods),
            });
        }

        // Pre-index reachability prelude facts (auto-cleanup symbols, monomorphic
        // operator machines, and distinct prelude SourceIds).
        let mut prefix_auto_cleanup_symbols = Vec::new();
        for &item_handle in &prefix_root_handles {
            let Item::Data(definition) = syntax.items.item(item_handle) else {
                continue;
            };
            let Some(policy) = definition.access_policy.as_deref() else {
                continue;
            };
            let Some(plan) = super::access::policy_plan(&context, policy) else {
                continue;
            };
            let Some(cleanup) = plan.auto_cleanup else {
                continue;
            };
            if let Some((sym, _)) = super::access::callable_symbol(&context, cleanup) {
                prefix_auto_cleanup_symbols.push(sym.raw());
            }
        }
        let mut prefix_public_operator_sources = Vec::new();
        let mut prefix_private_operator_sources = Vec::new();
        let mut prelude_source_ids: Vec<SourceId> = Vec::new();
        for &(_, candidate) in prefix_root_machine_sources
            .iter()
            .chain(default_machine_sources.iter())
        {
            if let Some(decl) = context.machine_decl(candidate) {
                prelude_source_ids.push(decl.name.source_span().source_id);
                if decl.type_parameters.is_empty() && decl.spelling.is_some() {
                    if decl.is_public {
                        prefix_public_operator_sources.push(candidate);
                    } else {
                        prefix_private_operator_sources
                            .push((decl.name.source_span().source_id, candidate));
                    }
                }
            }
        }
        for &item_handle in &prefix_root_handles {
            let sid = match syntax.items.item(item_handle) {
                Item::Data(data) => Some(data.name.source_span().source_id),
                Item::Trait(trait_def) => Some(trait_def.name.source_span().source_id),
                Item::Machine(machine) => Some(machine.name.source_span().source_id),
                Item::Domain(domain) => Some(domain.name.source_span().source_id),
                _ => None,
            };
            if let Some(sid) = sid {
                prelude_source_ids.push(sid);
            }
        }
        prelude_source_ids.sort_unstable_by_key(|sid| sid.0);
        prelude_source_ids.dedup();

        let domain_bindings: Vec<(u32, ItemHandle)> = context
            .domain_items
            .iter()
            .map(|&(symbol_id, _, handle)| (symbol_id, handle))
            .collect();
        let callable_signature_bindings = context.export_callable_signature_bindings();
        let member_parameters = context.member_parameters.to_vec();
        let builtin_generic_symbols = context.export_builtin_generic_symbols();
        let indexed_records = context.indexed.records.clone();
        let indexed_names = context.indexed.names.clone();
        let prefix_math_def_count = resolved.mathematical_definitions.len();
        let prefix_non_scalar_math_defs = collect_prelude_non_scalar_math_defs(&context);
        let prefix_array_extent_symbols = collect_prelude_array_extent_machine_symbols(&context);
        let symbol_item_map = context.take_symbol_item_map();
        let conformance_member_map = context.take_conformance_member_map();
        let enclosing_parameter_map = context.take_enclosing_parameter_map();
        let trait_by_state_signature_map = context.take_trait_by_state_signature_map();
        let root_machine_by_source_name_map = context.take_root_machine_by_source_name_map();

        drop(context);

        Some(Self {
            prefix_root_handles: Arc::from(prefix_root_handles),
            prefix_item_count,
            prefix_type_ref_count,
            prefix_expression_count,
            prefix_intrinsics: Arc::from(prefix_intrinsics),
            defaults: Arc::from(defaults),
            member_parameters: Arc::from(member_parameters),
            local_alias_items: Arc::from(local_alias_items),
            domain_root_items: Arc::from(domain_root_items),
            prelude_boundary_traits: Arc::from(prelude_boundary_traits),
            symbol_item_map,
            conformance_member_map,
            enclosing_parameter_map,
            trait_by_state_signature_map,
            root_machine_by_source_name_map,
            domain_bindings: Arc::from(domain_bindings),
            callable_signature_bindings: Arc::from(callable_signature_bindings),
            prefix_root_data_items: Arc::from(prefix_root_data_items),
            default_data_items: Arc::from(default_data_items),
            prefix_root_machine_sources: Arc::from(prefix_root_machine_sources),
            default_machine_sources: Arc::from(default_machine_sources),
            prefix_root_boundary_items: Arc::from(prefix_root_boundary_items),
            default_boundary_items: Arc::from(default_boundary_items),
            prefix_root_nested_in_conformance: Arc::from(prefix_root_nested_in_conformance),
            default_nested_in_conformance: Arc::from(default_nested_in_conformance),
            atomic_records: Arc::from(atomic_records),
            builtin_generic_symbols: Arc::from(builtin_generic_symbols),
            indexed_records: Arc::from(indexed_records),
            indexed_names: Arc::from(indexed_names),
            skipped_data_symbols: Arc::from(skipped_data_symbols),
            resident_generic_candidates: Arc::from(resident_generic_candidates),
            resident_data_field_candidates: Arc::from(resident_data_field_candidates),
            resident_mutable_candidates: Arc::from(resident_mutable_candidates),
            prefix_math_def_count,
            prefix_non_scalar_math_defs: Arc::from(prefix_non_scalar_math_defs),
            prefix_array_extent_symbols: Arc::from(prefix_array_extent_symbols),
            prefix_auto_cleanup_symbols: Arc::from(prefix_auto_cleanup_symbols),
            prefix_public_operator_sources: Arc::from(prefix_public_operator_sources),
            prefix_private_operator_sources: Arc::from(prefix_private_operator_sources),
            prelude_source_ids: Arc::from(prelude_source_ids),
            frozen_pass3c: std::sync::RwLock::new(Vec::new()),
            frozen_tail_plans: std::sync::RwLock::new(Vec::new()),
        })
    }

    pub(super) fn try_restore_pass3c(
        &self,
        context: &mut SideTableContext<'_>,
        key: &Pass3cFrozenKey,
    ) -> bool {
        let Ok(guard) = self.frozen_pass3c.read() else {
            return false;
        };
        for stored in guard.iter() {
            if stored.key == *key && context.pass3c_pre_state_matches(&stored.pre) {
                context.restore_intern_state(&stored.post);
                return true;
            }
        }
        false
    }

    pub(super) fn record_pass3c(
        &self,
        key: Pass3cFrozenKey,
        pre: InternPreKey,
        post: SideTableInternSnapshot,
    ) {
        let Ok(mut guard) = self.frozen_pass3c.write() else {
            return;
        };
        if guard.len() >= MAX_FROZEN_PRELUDE_VARIANTS {
            return;
        }
        if guard.iter().any(|stored| stored.key == key) {
            return;
        }
        guard.push(FrozenPass3cSnapshot { key, pre, post });
    }

    pub(super) fn try_restore_tail_plan(
        &self,
        context: &mut SideTableContext<'_>,
        signatures: &mut arena::IdTable<MachineId, crate::body::Signature>,
        key: &TailPlanKey,
        live_tail_slots: &[usize],
    ) -> Option<std::sync::Arc<FrozenPreludeTail>> {
        let guard = self.frozen_tail_plans.read().ok()?;
        for stored in guard.iter() {
            if stored.key == *key && context.tail_pre_state_matches(&stored.pre) {
                // Verify every recorded spec key maps cleanly to a live spec slot
                // before mutating `context`.
                if stored.bindings.plan_spec_keys.len() != stored.bindings.plans.len() {
                    continue;
                }
                let live_keys: Vec<(usize, u32, Vec<u32>)> = live_tail_slots
                    .iter()
                    .map(|&slot| {
                        let entry = context.prepared.specs[slot];
                        let arguments = context
                            .prepared
                            .specialization_type_args(
                                prepared_source::side_table::SpecId::from_zero_based(slot),
                            )
                            .to_vec();
                        (slot, entry.declaration_symbol_id, arguments)
                    })
                    .collect();
                let mut resolved_plan_specs = Vec::with_capacity(stored.bindings.plans.len());
                let mut all_resolved = true;
                for spec_key in stored.bindings.plan_spec_keys.iter() {
                    match spec_key {
                        None => resolved_plan_specs.push(None),
                        Some((sym, arguments)) => {
                            if let Some((slot, _, _)) =
                                live_keys.iter().find(|(_, live_sym, live_args)| {
                                    live_sym == sym && live_args.as_slice() == &**arguments
                                })
                            {
                                resolved_plan_specs.push(Some(
                                    prepared_source::side_table::SpecId::from_zero_based(*slot),
                                ));
                            } else {
                                all_resolved = false;
                                break;
                            }
                        }
                    }
                }
                if !all_resolved {
                    continue;
                }
                let mut resolved_extra_specs = Vec::new();
                for ((sym, arguments), machine_id) in stored.bindings.all_spec_keys.iter() {
                    if let Some((slot, _, _)) = live_keys.iter().find(|(_, live_sym, live_args)| {
                        live_sym == sym && live_args.as_slice() == &**arguments
                    }) {
                        resolved_extra_specs.push((
                            prepared_source::side_table::SpecId::from_zero_based(*slot),
                            *machine_id,
                        ));
                    } else {
                        all_resolved = false;
                        break;
                    }
                }
                if !all_resolved {
                    continue;
                }
                context.restore_intern_state(&stored.post);
                context.restore_tail_bindings_resolved(
                    &stored.bindings,
                    &resolved_plan_specs,
                    &resolved_extra_specs,
                );
                for signature in stored.signatures.iter() {
                    signatures.push(signature.clone());
                }
                return Some(Arc::clone(&stored.tail));
            }
        }
        None
    }

    pub fn record_tail_plan(
        &self,
        pending: PendingTailPlanRecord,
        captured: chi_internal::handoff::CapturedFrozenTail,
    ) {
        let chi_internal::handoff::CapturedFrozenTail {
            names,
            calls,
            elaboration,
            ..
        } = captured;
        let Ok(mut guard) = self.frozen_tail_plans.write() else {
            return;
        };
        if guard.len() >= MAX_FROZEN_PRELUDE_VARIANTS {
            return;
        }
        if guard.iter().any(|stored| stored.key == pending.key) {
            return;
        }
        let tail = Arc::new(FrozenPreludeTail {
            first_machine_id: pending.first_machine_id,
            last_machine_id: pending.last_machine_id,
            names: Arc::from(names),
            calls: Arc::from(calls),
            elaboration,
        });
        guard.push(FrozenPreludeTailPlan {
            key: pending.key,
            pre: pending.pre,
            post: pending.post,
            bindings: pending.bindings,
            signatures: pending.signatures,
            tail,
        });
    }

    pub(super) fn prefix_root_count(&self) -> usize {
        self.prefix_root_handles.len()
    }

    pub(super) fn prefix_type_ref_count(&self) -> usize {
        self.prefix_type_ref_count
    }

    pub(super) fn prefix_expression_count(&self) -> usize {
        self.prefix_expression_count
    }

    pub(super) fn prefix_intrinsics_len(&self) -> usize {
        self.prefix_intrinsics.len()
    }

    /// Fail-closed verification that `syntax`, `dense_index`, and `resolved`
    /// extend this prelude prefix strictly by appending `Item::Use` or plain
    /// `Item::Machine` items (without modifying any prelude root, intrinsic, or
    /// arena prefix, and without appending declarations that could alter Pass 1b
    /// or Pass 2).
    pub(super) fn matches_appended_prefix(
        &self,
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
    ) -> bool {
        let root_handles = syntax.root_item_handles();
        let prefix_len = self.prefix_root_handles.len();
        if root_handles.len() < prefix_len
            || root_handles[..prefix_len] != self.prefix_root_handles[..]
            || syntax.items.item_count() < self.prefix_item_count
            || dense_index.type_references.len() < self.prefix_type_ref_count
            || dense_index.expressions.len() < self.prefix_expression_count
            || resolved.intrinsics.len() < self.prefix_intrinsics.len()
            || resolved.intrinsics[..self.prefix_intrinsics.len()] != self.prefix_intrinsics[..]
        {
            return false;
        }
        // Every appended root item must be `Item::Use` or `Item::Machine` with no
        // nested data/trait/conformance/domain/const/alias items.
        for &handle in &root_handles[prefix_len..] {
            match syntax.items.item(handle) {
                Item::Use(_) => {}
                Item::Machine(machine) => {
                    if !machine_tree_only_machines(syntax, machine) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

fn machine_tree_only_machines(syntax: &SyntaxTrees, machine: &syntax_trees::item::Machine) -> bool {
    for nested_handle in machine.nested_machines.handles() {
        let Item::Machine(nested) = syntax.items.item(nested_handle) else {
            return false;
        };
        if !machine_tree_only_machines(syntax, nested) {
            return false;
        }
    }
    true
}

/// Checks whether an appended `TypeReferenceHandle` range contributes any
/// `TypeReferenceNode::Named` builtin atomic shorthands and registers them.
pub(super) fn preregister_appended_builtin_atomics(
    context: &mut SideTableContext<'_>,
    snapshot: &BuildPreludeDeclarations,
) {
    for (symbol_id, name, cell) in snapshot.atomic_records.iter() {
        context.register_preindexed_builtin_atomic_record(*symbol_id, name.as_ref(), *cell);
    }
    for &(symbol_id, kind) in snapshot.builtin_generic_symbols.iter() {
        context.register_builtin_generic_symbol(symbol_id, kind);
    }
    let dense = &context.dense_index.type_references;
    for index in snapshot.prefix_type_ref_count()..dense.len() {
        if let Some(type_ref) = dense.handle_at(index) {
            let _ = preregister_builtin_atomic_in_type_ref(context, type_ref);
        }
    }
    for &(owner, kind) in &context.resolved.intrinsics[snapshot.prefix_intrinsics_len()..] {
        match kind {
            IntrinsicDeclaration::Atomic => {
                context.register_builtin_atomic_generic_symbol(owner.raw());
            }
            IntrinsicDeclaration::Unsigned => {
                context.register_builtin_unsigned_width_symbol(owner.raw());
            }
            IntrinsicDeclaration::Signed => {
                context.register_builtin_signed_width_symbol(owner.raw());
            }
            IntrinsicDeclaration::BuildFacet(_)
            | IntrinsicDeclaration::BuildFacetMethod(_)
            | IntrinsicDeclaration::CompositionMode
            | IntrinsicDeclaration::TypeWitness
            | IntrinsicDeclaration::Strict
            | IntrinsicDeclaration::Binary32
            | IntrinsicDeclaration::Binary64
            | IntrinsicDeclaration::Old
            | IntrinsicDeclaration::IntegerBounds
            | IntrinsicDeclaration::IntegerCarrier
            | IntrinsicDeclaration::FixedWidthInteger
            | IntrinsicDeclaration::IntegerQuotient
            | IntrinsicDeclaration::IntegerRemainder
            | IntrinsicDeclaration::Wrapping
            | IntrinsicDeclaration::Saturating
            | IntrinsicDeclaration::Trapping
            | IntrinsicDeclaration::MathematicalInteger
            | IntrinsicDeclaration::Natural
            | IntrinsicDeclaration::NaturalZero
            | IntrinsicDeclaration::NaturalSuccessor
            | IntrinsicDeclaration::FloatMeaning
            | IntrinsicDeclaration::FloatClass
            | IntrinsicDeclaration::FloatProjection32
            | IntrinsicDeclaration::FloatProjection64
            | IntrinsicDeclaration::FloatSemantics
            | IntrinsicDeclaration::FloatComparison
            | IntrinsicDeclaration::Proposition
            | IntrinsicDeclaration::UniverseLevel
            | IntrinsicDeclaration::Identity
            | IntrinsicDeclaration::ProofEmpty
            | IntrinsicDeclaration::ProofAbsurd
            | IntrinsicDeclaration::ProofBoxIntro
            | IntrinsicDeclaration::ProofUnbox
            | IntrinsicDeclaration::ProofOpenBox
            | IntrinsicDeclaration::ProofSquashIntro
            | IntrinsicDeclaration::ProofOpenSquash
            | IntrinsicDeclaration::ProofReflexivity
            | IntrinsicDeclaration::ProofEliminateIdentity
            | IntrinsicDeclaration::ProofMaximumLevel
            | IntrinsicDeclaration::Boolean
            | IntrinsicDeclaration::Accessor
            | IntrinsicDeclaration::LayoutStorage
            | IntrinsicDeclaration::CodeLayout
            | IntrinsicDeclaration::CodeLayoutRecord
            | IntrinsicDeclaration::Predicate
            | IntrinsicDeclaration::Snapshot
            | IntrinsicDeclaration::Remainder
            | IntrinsicDeclaration::Embed
            | IntrinsicDeclaration::AddressBound
            | IntrinsicDeclaration::Extent
            | IntrinsicDeclaration::Address
            | IntrinsicDeclaration::Reflection
            | IntrinsicDeclaration::InspectRecordFields
            | IntrinsicDeclaration::VisitRuntimeFields
            | IntrinsicDeclaration::VisitRuntimeFieldsMut
            | IntrinsicDeclaration::VisitActiveFields
            | IntrinsicDeclaration::VisitActiveFieldsMut
            | IntrinsicDeclaration::FieldInfo
            | IntrinsicDeclaration::CaseInfo
            | IntrinsicDeclaration::AtomicFence
            | IntrinsicDeclaration::AtomicOutcome(_)
            | IntrinsicDeclaration::Quantity
            | IntrinsicDeclaration::IntervalSet
            | IntrinsicDeclaration::MachineControl
            | IntrinsicDeclaration::Resident
            | IntrinsicDeclaration::EachQuantity
            | IntrinsicDeclaration::Each
            | IntrinsicDeclaration::EachAt
            | IntrinsicDeclaration::SparseEach
            | IntrinsicDeclaration::SparseEachAt
            | IntrinsicDeclaration::ActivationClaim
            | IntrinsicDeclaration::BorrowingOpaqueActivation
            | IntrinsicDeclaration::IsMere
            | IntrinsicDeclaration::MereEquivalence
            | IntrinsicDeclaration::QuotientLift
            | IntrinsicDeclaration::UnsafeAtom(_)
            | IntrinsicDeclaration::BuildPlan
            | IntrinsicDeclaration::AssemblyMachineControl
            | IntrinsicDeclaration::AssemblyPortIo
            | IntrinsicDeclaration::AssemblyInterruptControl
            | IntrinsicDeclaration::CryptoRound(_)
            | IntrinsicDeclaration::Secrecy
            | IntrinsicDeclaration::Classified
            | IntrinsicDeclaration::SecretAlias
            | IntrinsicDeclaration::SecretSelect
            | IntrinsicDeclaration::SecretDeclassify
            | IntrinsicDeclaration::DeclassificationService => {}
        }
    }
}

pub(super) fn collect_appended_resident_candidates(
    context: &SideTableContext<'_>,
    snapshot: &BuildPreludeDeclarations,
    machine_id: MachineId,
) -> Vec<(ScalarType, TypeReferenceHandle)> {
    let _ = machine_id;
    let (appended_generic, appended_data, appended_mutable) = context
        .collect_resident_generic_scalar_candidates(
            snapshot.prefix_type_ref_count(),
            snapshot.prefix_root_count(),
            snapshot.prefix_expression_count(),
        );
    let mut candidates = Vec::with_capacity(
        snapshot.resident_generic_candidates.len()
            + appended_generic.len()
            + snapshot.resident_data_field_candidates.len()
            + appended_data.len()
            + snapshot.resident_mutable_candidates.len()
            + appended_mutable.len(),
    );
    candidates.extend_from_slice(&snapshot.resident_generic_candidates);
    candidates.extend(appended_generic);
    candidates.extend_from_slice(&snapshot.resident_data_field_candidates);
    candidates.extend(appended_data);
    candidates.extend_from_slice(&snapshot.resident_mutable_candidates);
    candidates.extend(appended_mutable);
    candidates
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::HandleSpan;
    use source_text::{SourceId, SourceSpan, Span};
    use syntax_trees::identifier::Identifier;
    use syntax_trees::item::{DataDefinition, DataProperties, Machine};
    use typed_trees::side_table::TypedSideTableCounts;

    fn test_ident(name: &str, source_id: SourceId, offset: usize) -> Identifier {
        Identifier::new(
            name,
            SourceSpan::new(source_id, Span::new(offset, offset + name.len())),
        )
    }

    #[test]
    fn prelude_declarations_matches_appended_machine_and_fails_closed_on_mutations() {
        let mut prelude_syntax = SyntaxTrees::new(SourceId(1));
        let helper = Machine {
            name: test_ident("prelude_helper", SourceId(1), 0),
            ..Machine::default()
        };
        prelude_syntax.push_root_item(Item::Machine(helper));
        let prelude_dense = DenseSyntaxIndex::from_trees(&prelude_syntax);
        let prelude_resolved = ResolvedSideTable::default();
        let prelude_typed = TypedSideTable::from_counts(TypedSideTableCounts {
            item_count: prelude_dense.items.len(),
            expression_count: prelude_dense.expressions.len(),
            statement_count: prelude_dense.statements.len(),
            type_reference_count: prelude_dense.type_references.len(),
            symbol_count: 1,
        });

        let snapshot = BuildPreludeDeclarations::prepare(
            &prelude_syntax,
            &prelude_dense,
            &prelude_resolved,
            &prelude_typed,
        )
        .expect("clean prelude must build declaration snapshot");

        // Positive: appending a plain user machine matches the prefix.
        let mut appended_syntax = prelude_syntax.clone();
        appended_syntax.push_root_item(Item::Machine(Machine {
            name: test_ident("build", SourceId(2), 0),
            ..Machine::default()
        }));
        let appended_dense = DenseSyntaxIndex::from_trees(&appended_syntax);
        assert!(snapshot.matches_appended_prefix(
            &appended_syntax,
            &appended_dense,
            &prelude_resolved,
        ));

        // Negative 1: appending a `data` declaration must fail closed.
        let mut with_data_syntax = prelude_syntax.clone();
        with_data_syntax.push_root_item(Item::Data(DataDefinition {
            name: test_ident("ExtraData", SourceId(2), 0),
            is_public: true,
            supply_mode: Default::default(),
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            generic_instance: None,
            properties: DataProperties {
                multiplicity: language_core::Multiplicity::Unrestricted,
                erased: false,
            },
            quotient: None,
            access_policy: None,
            requires_facts: HandleSpan::empty(),
            members: HandleSpan::empty(),
        }));
        let with_data_dense = DenseSyntaxIndex::from_trees(&with_data_syntax);
        assert!(!snapshot.matches_appended_prefix(
            &with_data_syntax,
            &with_data_dense,
            &prelude_resolved,
        ));

        // Negative 2: mutating the root prefix handle order must fail closed.
        let mut mutated_root = appended_syntax.clone();
        mutated_root.roots.items.swap(0, 1);
        assert!(!snapshot.matches_appended_prefix(
            &mutated_root,
            &appended_dense,
            &prelude_resolved,
        ));

        // Negative 3: shortening or mutating `resolved.intrinsics` prefix must fail closed.
        let mut resolved_with_intrinsic = ResolvedSideTable::default();
        resolved_with_intrinsic
            .intrinsics
            .push((SymbolId::new(1).expect("sym"), IntrinsicDeclaration::Atomic));
        let snapshot_with_intrinsic = BuildPreludeDeclarations::prepare(
            &prelude_syntax,
            &prelude_dense,
            &resolved_with_intrinsic,
            &prelude_typed,
        )
        .expect("prelude with intrinsic must snapshot");
        assert!(!snapshot_with_intrinsic.matches_appended_prefix(
            &appended_syntax,
            &appended_dense,
            &prelude_resolved,
        ));
    }
}
