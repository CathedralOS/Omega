// Common target control-flow graph lowering: turns a checked `AbstractFunction`
// into a `TargetControlGraph` in `lower`. We first validate that every scalar
// value and structural place has a unique definition, build CSR predecessor and
// successor tables (`incoming_offsets`/`incoming_targets`, `outgoing_offsets`/`outgoing_targets`),
// and compute the dominator tree. We then walk the dominator tree in DFS order,
// lowering each block's body and terminator while propagating reference
// descriptor storage (`ReferenceStorageMap`, `BorrowedSources`, and
// `retired_reference_roots`) across post-transfer, post-cleanup edges until a
// fixed point.
//
// `LiveDefinitions<'_>` separates dominator-scoped maps (which checkpoint and roll
// back on dominator-tree exit and around each branch arm in `with_edge_scope`,
// avoiding full-map clones per block) from flow-sensitive reference state. When
// the CFG has backedges, `block_deltas` records each dominating block's scoped
// writes so later passes can replay them for children of unchanged blocks
// without re-lowering the parent. Once reference arrivals settle, we attach
// optimization-unit work, effect, and ownership annotations once while
// publishing the final `TargetControlBlock`s.
//
// Scope boundary: this module does not re-run source borrow checking, allocate
// physical registers, or assign stack frame offsets. It trusts checked Terminal
// Psi contracts and carries target-neutral homes, call plans, and reference
// origins forward to selection and ABI realization.
//
// Provenance: unit tests for `DominatingStorageScope` live at the bottom of
// this file (`dominating_storage_scope_tests`).

use super::function_signature::integer_parameters;
use super::scalar::byte_views::{is_immutable_byte_carrier_parameter, is_owned_byte_parameter};
use super::scalar::element_views::is_element_view_parameter;
use super::unit::known_integers::KnownUnitInteger;
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::{DenseIdMap, DenseIdSet, ScopedDenseIdMap, ScopedIdSet};
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{
    AbstractFunction, AbstractFunctionResult, AbstractOperation, AbstractStructuralCallResult,
};
use aggregate_results::block_home;
use arena::IdSet;
use references::{merge_arrivals, merge_borrowed_arrivals};
use semantic_vocabulary::{
    BoundaryMachineId, MachineId, OperationId, PlaceId, StructuralTypeId, ValueId,
};
use std::sync::Arc;
use target::NativeTarget;
use target_operations::{
    BoundarySettlementBinding, ScalarFunctionAbi, TargetControlTerminator, TargetFunction,
    TargetUnitScalarHomeRequirement, TerminalPsiProvenance,
};
use terminal_psi::{StructuralAccess, TerminalAffineCleanupAction};
#[path = "operations/mod.rs"]
mod cf_operations;
pub(crate) use cf_operations::{operations, scalar_sources};
#[path = "calls/mod.rs"]
mod cf_calls;
pub(crate) use cf_calls::{
    borrowed_calls, call_signature, calls, owned_arguments, selected_boundary_calls,
};
#[path = "storage/mod.rs"]
mod cf_storage;
pub(crate) use cf_storage::{
    access_lifecycles, aggregate_borrows, aggregate_results, atomic_access, borrowed_windows,
    byte_concatenation, byte_write, element_view_write, leaf_copy, observations, primitive_storage,
    records,
};
#[path = "references/references.rs"]
pub(crate) mod references;

fn binding_indices(
    bindings: &[abstract_operations::AbstractStructuralBinding],
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
) -> Result<
    std::sync::Arc<[std::sync::Arc<[target_operations::TargetStructuralRuntimeIndex]>]>,
    LoweringError,
> {
    bindings
        .iter()
        .map(|binding| {
            if binding
                .argument
                .path
                .iter()
                .any(|segment| segment.runtime_index().is_some())
            {
                primitive_storage::field_indices(function, types, prepared, live, &binding.argument)
                    .map(Into::into)
            } else {
                Ok(std::sync::Arc::from([]))
            }
        })
        .collect::<Result<Vec<_>, _>>()
        .map(Into::into)
}

#[path = "blocks/dominance/dominance.rs"]
mod dominance;

#[path = "operations/system/interrupt_installation.rs"]
mod interrupt_installation;

#[path = "operations/system/program_image.rs"]
mod program_image;

pub(crate) mod row;

#[path = "operations/system/core_resident.rs"]
mod core_resident;

#[path = "operations/system/core_each.rs"]
mod core_each;

#[path = "operations/system/static_interrupts.rs"]
mod static_interrupts;

#[path = "blocks/structural_case.rs"]
mod structural_case;

#[path = "blocks/terminator/terminator.rs"]
mod terminator;

#[path = "blocks/transfers.rs"]
mod transfers;
use operations::lower_operation;
use row::RowSite;
use target_operations::{TargetControlBlock, TargetControlGraph, TargetScalarBlockParameter};
use terminator::lower_terminator;
pub(crate) use terminator::validate_external_completion_result;

#[derive(Clone)]
pub(crate) struct ReferenceEdgeStorage {
    target: semantic_vocabulary::BlockId, // Successor block that receives this post-transfer edge state.
    borrowed_sources: references::BorrowedSources, // Live origins for non-descriptor borrowed block parameters.
    references: references::ReferenceStorageMap, // Reference-descriptor leaves surviving transfer and cleanup.
    retired_reference_roots: DenseIdSet<PlaceId>, // Owned roots already discarded along this edge.
}

// Dominator-scoped scalar homes undo writes on scope exit instead of cloning
// the full map at every block.
pub(crate) type ScalarHomes = ScopedDenseIdMap<ValueId, TargetUnitScalarHomeRequirement>;

#[derive(Debug, Clone)]
pub(crate) enum LiveStructuralHomeOrigin<'a> {
    OperationResult {
        operation: OperationId,
        result: &'a terminal_psi::StructuralOperationResult,
    },
    OwnedOperationResult {
        operation: OperationId,
        result: Arc<terminal_psi::StructuralOperationResult>,
    },
    BlockParameter {
        block: semantic_vocabulary::BlockId,
        declaration: &'a terminal_psi::StructuralParameterDeclaration,
    },
}

#[derive(Debug, Clone)]
pub(crate) enum LiveHomeLayout {
    Standard,
    Custom(Arc<target_operations::TargetStructuralHomeLayout>),
}

#[derive(Debug, Clone)]
pub(crate) struct LiveStructuralHome<'a> {
    pub(crate) origin: LiveStructuralHomeOrigin<'a>,
    pub(crate) shape: calling_conventions::ValueShape,
    pub(crate) layout: LiveHomeLayout,
    pub(crate) primitive_local: bool,
}

impl<'a> LiveStructuralHome<'a> {
    #[inline]
    pub(crate) const fn operation(
        operation: OperationId,
        result: &'a terminal_psi::StructuralOperationResult,
        shape: calling_conventions::ValueShape,
    ) -> Self {
        Self {
            origin: LiveStructuralHomeOrigin::OperationResult { operation, result },
            shape,
            layout: LiveHomeLayout::Standard,
            primitive_local: false,
        }
    }

    #[inline]
    pub(crate) const fn primitive_local(
        operation: OperationId,
        result: &'a terminal_psi::StructuralOperationResult,
        shape: calling_conventions::ValueShape,
    ) -> Self {
        Self {
            origin: LiveStructuralHomeOrigin::OperationResult { operation, result },
            shape,
            layout: LiveHomeLayout::Standard,
            primitive_local: true,
        }
    }

    #[inline]
    pub(crate) fn operation_owned(
        operation: OperationId,
        result: Arc<terminal_psi::StructuralOperationResult>,
        shape: calling_conventions::ValueShape,
    ) -> Self {
        Self {
            origin: LiveStructuralHomeOrigin::OwnedOperationResult { operation, result },
            shape,
            layout: LiveHomeLayout::Standard,
            primitive_local: false,
        }
    }

    #[inline]
    pub(crate) const fn operation_custom(
        operation: OperationId,
        result: &'a terminal_psi::StructuralOperationResult,
        layout: Arc<target_operations::TargetStructuralHomeLayout>,
        shape: calling_conventions::ValueShape,
    ) -> Self {
        Self {
            origin: LiveStructuralHomeOrigin::OperationResult { operation, result },
            shape,
            layout: LiveHomeLayout::Custom(layout),
            primitive_local: false,
        }
    }

    #[inline]
    pub(crate) const fn block_parameter(
        block: semantic_vocabulary::BlockId,
        declaration: &'a terminal_psi::StructuralParameterDeclaration,
        shape: calling_conventions::ValueShape,
    ) -> Self {
        Self {
            origin: LiveStructuralHomeOrigin::BlockParameter { block, declaration },
            shape,
            layout: LiveHomeLayout::Standard,
            primitive_local: false,
        }
    }

    #[inline]
    pub(crate) fn operation_result(
        &self,
    ) -> Option<(OperationId, &terminal_psi::StructuralOperationResult)> {
        match &self.origin {
            LiveStructuralHomeOrigin::OperationResult { operation, result } => {
                Some((*operation, result))
            }
            LiveStructuralHomeOrigin::OwnedOperationResult { operation, result } => {
                Some((*operation, result.as_ref()))
            }
            LiveStructuralHomeOrigin::BlockParameter { .. } => None,
        }
    }

    #[inline]
    pub(crate) fn place(&self) -> PlaceId {
        match &self.origin {
            LiveStructuralHomeOrigin::OperationResult { result, .. } => result.place,
            LiveStructuralHomeOrigin::OwnedOperationResult { result, .. } => result.place,
            LiveStructuralHomeOrigin::BlockParameter { declaration, .. } => declaration.place,
        }
    }

    #[inline]
    pub(crate) fn argument_source(&self) -> target_operations::TargetStructuralArgumentSource {
        match &self.origin {
            LiveStructuralHomeOrigin::OperationResult { operation, .. }
            | LiveStructuralHomeOrigin::OwnedOperationResult { operation, .. } => {
                target_operations::TargetStructuralArgumentSource::StructuralHome {
                    psi_operation: *operation,
                }
            }
            LiveStructuralHomeOrigin::BlockParameter { block, declaration } => {
                target_operations::TargetStructuralArgumentSource::BlockParameter {
                    block: *block,
                    place: declaration.place,
                }
            }
        }
    }

    #[inline]
    pub(crate) fn structural_type(&self) -> StructuralTypeId {
        match &self.origin {
            LiveStructuralHomeOrigin::OperationResult { result, .. } => result.structural_type,
            LiveStructuralHomeOrigin::OwnedOperationResult { result, .. } => result.structural_type,
            LiveStructuralHomeOrigin::BlockParameter { declaration, .. } => {
                declaration.structural_type
            }
        }
    }

    #[inline]
    pub(crate) fn multiplicity(&self) -> terminal_psi::StructuralMultiplicity {
        match &self.origin {
            LiveStructuralHomeOrigin::OperationResult { result, .. } => result.multiplicity,
            LiveStructuralHomeOrigin::OwnedOperationResult { result, .. } => result.multiplicity,
            LiveStructuralHomeOrigin::BlockParameter { declaration, .. } => {
                declaration.multiplicity
            }
        }
    }

    #[inline]
    pub(crate) const fn access(&self) -> StructuralAccess {
        match &self.origin {
            LiveStructuralHomeOrigin::OperationResult { .. }
            | LiveStructuralHomeOrigin::OwnedOperationResult { .. } => StructuralAccess::Owned,
            LiveStructuralHomeOrigin::BlockParameter { declaration, .. } => declaration.access,
        }
    }

    #[inline]
    pub(crate) fn qualifications(&self) -> &[semantic_vocabulary::StructuralDomainId] {
        match &self.origin {
            LiveStructuralHomeOrigin::OperationResult { result, .. } => &result.qualifications,
            LiveStructuralHomeOrigin::OwnedOperationResult { result, .. } => &result.qualifications,
            LiveStructuralHomeOrigin::BlockParameter { declaration, .. } => {
                &declaration.qualifications
            }
        }
    }

    #[inline]
    pub(crate) fn projected_qualifications(&self) -> &[terminal_psi::StructuralPathQualification] {
        match &self.origin {
            LiveStructuralHomeOrigin::OperationResult { result, .. } => {
                &result.projected_qualifications
            }
            LiveStructuralHomeOrigin::OwnedOperationResult { result, .. } => {
                &result.projected_qualifications
            }
            LiveStructuralHomeOrigin::BlockParameter { declaration, .. } => {
                &declaration.projected_qualifications
            }
        }
    }

    #[inline]
    pub(crate) fn has_claims(&self) -> bool {
        match &self.origin {
            LiveStructuralHomeOrigin::OperationResult { result, .. } => !result.claims.is_empty(),
            LiveStructuralHomeOrigin::OwnedOperationResult { result, .. } => {
                !result.claims.is_empty()
            }
            LiveStructuralHomeOrigin::BlockParameter { .. } => false,
        }
    }

    #[inline]
    pub(crate) fn claims(&self) -> Option<&[terminal_psi::StructuralResultClaimBinding]> {
        match &self.origin {
            LiveStructuralHomeOrigin::OperationResult { result, .. } => Some(&result.claims),
            LiveStructuralHomeOrigin::OwnedOperationResult { result, .. } => Some(&result.claims),
            LiveStructuralHomeOrigin::BlockParameter { .. } => None,
        }
    }

    pub(crate) fn to_requirement(
        &self,
        types: &StructuralTypeLookup<'_>,
    ) -> Result<target_operations::TargetStructuralHomeRequirement, LoweringError> {
        let origin = match &self.origin {
            LiveStructuralHomeOrigin::OperationResult { operation, result } => {
                target_operations::TargetStructuralHomeOrigin::OperationResult {
                    operation: *operation,
                    result: (*result).clone(),
                }
            }
            LiveStructuralHomeOrigin::OwnedOperationResult { operation, result } => {
                target_operations::TargetStructuralHomeOrigin::OperationResult {
                    operation: *operation,
                    result: result.as_ref().clone(),
                }
            }
            LiveStructuralHomeOrigin::BlockParameter { block, declaration } => {
                target_operations::TargetStructuralHomeOrigin::BlockParameter {
                    block: *block,
                    declaration: (*declaration).clone(),
                }
            }
        };
        let layout = match &self.layout {
            LiveHomeLayout::Standard => {
                aggregate_results::lookup_home_layout(self.structural_type(), types)?
            }
            LiveHomeLayout::Custom(layout) => layout.as_ref().clone(),
        };
        Ok(target_operations::TargetStructuralHomeRequirement { origin, layout })
    }

    #[inline]
    pub(crate) fn matches_layout(
        &self,
        expected: &target_operations::TargetStructuralHomeLayout,
        types: &StructuralTypeLookup<'_>,
    ) -> bool {
        match &self.layout {
            LiveHomeLayout::Standard => types.home_layout(self.structural_type()) == Some(expected),
            LiveHomeLayout::Custom(layout) => layout.as_ref() == expected,
        }
    }
}

pub(crate) struct LiveDefinitions<'a> {
    // Flow-sensitive reference and access-view state (merged across CFG edges).
    borrowed_reference_sources: references::BorrowedSources, // Arc-shared map of borrowed block-parameter origins.
    stored_reference_effects: &'a references::StoredEffectCatalog, // Unit-wide precomputed call effects and observations.
    reference_position: terminal_semantics::descriptor_lifetimes::DescriptorPosition, // Current (block, op_index) for observation lookup.
    access_formals: Vec<(PlaceId, terminal_psi::TerminalAccessViewInput)>, // Entry formals bound to access-view plans.
    // Dominator-scoped value and storage maps (checkpointed/rolled back on DFS exit).
    pub(super) structural_homes: ScopedDenseIdMap<PlaceId, LiveStructuralHome<'a>>, // Live owned/view structural homes.
    pub(super) integers: ScopedDenseIdMap<ValueId, KnownUnitInteger>, // Known integer constants, params, and homes.
    booleans: ScopedDenseIdMap<ValueId, (OperationId, bool, semantic_vocabulary::ScalarType)>, // Known boolean immediates.
    pub(super) scalar_homes: ScalarHomes, // Materialized non-immediate scalar homes.
    ieee_float_constants:
        ScopedDenseIdMap<ValueId, (OperationId, semantic_vocabulary::IeeeFloatValue)>, // Known IEEE float immediates.
    scalar_block_parameters: ScopedDenseIdMap<ValueId, target_operations::TargetScalarBlockValue>, // Dominating block scalar params.
    views: ScopedDenseIdMap<PlaceId, (OperationId, StructuralTypeId)>, // Live byte/element view descriptors.
    pub(super) block_views: ScopedIdSet<PlaceId>, // Borrowed block parameters carrying view descriptors.
    pub(super) address_joins: ScopedIdSet<PlaceId>, // Borrowed block parameters joined by address.
    owned_arrivals: ScopedIdSet<PlaceId>, // Entry or block parameters arriving with owned custody.
    lengths: ScopedDenseIdMap<ValueId, terminal_psi::StructuralArgument>, // Scalar values known to be a view's length.
    trivial_affine_locals: ScopedDenseIdMap<PlaceId, (OperationId, StructuralTypeId)>, // Zero-sized affine locals without storage.
    // Block-exit reference state collected during terminator lowering.
    references: references::ReferenceStorageMap, // Current live reference-descriptor leaves.
    retired_reference_roots: DenseIdSet<PlaceId>, // Owned roots already discarded in this block.
    reference_edge_exits: Vec<ReferenceEdgeStorage>, // Per-arm exits captured by `with_edge_scope`.
    pub(super) allow_scalar_cleanup: bool, // True when target policy permits scalar-only cleanup lowering.
    pub(super) byte_field_lengths: DenseIdMap<
        ValueId,
        (
            PlaceId,
            &'a [terminal_psi::StructuralPathSegment],
            semantic_vocabulary::StructuralFieldId,
        ),
    >, // Length values established by StructuralByteSequenceFieldLength.
}

#[derive(Clone, Copy)]
struct LiveCheckpoint {
    structural_homes: usize,
    integers: usize,
    booleans: usize,
    scalar_homes: usize,
    ieee_float_constants: usize,
    scalar_block_parameters: usize,
    views: usize,
    block_views: usize,
    address_joins: usize,
    owned_arrivals: usize,
    lengths: usize,
    trivial_affine_locals: usize,
}

enum LiveDeltaEntry<'a> {
    StructuralHome(PlaceId, Option<LiveStructuralHome<'a>>),
    Integer(ValueId, Option<KnownUnitInteger>),
    Boolean(
        ValueId,
        Option<(OperationId, bool, semantic_vocabulary::ScalarType)>,
    ),
    ScalarHome(ValueId, Option<TargetUnitScalarHomeRequirement>),
    IeeeFloatConstant(
        ValueId,
        Option<(OperationId, semantic_vocabulary::IeeeFloatValue)>,
    ),
    ScalarBlockParameter(ValueId, Option<target_operations::TargetScalarBlockValue>),
    View(PlaceId, Option<(OperationId, StructuralTypeId)>),
    BlockView(PlaceId, bool),
    AddressJoin(PlaceId, bool),
    OwnedArrival(PlaceId, bool),
    Length(ValueId, Option<terminal_psi::StructuralArgument>),
    TrivialAffineLocal(PlaceId, Option<(OperationId, StructuralTypeId)>),
}

struct TrackedBlockEntry {
    references: references::ReferenceStorageMap,
    borrowed_sources: references::BorrowedSources,
    retired_reference_roots: DenseIdSet<PlaceId>,
}

struct ReferenceBlockExit {
    borrowed_sources: references::BorrowedSources,
    references: references::ReferenceStorageMap,
    retired_reference_roots: DenseIdSet<PlaceId>,
    edge_exits: Vec<ReferenceEdgeStorage>,
}

const EXTRA_DEF_EMPTY: u32 = u32::MAX; // Intrusive list terminator for `DominatingStorageScope::extra_nodes`.

#[derive(Clone, Copy)]
enum StorageDefSite {
    EntryParam,
    BlockParam(u32), // Visible in `block` and all blocks it dominates.
    OpResult(u32),   // Visible only in blocks strictly dominated by `block`.
    Multi(u32),      // Head index into `extra_nodes` when a place has multiple def sites.
}

/// `O(B + P)` Euler-tour replacement for per-block `Vec<IdSet<PlaceId>>`
/// (`reference_storage` / `reference_storage_exit`): records each reachable
/// storage definition once and answers per-block visibility in `O(1)` via
/// `DominatorTree::dominates` / `strictly_dominates`.
struct DominatingStorageScope {
    defs: DenseIdMap<PlaceId, StorageDefSite>, // Primary def site per place; spills to `extra_nodes` on >1 def.
    extra_nodes: Vec<(bool, u32, u32)>, // (inclusive, def_block, next_index) intrusive list for multi-def places.
}

impl DominatingStorageScope {
    fn new() -> Self {
        Self {
            defs: DenseIdMap::new(),
            extra_nodes: Vec::new(),
        }
    }

    fn record_entry_param(&mut self, id: PlaceId) {
        self.defs.insert(id, StorageDefSite::EntryParam);
    }

    fn record_block_site(&mut self, id: PlaceId, block: u32, inclusive: bool) {
        let next_site = if inclusive {
            StorageDefSite::BlockParam(block)
        } else {
            StorageDefSite::OpResult(block)
        };
        let Some(&existing) = self.defs.get(&id) else {
            self.defs.insert(id, next_site);
            return;
        };
        match existing {
            StorageDefSite::EntryParam => {}
            StorageDefSite::BlockParam(prev_b) if prev_b == block => {}
            StorageDefSite::OpResult(prev_b) if prev_b == block && !inclusive => {}
            StorageDefSite::OpResult(prev_b) if prev_b == block && inclusive => {
                self.defs.insert(id, StorageDefSite::BlockParam(block));
            }
            StorageDefSite::BlockParam(prev_b) => {
                let first = self.push_extra(true, prev_b, EXTRA_DEF_EMPTY);
                let head = self.push_extra(inclusive, block, first);
                self.defs.insert(id, StorageDefSite::Multi(head));
            }
            StorageDefSite::OpResult(prev_b) => {
                let first = self.push_extra(false, prev_b, EXTRA_DEF_EMPTY);
                let head = self.push_extra(inclusive, block, first);
                self.defs.insert(id, StorageDefSite::Multi(head));
            }
            StorageDefSite::Multi(head) => {
                let new_head = self.push_extra(inclusive, block, head);
                self.defs.insert(id, StorageDefSite::Multi(new_head));
            }
        }
    }

    fn push_extra(&mut self, inclusive: bool, block: u32, next: u32) -> u32 {
        let entry_index =
            u32::try_from(self.extra_nodes.len()).expect("storage def extra nodes fit in u32");
        assert!(
            entry_index != EXTRA_DEF_EMPTY,
            "storage def extra sentinel overflow"
        );
        self.extra_nodes.push((inclusive, block, next));
        entry_index
    }

    #[inline]
    fn contains(
        &self,
        dominator_tree: &dominance::DominatorTree,
        block: usize,
        id: PlaceId,
    ) -> bool {
        if !dominator_tree.is_reachable(block) {
            return false;
        }
        let Some(&site) = self.defs.get(&id) else {
            return false;
        };
        match site {
            StorageDefSite::EntryParam => true,
            StorageDefSite::BlockParam(def_block) => {
                dominator_tree.dominates(def_block as usize, block)
            }
            StorageDefSite::OpResult(def_block) => {
                dominator_tree.strictly_dominates(def_block as usize, block)
            }
            StorageDefSite::Multi(mut cursor) => {
                while cursor != EXTRA_DEF_EMPTY {
                    let (inclusive, def_block, next) = self.extra_nodes[cursor as usize];
                    let ok = if inclusive {
                        dominator_tree.dominates(def_block as usize, block)
                    } else {
                        dominator_tree.strictly_dominates(def_block as usize, block)
                    };
                    if ok {
                        return true;
                    }
                    cursor = next;
                }
                false
            }
        }
    }
}

impl ReferenceBlockExit {
    fn reference_arrival(
        &self,
        target: semantic_vocabulary::BlockId,
        function: &optimization_unit::PsiOptimizationFunction,
        storage: &DominatingStorageScope,
        dominator_tree: &dominance::DominatorTree,
        target_position: usize,
    ) -> Result<ReferenceEdgeStorage, LoweringError> {
        let scoped = |mut exit: ReferenceEdgeStorage| {
            exit.references.retain(|(carrier, _), _| {
                storage.contains(dominator_tree, target_position, *carrier)
            });
            exit
        };
        if self.edge_exits.is_empty() {
            return Ok(scoped(ReferenceEdgeStorage {
                target,
                borrowed_sources: self.borrowed_sources.clone(),
                references: self.references.clone(),
                retired_reference_roots: self.retired_reference_roots.clone(),
            }));
        }
        let mut exits = self.edge_exits.iter().filter(|exit| exit.target == target);
        let mut arrival = scoped(
            exits
                .next()
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?
                .clone(),
        );
        for other in exits {
            let other = scoped(other.clone());
            merge_borrowed_arrivals(&mut arrival.borrowed_sources, &other.borrowed_sources);
            references::merge_arrivals(function, &mut arrival.references, &other.references)?;
            arrival
                .retired_reference_roots
                .intersect_with(&other.retired_reference_roots);
        }
        Ok(arrival)
    }
}

impl<'a> LiveDefinitions<'a> {
    fn checkpoint(&self) -> LiveCheckpoint {
        LiveCheckpoint {
            structural_homes: self.structural_homes.checkpoint(),
            integers: self.integers.checkpoint(),
            booleans: self.booleans.checkpoint(),
            scalar_homes: self.scalar_homes.checkpoint(),
            ieee_float_constants: self.ieee_float_constants.checkpoint(),
            scalar_block_parameters: self.scalar_block_parameters.checkpoint(),
            views: self.views.checkpoint(),
            block_views: self.block_views.checkpoint(),
            address_joins: self.address_joins.checkpoint(),
            owned_arrivals: self.owned_arrivals.checkpoint(),
            lengths: self.lengths.checkpoint(),
            trivial_affine_locals: self.trivial_affine_locals.checkpoint(),
        }
    }

    fn rollback(&mut self, mark: LiveCheckpoint) {
        self.structural_homes.rollback(mark.structural_homes);
        self.integers.rollback(mark.integers);
        self.booleans.rollback(mark.booleans);
        self.scalar_homes.rollback(mark.scalar_homes);
        self.ieee_float_constants
            .rollback(mark.ieee_float_constants);
        self.scalar_block_parameters
            .rollback(mark.scalar_block_parameters);
        self.views.rollback(mark.views);
        self.block_views.rollback(mark.block_views);
        self.address_joins.rollback(mark.address_joins);
        self.owned_arrivals.rollback(mark.owned_arrivals);
        self.lengths.rollback(mark.lengths);
        self.trivial_affine_locals
            .rollback(mark.trivial_affine_locals);
    }

    fn capture_delta_into(
        &self,
        mark: LiveCheckpoint,
        out: &mut Vec<LiveDeltaEntry<'a>>,
    ) -> (u32, u32) {
        let start = u32::try_from(out.len()).expect("live block delta arena fits in u32");
        self.structural_homes
            .for_each_delta(mark.structural_homes, |id, value| {
                out.push(LiveDeltaEntry::StructuralHome(id, value.cloned()));
            });
        self.integers.for_each_delta(mark.integers, |id, value| {
            out.push(LiveDeltaEntry::Integer(id, value.cloned()));
        });
        self.booleans.for_each_delta(mark.booleans, |id, value| {
            out.push(LiveDeltaEntry::Boolean(id, value.copied()));
        });
        self.scalar_homes
            .for_each_delta(mark.scalar_homes, |id, value| {
                out.push(LiveDeltaEntry::ScalarHome(id, value.cloned()));
            });
        self.ieee_float_constants
            .for_each_delta(mark.ieee_float_constants, |id, value| {
                out.push(LiveDeltaEntry::IeeeFloatConstant(id, value.copied()));
            });
        self.scalar_block_parameters
            .for_each_delta(mark.scalar_block_parameters, |id, value| {
                out.push(LiveDeltaEntry::ScalarBlockParameter(id, value.cloned()));
            });
        self.views.for_each_delta(mark.views, |id, value| {
            out.push(LiveDeltaEntry::View(id, value.copied()));
        });
        self.block_views
            .for_each_delta(mark.block_views, |id, present| {
                out.push(LiveDeltaEntry::BlockView(id, present));
            });
        self.address_joins
            .for_each_delta(mark.address_joins, |id, present| {
                out.push(LiveDeltaEntry::AddressJoin(id, present));
            });
        self.owned_arrivals
            .for_each_delta(mark.owned_arrivals, |id, present| {
                out.push(LiveDeltaEntry::OwnedArrival(id, present));
            });
        self.lengths.for_each_delta(mark.lengths, |id, value| {
            out.push(LiveDeltaEntry::Length(id, value.cloned()));
        });
        self.trivial_affine_locals
            .for_each_delta(mark.trivial_affine_locals, |id, value| {
                out.push(LiveDeltaEntry::TrivialAffineLocal(id, value.copied()));
            });
        let end = u32::try_from(out.len()).expect("live block delta arena fits in u32");
        (start, end)
    }

    fn apply_delta_slice(&mut self, entries: &[LiveDeltaEntry<'a>]) {
        for entry in entries {
            match entry {
                LiveDeltaEntry::StructuralHome(id, value) => {
                    self.structural_homes.apply_entry(*id, value.as_ref());
                }
                LiveDeltaEntry::Integer(id, value) => {
                    self.integers.apply_entry(*id, value.as_ref());
                }
                LiveDeltaEntry::Boolean(id, value) => {
                    self.booleans.apply_entry(*id, value.as_ref());
                }
                LiveDeltaEntry::ScalarHome(id, value) => {
                    self.scalar_homes.apply_entry(*id, value.as_ref());
                }
                LiveDeltaEntry::IeeeFloatConstant(id, value) => {
                    self.ieee_float_constants.apply_entry(*id, value.as_ref());
                }
                LiveDeltaEntry::ScalarBlockParameter(id, value) => {
                    self.scalar_block_parameters
                        .apply_entry(*id, value.as_ref());
                }
                LiveDeltaEntry::View(id, value) => {
                    self.views.apply_entry(*id, value.as_ref());
                }
                LiveDeltaEntry::BlockView(id, present) => {
                    self.block_views.apply_entry(*id, *present);
                }
                LiveDeltaEntry::AddressJoin(id, present) => {
                    self.address_joins.apply_entry(*id, *present);
                }
                LiveDeltaEntry::OwnedArrival(id, present) => {
                    self.owned_arrivals.apply_entry(*id, *present);
                }
                LiveDeltaEntry::Length(id, value) => {
                    self.lengths.apply_entry(*id, value.as_ref());
                }
                LiveDeltaEntry::TrivialAffineLocal(id, value) => {
                    self.trivial_affine_locals.apply_entry(*id, value.as_ref());
                }
            }
        }
    }

    fn capture_reference_exit(&mut self) -> ReferenceBlockExit {
        ReferenceBlockExit {
            borrowed_sources: std::sync::Arc::clone(&self.borrowed_reference_sources),
            references: std::mem::take(&mut self.references),
            retired_reference_roots: std::mem::take(&mut self.retired_reference_roots),
            edge_exits: std::mem::take(&mut self.reference_edge_exits),
        }
    }

    fn element_view_backings(&self) -> super::scalar::element_views::ElementViewBackings<'_> {
        super::scalar::element_views::ElementViewBackings::new(
            &self.structural_homes,
            &self.views,
            &self.address_joins,
            scalar_sources::ScalarSources::from(self),
        )
    }

    fn view_result<'function>(
        &self,
        function: &'function optimization_unit::PsiOptimizationFunction,
        place: PlaceId,
    ) -> Option<&'function terminal_psi::StructuralOperationResult> {
        self.element_view_backings().view_result(function, place)
    }

    fn reference_edge_exit(&self, target: semantic_vocabulary::BlockId) -> ReferenceEdgeStorage {
        ReferenceEdgeStorage {
            target,
            borrowed_sources: self.borrowed_reference_sources.clone(),
            references: self.references.clone(),
            retired_reference_roots: self.retired_reference_roots.clone(),
        }
    }

    fn finish_reference_edges(&mut self, exits: Vec<ReferenceEdgeStorage>) {
        self.reference_edge_exits = exits;
    }

    /// Run one outgoing branch arm against `self`, capture its post-transfer
    /// reference exit, and roll back all scoped writes so sibling arms see the
    /// exact same pre-branch state without cloning `LiveDefinitions<'_>`.
    pub(super) fn with_edge_scope<T>(
        &mut self,
        target: semantic_vocabulary::BlockId,
        run: impl FnOnce(&mut Self) -> Result<T, LoweringError>,
    ) -> Result<(T, ReferenceEdgeStorage), LoweringError> {
        let mark = self.checkpoint();
        let saved_borrowed = self.borrowed_reference_sources.clone();
        let saved_references = self.references.clone();
        let saved_retired = self.retired_reference_roots.clone();
        let result = run(self);
        let exit = ReferenceEdgeStorage {
            target,
            borrowed_sources: std::mem::replace(
                &mut self.borrowed_reference_sources,
                saved_borrowed,
            ),
            references: std::mem::replace(&mut self.references, saved_references),
            retired_reference_roots: std::mem::replace(
                &mut self.retired_reference_roots,
                saved_retired,
            ),
        };
        self.rollback(mark);
        result.map(|value| (value, exit))
    }

    fn structural_observation_type(
        &self,
        function: &optimization_unit::PsiOptimizationFunction,
        place: PlaceId,
    ) -> Option<StructuralTypeId> {
        if let Some(home) = self.structural_homes.get(&place) {
            return (home.access() != StructuralAccess::WriteOnlyBorrow)
                .then(|| home.structural_type());
        }
        if let Some((_, structural_type)) = self.views.get(&place) {
            return Some(*structural_type);
        }
        let parameter = function
            .arrival_parameter(place)
            .filter(|parameter| parameter.access != StructuralAccess::WriteOnlyBorrow)?;
        let entry = function
            .structural_parameters
            .iter()
            .any(|entry| entry.place == place);
        (entry || self.address_joins.contains(place) || self.block_views.contains(place))
            .then_some(parameter.structural_type)
    }
}

// Arrival inference may rebuild a block. Attach owned source annotations only
// after it settles, rather than cloning them on every visit to the fixed point.
#[derive(Clone)]
pub(crate) struct PendingControlBlock {
    pub(crate) block: semantic_vocabulary::BlockId,
    pub(crate) source_block_index: usize,
    pub(crate) ordinary_count: usize,
    pub(crate) operations: PendingInstructions,
    pub(crate) terminator: target_operations::TargetControlTerminator,
}

pub(crate) struct LoweredPendingFunction {
    pub(crate) assembly_return: Option<terminal_psi::AsmRegisterView>,
    pub(crate) assembly_hardware_entry: Option<terminal_psi::AssemblyHardwareEntry>,
    pub(crate) assembly_verbatim: bool,
    pub(crate) machine: MachineId,
    pub(crate) attachment: Option<StructuralTypeId>,
    pub(crate) scalar_abi: Option<ScalarFunctionAbi>,
    pub(crate) mixed_structural_scalar_abi:
        Option<target_operations::MixedStructuralScalarFunctionAbi>,
    pub(crate) structural_contract: Option<target_operations::TargetStructuralContract>,
    pub(crate) structural_types: structural_storage::structural_type_catalog::StructuralTypeCatalog,
    pub(crate) call_plan: calling_conventions::CallPlan,
    pub(crate) scalar_parameters: Vec<target_operations::ScalarAbiValue>,
    pub(crate) parameters: Vec<target_operations::TargetStructuralParameter>,
    pub(crate) entry: semantic_vocabulary::BlockId,
    pub(crate) provenance: TerminalPsiProvenance,
    pub(crate) blocks: Vec<PendingControlBlock>,
    pub(crate) secret_values: abstract_operations::SecretValues,
}

impl LoweredPendingFunction {
    pub(crate) fn into_target_function(
        self,
        optimized: &optimization_unit::PsiOptimizationFunction,
        verified_input: Option<&verified_optimization_input::AdmittedLoweringFacts>,
        scratch: &mut GraphScratch,
    ) -> Result<TargetFunction, LoweringError> {
        let mut blocks = graph_buffer(std::mem::take(&mut scratch.blocks), self.blocks.len());
        let contracts = super::function_contract::InstructionContracts::new(self.machine);
        for pending in self.blocks {
            let source = &optimized.blocks[pending.source_block_index];
            let source_terminal = source
                .metadata
                .last()
                .ok_or_else(|| LoweringError::unsupported_control_flow(self.machine))?;
            let parameters: std::sync::Arc<[TargetScalarBlockParameter]> = source
                .parameters
                .iter()
                .map(|parameter| TargetScalarBlockParameter {
                    value: parameter.value,
                    scalar_type: parameter.scalar_type,
                })
                .collect::<Vec<_>>()
                .into();
            blocks.push(TargetControlBlock {
                block: pending.block,
                parameters,
                structural_parameters: source.structural_parameters.as_slice().into(),
                operations: contracts
                    .instructions(source, pending.operations.rows)?
                    .into(),
                terminator: pending.terminator,
                terminator_metadata: contracts.metadata(source_terminal),
            });
        }
        Ok(TargetFunction {
            assembly_return: self.assembly_return,
            assembly_register_versions: verified_input
                .and_then(|facts| facts.assembly_call_plan(self.machine))
                .map_or_else(
                    || std::sync::Arc::from([]),
                    |plan| std::sync::Arc::from(plan.assembly_register_versions.as_slice()),
                ),
            assembly_hardware_entry: self.assembly_hardware_entry,
            assembly_verbatim: self.assembly_verbatim,
            machine: self.machine,
            attachment: self.attachment,
            scalar_abi: self.scalar_abi,
            mixed_structural_scalar_abi: self.mixed_structural_scalar_abi,
            structural_contract: self.structural_contract,
            provenance: self.provenance,
            graph: TargetControlGraph {
                structural_types: self.structural_types,
                call_plan: self.call_plan,
                scalar_parameters: self.scalar_parameters.into(),
                parameters: self.parameters.into(),
                entry: self.entry,
                blocks: blocks.into(),
            },
            secret_values: self.secret_values,
        })
    }
}

/// Emit directly into the final block buffer. Annotations wait until
/// arrivals settle, so revisiting a block never copies ownership evidence.
#[derive(Clone)]
pub(crate) struct PendingInstructions {
    pub(crate) rows: Vec<target_operations::TargetInstruction>,
}

impl PendingInstructions {
    #[inline]
    pub(crate) fn push(&mut self, kind: target_operations::TargetUnitOperation) {
        self.rows
            .push(target_operations::TargetInstruction { kind, source: None });
    }

    fn len(&self) -> usize {
        self.rows.len()
    }

    pub(crate) fn last(&self) -> Option<&target_operations::TargetUnitOperation> {
        self.rows.last().map(|row| &row.kind)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &target_operations::TargetUnitOperation> {
        self.rows.iter().map(|row| &row.kind)
    }
}

use crate::graph_scratch::Slab;

/// Forward and reverse CSR indexed by dense block position.
#[derive(Default)]
pub(crate) struct GraphScratch {
    // Reclaim the last consumed graph's outer allocation and each block's
    // instruction storage. Retained graphs never enter this workspace.
    blocks: Box<[TargetControlBlock]>,
    reclaimed_rows: Vec<Vec<target_operations::TargetInstruction>>,
    outgoing_offsets: Slab<u32>,
    outgoing_targets: Slab<u32>,
    target_stamps: Slab<u32>,
    incoming_offsets: Slab<usize>,
    incoming_targets: Slab<usize>,
    dominator_tree: dominance::DominatorTree,
    dominator_scratch: dominance::DominatorScratch,
    definitions: IdSet<ValueId>,
    places: IdSet<PlaceId>,
}

// Publishing a boxed slice discards excess capacity. Reuse matching
// buffers and allocate the requested size directly when lengths differ.
fn graph_buffer<Row>(previous: Box<[Row]>, length: usize) -> Vec<Row> {
    if previous.len() != length {
        return Vec::with_capacity(length);
    }
    let mut rows = previous.into_vec();
    rows.clear();
    rows
}

impl GraphScratch {
    pub(super) fn reclaim_pending(&mut self, blocks: Vec<PendingControlBlock>) {
        // Keep a bounded pool of reusable instruction buffers across functions
        // so consecutive functions with different block counts avoid thrashing
        // 704-byte TargetInstruction Vec allocations.
        let mut retained_bytes: usize = self
            .reclaimed_rows
            .iter()
            .map(|rows| {
                rows.capacity() * std::mem::size_of::<target_operations::TargetInstruction>()
            })
            .sum();
        for mut block in blocks {
            block.operations.rows.clear();
            let cap = block.operations.rows.capacity();
            let bytes = cap * std::mem::size_of::<target_operations::TargetInstruction>();
            if cap > 0
                && cap <= 256
                && self.reclaimed_rows.len() < 64
                && retained_bytes + bytes <= crate::graph_scratch::SCRATCH_BYTES
            {
                retained_bytes += bytes;
                self.reclaimed_rows.push(block.operations.rows);
            }
        }
    }

    pub(super) fn reset(&mut self) {
        self.outgoing_targets.reset();
        self.dominator_tree.reset();
        self.dominator_scratch.reset();
        self.definitions.clear();
        self.places.clear();
        let bytes = self.outgoing_offsets.bytes()
            + self.outgoing_targets.bytes()
            + self.target_stamps.bytes()
            + self.incoming_offsets.bytes()
            + self.incoming_targets.bytes();
        if bytes > crate::graph_scratch::SCRATCH_BYTES {
            self.outgoing_offsets = Slab::default();
            self.outgoing_targets = Slab::default();
            self.target_stamps = Slab::default();
            self.incoming_offsets = Slab::default();
            self.incoming_targets = Slab::default();
        }
    }
}

pub(crate) fn lower_pending(
    header: &AbstractFunction,
    function: &optimization_unit::PsiOptimizationFunction,
    scratch: &mut GraphScratch,
    target: NativeTarget,
    profile: Option<target::TargetProfile>,
    functions: &DenseIdMap<MachineId, &AbstractFunction>,
    callables: &terminal_psi::TerminalCallableCatalog,
    borrowed_reference_sources: references::BorrowedSources,
    stored_reference_effects: &references::StoredEffectCatalog,
    structural_types: &StructuralTypeLookup<'_>,
    boundary_machines: &DenseIdMap<BoundaryMachineId, &terminal_psi::BoundaryMachineDeclaration>,
    settlements: &DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>,
    selected_calls: &crate::target_lowering::selected_boundary_calls::SelectedCallsByCall,
    scalar_abis: &DenseIdMap<MachineId, ScalarFunctionAbi>,
    native_callbacks: &crate::target_lowering::coordination::native_callbacks::NativeCallbacksByOperation,
    installed_interrupts: Option<&provider_admission::AdmittedInstalledInterruptCohort>,
    allow_scalar_cleanup: bool,
) -> Result<LoweredPendingFunction, LoweringError> {
    if function.blocks.is_empty() {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let has_secret_ops = header.operations().any(|operation| {
        matches!(
            operation,
            AbstractOperation::ScalarSelect { .. }
                | AbstractOperation::ScalarClassify { .. }
                | AbstractOperation::ScalarDeclassify { .. }
        )
    });
    if (header.has_secret_values() || has_secret_ops)
        && !target::supports_secret_data(target.architecture)
    {
        return Err(LoweringError::FunctionContract {
            machine: function.machine,
            reason: "target lacks an admitted data-independent timing (DIT/DOIT) hardware model for secret data",
        });
    }
    if !matches!(
        function.result,
        AbstractFunctionResult::Unit
            | AbstractFunctionResult::Scalar(_)
            | AbstractFunctionResult::Structural(_)
    ) || !function.structural_parameters.iter().all(|parameter| {
        (parameter.access != StructuralAccess::Owned
            && matches!(
                parameter.multiplicity,
                terminal_psi::nonlinear_multiplicity_pair_pattern!()
            ))
            || owned_arguments::is_owned_parameter(parameter, structural_types)
    }) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let prepared = super::function_signature::prepare_function_signature(
        header,
        target,
        structural_types,
        scalar_abis.get(&function.machine),
    )?;
    let parameters_by_place = super::function_signature::parameters_by_place(&prepared.parameters);
    let definitions = &mut scratch.definitions;
    definitions.clear();
    for parameter in &function.parameters {
        if !definitions.insert(parameter.value) {
            return Err(LoweringError::DuplicateValue(parameter.value));
        }
    }
    transfers::validate_parameters(function, definitions)?;
    for operation in function.operations() {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        let result = match operation {
            abstract_operations::constant_value_triple_pattern!(result, ..)
            | AbstractOperation::WideIntegerConstant { result, .. }
            | AbstractOperation::IeeeFloatCompare { result, .. }
            | AbstractOperation::FloatResultPolicy { result, .. }
            | abstract_operations::integer_widen_or_exact_cast_pattern!(result, ..)
            | AbstractOperation::ScalarRepresentationView { result, .. }
            | abstract_operations::integer_equal_less_pair_pattern!(result, ..)
            | AbstractOperation::IntegerLessOrEqual { result, .. }
            | abstract_operations::boolean_not_or_equal_pair_pattern!(result, ..) => Some(*result),
            AbstractOperation::ScalarSelect { result, .. }
            | AbstractOperation::ScalarClassify { result, .. }
            | AbstractOperation::ScalarDeclassify { result, .. } => Some(result.value),
            AbstractOperation::IntegerArithmetic { result, .. }
            | AbstractOperation::TrappingInteger { result, .. }
            | AbstractOperation::IntegerBitwiseAnd { result, .. }
            | abstract_operations::bitwise_or_xor_pair_pattern!(result, ..)
            | AbstractOperation::IntegerBitwiseNot { result, .. }
            | AbstractOperation::IntegerBitOp { result, .. }
            | AbstractOperation::IntegerShift { result, .. } => Some(*result),
            AbstractOperation::ByteSequenceLength { result, .. }
            | AbstractOperation::ByteSequenceRead { result, .. }
            | AbstractOperation::ObserveStorageLocation { result, .. }
            | AbstractOperation::PrimitiveScalarRead { result, .. }
            | AbstractOperation::StructuralScalarFieldRead { result, .. }
            | abstract_operations::byte_len_or_field_read_pattern!(result, ..)
            | AbstractOperation::StructuralCaseMembership { result, .. }
            | AbstractOperation::SelectMachine { result, .. }
            | AbstractOperation::MachineAddress { result, .. }
            | AbstractOperation::CallStructural {
                result: AbstractStructuralCallResult::Scalar(result),
                ..
            } => Some(result.value),
            _ => None,
        };
        if let Some(result) = result
            && !definitions.insert(result)
        {
            return Err(LoweringError::DuplicateValue(result));
        }
    }
    let places = &mut scratch.places;
    places.clear();
    let mut byte_field_lengths: DenseIdMap<
        ValueId,
        (
            PlaceId,
            &[terminal_psi::StructuralPathSegment],
            semantic_vocabulary::StructuralFieldId,
        ),
    > = DenseIdMap::new();
    for parameter in function.structural_parameters.iter() {
        if !places.insert(parameter.place) {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
    }
    let entry_references = references::entry(function, structural_types)?;
    for entry in &function.blocks {
        for (position, parameter) in entry.structural_parameters.iter().enumerate() {
            if entry.id == function.entry
                || parameter.position as usize != position
                || (!super::scalar::byte_views::is_byte_parameter(parameter, structural_types)
                    && !is_immutable_byte_carrier_parameter(parameter, structural_types)
                    && !is_element_view_parameter(parameter, structural_types)
                    && !structural_storage_queries::address_joins::is_descriptor_join(
                        parameter,
                        |identity| structural_types.get(identity).copied(),
                    )
                    && !transfers::is_address_join(parameter, structural_types)
                    && !is_owned_byte_parameter(parameter, structural_types)
                    && !structural_storage_queries::owner_loans::is_shared_view_carrier_loan(
                        parameter,
                        |identity| structural_types.get(identity).copied(),
                    )
                    && !owned_arguments::is_owned_parameter(parameter, structural_types))
                || !places.insert(parameter.place)
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
        }
    }
    for operation in function.operations() {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        if let AbstractOperation::StructuralByteSequenceFieldLength {
            source,
            path,
            field,
            result,
            ..
        } = operation
        {
            byte_field_lengths.insert(result.value, (*source, path.as_slice(), *field));
        }
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        let established = match operation {
            AbstractOperation::EstablishPrimitiveLocal { result, .. }
            | AbstractOperation::PackedIntegerUnary { result, .. }
            | AbstractOperation::PackedIntegerBinary { result, .. }
            | AbstractOperation::PackedIntegerTernary { result, .. }
            | AbstractOperation::PackedFloatUnary { result, .. }
            | AbstractOperation::PackedFloatBinary { result, .. }
            | AbstractOperation::PackedFloatTernary { result, .. }
            | AbstractOperation::EstablishScalarArray { result, .. }
            | AbstractOperation::EstablishStructuralArray { result, .. }
            | AbstractOperation::EstablishByteSequenceConcatenation { result, .. }
            | AbstractOperation::EstablishNativeCodeLayout { result, .. }
            | AbstractOperation::EstablishRecord { result, .. }
            | AbstractOperation::EstablishZeroedStructural { result, .. }
            | AbstractOperation::EstablishCase { result, .. }
            | AbstractOperation::BorrowAt { result, .. }
            | AbstractOperation::UpgradeMutability { result, .. }
            | AbstractOperation::EstablishReference { result, .. }
            | AbstractOperation::EstablishAccessReference { result, .. }
            | AbstractOperation::CallStructural {
                result: AbstractStructuralCallResult::Structural { result, .. },
                ..
            }
            | abstract_operations::element_view_or_byte_subslice_pattern!(result, ..)
            | AbstractOperation::BoundaryCall {
                result: abstract_operations::AbstractBoundaryResult::Structural(result),
                ..
            } => Some(result.place),
            AbstractOperation::EstablishElementView { destination, .. } => Some(*destination),
            AbstractOperation::EstablishByteSequenceLiteral { place, .. } => Some(place.id),
            _ => None,
        };
        if established.is_some_and(|place| !places.insert(place)) {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
    }
    let entries = &function.blocks;
    if entries.is_empty()
        || entries.iter().any(|entry| {
            entry.id == function.entry
                && !entry.parameters.is_empty()
                && (entry.parameters.len() != function.parameters.len()
                    || entry
                        .parameters
                        .iter()
                        .zip(&function.parameters)
                        .any(|(left, right)| {
                            left.value != right.value || left.scalar_type != right.scalar_type
                        }))
        })
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    for position in 1..entries.len() {
        if entries[position - 1].id >= entries[position].id {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
    }
    let block_count = entries.len();
    if block_count >= dominance::NO_DOMINATOR as usize {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let outgoing_offsets = scratch.outgoing_offsets.zeroed(block_count + 1);
    let outgoing_targets = &mut scratch.outgoing_targets;
    let incoming_offsets = scratch.incoming_offsets.zeroed(block_count + 1);
    let seen_target_stamp = scratch.target_stamps.zeroed(block_count);
    let mut entry_position = None;
    let add_edge = |position: usize,
                    target_block,
                    seen_target_stamp: &mut [u32],
                    outgoing_targets: &mut Slab<u32>,
                    incoming_offsets: &mut [usize]|
     -> Result<(), LoweringError> {
        let target_position = entries
            .binary_search_by_key(&target_block, |candidate| candidate.id)
            .map_err(|_| LoweringError::unsupported_control_flow(function.machine))?;
        let edge_stamp = (position + 1) as u32;
        if seen_target_stamp[target_position] != edge_stamp {
            seen_target_stamp[target_position] = edge_stamp;
            outgoing_targets.push(target_position as u32);
            incoming_offsets[target_position + 1] += 1;
        }
        Ok(())
    };
    for (position, entry) in entries.iter().enumerate() {
        if entry.id == function.entry {
            entry_position = Some(position);
        }
        let terminator = entry
            .operations()
            .last()
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        match terminator {
            AbstractOperation::ReturnStructural { .. }
            | AbstractOperation::InvokeNoNormal { .. }
            | AbstractOperation::ExternalCompletion { .. }
            | AbstractOperation::EliminateEmpty { .. }
            | AbstractOperation::Crash { .. }
            | AbstractOperation::PrivilegeExit { .. } => {}
            abstract_operations::return_or_return_unit_pattern!(cleanup_actions, ..)
                if cleanup_actions.iter().all(|action| {
                    matches!(
                        action,
                        TerminalAffineCleanupAction::DiscardRoot(_)
                            | TerminalAffineCleanupAction::RetireHome(_)
                            | TerminalAffineCleanupAction::DiscardResidual(_)
                            | TerminalAffineCleanupAction::InvokeOwned(_)
                    )
                }) => {}
            AbstractOperation::Jump { target, .. } => {
                add_edge(
                    position,
                    *target,
                    seen_target_stamp,
                    outgoing_targets,
                    incoming_offsets,
                )?;
            }
            AbstractOperation::Conditional {
                when_true,
                when_false,
                ..
            } => {
                add_edge(
                    position,
                    when_true.target,
                    seen_target_stamp,
                    outgoing_targets,
                    incoming_offsets,
                )?;
                add_edge(
                    position,
                    when_false.target,
                    seen_target_stamp,
                    outgoing_targets,
                    incoming_offsets,
                )?;
            }
            AbstractOperation::StructuralCase { cases, .. } => {
                for case in cases {
                    add_edge(
                        position,
                        case.target,
                        seen_target_stamp,
                        outgoing_targets,
                        incoming_offsets,
                    )?;
                }
            }
            _ => return Err(LoweringError::unsupported_control_flow(function.machine)),
        }
        let end_offset = u32::try_from(outgoing_targets.len())
            .map_err(|_| LoweringError::unsupported_control_flow(function.machine))?;
        outgoing_offsets[position + 1] = end_offset;
    }
    let entry_position =
        entry_position.ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    if incoming_offsets[entry_position + 1] != 0 {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    for block_position in 0..block_count {
        incoming_offsets[block_position + 1] += incoming_offsets[block_position];
    }
    let incoming_targets = scratch.incoming_targets.zeroed(outgoing_targets.len());
    // Fill from the end of each predecessor range in reverse source order.
    // This leaves the range starts in slots 1.., avoiding a cursor allocation.
    for source_block in (0..block_count).rev() {
        let start = outgoing_offsets[source_block] as usize;
        let end = outgoing_offsets[source_block + 1] as usize;
        for &target_block in &outgoing_targets[start..end] {
            let target_block_position = target_block as usize;
            incoming_offsets[target_block_position + 1] -= 1;
            incoming_targets[incoming_offsets[target_block_position + 1]] = source_block;
        }
    }
    incoming_offsets.copy_within(1.., 0);
    incoming_offsets[block_count] = outgoing_targets.len();
    if block_count == 1 && outgoing_targets.is_empty() && entry_position == 0 {
        scratch.dominator_tree.set_single_block();
    } else {
        scratch
            .dominator_tree
            .compute_into(
                &mut scratch.dominator_scratch,
                incoming_offsets,
                incoming_targets,
                outgoing_offsets,
                outgoing_targets,
                entry_position,
            )
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    }
    let dominator_tree = &scratch.dominator_tree;
    let mut reference_storage_scope = DominatingStorageScope::new();
    for parameter in function.structural_parameters.iter() {
        reference_storage_scope.record_entry_param(parameter.place);
    }
    for &(position, _) in &dominator_tree.preorder {
        let block_idx = position as usize;
        for parameter in &entries[block_idx].structural_parameters {
            reference_storage_scope.record_block_site(parameter.place, position, true);
        }
        for operation in entries[block_idx].operations() {
            if let Some((_, result)) = operation.structural_result() {
                reference_storage_scope.record_block_site(result.place, position, false);
            }
        }
    }
    let mut reference_exits: Vec<Option<ReferenceBlockExit>> =
        (0..entries.len()).map(|_| None).collect();
    let mut block_delta_ranges: Vec<(u32, u32)> = if dominator_tree.has_backedge {
        vec![(0, 0); entries.len()]
    } else {
        Vec::new()
    };
    let mut block_delta_entries: Vec<LiveDeltaEntry<'_>> = Vec::new();
    let mut track_entries = dominator_tree.has_backedge;
    let saved_entry_state = if !track_entries {
        Some((
            entry_references.clone(),
            std::sync::Arc::clone(&borrowed_reference_sources),
        ))
    } else {
        None
    };
    let mut tracked_entries: Vec<Option<TrackedBlockEntry>> = if track_entries {
        (0..entries.len()).map(|_| None).collect()
    } else {
        Vec::new()
    };
    let mut lowered: Vec<Option<PendingControlBlock>> = (0..entries.len()).map(|_| None).collect();
    let mut block_provenance = vec![row::ProvenanceBuilder::default(); entries.len()];
    let mut live = LiveDefinitions {
        borrowed_reference_sources,
        stored_reference_effects,
        reference_position: (entries[entry_position].id, 0),
        access_formals: references::access_formals(function, structural_types)?,
        structural_homes: ScopedDenseIdMap::new(),
        integers: ScopedDenseIdMap::from_dense(integer_parameters(
            function.machine,
            &prepared.scalar_parameters,
        )?),
        booleans: ScopedDenseIdMap::new(),
        scalar_homes: ScalarHomes::new(),
        ieee_float_constants: ScopedDenseIdMap::new(),
        scalar_block_parameters: ScopedDenseIdMap::new(),
        views: ScopedDenseIdMap::new(),
        block_views: ScopedIdSet::new(),
        address_joins: ScopedIdSet::new(),
        owned_arrivals: {
            let mut owned = IdSet::new();
            for parameter in function
                .structural_parameters
                .iter()
                .filter(|parameter| parameter.access == StructuralAccess::Owned)
            {
                owned.insert(parameter.place);
            }
            ScopedIdSet::from_set(owned)
        },
        lengths: ScopedDenseIdMap::new(),
        trivial_affine_locals: ScopedDenseIdMap::new(),
        references: entry_references,
        retired_reference_roots: DenseIdSet::new(),
        reference_edge_exits: Vec::new(),
        allow_scalar_cleanup,
        byte_field_lengths,
    };
    enum DomWalkStep {
        Enter(u32),
        Exit(LiveCheckpoint),
    }
    let mut dfs_stack =
        Vec::with_capacity((dominator_tree.reachable_count as usize).saturating_mul(2));
    let mut pass_index = 0usize;
    let mut single_pass_complete = false;
    loop {
        let mut changed = false;
        let mut deferred = false;
        let mut all_predecessors_ready =
            pass_index == 0 && dominator_tree.reachable_count as usize == entries.len();
        dfs_stack.clear();
        dfs_stack.push(DomWalkStep::Enter(dominator_tree.entry));
        'blocks: while let Some(step) = dfs_stack.pop() {
            let position = match step {
                DomWalkStep::Exit(mark) => {
                    live.rollback(mark);
                    continue;
                }
                DomWalkStep::Enter(position) => position as usize,
            };
            let children = dominator_tree.children(position);
            let mut unchanged = false;
            let arrival = if position == entry_position {
                if track_entries && tracked_entries[position].is_some() {
                    unchanged = true;
                }
                None
            } else {
                let predecessor_positions =
                    &incoming_targets[incoming_offsets[position]..incoming_offsets[position + 1]];
                if all_predecessors_ready
                    && predecessor_positions
                        .iter()
                        .any(|predecessor| reference_exits[*predecessor].is_none())
                {
                    all_predecessors_ready = false;
                }
                let mut predecessors = predecessor_positions
                    .iter()
                    .filter_map(|predecessor| reference_exits[*predecessor].as_ref());
                let Some(predecessor) = predecessors.next() else {
                    deferred = true;
                    all_predecessors_ready = false;
                    continue;
                };
                let mut arrival = match predecessor.reference_arrival(
                    entries[position].id,
                    function,
                    &reference_storage_scope,
                    dominator_tree,
                    position,
                ) {
                    Ok(arrival) => arrival,
                    Err(_) => {
                        deferred = true;
                        all_predecessors_ready = false;
                        continue;
                    }
                };
                for predecessor in predecessors {
                    let other = match predecessor.reference_arrival(
                        entries[position].id,
                        function,
                        &reference_storage_scope,
                        dominator_tree,
                        position,
                    ) {
                        Ok(arrival) => arrival,
                        Err(_) => {
                            deferred = true;
                            all_predecessors_ready = false;
                            continue 'blocks;
                        }
                    };
                    if merge_arrivals(function, &mut arrival.references, &other.references).is_err()
                    {
                        deferred = true;
                        all_predecessors_ready = false;
                        continue 'blocks;
                    }
                    references::merge_borrowed_arrivals(
                        &mut arrival.borrowed_sources,
                        &other.borrowed_sources,
                    );
                    arrival
                        .retired_reference_roots
                        .intersect_with(&other.retired_reference_roots);
                }
                if track_entries
                    && tracked_entries[position].as_ref().is_some_and(|saved| {
                        saved.references == arrival.references
                            && saved.borrowed_sources == arrival.borrowed_sources
                            && saved.retired_reference_roots == arrival.retired_reference_roots
                    })
                {
                    unchanged = true;
                    None
                } else {
                    Some(arrival)
                }
            };
            if unchanged {
                if !children.is_empty() {
                    let mark = live.checkpoint();
                    if let Some(&(start, end)) = block_delta_ranges.get(position)
                        && start < end
                    {
                        live.apply_delta_slice(&block_delta_entries[start as usize..end as usize]);
                    }
                    dfs_stack.push(DomWalkStep::Exit(mark));
                    for &child in children.iter().rev() {
                        dfs_stack.push(DomWalkStep::Enter(child));
                    }
                }
                continue;
            }
            let mark = live.checkpoint();
            if let Some(arrival) = arrival {
                live.references = arrival.references;
                live.borrowed_reference_sources = arrival.borrowed_sources;
                live.retired_reference_roots = arrival.retired_reference_roots;
            }
            live.reference_edge_exits.clear();
            changed = true;
            if track_entries {
                tracked_entries[position] = Some(TrackedBlockEntry {
                    references: live.references.clone(),
                    borrowed_sources: live.borrowed_reference_sources.clone(),
                    retired_reference_roots: live.retired_reference_roots.clone(),
                });
            }
            if position != entry_position {
                transfers::enter(&entries[position], &mut live);
                for parameter in &entries[position].structural_parameters {
                    match parameter.access {
                        StructuralAccess::SharedBorrow
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow => {
                            if transfers::is_address_join(parameter, structural_types) {
                                live.address_joins.insert(parameter.place);
                            } else {
                                live.block_views.insert(parameter.place);
                            }
                        }
                        StructuralAccess::Owned => {
                            let home =
                                block_home(entries[position].id, parameter, structural_types)?;
                            if live
                                .structural_homes
                                .insert(
                                    parameter.place,
                                    LiveStructuralHome::block_parameter(
                                        entries[position].id,
                                        parameter,
                                        home.layout.shape(),
                                    ),
                                )
                                .is_some()
                            {
                                return Err(LoweringError::unsupported_control_flow(
                                    function.machine,
                                ));
                            }
                            live.owned_arrivals.insert(parameter.place);
                        }
                    }
                }
            }
            let (terminal, body) = entries[position]
                .operations()
                .split_last()
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            // Each owned cleanup emits one extra instruction after the body.
            let cleanup_calls = terminal
                .cleanup_rosters()
                .flat_map(|(_, actions)| actions)
                .filter(|action| {
                    matches!(
                        action,
                        terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                    )
                })
                .count();
            let needed = body.len() + cleanup_calls;
            let rows = if let Some(mut existing) = lowered[position]
                .take()
                .map(|pending: PendingControlBlock| pending.operations.rows)
            {
                existing.clear();
                if existing.capacity() < needed {
                    existing.reserve(needed - existing.capacity());
                }
                existing
            } else if let Some(mut recycled) = scratch.reclaimed_rows.pop() {
                recycled.clear();
                if recycled.capacity() < needed {
                    recycled.reserve(needed - recycled.capacity());
                }
                recycled
            } else {
                Vec::with_capacity(needed)
            };
            let mut operations = PendingInstructions { rows };
            block_provenance[position] = row::ProvenanceBuilder::default();
            let provenance = &mut block_provenance[position];
            for (operation_index, operation) in body.iter().enumerate() {
                live.reference_position = (
                    entries[position].id,
                    u32::try_from(operation_index)
                        .map_err(|_| LoweringError::unsupported_control_flow(function.machine))?,
                );
                lower_operation(
                    operation,
                    &mut RowSite::new(
                        function,
                        &header.inlined_origins,
                        structural_types,
                        &mut live,
                        &mut operations,
                        provenance,
                    ),
                    target,
                    profile,
                    functions,
                    callables,
                    boundary_machines,
                    settlements,
                    selected_calls,
                    scalar_abis,
                    native_callbacks,
                    installed_interrupts,
                    &prepared,
                    &parameters_by_place,
                )?;
            }
            live.reference_position = (
                entries[position].id,
                u32::try_from(body.len())
                    .map_err(|_| LoweringError::unsupported_control_flow(function.machine))?,
            );
            transfers::validate_successors(terminal, function, &live, structural_types)?;
            calls::lower_cleanup_calls(
                terminal,
                function,
                target,
                functions,
                structural_types,
                &prepared,
                &live,
                &mut operations,
            )?;
            let terminator = if matches!(terminal, AbstractOperation::InvokeNoNormal { .. }) {
                calls::lower_no_normal(
                    terminal,
                    function,
                    target,
                    functions,
                    scalar_abis,
                    structural_types,
                    &prepared,
                    &parameters_by_place,
                    &live,
                    &operations,
                    provenance,
                )?
            } else {
                lower_terminator(
                    terminal,
                    function,
                    &prepared,
                    &mut live,
                    structural_types,
                    target,
                    boundary_machines,
                    settlements,
                    selected_calls,
                    provenance,
                )?
            };
            lowered[position] = Some(PendingControlBlock {
                block: entries[position].id,
                source_block_index: position,
                ordinary_count: 0,
                operations,
                terminator,
            });
            if outgoing_offsets[position] != outgoing_offsets[position + 1] {
                reference_exits[position] = Some(live.capture_reference_exit());
            }
            if dominator_tree.has_backedge && !children.is_empty() {
                block_delta_ranges[position] =
                    live.capture_delta_into(mark, &mut block_delta_entries);
            }
            if children.is_empty() {
                live.rollback(mark);
            } else {
                dfs_stack.push(DomWalkStep::Exit(mark));
                for &child in children.iter().rev() {
                    dfs_stack.push(DomWalkStep::Enter(child));
                }
            }
        }
        // If every block was lowered on pass 0 with all of its predecessors
        // already finalized, the merged arrivals are already exact and we can
        // skip the post-loop convergence verification pass below.
        if pass_index == 0 && !deferred && all_predecessors_ready {
            single_pass_complete = true;
            break;
        }
        if !track_entries {
            // Unexpected non-RPO DAG order: restart pass 0 once from the saved
            // entry state with full entry tracking enabled.
            track_entries = true;
            if let Some((refs, borrowed)) = saved_entry_state.as_ref() {
                live.references = refs.clone();
                live.borrowed_reference_sources = std::sync::Arc::clone(borrowed);
            }
            live.retired_reference_roots = DenseIdSet::new();
            live.reference_edge_exits.clear();
            tracked_entries = (0..entries.len()).map(|_| None).collect();
            for exit in &mut reference_exits {
                *exit = None;
            }
            for slot in &mut lowered {
                *slot = None;
            }
            continue;
        }
        if !dominator_tree.has_backedge && deferred {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        if !changed {
            if deferred {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            break;
        }
        pass_index += 1;
    }
    if !single_pass_complete {
        for position in 0..block_count {
            let predecessors =
                &incoming_targets[incoming_offsets[position]..incoming_offsets[position + 1]];
            let mut arrivals = predecessors.iter().map(|predecessor| {
                reference_exits[*predecessor]
                    .as_ref()
                    .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?
                    .reference_arrival(
                        entries[position].id,
                        function,
                        &reference_storage_scope,
                        dominator_tree,
                        position,
                    )
            });
            let Some(first) = arrivals.next() else {
                continue;
            };
            let mut arrival = first?;
            for other in arrivals {
                let other = other?;
                references::merge_arrivals(function, &mut arrival.references, &other.references)?;
                merge_borrowed_arrivals(&mut arrival.borrowed_sources, &other.borrowed_sources);
            }
            if !tracked_entries[position].as_ref().is_some_and(|saved| {
                saved.references == arrival.references
                    && saved.borrowed_sources == arrival.borrowed_sources
            }) {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
        }
    }
    let mut blocks = Vec::with_capacity(lowered.len());
    let contracts = super::function_contract::InstructionContracts::new(function.machine);
    for (block_position, pending) in lowered.into_iter().enumerate() {
        let mut pending =
            pending.ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        // Live arrivals can revisit a pending block. Stable source annotations
        // are copied only once, when publishing the final target graph or
        // streaming directly into LegalizedSlab.
        let source_block_index = if function
            .blocks
            .get(block_position)
            .is_some_and(|block| block.id == pending.block)
        {
            block_position
        } else {
            function
                .blocks
                .iter()
                .position(|block| block.id == pending.block)
                .ok_or(LoweringError::InstructionMetadata {
                    machine: function.machine,
                    block: pending.block,
                    reason: "instruction metadata has no source block",
                })?
        };
        let source = &function.blocks[source_block_index];
        let source_terminal = source
            .metadata
            .last()
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
        let retain_work = |target: &mut std::sync::Arc<[optimization_unit::WorkSettlement]>,
                           identity,
                           source: &optimization_unit::OptimizationEdge| {
            if identity != source.psi_edge {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            *target = if source.work.is_empty() {
                contracts.empty_work()
            } else {
                std::sync::Arc::from(source.work.as_slice())
            };
            Ok(())
        };
        match &mut pending.terminator {
            TargetControlTerminator::Jump { successor } => {
                let [source] = source_terminal.successors.as_ref() else {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                };
                retain_work(&mut successor.work, successor.psi_edge, source)?;
            }
            TargetControlTerminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                let [source_true, source_false] = source_terminal.successors.as_ref() else {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                };
                retain_work(&mut when_true.work, when_true.psi_edge, source_true)?;
                retain_work(&mut when_false.work, when_false.psi_edge, source_false)?;
            }
            TargetControlTerminator::StructuralCase { cases, .. } => {
                if cases.len() != source_terminal.successors.len() {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
                let cases = std::sync::Arc::get_mut(cases)
                    .expect("freshly constructed StructuralCase cases are uniquely owned");
                for (case, source) in cases.iter_mut().zip(&source_terminal.successors) {
                    retain_work(&mut case.work, case.psi_edge, source)?;
                }
            }
            TargetControlTerminator::EliminateEmpty { .. }
            | TargetControlTerminator::InvokeNoNormal { .. }
            | TargetControlTerminator::ExternalCompletion { .. }
            | TargetControlTerminator::Crash { .. }
            | TargetControlTerminator::PrivilegeExit { .. }
            | TargetControlTerminator::ReturnStructural { .. }
            | TargetControlTerminator::ReturnScalar { .. }
            | TargetControlTerminator::Return { .. } => {}
        }
        // Validate the 1:1 nonterminal instruction roster + trailing cleanup
        // calls right here so lowering errors always take precedence over
        // downstream projection errors even on the direct slab path.
        let invalid = |reason| LoweringError::InstructionMetadata {
            machine: function.machine,
            block: source.id,
            reason,
        };
        let mut body = source.nodes();
        body.next_back()
            .ok_or_else(|| invalid("instruction block has no terminator"))?;
        let ordinary_count = pending
            .operations
            .rows
            .iter()
            .position(|row| {
                matches!(
                    row.kind,
                    target_operations::TargetUnitOperation::CleanupCall { .. }
                )
            })
            .unwrap_or(pending.operations.rows.len());
        if ordinary_count != body.len() {
            return Err(invalid("target instruction roster differs from its input"));
        }
        for node in body {
            if node.definitions.len() > 1 {
                return Err(invalid(
                    "target instruction has more than one scalar definition",
                ));
            }
            if node.operation.psi_operation().is_none() {
                return Err(invalid("nonterminal instruction has no operation identity"));
            }
        }
        for row in &pending.operations.rows[ordinary_count..] {
            if !matches!(
                row.kind,
                target_operations::TargetUnitOperation::CleanupCall { .. }
            ) {
                return Err(invalid("ordinary instruction follows a cleanup call"));
            }
        }
        pending.source_block_index = source_block_index;
        pending.ordinary_count = ordinary_count;
        blocks.push(pending);
    }
    let mut operations = Vec::with_capacity(
        block_provenance
            .iter()
            .map(|block| block.operations.len())
            .sum(),
    );
    let mut edges =
        Vec::with_capacity(block_provenance.iter().map(|block| block.edges.len()).sum());
    for block in block_provenance {
        operations.extend(block.operations);
        edges.extend(block.edges);
    }
    let provenance = TerminalPsiProvenance {
        operations: operations.into(),
        edges: edges.into(),
    };
    Ok(LoweredPendingFunction {
        assembly_return: None,
        assembly_hardware_entry: None,
        assembly_verbatim: false,
        machine: function.machine,
        attachment: function.attachment,
        scalar_abi: None,
        mixed_structural_scalar_abi: None,
        structural_contract: None,
        structural_types: structural_types.catalog().clone(),
        call_plan: prepared.call_plan.into_call_plan(),
        scalar_parameters: prepared.scalar_parameters,
        parameters: prepared.parameters,
        entry: function.entry,
        provenance,
        blocks,
        secret_values: header.secret_values.clone(),
    })
}

#[cfg(test)]
mod dominating_storage_scope_tests {
    use super::{DominatingStorageScope, dominance};
    use semantic_vocabulary::PlaceId;

    fn place_id(raw_id: u64) -> PlaceId {
        PlaceId::new(raw_id).expect("non-zero place id")
    }

    #[test]
    fn scope_matches_dominator_visibility_and_multi_def_fallback() {
        // 0 -> {1, 3}, 1 -> {2}, 2 -> {3}; block 4 is out-of-range/unreachable.
        let outgoing_offsets = [0u32, 2, 3, 4, 4];
        let outgoing_targets = [1u32, 3, 2, 3];
        let incoming_offsets = [0usize, 0, 1, 2, 4];
        let incoming_targets = [0usize, 1, 0, 2];
        let dom = dominance::DominatorTree::compute(
            &incoming_offsets,
            &incoming_targets,
            &outgoing_offsets,
            &outgoing_targets,
            0,
        )
        .unwrap();

        let mut scope = DominatingStorageScope::new();
        scope.record_entry_param(place_id(1));
        scope.record_block_site(place_id(2), 1, true);
        scope.record_block_site(place_id(3), 1, false);
        // Multi-def fallback: place_id(4) defined as OpResult in block 1 AND BlockParam in block 3.
        scope.record_block_site(place_id(4), 1, false);
        scope.record_block_site(place_id(4), 3, true);

        // Entry param visible in every reachable block, absent in unreachable block 4.
        assert!(scope.contains(&dom, 0, place_id(1)));
        assert!(scope.contains(&dom, 2, place_id(1)));
        assert!(!scope.contains(&dom, 4, place_id(1)));

        // BlockParam(1): visible at 1 and 2, absent at 0 and 3.
        assert!(!scope.contains(&dom, 0, place_id(2)));
        assert!(scope.contains(&dom, 1, place_id(2)));
        assert!(scope.contains(&dom, 2, place_id(2)));
        assert!(!scope.contains(&dom, 3, place_id(2)));

        // OpResult(1): strictly dominated descendants only (2, not 1 or 3).
        assert!(!scope.contains(&dom, 1, place_id(3)));
        assert!(scope.contains(&dom, 2, place_id(3)));
        assert!(!scope.contains(&dom, 3, place_id(3)));

        // Multi-def pid(4): visible at 2 (strictly dominated by 1) and 3 (inclusive at 3), not 0 or 1.
        assert!(!scope.contains(&dom, 0, place_id(4)));
        assert!(!scope.contains(&dom, 1, place_id(4)));
        assert!(scope.contains(&dom, 2, place_id(4)));
        assert!(scope.contains(&dom, 3, place_id(4)));
        assert!(!scope.contains(&dom, 4, place_id(4)));

        // Absent place always returns false.
        assert!(!scope.contains(&dom, 0, place_id(99)));
    }
}
