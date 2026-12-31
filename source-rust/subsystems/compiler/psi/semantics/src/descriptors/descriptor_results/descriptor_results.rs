// Per-machine descriptor flow graphs, invocation targets, result-slot origin
// tables, and flat sorted containers (`FlatIdMap`, `FlatIdSet`).
//
// We adapt `TerminalMachine` bodies into `DescriptorMachine` records that carry
// per-position descriptor flow steps, originations, projections, contents
// queries, payload scalar/case facts, and ordered `DescriptorInvocation` rosters.
// `DescriptorResultSlot` canonicalizes returned and carried slot paths in sorted
// order so prefix matching (`matching`) runs by binary search without scanning
// the whole frontier. Top-level `terminal_graph*` entry points delegate closure
// construction to `crate::module_analyses::ModuleAnalyses`.
//
// Scope boundary: this module defines the adapted graph representation, origin
// vocabulary, and per-machine queries. The interprocedural fixed-point dataflow
// engine lives in `super::dataflow`, and per-instruction lowering from Terminal
// Psi lives in `terminal_flow/`.

pub(crate) use super::dataflow;

pub(crate) use crate::exactly_one::exactly_one;

pub(crate) use semantic_vocabulary::{MachineId, PlaceId, StructuralPlaceKind, StructuralTypeId};
pub(crate) use terminal_psi::{
    ByteSequenceCarrier, Operation, OperationKind, StructuralAccess, StructuralArgument,
    StructuralMultiplicity, StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalMachine, TerminalModule, Terminator,
};

pub(crate) use crate::descriptors::descriptor_lifetimes::{
    DescriptorFlowStep, DescriptorLocation, DescriptorPosition,
};
pub(crate) use crate::storage::borrowed_storage::Projection;
#[path = "invocation/boundary.rs"]
pub(crate) mod boundary_calls;
pub(crate) use crate::descriptors::descriptor_lifetimes;
pub(crate) use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;
pub use boundary_calls::{
    BoundaryCompletionResult, boundary_call_preserves_descriptor_storage,
    boundary_call_write_effect, boundary_completion_preserves_descriptor_storage,
    selected_checked_provider_bodies, selected_checked_provider_body,
};
pub(crate) use semantic_vocabulary::Proposition;
pub(crate) use semantic_vocabulary::PropositionContext;
pub(crate) use semantic_vocabulary::ScalarTerm;
pub(crate) use semantic_vocabulary::ValueId;
#[path = "contents/contents.rs"]
pub(crate) mod contents;
#[path = "payload/entry/entry.rs"]
pub(crate) mod payload_entry;
#[path = "invocation/prepared_owner.rs"]
mod prepared_owner;
pub(crate) use payload_entry::prove as prove_payload_predicate;
#[path = "payload/history/history.rs"]
pub(crate) mod payload_history;
pub(crate) use payload_history::{
    PayloadCutQuery, PayloadMembershipCut, PayloadSchema, PayloadSelection, payload_contract_at,
    selected_payload_contract,
};
#[path = "payload/predicates.rs"]
pub(crate) mod payload_predicates;
#[path = "payload/reachability.rs"]
pub(crate) mod payload_reachability;
#[path = "payload/versions.rs"]
pub(crate) mod payload_versions;
#[path = "payload/scalar_captures.rs"]
pub(crate) mod scalar_captures;
#[path = "value_identity/value_identity.rs"]
pub(crate) mod value_identity;
pub use value_identity::{ValueIdentityAnalysis, ValueIdentitySeed};
#[path = "payload/scalar_contracts.rs"]
pub(crate) mod scalar_contracts;
#[cfg(test)]
pub(crate) use contents::descriptor_storage_use_source;
pub(crate) use contents::payload_memberships;
pub use contents::{
    DescriptorContentsOperand, DescriptorContentsQuery, DescriptorContentsStep,
    DescriptorContentsTransfer, DescriptorPayloadTarget, DescriptorStoreFlow,
    ElementPayloadMemberships, PayloadMembershipContract, descriptor_contents_query,
    descriptor_contents_query_indexed, descriptor_contents_query_with,
    descriptor_contents_query_with_indexed, descriptor_contents_transfers,
    descriptor_contents_transfers_indexed, descriptor_leaf_store, descriptor_leaf_store_indexed,
    descriptor_scalar_arguments, element_payload_memberships, entry_selector,
    terminal_payload_contract, terminal_payload_contract_canonical,
};
pub(crate) use contents::{
    contents_membership_path, descriptor_storage_use_source_indexed, inline_selected_index,
};
pub use payload_history::PayloadMembershipHistory;
mod package_fields;
mod transfer_sources;
pub(crate) use payload_predicates::terminal_scalar_snapshots;
pub use payload_predicates::{
    PayloadEntryScalarIdentity, PayloadScalarObservation, TerminalScalarExpressions,
    scalar_payload_expression,
};
pub use payload_versions::{
    ProducedPayloadVersion, projected_stored_sources_in, require_unchanged_entry_storage,
    require_unchanged_observed_storage, unchanged_payload_producer,
};
pub(crate) use payload_versions::{
    require_completed_scalar_capture, require_unchanged_between_inputs,
    require_unchanged_produced_payload, require_unchanged_produced_payload_in,
    unchanged_stored_projection_sources_in,
};
pub use scalar_captures::{
    CapturedScalarOperand, ResidentValueCapture, ResidentValueCaptures, ResidentValueTransfer,
    TerminalScalarCaptures, terminal_resident_value_transfers,
};
pub use scalar_contracts::{
    case_payload_scalar_types, case_payload_scalar_types_indexed,
    instantiate_payload_scalar_guarantees,
};
pub use transfer_sources::{
    is_same_owned_static_move, transfer_needs_payload_history,
    validate_transfer_source_memberships, validate_transfer_source_memberships_in,
    validate_transfer_source_memberships_in_history,
    validate_transfer_source_memberships_in_history_deferred,
};
pub(crate) mod owned_shape;
pub(crate) use owned_shape::{
    owned_shared_byte_descriptor_shape, owned_without_write_access_indexed, plain_owned_shape,
    plain_owned_shape_indexed,
};
#[path = "invocation/invocation.rs"]
pub(crate) mod invocation;
#[path = "invocation/private_parameters.rs"]
mod private_parameters;
pub use private_parameters::PrivateStorage;
#[path = "invocation/provider.rs"]
pub(crate) mod provider_invocation;
pub use provider_invocation::{
    owned_activation_prepare_invocation, owned_activation_prepare_invocation_indexed,
    provider_invocation, provider_invocation_indexed,
};
pub(crate) use provider_invocation::{
    provider_invocation_with_write_effect_indexed, provider_outputs_cover_writable_slots,
    provider_outputs_cover_writable_slots_indexed,
};
mod definitions;
#[path = "terminal_flow/terminal_flow.rs"]
pub(crate) mod terminal_flow;
pub use dataflow::{
    DescriptorAnalysis, DescriptorReadError, DescriptorResultContents, DescriptorSlotInventory,
    DescriptorSlotKind, DescriptorSourceObservation, DescriptorSourceObservations,
    DescriptorStoredEffect, DescriptorStoredOrigin, LocalReturnBacking, ModuleSummaries,
    UnknownContentsKind, UnknownDescriptorContents,
};
pub use invocation::{
    DescriptorMachineSignature, machine_invocation_for_signature,
    machine_invocation_for_signature_indexed, public_invocation, public_invocation_indexed,
    writable_descriptor_slots, writable_descriptor_slots_indexed,
};
pub(crate) use invocation::{machine_invocation, public_result_slots};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DescriptorCallOrigin {
    Invocation {
        carrier_type: StructuralTypeId,
        projection: Projection,
    },
    AccessFormation {
        machine: MachineId,
        operation: semantic_vocabulary::OperationId,
        place: PlaceId,
        carrier: StructuralTypeId,
        projection: Projection,
    },
    NativeAddress {
        /// An independent native alternative has no tracked lifetime source.
        opaque: bool,
        exact_parameters: bool,
        parameters: Vec<semantic_vocabulary::ValueId>,
        machine: MachineId,
        operation: semantic_vocabulary::OperationId,
        place: PlaceId,
        carrier: StructuralTypeId,
        projection: Projection,
    },
    Empty,
    Argument {
        source: PlaceId,
        projection: Projection,
    },
    Literal {
        machine: MachineId,
        place: PlaceId,
    },
}

pub fn native_code_layout_regions(
    types: &[StructuralTypeDeclaration],
    result: &terminal_psi::StructuralOperationResult,
) -> Option<DescriptorLocation> {
    let StructuralTypeShape::Record { fields, .. } =
        &terminal_psi::find_structural_type(types, result.structural_type)?.shape
    else {
        return None;
    };
    if fields.len() != 2 {
        return None;
    }
    let terminal_psi::StructuralFieldType::Structural(view) = fields[1].field_type else {
        return None;
    };
    let StructuralTypeShape::ElementView { access, .. } =
        terminal_psi::find_structural_type(types, view)?.shape
    else {
        return None;
    };
    if access.is_some_and(|access| access != StructuralAccess::SharedBorrow) {
        return None;
    }
    Some(DescriptorLocation {
        root: result.place,
        path: vec![DescriptorPathSegment::Field(fields[1].id)],
    })
}

pub fn native_code_layout_regions_indexed(
    types: &descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    result: &terminal_psi::StructuralOperationResult,
) -> Option<DescriptorLocation> {
    let StructuralTypeShape::Record { fields, .. } = &types.find(result.structural_type)?.shape
    else {
        return None;
    };
    if fields.len() != 2 {
        return None;
    }
    let terminal_psi::StructuralFieldType::Structural(view) = fields[1].field_type else {
        return None;
    };
    let StructuralTypeShape::ElementView { access, .. } = types.find(view)?.shape else {
        return None;
    };
    if access.is_some_and(|access| access != StructuralAccess::SharedBorrow) {
        return None;
    }
    Some(DescriptorLocation {
        root: result.place,
        path: vec![DescriptorPathSegment::Field(fields[1].id)],
    })
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DescriptorSourceOrigin {
    OwnerBacking(dataflow::OwnerBacking<DescriptorSourceOrigin>),
    Provider(DescriptorProviderOrigin<DescriptorSourceOrigin>),
    Backing(DescriptorCallOrigin),
    IncomingSlot(DescriptorLocation),
    IncomingContents {
        query: DescriptorContentsQuery,
        projection: Projection,
    },
}

impl dataflow::OwnerBacking<DescriptorSourceOrigin> {
    /// The incoming owner retains the borrow. Its own address is never the
    /// address of the slice released by a returning step.
    pub(crate) fn owner_query(&self) -> Option<DescriptorContentsQuery> {
        let mut query = match self.owner.as_ref() {
            DescriptorSourceOrigin::IncomingSlot(slot) => {
                DescriptorContentsQuery::from_location(slot)
            }
            DescriptorSourceOrigin::IncomingContents { query, projection }
                if *projection == Projection::new(&[]) =>
            {
                query.clone()
            }
            _ => return None,
        };
        (query.steps.pop()?
            == DescriptorContentsStep::Address(DescriptorPathSegment::UnknownContents))
        .then_some(query)
    }
}

impl DescriptorSourceOrigin {
    pub fn captured_entry_slot(&self) -> Option<std::borrow::Cow<'_, DescriptorLocation>> {
        match self {
            Self::IncomingSlot(slot) => Some(std::borrow::Cow::Borrowed(slot)),
            Self::IncomingContents { query, projection } if *projection == Projection::new(&[]) => {
                Some(std::borrow::Cow::Owned(query.exact_location()?))
            }
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DescriptorProviderOutput {
    /// An exact row in the boundary's `reference_outputs` table.
    Stored(u32),
    /// A canonical borrowed leaf in the declared result frontier.
    Result(Vec<StructuralPathSegment>),
}

impl DescriptorProviderOutput {
    pub fn stored_output(&self) -> Option<u32> {
        match self {
            Self::Stored(index) => Some(*index),
            Self::Result(_) => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DescriptorProviderOrigin<Dependency> {
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    pub output: DescriptorProviderOutput,
    pub invocations: Vec<DescriptorInvocationSite>,
    pub projection: Projection,
    pub lifetime_dependencies: Vec<DescriptorLifetimeDebt<Dependency>>,
    /// True when `boundary` has `CheckedBoundaryExecution::AccessView`
    /// (`view_from_profile`, `view_mut_from_profile`, `view_resident_mut`),
    /// so writes through its view address external/resident storage rather
    /// than ordinary Omega descriptor storage.
    pub is_access_view: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DescriptorLifetimeDebt<Origin> {
    pub origin: Origin,
    pub access: StructuralAccess,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DescriptorInvocationSite {
    pub machine: MachineId,
    pub owner: DescriptorInvocationOwner,
}

pub use terminal_psi::InvocationOwner as DescriptorInvocationOwner;

pub fn is_descriptor<'a>(
    types: impl IntoIterator<Item = &'a StructuralTypeDeclaration>,
    structural_type: StructuralTypeId,
) -> bool {
    let mut declarations = types.into_iter().filter(|item| item.id == structural_type);
    let Some(declaration) = declarations.next() else {
        return false;
    };
    declarations.next().is_none() && declaration.shape.is_view_descriptor()
}

pub fn is_descriptor_indexed(
    types: &descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    structural_type: StructuralTypeId,
) -> bool {
    types
        .unique(structural_type)
        .is_some_and(|declaration| declaration.shape.is_view_descriptor())
}

/// True when `source` names a borrowed view descriptor (an explicit borrowed
/// view type, a borrowed byte view, or a direct borrowed slice formal) rather
/// than an owned sequence `[T]`.
pub fn is_borrowed_view_source<'a>(
    machine: &terminal_psi::TerminalMachine,
    types: impl crate::StructuralDeclarations<'a>,
    source: &terminal_psi::StructuralArgument,
) -> bool {
    let Some(root) = machine.structural_place_type(source.place) else {
        return false;
    };
    let Some(tip) = crate::runtime_structural_path_tip(types, root, &source.path) else {
        return false;
    };
    match tip.shape {
        StructuralTypeShape::ElementView { access: None, .. } => {
            source.path.is_empty()
                && crate::arrival_parameter(machine, source.place)
                    .is_some_and(|parameter| parameter.access != StructuralAccess::Owned)
        }
        _ => tip.shape.is_view_descriptor(),
    }
}

pub(crate) fn descriptor_value_access_declaration(
    declaration: &StructuralTypeDeclaration,
    multiplicity: StructuralMultiplicity,
) -> Option<StructuralAccess> {
    if multiplicity == StructuralMultiplicity::Linear {
        return None;
    }
    let access = match declaration.shape {
        StructuralTypeShape::ElementView { access, .. }
        | StructuralTypeShape::ByteSequence(
            ByteSequenceCarrier::BorrowedView { access }
            | ByteSequenceCarrier::BoundedView { access, .. },
        ) => access,
        _ => return None,
    };
    let access = access.unwrap_or(if multiplicity == StructuralMultiplicity::Affine {
        StructuralAccess::MutableBorrow
    } else {
        StructuralAccess::SharedBorrow
    });
    match access {
        StructuralAccess::SharedBorrow => Some(access),
        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
            if multiplicity == StructuralMultiplicity::Affine =>
        {
            Some(access)
        }
        _ => None,
    }
}

pub fn descriptor_value_access<'a>(
    types: impl IntoIterator<Item = &'a StructuralTypeDeclaration>,
    structural_type: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
) -> Option<StructuralAccess> {
    let declaration = exactly_one(types.into_iter(), |item| item.id == structural_type)?;
    descriptor_value_access_declaration(declaration, multiplicity)
}

pub fn descriptor_value_access_in<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    structural_type: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
) -> Option<StructuralAccess> {
    let declaration = types.unique(structural_type)?;
    descriptor_value_access_declaration(declaration, multiplicity)
}

pub(crate) fn is_shared_descriptor<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    structural_type: StructuralTypeId,
) -> bool {
    let Some(declaration) = types.unique(structural_type) else {
        return false;
    };
    declaration.shape.is_shared_readable_byte_view()
        || matches!(
            declaration.shape,
            StructuralTypeShape::ElementView {
                access: None | Some(StructuralAccess::SharedBorrow),
                ..
            }
        )
}

pub fn result_access<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    result: &terminal_psi::StructuralOperationResult,
) -> Option<StructuralAccess> {
    descriptor_value_access_in(types, result.structural_type, result.multiplicity)
        .filter(|access| matches!(access, terminal_psi::reading_borrow_pair_pattern!()))
}

pub(crate) type DescriptorReadQueries = FlatIdMap<
    (DescriptorPosition, DescriptorLocation, DescriptorLocation),
    DescriptorContentsQuery,
>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatIdMap<K, V>(Vec<(K, V)>); // Sorted by unique `K`; binary search for lookup, O(1) push when keys arrive in order.

impl<K, V> Default for FlatIdMap<K, V> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<K: Ord, V> FlatIdMap<K, V> {
    #[inline]
    pub fn new() -> Self {
        Self(Vec::new())
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    pub fn get(&self, key: &K) -> Option<&V> {
        self.0
            .binary_search_by(|(entry, _)| entry.cmp(key))
            .ok()
            .map(|index| &self.0[index].1)
    }

    #[inline]
    pub fn contains_key(&self, key: &K) -> bool {
        self.0.binary_search_by(|(entry, _)| entry.cmp(key)).is_ok()
    }

    #[inline]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        if self.0.last().is_some_and(|(last, _)| *last < key) {
            self.0.push((key, value));
            return None;
        }
        match self.0.binary_search_by(|(entry, _)| entry.cmp(&key)) {
            Ok(index) => Some(std::mem::replace(&mut self.0[index].1, value)),
            Err(index) => {
                self.0.insert(index, (key, value));
                None
            }
        }
    }

    pub fn retain(&mut self, mut predicate: impl FnMut(&K, &mut V) -> bool) {
        self.0.retain_mut(|(key, value)| predicate(key, value));
    }

    #[inline]
    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        let index = self.0.binary_search_by(|(entry, _)| entry.cmp(key)).ok()?;
        Some(&mut self.0[index].1)
    }

    #[inline]
    pub fn remove(&mut self, key: &K) -> Option<V> {
        let index = self.0.binary_search_by(|(entry, _)| entry.cmp(key)).ok()?;
        Some(self.0.remove(index).1)
    }

    #[inline]
    pub fn clear(&mut self) {
        self.0.clear();
    }

    #[inline]
    pub(crate) fn compact(&mut self) {
        self.0.shrink_to_fit();
    }

    #[inline]
    pub fn entry_or_insert_with(&mut self, key: K, make: impl FnOnce() -> V) -> &mut V {
        if let Some((last_key, _)) = self.0.last() {
            match last_key.cmp(&key) {
                std::cmp::Ordering::Equal => {
                    return &mut self.0.last_mut().expect("non-empty").1;
                }
                std::cmp::Ordering::Less => {
                    self.0.push((key, make()));
                    return &mut self.0.last_mut().expect("non-empty").1;
                }
                std::cmp::Ordering::Greater => {}
            }
        } else {
            self.0.push((key, make()));
            return &mut self.0.last_mut().expect("non-empty").1;
        }
        match self.0.binary_search_by(|(entry, _)| entry.cmp(&key)) {
            Ok(index) => &mut self.0[index].1,
            Err(index) => {
                self.0.insert(index, (key, make()));
                &mut self.0[index].1
            }
        }
    }

    pub fn entry_or_default(&mut self, key: K) -> &mut V
    where
        V: Default,
    {
        self.entry_or_insert_with(key, V::default)
    }

    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.0.iter_mut().map(|(_, value)| value)
    }

    #[inline]
    pub fn as_slice(&self) -> &[(K, V)] {
        &self.0
    }

    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.0.iter().map(|(key, value)| (key, value))
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (&K, &mut V)> {
        self.0.iter_mut().map(|(key, value)| (&*key, value))
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.0.iter().map(|(key, _)| key)
    }

    /// Linear-time two-pointer merge of two sorted maps, combining colliding
    /// values with `combine` without binary searches or index-shifting inserts.
    pub(crate) fn merge_with(&mut self, other: Self, mut combine: impl FnMut(&mut V, V)) {
        if other.0.is_empty() {
            return;
        }
        if self.0.is_empty() {
            self.0 = other.0;
            return;
        }
        if self.0.last().expect("non-empty").0 < other.0.first().expect("non-empty").0 {
            self.0.extend(other.0);
            return;
        }
        let left = std::mem::take(&mut self.0);
        let mut merged = Vec::with_capacity(left.len() + other.0.len());
        let mut left_iter = left.into_iter().peekable();
        let mut right_iter = other.0.into_iter().peekable();
        while let (Some((left_key, _)), Some((right_key, _))) =
            (left_iter.peek(), right_iter.peek())
        {
            match left_key.cmp(right_key) {
                std::cmp::Ordering::Less => merged.push(left_iter.next().expect("peeked")),
                std::cmp::Ordering::Greater => merged.push(right_iter.next().expect("peeked")),
                std::cmp::Ordering::Equal => {
                    let (key, mut left_value) = left_iter.next().expect("peeked");
                    let (_, right_value) = right_iter.next().expect("peeked");
                    combine(&mut left_value, right_value);
                    merged.push((key, left_value));
                }
            }
        }
        merged.extend(left_iter);
        merged.extend(right_iter);
        self.0 = merged;
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.0.iter().map(|(_, value)| value)
    }
}

impl<K: Ord, V> std::ops::Index<&K> for FlatIdMap<K, V> {
    type Output = V;

    fn index(&self, key: &K) -> &Self::Output {
        self.get(key).expect("key not found in FlatIdMap")
    }
}

impl crate::ValueTypes for FlatIdMap<ValueId, semantic_vocabulary::ScalarType> {
    fn value_type(&self, value: ValueId) -> Option<semantic_vocabulary::ScalarType> {
        self.get(&value).copied()
    }
}

impl<'a, K, V> IntoIterator for &'a FlatIdMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = std::iter::Map<std::slice::Iter<'a, (K, V)>, fn(&'a (K, V)) -> (&'a K, &'a V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(|(key, value)| (key, value))
    }
}

impl<'a, K, V> IntoIterator for &'a mut FlatIdMap<K, V> {
    type Item = (&'a K, &'a mut V);
    type IntoIter =
        std::iter::Map<std::slice::IterMut<'a, (K, V)>, fn(&'a mut (K, V)) -> (&'a K, &'a mut V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter_mut().map(|(key, value)| (&*key, value))
    }
}

impl<K, V> IntoIterator for FlatIdMap<K, V> {
    type Item = (K, V);
    type IntoIter = std::vec::IntoIter<(K, V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for FlatIdMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        let mut rows = iter.into_iter().collect::<Vec<_>>();
        if rows.len() <= 1 {
            return Self(rows);
        }
        if !rows.is_sorted_by(|(left, _), (right, _)| left <= right) {
            rows.sort_by(|(left, _), (right, _)| left.cmp(right));
        }
        let mut write = 0usize;
        for read in 1..rows.len() {
            if rows[write].0 == rows[read].0 {
                rows.swap(write, read);
            } else {
                write += 1;
                if write != read {
                    rows.swap(write, read);
                }
            }
        }
        rows.truncate(write + 1);
        Self(rows)
    }
}

impl<K: Ord, V, const N: usize> From<[(K, V); N]> for FlatIdMap<K, V> {
    fn from(rows: [(K, V); N]) -> Self {
        rows.into_iter().collect()
    }
}

impl<K: Ord, V> Extend<(K, V)> for FlatIdMap<K, V> {
    fn extend<T: IntoIterator<Item = (K, V)>>(&mut self, iter: T) {
        for (key, value) in iter {
            self.insert(key, value);
        }
    }
}

/// Flat sorted unique set backed by contiguous storage.
///
/// Replaces `BTreeSet<T>` on per-machine descriptor tables while preserving
/// sorted iteration order and exact set semantics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatIdSet<T>(Vec<T>);

impl<T> Default for FlatIdSet<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T: Ord> FlatIdSet<T> {
    pub const fn new() -> Self {
        Self(Vec::new())
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn contains(&self, item: &T) -> bool {
        self.0.binary_search(item).is_ok()
    }

    pub fn insert(&mut self, item: T) -> bool {
        if self.0.last().is_some_and(|last| *last < item) {
            self.0.push(item);
            return true;
        }
        match self.0.binary_search(&item) {
            Ok(_) => false,
            Err(index) => {
                self.0.insert(index, item);
                true
            }
        }
    }

    pub fn remove(&mut self, item: &T) -> bool {
        let Ok(index) = self.0.binary_search(item) else {
            return false;
        };
        self.0.remove(index);
        true
    }

    pub fn retain(&mut self, mut predicate: impl FnMut(&T) -> bool) {
        self.0.retain(|item| predicate(item));
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    #[inline]
    pub(crate) fn compact(&mut self) {
        self.0.shrink_to_fit();
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        if self.0.len() > other.0.len() {
            return false;
        }
        let mut other_index = 0usize;
        for item in &self.0 {
            while other_index < other.0.len() && &other.0[other_index] < item {
                other_index += 1;
            }
            if other_index >= other.0.len() || &other.0[other_index] != item {
                return false;
            }
            other_index += 1;
        }
        true
    }

    pub fn as_slice(&self) -> &[T] {
        &self.0
    }

    pub fn first(&self) -> Option<&T> {
        self.0.first()
    }

    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.0.iter()
    }

    /// Linear-time two-pointer union of two sorted unique sets.
    pub(crate) fn merge_sorted(&mut self, other: Self) {
        if other.0.is_empty() {
            return;
        }
        if self.0.is_empty() {
            self.0 = other.0;
            return;
        }
        if self.0.last().expect("non-empty") < other.0.first().expect("non-empty") {
            self.0.extend(other.0);
            return;
        }
        let left = std::mem::take(&mut self.0);
        let mut merged = Vec::with_capacity(left.len() + other.0.len());
        let mut left_iter = left.into_iter().peekable();
        let mut right_iter = other.0.into_iter().peekable();
        while let (Some(left_item), Some(right_item)) = (left_iter.peek(), right_iter.peek()) {
            match left_item.cmp(right_item) {
                std::cmp::Ordering::Less => merged.push(left_iter.next().expect("peeked")),
                std::cmp::Ordering::Greater => merged.push(right_iter.next().expect("peeked")),
                std::cmp::Ordering::Equal => {
                    merged.push(left_iter.next().expect("peeked"));
                    let _ = right_iter.next();
                }
            }
        }
        merged.extend(left_iter);
        merged.extend(right_iter);
        self.0 = merged;
    }
}

impl<T: Ord> Extend<T> for FlatIdSet<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        let start = self.0.len();
        self.0.extend(iter);
        if self.0.len() == start {
            return;
        }
        if !self.0.is_sorted() {
            self.0.sort_unstable();
        }
        self.0.dedup();
    }
}

impl<'a, T> IntoIterator for &'a FlatIdSet<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<T> IntoIterator for FlatIdSet<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<T: Ord> FromIterator<T> for FlatIdSet<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut items: Vec<T> = iter.into_iter().collect();
        if items.len() > 1 {
            if !items.is_sorted() {
                items.sort_unstable();
            }
            items.dedup();
        }
        Self(items)
    }
}

impl<T: Ord, const N: usize> From<[T; N]> for FlatIdSet<T> {
    fn from(items: [T; N]) -> Self {
        items.into_iter().collect()
    }
}

/// Flat sorted map from unique `K` to contiguous slices of `V`.
///
/// Replaces `FlatIdMap<K, Vec<V>>` on per-machine descriptor tables so every
/// table stores one contiguous `values` arena instead of a heap `Vec<V>` per
/// operation position.
#[derive(Clone, Debug)]
pub struct FlatIdSlices<K, V> {
    /// Sorted by unique `K`; each `(key, start, len)` slices `values[start..start + len]`.
    /// Empty slices (`len == 0`) always store `start == 0`; non-empty slices partition `values`.
    entries: Vec<(K, u32, u32)>,
    values: Vec<V>,
}

impl<K, V> Default for FlatIdSlices<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            values: Vec::new(),
        }
    }
}

impl<K: PartialEq, V: PartialEq> PartialEq for FlatIdSlices<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.entries.len() == other.entries.len()
            && self
                .entries
                .iter()
                .zip(&other.entries)
                .all(|((lk, ls, ll), (rk, rs, rl))| {
                    lk == rk
                        && ll == rl
                        && self.values[*ls as usize..(*ls + *ll) as usize]
                            == other.values[*rs as usize..(*rs + *rl) as usize]
                })
    }
}

impl<K: Eq, V: Eq> Eq for FlatIdSlices<K, V> {}

impl<K: Ord, V> FlatIdSlices<K, V> {
    #[inline]
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
            values: Vec::new(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn clear(&mut self) {
        self.entries.clear();
        self.values.clear();
    }

    #[inline]
    pub(crate) fn compact(&mut self) {
        self.entries.shrink_to_fit();
        self.values.shrink_to_fit();
    }

    #[inline]
    pub fn contains_key(&self, key: &K) -> bool {
        self.entries
            .binary_search_by(|(entry, _, _)| entry.cmp(key))
            .is_ok()
    }

    #[inline]
    pub fn get(&self, key: &K) -> Option<&[V]> {
        let index = self
            .entries
            .binary_search_by(|(entry, _, _)| entry.cmp(key))
            .ok()?;
        let (_, start, len) = self.entries[index];
        Some(&self.values[start as usize..(start + len) as usize])
    }

    #[inline]
    pub fn get_mut(&mut self, key: &K) -> Option<&mut [V]> {
        let index = self
            .entries
            .binary_search_by(|(entry, _, _)| entry.cmp(key))
            .ok()?;
        let (_, start, len) = self.entries[index];
        Some(&mut self.values[start as usize..(start + len) as usize])
    }

    fn free_range(&mut self, skip_index: Option<usize>, start: u32, len: u32) {
        if len == 0 {
            return;
        }
        let end = start + len;
        if end as usize == self.values.len() {
            self.values.truncate(start as usize);
            return;
        }
        self.values.drain(start as usize..end as usize);
        for (idx, (_, entry_start, entry_len)) in self.entries.iter_mut().enumerate() {
            if Some(idx) != skip_index && *entry_len > 0 && *entry_start >= end {
                *entry_start -= len;
            }
        }
    }

    fn append_values(&mut self, items: impl IntoIterator<Item = V>) -> (u32, u32) {
        let start = self.values.len();
        self.values.extend(items);
        let value_count = self.values.len() - start;
        if value_count == 0 {
            (0, 0)
        } else {
            (
                u32::try_from(start).expect("FlatIdSlices start fits in u32"),
                u32::try_from(value_count).expect("FlatIdSlices len fits in u32"),
            )
        }
    }

    pub fn insert(&mut self, key: K, items: impl IntoIterator<Item = V>) {
        if !self.entries.last().is_some_and(|(last, _, _)| *last >= key) {
            let (start, len) = self.append_values(items);
            self.entries.push((key, start, len));
            return;
        }
        match self
            .entries
            .binary_search_by(|(entry, _, _)| entry.cmp(&key))
        {
            Ok(index) => {
                let (_, old_start, old_len) = self.entries[index];
                self.entries[index].1 = 0;
                self.entries[index].2 = 0;
                self.free_range(Some(index), old_start, old_len);
                let (start, len) = self.append_values(items);
                self.entries[index].1 = start;
                self.entries[index].2 = len;
            }
            Err(index) => {
                let (start, len) = self.append_values(items);
                self.entries.insert(index, (key, start, len));
            }
        }
    }

    pub fn push(&mut self, key: K, value: V) {
        if let Some((last_key, start, len)) = self.entries.last_mut()
            && *last_key == key
        {
            if *len == 0 {
                *start = u32::try_from(self.values.len()).expect("FlatIdSlices start fits in u32");
                self.values.push(value);
                *len = 1;
                return;
            }
            if (*start as usize + *len as usize) == self.values.len() {
                self.values.push(value);
                *len += 1;
                return;
            }
        }
        self.extend_key(key, std::iter::once(value));
    }

    pub fn extend_key(&mut self, key: K, items: impl IntoIterator<Item = V>) {
        let index = if let Some((last_key, _, _)) = self.entries.last() {
            match last_key.cmp(&key) {
                std::cmp::Ordering::Equal => Ok(self.entries.len() - 1),
                std::cmp::Ordering::Less => Err(self.entries.len()),
                std::cmp::Ordering::Greater => self
                    .entries
                    .binary_search_by(|(entry, _, _)| entry.cmp(&key)),
            }
        } else {
            Err(0)
        };
        match index {
            Err(insert_at) => {
                let (start, len) = self.append_values(items);
                self.entries.insert(insert_at, (key, start, len));
            }
            Ok(idx) => {
                let (_, start, len) = self.entries[idx];
                if len == 0 {
                    let (new_start, new_len) = self.append_values(items);
                    self.entries[idx].1 = new_start;
                    self.entries[idx].2 = new_len;
                    return;
                }
                let end = start + len;
                if end as usize == self.values.len() {
                    let before = self.values.len();
                    self.values.extend(items);
                    let added = u32::try_from(self.values.len() - before)
                        .expect("FlatIdSlices len fits in u32");
                    self.entries[idx].2 = len
                        .checked_add(added)
                        .expect("FlatIdSlices len fits in u32");
                    return;
                }
                let before = self.values.len();
                self.values.splice(end as usize..end as usize, items);
                let added = u32::try_from(self.values.len() - before)
                    .expect("FlatIdSlices len fits in u32");
                if added == 0 {
                    return;
                }
                self.entries[idx].2 = len
                    .checked_add(added)
                    .expect("FlatIdSlices len fits in u32");
                for (j, (_, entry_start, entry_len)) in self.entries.iter_mut().enumerate() {
                    if j != idx && *entry_len > 0 && *entry_start >= end {
                        *entry_start += added;
                    }
                }
            }
        }
    }

    pub fn retain_key(&mut self, key: &K, mut predicate: impl FnMut(&V) -> bool) {
        let Ok(idx) = self
            .entries
            .binary_search_by(|(entry, _, _)| entry.cmp(key))
        else {
            return;
        };
        let (_, start, len) = self.entries[idx];
        if len == 0 {
            return;
        }
        let start_usize = start as usize;
        let end_usize = start_usize + len as usize;
        let mut write = start_usize;
        for read in start_usize..end_usize {
            if predicate(&self.values[read]) {
                if write != read {
                    self.values.swap(write, read);
                }
                write += 1;
            }
        }
        let removed = end_usize - write;
        if removed == 0 {
            return;
        }
        let new_len = (write - start_usize) as u32;
        if end_usize == self.values.len() {
            self.values.truncate(write);
        } else {
            self.values.drain(write..end_usize);
            let end_u32 = start + len;
            let removed_u32 = removed as u32;
            for (j, (_, entry_start, entry_len)) in self.entries.iter_mut().enumerate() {
                if j != idx && *entry_len > 0 && *entry_start >= end_u32 {
                    *entry_start -= removed_u32;
                }
            }
        }
        if new_len == 0 {
            self.entries[idx].1 = 0;
            self.entries[idx].2 = 0;
        } else {
            self.entries[idx].2 = new_len;
        }
    }

    pub fn remove(&mut self, key: &K) -> bool {
        let Ok(index) = self
            .entries
            .binary_search_by(|(entry, _, _)| entry.cmp(key))
        else {
            return false;
        };
        let (_, start, len) = self.entries.remove(index);
        self.free_range(None, start, len);
        true
    }

    pub fn iter(&self) -> impl Iterator<Item = (&K, &[V])> {
        self.entries
            .iter()
            .map(|(key, start, len)| (key, &self.values[*start as usize..(*start + *len) as usize]))
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.entries.iter().map(|(key, _, _)| key)
    }

    pub fn values(&self) -> impl Iterator<Item = &[V]> {
        self.entries
            .iter()
            .map(|(_, start, len)| &self.values[*start as usize..(*start + *len) as usize])
    }
}

pub struct FlatIdSlicesIter<'a, K, V> {
    entries: std::slice::Iter<'a, (K, u32, u32)>,
    values: &'a [V],
}

impl<'a, K, V> Iterator for FlatIdSlicesIter<'a, K, V> {
    type Item = (&'a K, &'a [V]);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let (key, start, len) = self.entries.next()?;
        Some((key, &self.values[*start as usize..(*start + *len) as usize]))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.entries.size_hint()
    }
}

impl<K, V> ExactSizeIterator for FlatIdSlicesIter<'_, K, V> {}

impl<'a, K, V> IntoIterator for &'a FlatIdSlices<K, V> {
    type Item = (&'a K, &'a [V]);
    type IntoIter = FlatIdSlicesIter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        FlatIdSlicesIter {
            entries: self.entries.iter(),
            values: &self.values,
        }
    }
}

impl<K: Ord, V> std::ops::Index<&K> for FlatIdSlices<K, V> {
    type Output = [V];

    fn index(&self, key: &K) -> &Self::Output {
        self.get(key).expect("key not found in FlatIdSlices")
    }
}

impl<K: Ord, V, I: IntoIterator<Item = V>> Extend<(K, I)> for FlatIdSlices<K, V> {
    fn extend<T: IntoIterator<Item = (K, I)>>(&mut self, iter: T) {
        for (key, values) in iter {
            self.insert(key, values);
        }
    }
}

impl<K: Ord, V, I: IntoIterator<Item = V>> FromIterator<(K, I)> for FlatIdSlices<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, I)>>(iter: T) -> Self {
        let mut out = Self::new();
        out.extend(iter);
        out
    }
}

impl<K: Ord, V, I: IntoIterator<Item = V>, const N: usize> From<[(K, I); N]>
    for FlatIdSlices<K, V>
{
    fn from(rows: [(K, I); N]) -> Self {
        rows.into_iter().collect()
    }
}

#[cfg(test)]
mod flat_id_set_tests {
    use super::{FlatIdMap, FlatIdSet, FlatIdSlices};

    #[test]
    fn flat_id_set_maintains_sorted_uniqueness_and_removal() {
        let mut set = FlatIdSet::from([5u32, 2, 5, 1, 3]);
        assert_eq!(set.len(), 4);
        assert_eq!(set.iter().copied().collect::<Vec<_>>(), vec![1, 2, 3, 5]);
        assert!(set.insert(4));
        assert!(!set.insert(3));
        assert!(set.insert(9));
        assert_eq!(set.first(), Some(&1));
        assert!(set.contains(&4));
        assert!(FlatIdSet::from([1u32, 4, 9]).is_subset(&set));
        assert!(!FlatIdSet::from([1u32, 7]).is_subset(&set));
        assert!(set.remove(&2));
        assert!(!set.remove(&2));
        assert_eq!(set.into_iter().collect::<Vec<_>>(), vec![1, 3, 4, 5, 9]);
    }

    #[test]
    fn flat_id_map_entry_or_default_and_clear_preserve_sorted_order() {
        let mut map: FlatIdMap<u32, Vec<u32>> = FlatIdMap::new();
        map.entry_or_default(2).push(20);
        map.entry_or_default(5).push(50);
        map.entry_or_default(5).push(51);
        map.entry_or_default(1).push(10);
        map.entry_or_default(2).push(21);
        assert_eq!(
            map.iter().map(|(&k, v)| (k, v.clone())).collect::<Vec<_>>(),
            vec![(1, vec![10]), (2, vec![20, 21]), (5, vec![50, 51])]
        );
        map.clear();
        assert!(map.is_empty());
    }

    #[test]
    fn flat_id_slices_handles_out_of_order_push_retain_overwrite_and_remove() {
        let mut slices: FlatIdSlices<u32, u32> = FlatIdSlices::new();
        slices.push(2, 20);
        slices.push(5, 50);
        slices.push(5, 51);
        slices.push(1, 10);
        slices.push(2, 21);
        slices.extend_key(2, [22, 23]);
        slices.insert(3, []);
        assert_eq!(slices.get(&3), Some(&[][..]));
        assert!(slices.contains_key(&3));

        // Retain middle and tail slices while preserving order and packing values tightly.
        slices.retain_key(&2, |&v| v != 21 && v != 22);
        assert_eq!(slices.get(&2), Some(&[20, 23][..]));
        slices.retain_key(&5, |&v| v == 51);
        assert_eq!(slices.get(&5), Some(&[51][..]));

        // Overwrite an existing middle key and remove another.
        slices.insert(1, [100, 101]);
        assert!(slices.remove(&3));
        assert!(!slices.remove(&3));

        let expected =
            FlatIdSlices::from([(1u32, vec![100u32, 101]), (2, vec![20, 23]), (5, vec![51])]);
        assert_eq!(slices, expected);
        assert_eq!(slices.values.len(), 5);
    }
}

/// Inline storage for zero or one scalar `ValueId`s so per-operation
/// definitions and single-parameter blocks avoid heap allocation.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum ScalarIdList {
    #[default]
    Empty,
    Single(ValueId),
    Many(std::sync::Arc<[ValueId]>),
}

impl ScalarIdList {
    #[inline]
    pub fn as_slice(&self) -> &[ValueId] {
        match self {
            Self::Empty => &[],
            Self::Single(value) => std::slice::from_ref(value),
            Self::Many(values) => values,
        }
    }
}

impl std::ops::Deref for ScalarIdList {
    type Target = [ValueId];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl From<Vec<ValueId>> for ScalarIdList {
    fn from(mut values: Vec<ValueId>) -> Self {
        match values.len() {
            0 => Self::Empty,
            1 => Self::Single(values.pop().expect("len == 1")),
            _ => Self::Many(std::sync::Arc::from(values)),
        }
    }
}

impl FromIterator<ValueId> for ScalarIdList {
    fn from_iter<I: IntoIterator<Item = ValueId>>(iter: I) -> Self {
        let mut iter = iter.into_iter();
        let Some(first) = iter.next() else {
            return Self::Empty;
        };
        let Some(second) = iter.next() else {
            return Self::Single(first);
        };
        let mut values = Vec::with_capacity(2 + iter.size_hint().0);
        values.push(first);
        values.push(second);
        values.extend(iter);
        Self::Many(std::sync::Arc::from(values))
    }
}

pub struct DescriptorMachine {
    pub id: MachineId,
    pub returns: Option<Vec<(DescriptorPosition, DescriptorLocation)>>,
    /// Sorted by place identity with no duplicate declarations.
    pub places: Vec<DescriptorPlace>,
    pub place_types: FlatIdMap<PlaceId, StructuralTypeId>,
    pub entry: DescriptorPosition,
    pub flow: crate::descriptor_lifetimes::RawFlow,
    pub case_constructors: FlatIdSlices<DescriptorPosition, DescriptorCasePredicate>,
    /// `EstablishZeroedStructural` operations whose result type contains at
    /// least one zero-initialized sum. Kept symbolically as `(place, type)`
    /// rather than expanding every fixed-array element into `case_constructors`.
    pub zeroed_case_roots: FlatIdMap<DescriptorPosition, (PlaceId, StructuralTypeId)>,
    pub case_successors: FlatIdSlices<DescriptorPosition, (DescriptorCasePredicate, bool)>,
    pub originations: FlatIdSlices<DescriptorPosition, (DescriptorLocation, DescriptorCallOrigin)>,
    pub projections:
        FlatIdMap<(DescriptorPosition, DescriptorLocation, DescriptorLocation), Projection>,
    pub contents_queries: DescriptorReadQueries,
    pub contents_transfers: FlatIdSlices<DescriptorPosition, DescriptorContentsTransfer>,
    pub payload_producers: FlatIdMap<DescriptorPosition, PlaceId>,
    pub payload_entry_predicates: Option<(PropositionContext, Vec<Proposition>)>,
    /// Only literal definitions have rows. Their value IDs are sorted and
    /// unique within this machine. Their ordinals survive calls.
    pub unsigned_index_literals: Vec<(ValueId, u64)>,
    pub payload_scalar_definitions: FlatIdMap<DescriptorPosition, ScalarIdList>,
    pub payload_scalar_postconditions: FlatIdSlices<DescriptorPosition, Proposition>,
    pub payload_scalar_parameters: FlatIdMap<semantic_vocabulary::BlockId, ScalarIdList>,
    pub scalar_payload_reads: FlatIdSlices<DescriptorPosition, (DescriptorLocation, ScalarTerm)>,
    pub payload_edge_predicates: FlatIdSlices<DescriptorPosition, Option<Proposition>>,
    pub payload_scalar_bindings: FlatIdSlices<(DescriptorPosition, usize), (ValueId, ScalarTerm)>,
    pub scalar_payload_writes: FlatIdSlices<DescriptorPosition, (DescriptorLocation, ScalarTerm)>,
    pub payload_invalidations: FlatIdSlices<DescriptorPosition, Option<DescriptorContentsQuery>>,
    /// Private caller inputs and inline tags that a checked call cannot reach through its arguments.
    pub private_storage: PrivateStorage,
    pub unresolved_contents_writes: FlatIdSet<DescriptorPosition>,
    /// Physical address of an indexed inline argument that has no exact
    /// descriptor location. Contents queries still govern descriptor reads.
    pub indexed_call_storage:
        FlatIdMap<(DescriptorInvocationOwner, usize), (DescriptorLocation, Projection)>,
    pub storage_derivations:
        FlatIdSet<(DescriptorPosition, DescriptorLocation, DescriptorLocation)>,
    /// Missing is not a call; None is a real invocation whose effects
    /// cannot be represented. Known rows retain their exact ordered owners.
    pub calls: FlatIdMap<DescriptorPosition, Option<Vec<DescriptorInvocation>>>,
    pub normal_exits: Vec<DescriptorPosition>,
}

pub fn insert_invocation(
    calls: &mut FlatIdMap<DescriptorPosition, Option<Vec<DescriptorInvocation>>>,
    position: DescriptorPosition,
    call: DescriptorInvocation,
) -> Option<()> {
    let calls = calls
        .entry_or_insert_with(position, || Some(Vec::with_capacity(1)))
        .as_mut()?;
    if let Some(first) = calls.first()
        && (first.owner.is_direct() || call.owner.is_direct())
    {
        return None;
    }
    if !calls.last().is_some_and(|last| last.owner >= call.owner) {
        calls.push(call);
        return Some(());
    }
    let insertion = calls
        .binary_search_by_key(&call.owner, |existing| existing.owner)
        .err()?;
    calls.insert(insertion, call);
    Some(())
}

impl DescriptorMachine {
    /// Release spare growth capacity across every adapted table once graph
    /// adaptation completes and the machine becomes read-only.
    pub(crate) fn compact(&mut self) {
        if let Some(returns) = &mut self.returns {
            returns.shrink_to_fit();
        }
        self.places.shrink_to_fit();
        self.place_types.compact();
        self.flow.compact();
        self.case_constructors.compact();
        self.zeroed_case_roots.compact();
        self.case_successors.compact();
        self.originations.compact();
        self.projections.compact();
        self.contents_queries.compact();
        self.contents_transfers.compact();
        self.payload_producers.compact();
        if let Some((_, predicates)) = &mut self.payload_entry_predicates {
            predicates.shrink_to_fit();
        }
        self.unsigned_index_literals.shrink_to_fit();
        self.payload_scalar_definitions.compact();
        self.payload_scalar_postconditions.compact();
        self.payload_scalar_parameters.compact();
        self.scalar_payload_reads.compact();
        self.payload_edge_predicates.compact();
        self.payload_scalar_bindings.compact();
        self.scalar_payload_writes.compact();
        self.payload_invalidations.compact();
        self.private_storage.compact();
        self.unresolved_contents_writes.compact();
        self.indexed_call_storage.compact();
        self.storage_derivations.compact();
        for calls in self.calls.values_mut().flatten() {
            calls.shrink_to_fit();
        }
        self.calls.compact();
        self.normal_exits.shrink_to_fit();
    }

    /// Zero-allocation membership test over `self.storage_derivations`.
    #[inline]
    pub(crate) fn has_storage_derivation(
        &self,
        position: DescriptorPosition,
        actual: &DescriptorLocation,
        destination: &DescriptorLocation,
    ) -> bool {
        if self.storage_derivations.is_empty() {
            return false;
        }
        self.storage_derivations
            .as_slice()
            .binary_search_by(|entry| {
                entry
                    .0
                    .cmp(&position)
                    .then_with(|| entry.1.cmp(actual))
                    .then_with(|| entry.2.cmp(destination))
            })
            .is_ok()
    }

    /// Both Psi and native operations can present blocks out of value order.
    /// A repeated definition cannot establish the ordinal of a captured index.
    pub fn finish_index_literals(mut self) -> Option<Self> {
        if self.unsigned_index_literals.len() <= 1 {
            return Some(self);
        }
        if !self.unsigned_index_literals.is_sorted_by_key(|&(id, _)| id) {
            self.unsigned_index_literals
                .sort_unstable_by_key(|&(id, _)| id);
        }
        self.unsigned_index_literals
            .windows(2)
            .all(|pair| pair[0].0 != pair[1].0)
            .then_some(self)
    }

    /// Resolve only indices captured from this machine's input storage. Other
    /// origins can carry coordinates formed in a different machine.
    pub(super) fn export_input_projection(
        &self,
        projection: &Projection,
        bounds: Option<(&[StructuralTypeDeclaration], StructuralTypeId)>,
    ) -> Projection {
        projection.clone().without_runtime_coordinates_in_type(
            |index| {
                self.unsigned_index_literals
                    .binary_search_by_key(&index, |&(id, _)| id)
                    .ok()
                    .map(|row| self.unsigned_index_literals[row].1)
            },
            |at| self.flow.contains_key(&at),
            bounds,
        )
    }

    pub fn calls_at(&self, position: DescriptorPosition) -> &[DescriptorInvocation] {
        self.calls
            .get(&position)
            .and_then(Option::as_ref)
            .map_or(&[], Vec::as_slice)
    }

    /// One source call, including a call with no normal return. Cleanup
    /// actions have their own ordered owners and are queried separately.
    pub fn direct_call(&self, position: DescriptorPosition) -> Option<&DescriptorInvocation> {
        let [call] = self.calls_at(position) else {
            return None;
        };
        call.owner.is_direct().then_some(call)
    }

    pub fn invocation(
        &self,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
    ) -> Option<&DescriptorInvocation> {
        // Prepared dataflow validates the entire owner roster once before
        // publishing any state. Query its sorted rows without rewalking
        // every action, and retain local duplicate refusal for raw users.
        let calls = self.calls_at(position);
        let index = calls.binary_search_by_key(&owner, |call| call.owner).ok()?;
        if index
            .checked_sub(1)
            .and_then(|previous| calls.get(previous))
            .is_some_and(|call| call.owner == owner)
            || calls.get(index + 1).is_some_and(|call| call.owner == owner)
        {
            return None;
        }
        Some(&calls[index])
    }

    pub fn insert_call(
        &mut self,
        position: DescriptorPosition,
        call: DescriptorInvocation,
    ) -> Option<()> {
        insert_invocation(&mut self.calls, position, call)
    }

    pub(crate) fn validate_invocation_owners(&self) -> Option<()> {
        // Only wide, unordered branches need scratch. Reuse it across steps.
        let mut unordered_edges = Vec::new();
        for (&position, calls) in &self.calls {
            let step = self.flow.get(&position)?;
            let Some(calls) = calls else {
                continue;
            };
            let first = calls.first()?.owner;
            if first.is_direct() {
                (calls.len() == 1).then_some(())?;
                continue;
            }
            if !calls.is_sorted_by(|left, right| left.owner < right.owner) {
                return None;
            }
            let successors = &step.successors;
            if self.normal_exits.contains(&position) {
                // A sorted cleanup roster uses one edge iff its endpoints agree.
                let DescriptorInvocationOwner::Cleanup { edge, .. } = first else {
                    return None;
                };
                if !successors.is_empty()
                    || !matches!(calls.last()?.owner, DescriptorInvocationOwner::Cleanup { edge: last, .. } if last == edge)
                {
                    return None;
                }
                continue;
            }

            // Internal sequence edges have no ID. Skip them when checking
            // uniqueness and when walking the two sorted sequences together.
            let named = successors.iter().filter_map(|successor| successor.edge);
            let ordered = named.clone().is_sorted_by(|left, right| left < right);
            let mut remaining = named.clone().peekable();
            if !ordered {
                if successors.len() <= 8 {
                    for (index, successor) in successors.iter().enumerate() {
                        if successor.edge.is_some()
                            && successors[..index]
                                .iter()
                                .any(|prev| prev.edge == successor.edge)
                        {
                            return None;
                        }
                    }
                } else {
                    unordered_edges.clear();
                    unordered_edges.extend(named);
                    unordered_edges.sort_unstable();
                    if unordered_edges.windows(2).any(|pair| pair[0] == pair[1]) {
                        return None;
                    }
                }
            }
            for call in calls {
                let DescriptorInvocationOwner::Cleanup { edge, .. } = call.owner else {
                    return None;
                };
                let found = if ordered {
                    while remaining.next_if(|candidate| *candidate < edge).is_some() {}
                    remaining.peek() == Some(&edge)
                } else if successors.len() <= 8 {
                    successors
                        .iter()
                        .any(|successor| successor.edge == Some(edge))
                } else {
                    unordered_edges.binary_search(&edge).is_ok()
                };
                found.then_some(())?;
            }
        }
        Some(())
    }

    pub(crate) fn known_invocation(
        &self,
        position: &DescriptorPosition,
    ) -> Option<&DescriptorInvocation> {
        self.direct_call(*position)
    }

    pub fn known_invocations(
        &self,
    ) -> impl Iterator<Item = (&DescriptorPosition, &DescriptorInvocation)> {
        self.calls
            .iter()
            .flat_map(|(position, calls)| calls.iter().flatten().map(move |call| (position, call)))
    }

    pub(crate) fn unique_place(&self, root: PlaceId) -> Option<&DescriptorPlace> {
        let index = self
            .places
            .binary_search_by_key(&root, |row| row.place)
            .ok()?;
        if index
            .checked_sub(1)
            .and_then(|index| self.places.get(index))
            .is_some_and(|row| row.place == root)
            || self
                .places
                .get(index + 1)
                .is_some_and(|row| row.place == root)
        {
            return None;
        }
        Some(&self.places[index])
    }

    pub(crate) fn producer(&self, root: PlaceId) -> Option<DescriptorPosition> {
        self.unique_place(root)?.producer
    }

    pub(crate) fn place_definition(&self, place: PlaceId) -> Option<&DescriptorDefinition> {
        let index = self
            .places
            .binary_search_by_key(&place, |row| row.place)
            .ok()?;
        Some(&self.places[index].definition)
    }

    pub(crate) fn sequence_construction<'graph>(
        &'graph self,
        types: &[StructuralTypeDeclaration],
        root: PlaceId,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<(
        DescriptorPosition,
        StructuralTypeId,
        &'graph DescriptorFlowStep,
    )> {
        self.sequence_construction_with(
            |id| terminal_psi::find_structural_type(types, id),
            root,
            completed,
        )
    }

    pub(crate) fn sequence_construction_indexed<'graph, 'types>(
        &'graph self,
        types: &descriptor_lifetimes::locations::StructuralTypeIndex<'types>,
        root: PlaceId,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<(
        DescriptorPosition,
        StructuralTypeId,
        &'graph DescriptorFlowStep,
    )> {
        self.sequence_construction_with(|id| types.find(id), root, completed)
    }

    fn sequence_construction_with<'graph, 'types>(
        &'graph self,
        find_type: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
        root: PlaceId,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<(
        DescriptorPosition,
        StructuralTypeId,
        &'graph DescriptorFlowStep,
    )> {
        let value_type = *self.place_types.get(&root)?;
        let StructuralTypeShape::ElementView {
            element,
            access: None | Some(StructuralAccess::SharedBorrow),
        } = find_type(value_type)?.shape
        else {
            return None;
        };
        // The outer sequence read authenticates the constructor once.
        // Its inner ordinal reads already carry that completed cut, so
        // they can borrow the same roster by its retained coordinate.
        let captured = match completed {
            Some((owner, (block, index))) => {
                if owner != self.id {
                    return None;
                }
                let position = (block, index.checked_sub(1)?);
                (self.producer(root) == Some(position)).then_some(position)
            }
            None => None,
        };
        let position = if let Some(position) = captured {
            position
        } else {
            self.producer(root)?
        };
        let origin = DescriptorLocation::whole(root);
        let origins = self.originations.get(&position)?;
        if !origins.iter().any(|(location, value)| {
            *location == origin
                && matches!(value,
                DescriptorCallOrigin::Argument { source, projection }
                if *source == root && *projection == Projection::new(&[]))
        }) {
            return None;
        }
        let step = self.flow.get(&position)?;
        if step.inputs.iter().any(|(input, _)| input.is_none()) {
            return None;
        }
        // The adapter forms this ordered roster once from the actual
        // constructor operands. Reads borrow it rather than rebuilding or
        // rechecking every source element at every ordinal.
        Some((position, element, step))
    }

    fn resolve_location(
        &self,
        types: &[StructuralTypeDeclaration],
        location: &DescriptorLocation,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<(Vec<StructuralPathSegment>, Option<StructuralTypeId>)> {
        descriptor_lifetimes::locations::resolved_path(
            types,
            *self.place_types.get(&location.root)?,
            &location.path,
            |prefix, ty, index| {
                self.sequence_element(
                    |id| terminal_psi::find_structural_type(types, id),
                    location,
                    completed,
                    (prefix, ty, index),
                )
            },
        )
    }

    /// The element type at `index` of a sequence the adapter constructed
    /// directly into `location.root`. Path resolvers use it to step through
    /// the ordinal reads of such a view.
    fn sequence_element<'types>(
        &self,
        find_type: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
        location: &DescriptorLocation,
        completed: Option<(MachineId, DescriptorPosition)>,
        (prefix, ty, index): (&[DescriptorPathSegment], StructuralTypeId, u64),
    ) -> Option<StructuralTypeId> {
        if !prefix.is_empty() || self.place_types.get(&location.root) != Some(&ty) {
            return None;
        }
        let (_, element, step) =
            self.sequence_construction_with(find_type, location.root, completed)?;
        let (_, destination) = step.derivations.get(usize::try_from(index).ok()?)?;
        (destination.root == location.root
            && destination.path == [DescriptorPathSegment::FixedIndex(index)])
        .then_some(element)
    }

    pub(crate) fn location_capture(
        &self,
        types: &[StructuralTypeDeclaration],
        location: &DescriptorLocation,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<(MachineId, DescriptorPosition)> {
        if !matches!(
            location.path.first(),
            Some(DescriptorPathSegment::FixedIndex(_))
        ) {
            return None;
        }
        self.resolve_location(types, location, completed)?;
        let (producer, _, _) = self.sequence_construction(types, location.root, completed)?;
        Some((self.id, (producer.0, producer.1.checked_add(1)?)))
    }

    pub(crate) fn location_type_indexed(
        &self,
        types: &descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        location: &DescriptorLocation,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<StructuralTypeId> {
        types.resolved_tip(
            *self.place_types.get(&location.root)?,
            &location.path,
            |prefix, ty, index| {
                self.sequence_element(
                    |id| types.find(id),
                    location,
                    completed,
                    (prefix, ty, index),
                )
            },
        )?
    }

    pub(crate) fn resolve_location_indexed(
        &self,
        types: &descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        location: &DescriptorLocation,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<(Vec<StructuralPathSegment>, Option<StructuralTypeId>)> {
        types.resolved_path(
            *self.place_types.get(&location.root)?,
            &location.path,
            |prefix, ty, index| {
                self.sequence_element(
                    |id| types.find(id),
                    location,
                    completed,
                    (prefix, ty, index),
                )
            },
        )
    }

    #[inline]
    pub(crate) fn has_location_path_indexed(
        &self,
        types: &descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        location: &DescriptorLocation,
    ) -> bool {
        if location.path.is_empty() {
            return self.place_types.contains_key(&location.root);
        }
        self.location_path_indexed(types, location, None).is_some()
    }

    pub(crate) fn location_path_indexed(
        &self,
        types: &descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        location: &DescriptorLocation,
        completed: Option<(MachineId, DescriptorPosition)>,
    ) -> Option<Vec<StructuralPathSegment>> {
        Some(
            types
                .resolved_path(
                    *self.place_types.get(&location.root)?,
                    &location.path,
                    |prefix, ty, index| {
                        self.sequence_element(
                            |id| types.find(id),
                            location,
                            completed,
                            (prefix, ty, index),
                        )
                    },
                )?
                .0,
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DescriptorCasePredicate {
    pub subject: descriptor_lifetimes::DescriptorFlowSource,
    pub case: semantic_vocabulary::StructuralCaseId,
}

pub fn zeroed_case_predicates(
    types: &[StructuralTypeDeclaration],
    root: PlaceId,
    structural_type: StructuralTypeId,
) -> Vec<DescriptorCasePredicate> {
    let index = descriptor_lifetimes::locations::StructuralTypeIndex::new(types);
    zeroed_case_predicates_indexed(&index, root, structural_type)
}

pub fn zeroed_case_predicates_indexed(
    index: &descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    root: PlaceId,
    structural_type: StructuralTypeId,
) -> Vec<DescriptorCasePredicate> {
    let Some(selections) =
        crate::structural::zeroed_structural::zeroed_sum_selections_indexed(index, structural_type)
    else {
        return Vec::new();
    };
    let mut predicates = Vec::with_capacity(selections.len());
    for (path, case) in selections {
        let Some(subject) = index.descriptor_location(root, structural_type, &path, None) else {
            return Vec::new();
        };
        predicates.push(DescriptorCasePredicate {
            subject: subject.into(),
            case,
        });
    }
    predicates
}

#[cfg(test)]
mod zeroed_case_tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlowFeasibility {
    ProvedImpossible,
    Possible,
    Unknown,
}

pub fn descriptor_machine(
    graph: &[DescriptorMachine],
    id: MachineId,
) -> Option<&DescriptorMachine> {
    graph.iter().find(|current| current.id == id)
}

/// Backing of a scalar actual needed when a callee forms a reference from it.
#[derive(Clone)]
pub struct NativeAddressObservation {
    pub(crate) at: DescriptorPosition,
    pub(crate) location: DescriptorLocation,
    pub(crate) projection: Option<Projection>,
    pub(crate) pointee: Option<StructuralTypeId>,
    pub(crate) storage_address: bool,
}

#[derive(Clone)]
pub struct NativeAddressActual {
    pub(crate) opaque: bool,
    pub parameter: ValueId,
    pub(crate) exact: bool,
    pub(crate) sources: Vec<NativeAddressObservation>,
    pub(crate) parameters: Vec<ValueId>,
}

#[derive(Clone, Copy)]
pub struct DescriptorActualInputs<'a> {
    pub native_address_arguments: &'a [NativeAddressActual],
    pub scalar_arguments: &'a [(ValueId, semantic_vocabulary::ScalarTerm)],
    pub arguments: &'a [Option<DescriptorLocation>],
    pub argument_contents: &'a [Option<DescriptorContentsQuery>],
}

pub struct DescriptorInvocation {
    pub native_address_arguments: Vec<NativeAddressActual>, // Scalar actuals that may supply a native address for reference formation.
    pub scalar_arguments: Vec<(ValueId, semantic_vocabulary::ScalarTerm)>, // Sorted by formal `ValueId` with no duplicates.
    pub owner: DescriptorInvocationOwner, // Direct operation or ordered cleanup-edge action owning this call.
    pub target: DescriptorInvocationTarget, // Resolved callee machine, prepared worker, provider, or public contract.
    pub arguments: Vec<Option<DescriptorLocation>>, // Positional structural arguments; `None` when no exact location exists.
    pub argument_contents: Vec<Option<DescriptorContentsQuery>>, // Parallel contents queries for indexed or indirect arguments.
    pub result: Option<DescriptorLocation>, // Destination location for a structural return value, if any.
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProviderWriteEffect {
    /// General opaque boundary call: may write any reachable storage.
    Opaque,
    /// Writes no caller storage (e.g. a read-only boundary without native
    /// write reach, or `CheckedBoundaryExecution::AccessView` borrowing only
    /// `toolchain::BackedRange` descriptors).
    None,
    /// Generated `AccessView` field write accessor on structural argument `0`.
    /// Writes external/resident storage (no Omega descriptor storage) when
    /// every origin of argument `0` is an `AccessView` provider; otherwise
    /// stays opaque (e.g. RAM access views).
    AccessViewWrite,
    /// Boundary uniquely bound across all targets to a single checked Omega
    /// provider machine in `module.machines`: delegate write-frame inference
    /// to that checked body.
    CheckedProvider(MachineId),
}

pub enum DescriptorInvocationTarget {
    Machine(MachineId),
    /// Preparing this owner snapshots the sources of the worker's eventual
    /// structural result. The worker has not run or produced effects at prepare.
    PrepareWorker {
        worker: MachineId,
        results: Vec<DescriptorResultSlot>,
        contents: Vec<DescriptorResultSlot>,
    },
    Provider {
        results: Vec<DescriptorResultSlot>,
        effects: Vec<DescriptorStoredEffect>,
        invalidates_contents: bool,
        write_effect: ProviderWriteEffect,
    },
    Public {
        effects_machine: Option<MachineId>,
        realizations: Vec<MachineId>,
        extent: semantic_vocabulary::ReferenceOriginExtent,
        results: Vec<DescriptorResultSlot>,
        contents: Vec<DescriptorResultSlot>,
        invalidates_contents: bool,
    },
}

impl DescriptorMachine {
    pub(crate) fn activation_access(
        &self,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
    ) -> Option<crate::descriptor_lifetimes::ActivationAccess> {
        let (operation, access) = self.flow.get(&position)?.activation_access?;
        (owner == DescriptorInvocationOwner::Operation(operation)).then_some(access)
    }
}

impl DescriptorInvocation {
    /// A mutable reference into a single integer cell of the identical
    /// type occupies that whole cell. Its public lifetime still names the region.
    fn retain_whole_scalar_result_address(
        &mut self,
        module: &terminal_psi::TerminalModule,
        public: &crate::references::DeclaredReferenceResult<'_>,
    ) {
        let contract = public.contract();
        let DescriptorInvocationTarget::Public {
            results, extent, ..
        } = &mut self.target
        else {
            return;
        };
        let [slot] = results.as_mut_slice() else {
            return;
        };
        let [
            DescriptorStoredOrigin::Parameter {
                position,
                projection,
            },
        ] = slot.origins.as_mut_slice()
        else {
            return;
        };
        let Some(formal) = contract.structural_parameters.get(*position) else {
            return;
        };
        let result_shape = contract
            .result
            .structural()
            .and_then(|result| module.structural_type(result.structural_type))
            .map(|ty| &ty.shape);
        let Some(StructuralTypeShape::Reference {
            referent,
            access: StructuralAccess::MutableBorrow,
        }) = result_shape
        else {
            return;
        };
        if !slot.path.is_empty()
            || formal.access != StructuralAccess::MutableBorrow
            || formal.structural_type != *referent
        {
            return;
        }
        let Some(StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(
            integer,
        ))) = module.structural_type(*referent).map(|ty| &ty.shape)
        else {
            return;
        };
        if integer.bits().is_some_and(|bits| bits > 0) {
            // Keep the supplied address during storage analysis, and preserve
            // the public region when the result is forwarded or published.
            *projection = Projection::new(&[]);
            projection.exact = false;
            *extent = semantic_vocabulary::ReferenceOriginExtent::Projected;
        }
    }

    pub fn actual_inputs(&self) -> DescriptorActualInputs<'_> {
        DescriptorActualInputs {
            native_address_arguments: &self.native_address_arguments,
            scalar_arguments: &self.scalar_arguments,
            arguments: &self.arguments,
            argument_contents: &self.argument_contents,
        }
    }

    pub(crate) fn stored_effects_callee(&self) -> Option<MachineId> {
        match self.target {
            DescriptorInvocationTarget::Public {
                effects_machine, ..
            } => effects_machine,
            _ => self.callee(),
        }
    }
    pub fn callee(&self) -> Option<MachineId> {
        match self.target {
            DescriptorInvocationTarget::Machine(machine) => Some(machine),
            DescriptorInvocationTarget::Public { .. }
            | DescriptorInvocationTarget::PrepareWorker { .. }
            | DescriptorInvocationTarget::Provider { .. } => None,
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct DescriptorResultSlot {
    pub path: Vec<DescriptorPathSegment>, // Canonical path within the result; slices of slots are sorted and unique by `path`.
    pub origins: Vec<DescriptorStoredOrigin>, // Possible origins supplying this slot (or nested `Carried` element rosters).
}

/// Keep the first nonempty leaf inline. Only selections spanning multiple
/// leaves need a list of additional slices, in declaration order.
#[derive(Default)]
pub(crate) struct SelectedOrigins<'slot> {
    first: &'slot [DescriptorStoredOrigin],
    additional: Vec<&'slot [DescriptorStoredOrigin]>,
}

impl SelectedOrigins<'_> {
    pub(crate) fn len(&self) -> usize {
        self.first.len() + self.additional.iter().map(|leaf| leaf.len()).sum::<usize>()
    }
}

impl<'slot> IntoIterator for SelectedOrigins<'slot> {
    type Item = &'slot DescriptorStoredOrigin;
    type IntoIter = std::iter::Chain<
        std::slice::Iter<'slot, DescriptorStoredOrigin>,
        std::iter::Flatten<std::vec::IntoIter<&'slot [DescriptorStoredOrigin]>>,
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.first
            .iter()
            .chain(self.additional.into_iter().flatten())
    }
}

impl DescriptorResultSlot {
    pub(crate) fn element_path(
        types: &[StructuralTypeDeclaration],
        account: (StructuralTypeId, &[Self]),
        path: &[DescriptorPathSegment],
    ) -> Option<(Vec<StructuralPathSegment>, Option<StructuralTypeId>)> {
        descriptor_lifetimes::locations::resolved_path(
            types,
            account.0,
            path,
            |prefix, view, ordinal| {
                let StructuralTypeShape::ElementView { element, .. } =
                    terminal_psi::find_structural_type(types, view)?.shape
                else {
                    return None;
                };
                let index = usize::try_from(ordinal).ok()?;
                Self::matching(account.1, prefix)?
                    .has_roster_element_at(prefix, element, index)
                    .then_some(element)
            },
        )
    }

    pub(crate) fn canonicalize(slots: &mut [Self]) -> Option<()> {
        if slots.len() > 1 {
            slots.sort_unstable_by(|left, right| left.path.cmp(&right.path));
            if slots.windows(2).any(|rows| rows[0].path == rows[1].path) {
                return None;
            }
        }
        for slot in slots {
            for origin in &mut slot.origins {
                if let DescriptorStoredOrigin::Carried { elements, .. } = origin {
                    for slots in elements {
                        Self::canonicalize(slots)?;
                    }
                }
            }
        }
        Some(())
    }

    pub(crate) fn matching<'slots>(
        mut slots: &'slots [Self],
        mut path: &[DescriptorPathSegment],
    ) -> Option<&'slots Self> {
        // The owner canonicalizes slots in path order. On a miss the nearest
        // predecessor bounds every possible prefix: a longer match would
        // sort between that predecessor and the query.
        loop {
            if let [slot] = slots {
                return path.starts_with(&slot.path).then_some(slot);
            }
            let upper = match slots.binary_search_by(|slot| slot.path.as_slice().cmp(path)) {
                Ok(index) => return slots.get(index),
                Err(upper) => upper,
            };
            let (predecessor, earlier) = slots[..upper].split_last()?;
            let shared = predecessor
                .path
                .iter()
                .zip(path)
                .take_while(|(left, right)| left == right)
                .count();
            if shared == predecessor.path.len() {
                return Some(predecessor);
            }
            slots = earlier;
            path = &path[..shared];
        }
    }

    pub(crate) fn origins_at(&self, path: &[DescriptorPathSegment]) -> Option<SelectedOrigins<'_>> {
        if self.path == path {
            return Some(SelectedOrigins {
                first: &self.origins,
                additional: Vec::new(),
            });
        }
        let mut origins = SelectedOrigins::default();
        self.visit_origin_slices(path, &mut |selected| {
            if origins.first.is_empty() {
                origins.first = selected;
            } else if !selected.is_empty() {
                origins.additional.push(selected);
            }
            Some(())
        })?;
        Some(origins)
    }

    /// Require at least one origin across the selected leaves.
    fn all_selected_origins(
        &self,
        path: &[DescriptorPathSegment],
        accepts: impl Fn(&DescriptorStoredOrigin) -> bool,
    ) -> bool {
        self.visit_origin_slices(path, &mut |selected| {
            selected.iter().all(&accepts).then_some(())
        }) == Some(true)
    }

    pub(crate) fn has_roster_origins_at(&self, path: &[DescriptorPathSegment]) -> bool {
        self.all_selected_origins(path, |origin| {
            matches!(
                origin,
                DescriptorStoredOrigin::Carried { .. } | DescriptorStoredOrigin::Empty
            )
        })
    }

    /// Alternatives can carry different extents. Every one must contain
    /// the requested element, even if its descriptor inventory is empty.
    pub(crate) fn has_roster_element_at(
        &self,
        path: &[DescriptorPathSegment],
        expected: StructuralTypeId,
        index: usize,
    ) -> bool {
        self.all_selected_origins(path, |origin| {
            matches!(origin, DescriptorStoredOrigin::Carried { element, elements }
                if *element == expected && index < elements.len())
        })
    }

    /// Visit matching leaves in declaration order. An exact slot may be
    /// empty (Some(false)), but each indexed selection needs at least one
    /// origin across its alternatives. An unresolved branch fails the walk.
    fn visit_origin_slices<'slot>(
        &'slot self,
        path: &[DescriptorPathSegment],
        visit: &mut impl FnMut(&'slot [DescriptorStoredOrigin]) -> Option<()>,
    ) -> Option<bool> {
        let suffix = path.strip_prefix(self.path.as_slice())?;
        if suffix.is_empty() {
            visit(&self.origins)?;
            return Some(!self.origins.is_empty());
        }
        let (DescriptorPathSegment::FixedIndex(ordinal), suffix) = suffix.split_first()? else {
            return None;
        };
        let ordinal = usize::try_from(*ordinal).ok()?;
        let mut found = false;
        for origin in &self.origins {
            let DescriptorStoredOrigin::Carried { elements, .. } = origin else {
                return None;
            };
            let slot = Self::matching(elements.get(ordinal)?, suffix)?;
            found |= slot.visit_origin_slices(suffix, visit)?;
        }
        found.then_some(true)
    }

    pub(crate) fn visit<'a, Error>(
        &'a self,
        containing_type: StructuralTypeId,
        prefix: &mut Vec<DescriptorPathSegment>,
        visit: &mut impl FnMut(
            &[DescriptorPathSegment],
            StructuralTypeId,
            &'a Self,
        ) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let length = prefix.len();
        prefix.extend_from_slice(&self.path);
        let result = (|| {
            visit(prefix, containing_type, self)?;
            for origin in &self.origins {
                if let DescriptorStoredOrigin::Carried { element, elements } = origin {
                    for (ordinal, slots) in elements.iter().enumerate() {
                        prefix.push(DescriptorPathSegment::FixedIndex(ordinal as u64));
                        for slot in slots {
                            slot.visit(*element, prefix, visit)?;
                        }
                        prefix.pop();
                    }
                }
            }
            Ok(())
        })();
        prefix.truncate(length);
        result
    }
}

pub struct DescriptorPlace {
    /// The canonical declaration's actual producer, retained once while
    /// adapting its instruction. Roster queries need not rescan the body.
    pub producer: Option<DescriptorPosition>,
    pub place: PlaceId,
    pub definition: DescriptorDefinition,
}

pub enum DescriptorDefinition {
    Parameter {
        position: usize,
        access: StructuralAccess,
        structural_type: StructuralTypeId,
    },
    Arrival {
        access: StructuralAccess,
    },
    Local,
    Literal,
}

impl DescriptorDefinition {
    pub(crate) fn has_independent_storage(&self) -> bool {
        match self {
            Self::Parameter { access, .. } | Self::Arrival { access } => {
                *access == StructuralAccess::Owned
            }
            Self::Local | Self::Literal => true,
        }
    }
}

pub(crate) fn external_backing<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> bool {
    (0..=path.len()).any(|length| {
        let Some(declaration) =
            crate::runtime_structural_path_tip(types.clone(), root, &path[..length])
        else {
            return false;
        };
        if matches!(
            declaration.shape,
            StructuralTypeShape::Reference {
                access: terminal_psi::reading_borrow_pair_pattern!(),
                ..
            } | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::ByteSequence(
                    ByteSequenceCarrier::BorrowedView {
                        access: None | Some(terminal_psi::reading_borrow_pair_pattern!())
                    } | ByteSequenceCarrier::BoundedView {
                        access: None | Some(terminal_psi::reading_borrow_pair_pattern!()),
                        ..
                    }
                )
        ) {
            return true;
        }
        let Some(StructuralPathSegment::Field(identity)) = path.get(length) else {
            return false;
        };
        let (terminal_psi::record_or_mixed_shape_pattern!(fields)) = &declaration.shape else {
            return false;
        };
        terminal_psi::live_field_by_identity(fields, *identity)
            .and_then(|field| field.field_type.byte_sequence_carrier())
            .is_some_and(|carrier| {
                matches!(
                    carrier,
                    ByteSequenceCarrier::BorrowedView {
                        access: None | Some(terminal_psi::reading_borrow_pair_pattern!())
                    } | ByteSequenceCarrier::BoundedView {
                        access: None | Some(terminal_psi::reading_borrow_pair_pattern!()),
                        ..
                    }
                )
            })
    })
}

pub fn terminal_graph(module: &TerminalModule) -> Vec<DescriptorMachine> {
    terminal_graph_for(module, DescriptorSlotKind::Views, &[]).unwrap_or_default()
}

pub fn terminal_borrowed_storage_graph_from(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = MachineId>,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
) -> Result<Vec<DescriptorMachine>, DescriptorGraphError> {
    terminal_graph_closure(
        module,
        roots,
        DescriptorSlotKind::BorrowedStorage,
        selected_calls,
    )
}

#[derive(Clone, Copy, Default)]
pub(crate) struct GenericCallInputs<'a> {
    pub nominal: &'a [terminal_psi::generic_calls::NominalCallType],
    pub scoped: Option<&'a arena::IdTable<MachineId, &'a [usize]>>,
}

pub fn terminal_borrowed_storage_graph_with_generic_calls(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = MachineId>,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    nominal: &[terminal_psi::generic_calls::NominalCallType],
    scoped: &arena::IdTable<MachineId, &[usize]>,
) -> Result<Vec<DescriptorMachine>, DescriptorGraphError> {
    terminal_graph_rows_with_generic_calls(
        module,
        roots,
        DescriptorSlotKind::BorrowedStorage,
        selected_calls,
        GenericCallInputs {
            nominal,
            scoped: Some(scoped),
        },
    )
    .into_iter()
    .collect()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DescriptorGraphError {
    InexactReferenceBacking {
        machine: MachineId,
        position: DescriptorPosition,
    },
    MissingOrAmbiguousMachine(MachineId),
    IncompleteMachine {
        machine: MachineId,
        position: Option<DescriptorPosition>,
        successor: Option<(semantic_vocabulary::EdgeId, semantic_vocabulary::BlockId)>,
        detail: Option<&'static str>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FlowLocationError {
    InexactReferenceBacking,
    InvalidStorage(&'static str),
}

impl FlowLocationError {
    pub(crate) fn at(
        self,
        machine: MachineId,
        position: DescriptorPosition,
    ) -> DescriptorGraphError {
        match self {
            Self::InexactReferenceBacking => {
                DescriptorGraphError::InexactReferenceBacking { machine, position }
            }
            Self::InvalidStorage(detail) => DescriptorGraphError::IncompleteMachine {
                machine,
                position: Some(position),
                successor: None,
                detail: Some(detail),
            },
        }
    }
}

impl DescriptorGraphError {
    /// Report a location only when the operation ID is unique and its
    /// instruction matches. Other failures retain only the machine.
    pub fn at_operation(
        module: &TerminalModule,
        machine: MachineId,
        operation: &Operation,
        detail: &'static str,
    ) -> Self {
        let position = exactly_one(module.machines.iter(), |row| row.id == machine)
            .and_then(|machine| {
                exactly_one(
                    machine.blocks.iter().flat_map(|block| {
                        block
                            .operations
                            .iter()
                            .enumerate()
                            .filter_map(move |(index, row)| {
                                (row.id == operation.id).then_some((block.id, index, row))
                            })
                    }),
                    |_| true,
                )
                .and_then(|(block, index, row)| (row == operation).then_some((block, index)))
            })
            .and_then(|(block, index)| u32::try_from(index).ok().map(|index| (block, index)));
        Self::IncompleteMachine {
            machine,
            position,
            successor: None,
            detail: Some(detail),
        }
    }

    pub const fn detail(self) -> Option<&'static str> {
        match self {
            Self::IncompleteMachine { detail, .. } => detail,
            Self::InexactReferenceBacking { .. } => {
                Some("reference use without exact live backing correspondence")
            }
            Self::MissingOrAmbiguousMachine(_) => None,
        }
    }

    pub const fn machine(self) -> MachineId {
        match self {
            Self::MissingOrAmbiguousMachine(machine)
            | Self::InexactReferenceBacking { machine, .. }
            | Self::IncompleteMachine { machine, .. } => machine,
        }
    }

    /// Resolve only an actual operation in the failed machine. Terminator
    /// failures retain their block and edge without becoming operations.
    pub fn operation(self, module: &TerminalModule) -> Option<semantic_vocabulary::OperationId> {
        self.operation_row(module).map(|operation| operation.id)
    }

    pub(crate) const fn position(self) -> Option<DescriptorPosition> {
        match self {
            Self::InexactReferenceBacking { position, .. } => Some(position),
            Self::IncompleteMachine { position, .. } => position,
            Self::MissingOrAmbiguousMachine(_) => None,
        }
    }

    fn operation_row(self, module: &TerminalModule) -> Option<&Operation> {
        let (block, index) = self.position()?;
        let machine = self.machine();
        let machine = exactly_one(module.machines.iter(), |row| row.id == machine)?;
        let block = exactly_one(machine.blocks.iter(), |row| row.id == block)?;
        block.operations.get(usize::try_from(index).ok()?)
    }

    /// A dependency may fail while another machine requests its closure.
    /// Keep that dependency's actual declaration in the diagnostic rather
    /// than blaming the first requested root or erasing the graph error.
    pub fn in_module(self, module: &TerminalModule) -> String {
        let name = exactly_one(module.machines.iter(), |machine| {
            machine.id == self.machine()
        })
        .and_then(|machine| machine.declaration.as_ref())
        .and_then(|declaration| module.identities.text(declaration.callable));
        let mut detail = self.to_string();
        if let Some(operation) = self.operation_row(module) {
            detail.push_str(&format!(
                "; checking {} ({:?})",
                crate::OperationSemanticTag::for_operation(&operation.kind).name(),
                operation.id
            ));
            if let Some(call) = operation.declared_invocation() {
                detail.push_str(&format!("; invocation target {:?}", call.callee));
                if let Some(required) = call.required_contract {
                    detail.push_str(&format!("; required contract {required:?}"));
                }
            }
        }
        if let Some((source, index)) = self.position()
            && let Some(machine) =
                exactly_one(module.machines.iter(), |row| row.id == self.machine())
            && let Some(block) = exactly_one(machine.blocks.iter(), |row| row.id == source)
            && usize::try_from(index).ok() == Some(block.operations.len())
        {
            let kind = match &block.terminator {
                Terminator::EliminateEmpty { .. } => "EliminateEmpty",
                Terminator::InvokeNoNormal { .. } => "InvokeNoNormal",
                Terminator::ExternalCompletion { .. } => "ExternalCompletion",
                Terminator::Jump { .. } => "Jump",
                Terminator::Conditional { .. } => "Conditional",
                Terminator::StructuralCase { .. } => "StructuralCase",
                Terminator::Return { .. } => "Return",
                Terminator::ReturnUnit { .. } => "ReturnUnit",
                Terminator::ReturnStructural { .. } => "ReturnStructural",
                Terminator::Crash { .. } => "Crash",
                Terminator::PrivilegeExit { .. } => "PrivilegeExit",
            };
            detail.push_str(&format!("; terminator {kind}"));
            if let Terminator::ReturnStructural { source, .. } = block.terminator {
                detail.push_str(&format!(
                    "; returned source {source:?} type {:?}; declared structural result {:?}",
                    machine.structural_place_type(source),
                    machine.result.structural(),
                ));
            }
        }
        if let Self::IncompleteMachine {
            position: Some((source, _)),
            successor: Some((identity, target)),
            ..
        } = self
            && let Some(machine) =
                exactly_one(module.machines.iter(), |row| row.id == self.machine())
        {
            if let Some(block) = exactly_one(machine.blocks.iter(), |row| row.id == source) {
                let mut scalar_arguments = None;
                let structural_arguments = match &block.terminator {
                    Terminator::Jump {
                        edge,
                        arguments,
                        structural_arguments,
                        ..
                    } if *edge == identity => {
                        scalar_arguments = Some(arguments.as_slice());
                        Some(structural_arguments.as_slice())
                    }
                    Terminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => [when_true, when_false]
                        .into_iter()
                        .find(|row| row.edge == identity)
                        .map(|row| {
                            scalar_arguments = Some(row.arguments.as_slice());
                            row.structural_arguments.as_slice()
                        }),
                    Terminator::StructuralCase {
                        source,
                        path,
                        cases,
                    } => cases.iter().find(|row| row.edge == identity).map(|row| {
                        detail.push_str(&format!(
                            "; case payload actuals {:?} from {source:?} via {path:?} case {:?}",
                            row.payload_fields, row.case,
                        ));
                        row.structural_arguments.as_slice()
                    }),
                    _ => None,
                };
                if let Some(arguments) = scalar_arguments {
                    let types = payload_predicates::TerminalScalarExpressions::new(machine);
                    let actual = arguments
                        .iter()
                        .map(|value| (*value, types.scalar_type(*value)))
                        .collect::<Vec<_>>();
                    detail.push_str(&format!("; scalar actuals {actual:?}"));
                }
                if let Some(arguments) = structural_arguments {
                    let actual = arguments
                        .iter()
                        .map(|argument| {
                            let root = machine.structural_place_type(argument.place);
                            let selected = root
                                .and_then(|root| {
                                    crate::runtime_structural_path_tip(
                                        module.types.structural_types.iter(),
                                        root,
                                        &argument.path,
                                    )
                                })
                                .map(|row| row.id);
                            (argument, selected)
                        })
                        .collect::<Vec<_>>();
                    detail.push_str(&format!("; structural actuals {actual:?}"));
                }
            }
            if let Some(target) = exactly_one(machine.blocks.iter(), |row| row.id == target) {
                detail.push_str(&format!(
                    "; target scalar parameters {:?}; target structural parameters {:?}",
                    target.parameters, target.structural_parameters,
                ));
            }
        }
        if let Some(name) = name {
            detail.push_str("; declaration ");
            detail.push_str(&application_identity::type_identity::callable_display_path(
                name,
            ));
        }
        detail
    }
}

impl std::fmt::Display for DescriptorGraphError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MissingOrAmbiguousMachine(machine) => write!(
                formatter,
                "descriptor storage closure has no unique machine {machine:?}"
            ),
            Self::IncompleteMachine { .. } | Self::InexactReferenceBacking { .. } => {
                let machine = self.machine();
                let position = self.position();
                let detail = self
                    .detail()
                    .unwrap_or("descriptor storage flow cannot be reconstructed");
                write!(formatter, "{detail} for machine {machine:?}")?;
                if let Some((block, index)) = position {
                    write!(formatter, " at block {block:?}, position {index}")?;
                }
                if let Self::IncompleteMachine {
                    successor: Some((edge, target)),
                    ..
                } = self
                {
                    write!(formatter, "; successor {edge:?} to block {target:?}")?;
                }
                Ok(())
            }
        }
    }
}

impl std::error::Error for DescriptorGraphError {}

pub(crate) fn terminal_graph_closure(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = MachineId>,
    kind: DescriptorSlotKind,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
) -> Result<Vec<DescriptorMachine>, DescriptorGraphError> {
    terminal_graph_rows(module, roots, kind, selected_calls)
        .into_iter()
        .collect()
}

// Row adaptation reads the module's machines sorted by identity.
fn terminal_graph_machine<'a>(
    machines: &[&'a TerminalMachine],
    identity: MachineId,
) -> Option<&'a TerminalMachine> {
    let position = machines
        .binary_search_by_key(&identity, |machine| machine.id)
        .ok()?;
    Some(machines[position])
}

// An unsupported body must not erase useful analyses of independent
// bodies. Keep its failure in the same roster: complete-closure consumers
// still reject it, while optional summaries retain their unknown ceiling.
pub(crate) fn terminal_graph_rows(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = MachineId>,
    kind: DescriptorSlotKind,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
) -> Vec<Result<DescriptorMachine, DescriptorGraphError>> {
    terminal_graph_rows_with_generic_calls(
        module,
        roots,
        kind,
        selected_calls,
        GenericCallInputs::default(),
    )
}

fn terminal_graph_rows_with_generic_calls(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = MachineId>,
    kind: DescriptorSlotKind,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    generic_calls: GenericCallInputs<'_>,
) -> Vec<Result<DescriptorMachine, DescriptorGraphError>> {
    match crate::module_analyses::ModuleAnalyses::new(module) {
        Ok(analyses) => analyses.closure_rows(kind, roots, selected_calls, generic_calls),
        Err(error) => vec![Err(error)],
    }
}

pub fn terminal_reference_graph_from(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = MachineId>,
) -> Result<Vec<DescriptorMachine>, DescriptorGraphError> {
    terminal_graph_closure(module, roots, DescriptorSlotKind::References, &[])
}

pub fn terminal_reference_graph(module: &TerminalModule) -> Vec<DescriptorMachine> {
    terminal_graph_for(module, DescriptorSlotKind::References, &[]).unwrap_or_default()
}

pub(crate) fn terminal_residence_rules(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    machine: &terminal_psi::TerminalMachine,
) -> Option<descriptor_lifetimes::DescriptorResidenceRules> {
    terminal_flow::residence_rules(module, types, machine)
}

pub fn terminal_access_origin_graph(
    module: &TerminalModule,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
) -> Option<Vec<DescriptorMachine>> {
    terminal_graph_for(module, DescriptorSlotKind::AccessOrigins, selected_calls)
}

pub(crate) fn terminal_graph_for(
    module: &TerminalModule,
    kind: DescriptorSlotKind,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
) -> Option<Vec<DescriptorMachine>> {
    crate::module_analyses::ModuleAnalyses::new(module)
        .ok()?
        .module_rows(kind, selected_calls)
}
