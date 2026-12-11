pub(crate) use super::replay;

pub(crate) use crate::exactly_one::exactly_one;
pub(crate) use std::collections::{BTreeMap, BTreeSet};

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
pub(crate) use payload_history::completed_payload_contract;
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
pub(crate) use contents::payload_memberships;
pub use contents::{
    DescriptorContentsOperand, DescriptorContentsQuery, DescriptorContentsStep,
    DescriptorContentsTransfer, DescriptorPayloadTarget, DescriptorStoreFlow,
    ElementPayloadMemberships, PayloadMembershipContract, descriptor_contents_query,
    descriptor_contents_query_with, descriptor_contents_transfers, descriptor_leaf_store,
    descriptor_scalar_arguments, element_payload_memberships, entry_selector,
    terminal_payload_contract,
};

#[cfg(test)]
pub(crate) use contents::descriptor_storage_use_source;
pub(crate) use contents::{
    contents_membership_path, descriptor_contents_query_with_indexed,
    descriptor_leaf_store_indexed, descriptor_storage_use_source_indexed, inline_selected_index,
};
pub use payload_history::PayloadMembershipHistory;
pub(crate) use payload_history::current_selected_payload_contract;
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
    unchanged_stored_scalar_sources,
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
pub use scalar_contracts::{case_payload_scalar_types, instantiate_payload_scalar_guarantees};
pub use transfer_sources::validate_transfer_source_memberships;
pub(crate) mod owned_shape;
pub(crate) use owned_shape::{
    owned_shared_byte_descriptor_shape, plain_owned_shape, plain_owned_shape_indexed,
};
#[path = "invocation/invocation.rs"]
pub(crate) mod invocation;
#[path = "invocation/private_parameters.rs"]
mod private_parameters;
pub use private_parameters::PrivateStorage;
#[path = "invocation/provider.rs"]
pub(crate) mod provider_invocation;
pub use provider_invocation::{owned_activation_prepare_invocation, provider_invocation};
pub(crate) use provider_invocation::{
    provider_invocation_with_write_effect_indexed, provider_outputs_cover_writable_slots,
    provider_outputs_cover_writable_slots_indexed,
};
mod definitions;
#[path = "terminal_flow/terminal_flow.rs"]
pub(crate) mod terminal_flow;
pub use invocation::{
    DescriptorMachineSignature, machine_invocation_for_signature, public_invocation,
    writable_descriptor_slots,
};
pub(crate) use invocation::{
    machine_invocation, public_invocation_indexed, public_result_slots,
    public_result_slots_indexed, writable_descriptor_slots_indexed,
};
pub use replay::{
    DescriptorAnalysis, DescriptorPositionObservations, DescriptorResultContents,
    DescriptorSlotInventory, DescriptorSlotKind, DescriptorSourceObservation,
    DescriptorSourceObservations, DescriptorStoredEffect, DescriptorStoredOrigin,
    LocalReturnBacking, ModuleSummaries, UnknownContentsKind, UnknownDescriptorContents,
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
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

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DescriptorSourceOrigin {
    OwnerBacking(replay::OwnerBacking<DescriptorSourceOrigin>),
    Provider(DescriptorProviderOrigin<DescriptorSourceOrigin>),
    Backing(DescriptorCallOrigin),
    IncomingSlot(DescriptorLocation),
    IncomingContents {
        query: DescriptorContentsQuery,
        projection: Projection,
    },
}

impl replay::OwnerBacking<DescriptorSourceOrigin> {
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

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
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

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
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

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct DescriptorLifetimeDebt<Origin> {
    pub origin: Origin,
    pub access: StructuralAccess,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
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
pub struct FlatIdMap<K, V>(Vec<(K, V)>);

pub enum FlatIdMapEntry<'map, K, V> {
    Occupied(FlatIdMapOccupiedEntry<'map, K, V>),
    Vacant(FlatIdMapVacantEntry<'map, K, V>),
}

pub struct FlatIdMapOccupiedEntry<'map, K, V> {
    rows: &'map mut Vec<(K, V)>,
    index: usize,
}

pub struct FlatIdMapVacantEntry<'map, K, V> {
    rows: &'map mut Vec<(K, V)>,
    index: usize,
    key: K,
}

impl<'map, K, V> FlatIdMapEntry<'map, K, V> {
    pub fn or_insert(self, default_value: V) -> &'map mut V {
        match self {
            Self::Occupied(occupied) => &mut occupied.rows[occupied.index].1,
            Self::Vacant(vacant) => {
                let insertion_index = vacant.index;
                vacant
                    .rows
                    .insert(insertion_index, (vacant.key, default_value));
                &mut vacant.rows[insertion_index].1
            }
        }
    }

    pub fn or_insert_with(self, make_default: impl FnOnce() -> V) -> &'map mut V {
        match self {
            Self::Occupied(occupied) => &mut occupied.rows[occupied.index].1,
            Self::Vacant(vacant) => {
                let insertion_index = vacant.index;
                vacant
                    .rows
                    .insert(insertion_index, (vacant.key, make_default()));
                &mut vacant.rows[insertion_index].1
            }
        }
    }

    pub fn or_default(self) -> &'map mut V
    where
        V: Default,
    {
        self.or_insert_with(V::default)
    }
}

impl<K, V> Default for FlatIdMap<K, V> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<K: Ord, V> FlatIdMap<K, V> {
    pub fn new() -> Self {
        Self(Vec::new())
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        self.0
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .ok()
            .map(|index| &self.0[index].1)
    }

    pub fn contains_key(&self, key: &K) -> bool {
        self.0
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .is_ok()
    }

    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        if self.0.last().is_none_or(|(last_key, _)| *last_key < key) {
            self.0.push((key, value));
            return None;
        }
        match self
            .0
            .binary_search_by(|(entry_key, _)| entry_key.cmp(&key))
        {
            Ok(index) => Some(std::mem::replace(&mut self.0[index].1, value)),
            Err(index) => {
                self.0.insert(index, (key, value));
                None
            }
        }
    }

    pub fn entry(&mut self, key: K) -> FlatIdMapEntry<'_, K, V> {
        if self.0.last().is_none_or(|(last_key, _)| *last_key < key) {
            let index = self.0.len();
            return FlatIdMapEntry::Vacant(FlatIdMapVacantEntry {
                rows: &mut self.0,
                index,
                key,
            });
        }
        match self
            .0
            .binary_search_by(|(entry_key, _)| entry_key.cmp(&key))
        {
            Ok(index) => FlatIdMapEntry::Occupied(FlatIdMapOccupiedEntry {
                rows: &mut self.0,
                index,
            }),
            Err(index) => FlatIdMapEntry::Vacant(FlatIdMapVacantEntry {
                rows: &mut self.0,
                index,
                key,
            }),
        }
    }

    pub fn retain(&mut self, mut predicate: impl FnMut(&K, &mut V) -> bool) {
        self.0.retain_mut(|(key, value)| predicate(key, value));
    }

    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        let index = self
            .0
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .ok()?;
        Some(&mut self.0[index].1)
    }

    pub fn remove(&mut self, key: &K) -> Option<V> {
        let index = self
            .0
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .ok()?;
        Some(self.0.remove(index).1)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.0.iter().map(|(_, value)| value)
    }

    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.0.iter_mut().map(|(_, value)| value)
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

    fn sort_and_dedup_last_wins(&mut self) {
        if self.0.len() <= 1 {
            return;
        }
        if !self
            .0
            .is_sorted_by(|(left_key, _), (right_key, _)| left_key <= right_key)
        {
            self.0
                .sort_by(|(left_key, _), (right_key, _)| left_key.cmp(right_key));
        }
        let mut write_index = 0usize;
        for read_index in 1..self.0.len() {
            if self.0[write_index].0 == self.0[read_index].0 {
                self.0.swap(write_index, read_index);
            } else {
                write_index += 1;
                if write_index != read_index {
                    self.0.swap(write_index, read_index);
                }
            }
        }
        self.0.truncate(write_index + 1);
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

impl<K: Ord, V> Extend<(K, V)> for FlatIdMap<K, V> {
    fn extend<T: IntoIterator<Item = (K, V)>>(&mut self, iter: T) {
        let mut needs_sort = false;
        for (key, value) in iter {
            if !needs_sort && self.0.last().is_none_or(|(last_key, _)| *last_key < key) {
                self.0.push((key, value));
            } else {
                needs_sort = true;
                self.0.push((key, value));
            }
        }
        if needs_sort {
            self.sort_and_dedup_last_wins();
        }
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for FlatIdMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        let mut map = Self::new();
        map.extend(iter);
        map
    }
}

impl<K: Ord, V, const N: usize> From<[(K, V); N]> for FlatIdMap<K, V> {
    fn from(rows: [(K, V); N]) -> Self {
        rows.into_iter().collect()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatIdSet<K>(Vec<K>);

impl<K> Default for FlatIdSet<K> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<K: Ord> FlatIdSet<K> {
    pub fn new() -> Self {
        Self(Vec::new())
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    pub fn contains(&self, key: &K) -> bool {
        self.0.binary_search(key).is_ok()
    }

    pub fn insert(&mut self, key: K) -> bool {
        if self.0.last().is_none_or(|last_key| *last_key < key) {
            self.0.push(key);
            return true;
        }
        match self.0.binary_search(&key) {
            Ok(_) => false,
            Err(index) => {
                self.0.insert(index, key);
                true
            }
        }
    }

    pub fn remove(&mut self, key: &K) -> bool {
        let Ok(index) = self.0.binary_search(key) else {
            return false;
        };
        self.0.remove(index);
        true
    }

    pub fn retain(&mut self, mut predicate: impl FnMut(&K) -> bool) {
        self.0.retain(|key| predicate(key));
    }

    pub fn iter(&self) -> std::slice::Iter<'_, K> {
        self.0.iter()
    }
}

impl<'a, K> IntoIterator for &'a FlatIdSet<K> {
    type Item = &'a K;
    type IntoIter = std::slice::Iter<'a, K>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<K> IntoIterator for FlatIdSet<K> {
    type Item = K;
    type IntoIter = std::vec::IntoIter<K>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<K: Ord> Extend<K> for FlatIdSet<K> {
    fn extend<T: IntoIterator<Item = K>>(&mut self, iter: T) {
        let mut needs_sort = false;
        for key in iter {
            if !needs_sort && self.0.last().is_none_or(|last_key| *last_key < key) {
                self.0.push(key);
            } else {
                needs_sort = true;
                self.0.push(key);
            }
        }
        if needs_sort {
            self.0.sort_unstable();
            self.0.dedup();
        }
    }
}

impl<K: Ord> FromIterator<K> for FlatIdSet<K> {
    fn from_iter<T: IntoIterator<Item = K>>(iter: T) -> Self {
        let mut set = Self::new();
        set.extend(iter);
        set
    }
}

impl<K: Ord, const N: usize> From<[K; N]> for FlatIdSet<K> {
    fn from(rows: [K; N]) -> Self {
        rows.into_iter().collect()
    }
}

pub struct DescriptorMachine {
    pub id: MachineId,
    pub returns: Option<Vec<(DescriptorPosition, DescriptorLocation)>>,
    /// Sorted by place identity with no duplicate declarations.
    pub places: Vec<DescriptorPlace>,
    pub place_types: FlatIdMap<PlaceId, StructuralTypeId>,
    pub entry: DescriptorPosition,
    pub flow: FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    pub case_constructors: FlatIdMap<DescriptorPosition, Vec<DescriptorCasePredicate>>,
    /// `EstablishZeroedStructural` operations whose result type contains at
    /// least one zero-initialized sum. Kept symbolically as `(place, type)`
    /// rather than expanding every fixed-array element into `case_constructors`.
    pub zeroed_case_roots: FlatIdMap<DescriptorPosition, (PlaceId, StructuralTypeId)>,
    pub case_successors: FlatIdMap<DescriptorPosition, Vec<(DescriptorCasePredicate, bool)>>,
    pub originations:
        FlatIdMap<DescriptorPosition, Vec<(DescriptorLocation, DescriptorCallOrigin)>>,
    pub projections:
        FlatIdMap<(DescriptorPosition, DescriptorLocation, DescriptorLocation), Projection>,
    pub contents_queries: DescriptorReadQueries,
    pub contents_transfers: FlatIdMap<DescriptorPosition, Vec<DescriptorContentsTransfer>>,
    pub payload_producers: FlatIdMap<DescriptorPosition, PlaceId>,
    pub payload_entry_predicates: Option<(PropositionContext, Vec<Proposition>)>,
    /// Only literal definitions have rows. Their value IDs are sorted and
    /// unique within this machine. Their ordinals survive calls.
    pub unsigned_index_literals: Vec<(ValueId, u64)>,
    pub payload_scalar_definitions: FlatIdMap<DescriptorPosition, Vec<ValueId>>,
    pub payload_scalar_postconditions: FlatIdMap<DescriptorPosition, Vec<Proposition>>,
    pub payload_scalar_parameters: FlatIdMap<semantic_vocabulary::BlockId, Vec<ValueId>>,
    pub scalar_payload_reads: FlatIdMap<DescriptorPosition, Vec<(DescriptorLocation, ScalarTerm)>>,
    pub payload_edge_predicates: FlatIdMap<DescriptorPosition, Vec<Option<Proposition>>>,
    pub payload_scalar_bindings: FlatIdMap<DescriptorPosition, Vec<Vec<(ValueId, ScalarTerm)>>>,
    pub scalar_payload_writes: FlatIdMap<DescriptorPosition, Vec<(DescriptorLocation, ScalarTerm)>>,
    pub payload_invalidations: FlatIdMap<DescriptorPosition, Vec<Option<DescriptorContentsQuery>>>,
    /// Private caller inputs and inline tags that a checked call cannot reach through its arguments.
    pub private_storage: PrivateStorage,
    pub unresolved_contents_writes: FlatIdSet<DescriptorPosition>,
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
        .entry(position)
        .or_insert_with(|| Some(Vec::new()))
        .as_mut()?;
    if !calls.is_empty()
        && (matches!(
            call.owner,
            DescriptorInvocationOwner::Operation(_) | DescriptorInvocationOwner::InvokeNoNormal(_)
        ) || matches!(
            calls[0].owner,
            DescriptorInvocationOwner::Operation(_) | DescriptorInvocationOwner::InvokeNoNormal(_)
        ))
    {
        return None;
    }
    if calls.last().is_some_and(|last| last.owner < call.owner) {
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
        matches!(
            call.owner,
            DescriptorInvocationOwner::Operation(_) | DescriptorInvocationOwner::InvokeNoNormal(_)
        )
        .then_some(call)
    }

    pub fn invocation(
        &self,
        position: DescriptorPosition,
        owner: DescriptorInvocationOwner,
    ) -> Option<&DescriptorInvocation> {
        // Prepared replay validates the entire owner roster once before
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
        for (&position, calls) in &self.calls {
            let step = self.flow.get(&position)?;
            let Some(calls) = calls else {
                continue;
            };
            if calls.is_empty() || !calls.windows(2).all(|rows| rows[0].owner < rows[1].owner) {
                return None;
            }
            if matches!(
                calls[0].owner,
                DescriptorInvocationOwner::Operation(_)
                    | DescriptorInvocationOwner::InvokeNoNormal(_)
            ) {
                if calls.len() != 1 {
                    return None;
                }
                continue;
            }
            let is_normal_exit = self.normal_exits.contains(&position);
            let mut exit_edge = None;
            let mut large_successor_edges: Option<Vec<semantic_vocabulary::EdgeId>> = None;
            if is_normal_exit {
                if !step.successors.is_empty() {
                    return None;
                }
            } else if step.successors.len() <= 8 {
                for (index, edge) in step.successors.iter().enumerate() {
                    if let Some(edge_id) = edge.edge
                        && step.successors[..index]
                            .iter()
                            .any(|prev| prev.edge == Some(edge_id))
                    {
                        return None;
                    }
                }
            } else {
                let mut edges: Vec<semantic_vocabulary::EdgeId> = step
                    .successors
                    .iter()
                    .filter_map(|edge| edge.edge)
                    .collect();
                edges.sort_unstable();
                if edges.windows(2).any(|pair| pair[0] == pair[1]) {
                    return None;
                }
                large_successor_edges = Some(edges);
            }
            for call in calls {
                let DescriptorInvocationOwner::Cleanup { edge, .. } = call.owner else {
                    return None;
                };
                if is_normal_exit {
                    if !step.successors.is_empty()
                        || exit_edge.is_some_and(|selected| selected != edge)
                    {
                        return None;
                    }
                    exit_edge = Some(edge);
                } else {
                    let has_edge = match &large_successor_edges {
                        Some(edges) => edges.binary_search(&edge).is_ok(),
                        None => step.successors.iter().any(|succ| succ.edge == Some(edge)),
                    };
                    if !has_edge {
                        return None;
                    }
                }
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
        let ty = *self.place_types.get(&root)?;
        let StructuralTypeShape::ElementView {
            element,
            access: None | Some(StructuralAccess::SharedBorrow),
        } = find_type(ty)?.shape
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
    let Some(selections) = crate::structural::zeroed_structural::zeroed_sum_selections_indexed(
        &index,
        structural_type,
    ) else {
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
    pub native_address_arguments: Vec<NativeAddressActual>,
    pub scalar_arguments: Vec<(ValueId, semantic_vocabulary::ScalarTerm)>,
    pub owner: DescriptorInvocationOwner,
    pub target: DescriptorInvocationTarget,
    pub arguments: Vec<Option<DescriptorLocation>>,
    pub argument_contents: Vec<Option<DescriptorContentsQuery>>,
    pub result: Option<DescriptorLocation>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProviderWriteEffect {
    /// General opaque boundary call: may write any reachable storage.
    Opaque,
    /// Writes no caller storage (e.g. a read-only boundary without native
    /// write reach, or `CheckedBoundaryExecution::AccessView` borrowing only
    /// `toolchain::Extent` descriptors).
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
            // Keep the supplied address during storage replay, and preserve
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
    pub path: Vec<DescriptorPathSegment>,
    pub origins: Vec<DescriptorStoredOrigin>,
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
                let origins = Self::matching(account.1, prefix)?.origins_at(prefix)?;
                crate::descriptors::replay::DescriptorStoredOrigin::element_at(
                    &origins, element, ordinal,
                )?;
                Some(element)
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
        slots: &'slots [Self],
        path: &[DescriptorPathSegment],
    ) -> Option<&'slots Self> {
        // Machine result accounts are ordered once by their owner. Query
        // the longest recorded prefix instead of rescanning every sibling.
        match slots {
            [] => None,
            [slot] => path.starts_with(slot.path.as_slice()).then_some(slot),
            _ => {
                let upper = slots.partition_point(|slot| slot.path.as_slice() <= path);
                let search = &slots[..upper];
                if search.is_empty() {
                    return None;
                }
                for length in (0..=path.len()).rev() {
                    if let Ok(index) =
                        search.binary_search_by(|slot| slot.path.as_slice().cmp(&path[..length]))
                    {
                        return search.get(index);
                    }
                }
                None
            }
        }
    }

    pub(crate) fn origins_at(
        &self,
        path: &[DescriptorPathSegment],
    ) -> Option<Vec<&DescriptorStoredOrigin>> {
        let suffix = path.strip_prefix(self.path.as_slice())?;
        if suffix.is_empty() {
            return Some(self.origins.iter().collect());
        }
        let (DescriptorPathSegment::FixedIndex(ordinal), suffix) = suffix.split_first()? else {
            return None;
        };
        let mut origins = Vec::new();
        for origin in &self.origins {
            let DescriptorStoredOrigin::Carried { elements, .. } = origin else {
                return None;
            };
            let slots = elements.get(usize::try_from(*ordinal).ok()?)?;
            let slot = Self::matching(slots, suffix)?;
            origins.extend(slot.origins_at(suffix)?);
        }
        (!origins.is_empty()).then_some(origins)
    }

    pub(crate) fn merge(&mut self, other: Self) -> Option<()> {
        if self.path != other.path {
            return None;
        }
        self.origins.extend(other.origins);
        Some(())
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

pub fn reconstruct_call_origins(
    types: &[StructuralTypeDeclaration],
    machines: &[DescriptorMachine],
    caller: MachineId,
    result: PlaceId,
) -> Option<Vec<DescriptorCallOrigin>> {
    replay::call_origins(types, machines, caller, result)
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
    MissingOrAmbiguousMachine(MachineId),
    IncompleteMachine {
        machine: MachineId,
        position: Option<DescriptorPosition>,
        successor: Option<(semantic_vocabulary::EdgeId, semantic_vocabulary::BlockId)>,
        detail: Option<&'static str>,
    },
}

pub(crate) const INEXACT_REFERENCE_BACKING: &str =
    "reference use without exact live backing correspondence";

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
            Self::MissingOrAmbiguousMachine(_) => None,
        }
    }

    pub const fn machine(self) -> MachineId {
        match self {
            Self::MissingOrAmbiguousMachine(machine) | Self::IncompleteMachine { machine, .. } => {
                machine
            }
        }
    }

    /// Resolve only an actual operation in the failed machine. Terminator
    /// failures retain their block and edge without becoming operations.
    pub fn operation(self, module: &TerminalModule) -> Option<semantic_vocabulary::OperationId> {
        self.operation_row(module).map(|operation| operation.id)
    }

    fn operation_row(self, module: &TerminalModule) -> Option<&Operation> {
        let Self::IncompleteMachine {
            machine,
            position: Some((block, index)),
            ..
        } = self
        else {
            return None;
        };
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
        if let Self::IncompleteMachine {
            position: Some((source, index)),
            ..
        } = self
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
            Self::IncompleteMachine {
                machine,
                position,
                successor,
                detail,
            } => {
                let detail = detail.unwrap_or("descriptor storage flow cannot be reconstructed");
                write!(formatter, "{detail} for machine {machine:?}")?;
                if let Some((block, index)) = position {
                    write!(formatter, " at block {block:?}, position {index}")?;
                }
                if let Some((edge, target)) = successor {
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

#[cfg(test)]
mod flat_table_tests {
    use super::{FlatIdMap, FlatIdSet};

    #[test]
    fn flat_id_map_supports_tail_fast_path_out_of_order_and_overwrite() {
        let mut map = FlatIdMap::new();
        assert!(map.is_empty());
        assert_eq!(map.insert(10u32, "ten"), None);
        assert_eq!(map.insert(20u32, "twenty"), None);
        assert_eq!(map.insert(5u32, "five"), None);
        assert_eq!(map.insert(15u32, "fifteen"), None);
        assert_eq!(map.insert(10u32, "TEN"), Some("ten"));
        assert_eq!(map.len(), 4);
        assert_eq!(
            map.iter()
                .map(|(&key, &value)| (key, value))
                .collect::<Vec<_>>(),
            vec![(5, "five"), (10, "TEN"), (15, "fifteen"), (20, "twenty")]
        );
        assert_eq!(
            map.values().copied().collect::<Vec<_>>(),
            vec!["five", "TEN", "fifteen", "twenty"]
        );
        for (&key, value) in map.iter_mut() {
            if key == 15 {
                *value = "FIFTEEN";
            }
        }
        assert_eq!(map.get(&15), Some(&"FIFTEEN"));
        assert_eq!(map.remove(&10), Some("TEN"));
        assert_eq!(map.remove(&10), None);
        map.retain(|&key, _| key != 20);
        assert_eq!(
            map.iter()
                .map(|(&key, &value)| (key, value))
                .collect::<Vec<_>>(),
            vec![(5, "five"), (15, "FIFTEEN")]
        );
        map.clear();
        assert!(map.is_empty());
    }

    #[test]
    fn flat_id_map_entry_and_extend_preserve_sorted_last_wins_order() {
        let mut map = FlatIdMap::<u32, Vec<u32>>::new();
        map.entry(3).or_default().push(30);
        map.entry(1).or_insert(vec![10]).push(11);
        map.entry(2).or_insert_with(|| vec![20]).push(21);
        map.entry(3).or_insert(vec![99]).push(31);
        assert_eq!(map[&1], vec![10, 11]);
        assert_eq!(map[&2], vec![20, 21]);
        assert_eq!(map[&3], vec![30, 31]);

        let mut extended = FlatIdMap::from([(2u32, "old_two"), (1u32, "one"), (2u32, "two")]);
        assert_eq!(extended.get(&2), Some(&"two"));
        extended.extend([(4u32, "four"), (5u32, "five")]);
        extended.extend([(3u32, "three"), (2u32, "TWO"), (5u32, "FIVE")]);
        assert_eq!(
            extended.into_iter().collect::<Vec<_>>(),
            vec![
                (1, "one"),
                (2, "TWO"),
                (3, "three"),
                (4, "four"),
                (5, "FIVE")
            ]
        );
    }

    #[test]
    fn flat_id_set_supports_sorted_insert_extend_remove_and_retain() {
        let mut set = FlatIdSet::new();
        assert!(set.is_empty());
        assert!(set.insert(10u32));
        assert!(set.insert(20u32));
        assert!(!set.insert(20u32));
        assert!(set.insert(5u32));
        assert!(set.insert(15u32));
        assert!(!set.insert(10u32));
        assert_eq!(set.len(), 4);
        assert!(set.contains(&15));
        assert!(!set.contains(&12));
        assert_eq!(set.iter().copied().collect::<Vec<_>>(), vec![5, 10, 15, 20]);

        assert!(set.remove(&10));
        assert!(!set.remove(&10));
        set.retain(|&key| key >= 15);
        assert_eq!(set.iter().copied().collect::<Vec<_>>(), vec![15, 20]);

        set.extend([25u32, 30u32]);
        set.extend([12u32, 20u32, 1u32]);
        assert_eq!(
            set.iter().copied().collect::<Vec<_>>(),
            vec![1, 12, 15, 20, 25, 30]
        );
        assert_eq!(
            FlatIdSet::from([3u32, 1u32, 2u32, 1u32])
                .into_iter()
                .collect::<Vec<_>>(),
            vec![1, 2, 3]
        );
        set.clear();
        assert!(set.is_empty());
    }
}
