// Anchor module for position-sensitive descriptor contents dataflow over `TerminalMachine`
// control-flow graphs.
//
// We track where borrowed descriptors (views, references, access views, and erased-lifetime
// carriers) point at each program position, along with sum/mixed case-flow narrowing and
// symbolic incoming-family joins. The module splits into:
//   - `engine/`: fixed-point worklist solver, abstract `State`, transfer functions, call
//     summary substitution, and per-position snapshot caching.
//   - `contents_queries.rs`: resolves indirect reads and writes through references, element
//     views, fixed arrays, and captured return rosters into live or incoming targets.
//   - `case_flow/`: tracks known sum/mixed tags, value-equality copy classes, and symbolic
//     zero-initialized subtrees (`ZeroedSubtree`) without exploding fixed arrays.
//   - `location_map.rs`: copy-on-write map from `DescriptorLocation` to abstract values,
//     splitting whole-place slots from projected subpaths.
//   - `module_summaries.rs` & `summary_interface.rs`: cross-machine summary publication,
//     SCC fixed-point iteration, and boundary serialization.
//   - `dispatch.rs`, `provider.rs`, `input_contents.rs`: public-dispatch realization joins,
//     access-view/slice provider origins, and retained input-debt queries.
//   - `analysis/`: public query facade (`DescriptorAnalysis`, `DescriptorSourceObservations`).
//
// This file itself owns the shared public vocabulary (`DescriptorSlotKind`,
// `DescriptorStoredOrigin`, `DescriptorStoredEffect`, `DescriptorResultContents`), the
// compact `WorkerResultTable` CSR layout, and slot-inventory enumeration (both unindexed
// and `StructuralTypeIndex`-cached template paths).

// Scope boundary: this subsystem computes sound, target-neutral origin sets and case facts
// on Terminal Psi; it does not emit diagnostics, enforce lifetime verdicts, or perform
// target ABI lowering. When a type exceeds the 4096-slot enumeration cap, crosses an
// unknown recursive referent, or hits an unlocated write, we fail closed (`None` or
// `contents_invalidated`) and let the lowered-form checker refuse the obligation.

use crate::descriptors::descriptor_lifetimes::{DescriptorPathSegment, descriptor_path};
use crate::descriptors::descriptor_results::*;
use crate::exactly_one::exactly_one;

mod input_contents;
pub(crate) use input_contents::{retained_input_debts_indexed, retained_parameter_debts};
mod location_map;
use location_map::LocationMap;

#[path = "analysis/analysis.rs"]
pub(crate) mod analysis;
#[path = "case_flow/case_flow.rs"]
pub(crate) mod case_flow;
pub(crate) mod contents_queries;
pub(crate) mod dispatch;
#[path = "engine/engine.rs"]
pub(crate) mod engine;
pub(crate) mod module_summaries;
pub(crate) mod provider;
pub(crate) mod summary_interface;
use crate::runtime_structural_path_tip;
/// A missing value and an unavailable dataflow result have different refusal reasons.
#[derive(Debug)]
pub enum DescriptorReadError {
    Unestablished(String),
    Unavailable(String),
}

pub use analysis::{
    DescriptorAnalysis, DescriptorSourceObservation, DescriptorSourceObservations,
    LocalReturnBacking,
};
use engine::DescriptorDataflow;

/// A physical place, or the native storage reached by a scalar formal.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum StorageWriteTarget {
    Storage(DescriptorLocation),
    NativeAddress(semantic_vocabulary::ValueId),
    Unlocated,
}

impl StorageWriteTarget {
    pub(crate) fn contains(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Storage(root), Self::Storage(location)) => root.contains(location),
            _ => self == other,
        }
    }
}

pub use module_summaries::ModuleSummaries;
use terminal_psi::find_structural_type;

/// Known reference origins and opaque value contents have different roles.
/// A contents packet records custody; it supplies no address or access mode.
#[derive(Clone)]
pub struct DescriptorResultContents {
    pub slots: Vec<DescriptorResultSlot>,
    pub unknown_contents: Vec<DescriptorResultSlot>,
    /// The flow retains all possible input loans for these descriptors.
    /// This lifetime account supplies no unique spatial origin.
    pub unresolved_slots: Vec<Vec<DescriptorPathSegment>>,
    /// Concrete referents at return slots reached from checked package initializers.
    pub(crate) package_referents: crate::packages::ReturnedReferences,
    pub(crate) case_facts: case_flow::ResultCases,
}

/// Flat CSR table of sorted unique `(path, sources)` rows for worker result slots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct WorkerResultTable<Source> {
    path_segments: Vec<DescriptorPathSegment>, // Concatenated paths for all rows; row `i` spans `path_ends[i - 1]..path_ends[i]`.
    path_ends: Vec<u32>, // Exclusive end offsets into `path_segments`; strictly sorted by row path for binary search.
    sources: Vec<Source>, // Concatenated origins for all rows; row `i` spans `source_ends[i - 1]..source_ends[i]`.
    source_ends: Vec<u32>, // Exclusive end offsets into `sources`; always same length as `path_ends`.
}

impl<Source> Default for WorkerResultTable<Source> {
    fn default() -> Self {
        Self {
            path_segments: Vec::new(),
            path_ends: Vec::new(),
            sources: Vec::new(),
            source_ends: Vec::new(),
        }
    }
}

impl<Source: PartialOrd> PartialOrd for WorkerResultTable<Source> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        self.iter().partial_cmp(other.iter())
    }
}

impl<Source: Ord> Ord for WorkerResultTable<Source> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.iter().cmp(other.iter())
    }
}

impl<Source> WorkerResultTable<Source> {
    pub(crate) fn len(&self) -> usize {
        self.path_ends.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.path_ends.is_empty()
    }

    pub(crate) fn path(&self, index: usize) -> &[DescriptorPathSegment] {
        let start = if index == 0 {
            0
        } else {
            self.path_ends[index - 1] as usize
        };
        let end = self.path_ends[index] as usize;
        &self.path_segments[start..end]
    }

    pub(crate) fn sources(&self, index: usize) -> &[Source] {
        let start = if index == 0 {
            0
        } else {
            self.source_ends[index - 1] as usize
        };
        let end = self.source_ends[index] as usize;
        &self.sources[start..end]
    }

    pub(crate) fn iter(
        &self,
    ) -> impl ExactSizeIterator<Item = (&[DescriptorPathSegment], &[Source])> + '_ {
        (0..self.path_ends.len()).map(|index| (self.path(index), self.sources(index)))
    }

    pub(crate) fn index_of(&self, path: &[DescriptorPathSegment]) -> Option<usize> {
        let mut low = 0usize;
        let mut high = self.path_ends.len();
        while low < high {
            let mid = low + (high - low) / 2;
            match self.path(mid).cmp(path) {
                std::cmp::Ordering::Less => low = mid + 1,
                std::cmp::Ordering::Greater => high = mid,
                std::cmp::Ordering::Equal => return Some(mid),
            }
        }
        None
    }

    pub(crate) fn push(
        &mut self,
        path: &[DescriptorPathSegment],
        sources: impl IntoIterator<Item = Source>,
    ) {
        self.path_segments.extend_from_slice(path);
        self.path_ends.push(
            u32::try_from(self.path_segments.len())
                .expect("WorkerResultTable path offset fits u32"),
        );
        self.sources.extend(sources);
        self.source_ends.push(
            u32::try_from(self.sources.len()).expect("WorkerResultTable source offset fits u32"),
        );
    }

    pub(crate) fn try_map_sources<Out>(
        &self,
        mut map: impl FnMut(&Source) -> Option<Out>,
    ) -> Option<WorkerResultTable<Out>> {
        let mut mapped_sources = Vec::with_capacity(self.sources.len());
        for source in &self.sources {
            mapped_sources.push(map(source)?);
        }
        Some(WorkerResultTable {
            path_segments: self.path_segments.clone(),
            path_ends: self.path_ends.clone(),
            sources: mapped_sources,
            source_ends: self.source_ends.clone(),
        })
    }

    pub(crate) fn append_sources_by_row<'a>(
        &mut self,
        additions: &[usize],
        entries: impl Iterator<Item = (usize, &'a [Source])>,
    ) where
        Source: Clone + 'a,
    {
        let total_added: usize = additions.iter().sum();
        if total_added == 0 {
            return;
        }
        let row_count = self.path_ends.len();
        let mut row_starts = Vec::with_capacity(row_count);
        let mut new_ends = Vec::with_capacity(row_count);
        let mut cursor = 0usize;
        for (row_index, &added) in additions.iter().enumerate() {
            let old_len = self.sources(row_index).len();
            row_starts.push(cursor);
            cursor += old_len + added;
            new_ends.push(u32::try_from(cursor).expect("WorkerResultTable source offset fits u32"));
        }
        let mut write_cursors = row_starts;
        let mut merged: Vec<Option<Source>> = vec![None; cursor];
        for (row_index, slot_cursor) in write_cursors.iter_mut().enumerate() {
            for source in self.sources(row_index) {
                merged[*slot_cursor] = Some(source.clone());
                *slot_cursor += 1;
            }
        }
        for (row_index, extra) in entries {
            let slot_cursor = &mut write_cursors[row_index];
            for source in extra {
                merged[*slot_cursor] = Some(source.clone());
                *slot_cursor += 1;
            }
        }
        self.sources = merged
            .into_iter()
            .map(|entry| entry.expect("WorkerResultTable row slot initialized"))
            .collect();
        self.source_ends = new_ends;
    }
}

/// Only a checked preparation associates a private, caller-supplied stack
/// with an execution owner. Its address becomes available on normal return.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ActivationBacking<Source> {
    pub(crate) preparation: semantic_vocabulary::BoundaryMachineId,
    pub(crate) sources: Vec<Source>,
    /// Sorted unique `(path, sources)` rows preserving each worker result slot's origins.
    pub(crate) worker_result: WorkerResultTable<Source>,
}

impl<Source> ActivationBacking<Source> {
    fn worker_result_index(&self, path: &[DescriptorPathSegment]) -> Option<usize> {
        self.worker_result.index_of(path)
    }

    pub(crate) fn worker_result_get(&self, path: &[DescriptorPathSegment]) -> Option<&[Source]> {
        let index = self.worker_result_index(path)?;
        Some(self.worker_result.sources(index))
    }
}

/// A helper stepping an incoming owner can return its original stack. Keep the
/// query until the helper's caller supplies that particular preparation packet.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OwnerBacking<Source> {
    pub(crate) preparation: semantic_vocabulary::BoundaryMachineId,
    pub(crate) owner: Box<Source>,
    /// None selects the retained stack. A path selects an input-backed worker result.
    pub(crate) worker_result: Option<Vec<DescriptorPathSegment>>,
    pub(crate) projection: Projection,
}

impl<Source> OwnerBacking<Source> {
    pub(crate) fn map_owner<Mapped>(
        &self,
        map: impl FnOnce(&Source) -> Option<Mapped>,
    ) -> Option<OwnerBacking<Mapped>> {
        Some(OwnerBacking {
            preparation: self.preparation,
            owner: Box::new(map(&self.owner)?),
            worker_result: self.worker_result.clone(),
            projection: self.projection.clone(),
        })
    }
}

/// The owned contents supplied by a completed call whose result type is
/// still generic. The producing call and field identify the value without
/// giving the caller a reference to its hidden backing.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProducedContents<Dependency> {
    pub(crate) producer: DescriptorInvocationSite,
    pub(crate) path: Vec<DescriptorPathSegment>,
    pub(crate) structural_type: StructuralTypeId,
    pub(crate) lifetime_dependencies: Vec<DescriptorLifetimeDebt<Dependency>>,
    pub(crate) activation_backing: Option<ActivationBacking<Dependency>>,
}

impl<Dependency> ProducedContents<Dependency> {
    fn with_mapped_sources<Mapped>(
        &self,
        lifetime_dependencies: Vec<DescriptorLifetimeDebt<Mapped>>,
        activation_backing: Option<ActivationBacking<Mapped>>,
    ) -> ProducedContents<Mapped> {
        ProducedContents {
            producer: self.producer.clone(),
            path: self.path.clone(),
            structural_type: self.structural_type,
            lifetime_dependencies,
            activation_backing,
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
pub enum DescriptorStoredOrigin {
    Invocation {
        carrier_type: StructuralTypeId,
        projection: Projection,
    },
    Provider(DescriptorProviderOrigin<DescriptorStoredOrigin>),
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
    Parameter {
        position: usize,
        projection: Projection,
    },
    IncomingSlot {
        position: usize,
        path: Vec<DescriptorPathSegment>,
    },
    IncomingContents {
        position: usize,
        steps: Vec<DescriptorContentsStep>,
        projection: Projection,
    },
    ProducedContents(ProducedContents<DescriptorStoredOrigin>),
    OwnerBacking(OwnerBacking<DescriptorStoredOrigin>),
    Literal {
        machine: MachineId,
        place: PlaceId,
    },
    /// The roster backing moves with this result origin. Its ordered element
    /// accounts retain the caller loans; carrying storage does not own their
    /// referents. Keep type and extent with this alternative, including empty
    /// descriptor inventories, rather than inferring ordinals from a nominal
    /// ElementView or forcing every return to have the same extent.
    Carried {
        element: StructuralTypeId,
        elements: Vec<Vec<DescriptorResultSlot>>,
    },
}
impl DescriptorStoredOrigin {
    pub fn captured_entry_slot(
        &self,
    ) -> Option<(usize, std::borrow::Cow<'_, [DescriptorPathSegment]>)> {
        match self {
            Self::IncomingSlot { position, path } => {
                Some((*position, std::borrow::Cow::Borrowed(path)))
            }
            Self::IncomingContents {
                position,
                steps,
                projection,
            } if *projection == Projection::new(&[]) => Some((
                *position,
                std::borrow::Cow::Owned(
                    steps
                        .iter()
                        .map(|step| match step {
                            DescriptorContentsStep::Address(segment) => Some(*segment),
                            DescriptorContentsStep::Element { .. } => None,
                        })
                        .collect::<Option<Vec<_>>>()?,
                ),
            )),
            _ => None,
        }
    }
}

#[derive(Clone)]
pub struct DescriptorStoredEffect {
    pub parameter: usize,
    pub steps: Vec<DescriptorContentsStep>,
    pub origins: Vec<DescriptorStoredOrigin>,
}
impl DescriptorStoredEffect {
    /// Whether `origin` is the slot this effect describes, as it was when
    /// the machine was entered.
    pub(crate) fn keeps_incoming_slot(&self, origin: &DescriptorStoredOrigin) -> bool {
        let DescriptorStoredOrigin::IncomingSlot { position, path } = origin else {
            return false;
        };
        *position == self.parameter
            && path.len() == self.steps.len()
            && path.iter().zip(&self.steps).all(|(segment, step)| {
                matches!(step, DescriptorContentsStep::Address(actual) if actual == segment)
            })
    }

    /// Whether `origin` says this effect's own storage still holds what it
    /// held when the machine was entered: the slot itself, or the same
    /// contents reached through a reference or view, unprojected.
    pub(crate) fn keeps_incoming(&self, origin: &DescriptorStoredOrigin) -> bool {
        self.keeps_incoming_slot(origin)
            || matches!(
                origin,
                DescriptorStoredOrigin::IncomingContents { position, steps, projection }
                    if *position == self.parameter
                        && *steps == self.steps
                        && *projection == Projection::new(&[])
            )
    }

    /// A call may replace one runtime-selected element of an inline array.
    /// Each possible slot still holds its previous reference on paths where
    /// the index selected a different element.
    pub fn writable_paths(
        &self,
        types: &[StructuralTypeDeclaration],
        root: PlaceId,
        root_type: StructuralTypeId,
        access: StructuralAccess,
    ) -> Option<crate::borrowed_storage::SegmentPool<DescriptorPathSegment>> {
        if let Some(path) = self.exact_path() {
            let mut pool = crate::borrowed_storage::SegmentPool::default();
            pool.push(&path)?;
            return Some(pool);
        }
        let query = DescriptorContentsQuery {
            root,
            steps: self.steps.clone(),
        };
        query.validate(types, root_type)?;
        if !query.is_symbolic_location() || !query.inline_layout(types, root_type)?.is_inline() {
            return None;
        }
        let mut paths = crate::borrowed_storage::SegmentPool::default();
        for slot in DescriptorSlotKind::References
            .writable_slots(types, root, root_type, access)?
            .into_iter()
            .filter(|slot| query.selects_inline_slot(slot))
        {
            paths.push(&slot.path)?;
        }
        (!paths.is_empty()).then_some(paths)
    }

    pub fn exact_path(&self) -> Option<Vec<DescriptorPathSegment>> {
        self.steps
            .iter()
            .map(|step| match step {
                DescriptorContentsStep::Address(segment) => Some(*segment),
                DescriptorContentsStep::Element { .. } => None,
            })
            .collect()
    }
}

fn may_contain_descriptor(
    kind: DescriptorSlotKind,
    scope: DescriptorStorageScope,
    types: &[StructuralTypeDeclaration],
    ty: StructuralTypeId,
    active: &mut Vec<StructuralTypeId>,
) -> bool {
    if active.contains(&ty) {
        return true;
    }
    let Some(declaration) = find_structural_type(types, ty) else {
        return true;
    };
    active.push(ty);
    let mut fields_contain = |fields: &[terminal_psi::StructuralFieldDeclaration]| {
        fields.iter().any(|field| match field.field_type {
            terminal_psi::StructuralFieldType::Structural(ty) => {
                may_contain_descriptor(kind, scope, types, ty, active)
            }
            _ => kind.is_view_field_slot(&field.field_type),
        })
    };
    let contains = match &declaration.shape {
        StructuralTypeShape::Record { fields, .. } => fields_contain(fields),
        StructuralTypeShape::Mixed { fields, cases } => {
            fields_contain(fields) || cases.iter().any(|case| fields_contain(&case.fields))
        }
        StructuralTypeShape::Sum { cases } => cases.iter().any(|case| fields_contain(&case.fields)),
        StructuralTypeShape::Reference { referent, .. } => {
            kind.is_slot(types, ty)
                || (scope != DescriptorStorageScope::Owned
                    && may_contain_descriptor(kind, scope, types, *referent, active))
        }
        StructuralTypeShape::FixedArray { element, .. } => {
            may_contain_descriptor(kind, scope, types, *element, active)
        }
        StructuralTypeShape::TypeParameter | StructuralTypeShape::BorrowingOpaque { .. } => true,
        _ => kind.is_slot(types, ty),
    };
    active.pop();
    contains
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DescriptorSlotKind {
    Views,
    References,
    BorrowedStorage,
    AccessOrigins,
}
impl DescriptorSlotKind {
    pub fn tracks_returned_value(
        self,
        types: &[StructuralTypeDeclaration],
        place: PlaceId,
        structural_type: StructuralTypeId,
    ) -> bool {
        self.owned_inventory(types, place, structural_type)
            .is_some_and(|inventory| {
                !inventory.slots.is_empty() || !inventory.unknown_contents.is_empty()
            })
            || case_flow::contains_case(
                types.iter(),
                structural_type,
                &mut Vec::new(),
                &mut Vec::new(),
            )
    }

    pub fn tracks_views(self) -> bool {
        matches!(self, Self::Views | Self::BorrowedStorage)
    }

    pub fn tracks_references(self) -> bool {
        matches!(self, Self::References | Self::BorrowedStorage)
    }

    pub(crate) fn is_slot_declaration(self, declaration: &StructuralTypeDeclaration) -> bool {
        match self {
            Self::Views => declaration.shape.is_view_descriptor(),
            Self::AccessOrigins => matches!(
                declaration.shape,
                StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::Record {
                        storage: terminal_psi::StructuralRecordStorage::AccessView(_)
                            | terminal_psi::StructuralRecordStorage::Accessor(_),
                        ..
                    }
            ),
            Self::References => {
                matches!(declaration.shape, StructuralTypeShape::Reference { .. })
            }
            Self::BorrowedStorage => {
                declaration.shape.is_borrowed_descriptor() || declaration.has_erased_lifetimes
            }
        }
    }

    pub fn is_slot(self, types: &[StructuralTypeDeclaration], ty: StructuralTypeId) -> bool {
        match self {
            Self::Views => is_descriptor(types.iter(), ty),
            _ => find_structural_type(types, ty)
                .is_some_and(|declaration| self.is_slot_declaration(declaration)),
        }
    }

    pub(crate) fn is_view_field_slot(self, field_type: &terminal_psi::StructuralFieldType) -> bool {
        self.tracks_views()
            && field_type
                .byte_sequence_carrier()
                .is_some_and(|carrier| carrier.is_borrowed())
    }
    pub fn slots(
        self,
        types: &[StructuralTypeDeclaration],
        root: PlaceId,
        structural_type: StructuralTypeId,
    ) -> Option<Vec<DescriptorLocation>> {
        let inventory = self.inventory(types, root, structural_type)?;
        inventory
            .unknown_contents
            .is_empty()
            .then_some(inventory.slots)
    }
    pub fn owned_slots(
        self,
        types: &[StructuralTypeDeclaration],
        root: PlaceId,
        structural_type: StructuralTypeId,
    ) -> Option<Vec<DescriptorLocation>> {
        let inventory = self.owned_inventory(types, root, structural_type)?;
        inventory
            .unknown_contents
            .is_empty()
            .then_some(inventory.slots)
    }

    pub fn owned_inventory(
        self,
        types: &[StructuralTypeDeclaration],
        root: PlaceId,
        structural_type: StructuralTypeId,
    ) -> Option<DescriptorSlotInventory> {
        slot_inventory(
            self,
            DescriptorStorageScope::Owned,
            types,
            root,
            structural_type,
        )?
        .fully_enumerated()
    }

    pub fn inventory(
        self,
        types: &[StructuralTypeDeclaration],
        root: PlaceId,
        structural_type: StructuralTypeId,
    ) -> Option<DescriptorSlotInventory> {
        slot_inventory(
            self,
            DescriptorStorageScope::Reachable,
            types,
            root,
            structural_type,
        )?
        .fully_enumerated()
    }

    pub fn may_write_indirect_contents(
        self,
        types: &[StructuralTypeDeclaration],
        root_type: StructuralTypeId,
        argument: &StructuralArgument,
    ) -> bool {
        if argument.access == StructuralAccess::SharedBorrow {
            return false;
        }
        let Some(selected) = runtime_structural_path_tip(types.iter(), root_type, &argument.path)
        else {
            return true;
        };
        let behind_view = argument.path.iter().enumerate().any(|(position, segment)| {
            matches!(
                segment,
                StructuralPathSegment::RuntimeIndex { .. } | StructuralPathSegment::FixedIndex(_)
            ) && runtime_structural_path_tip(types.iter(), root_type, &argument.path[..position])
                .is_none_or(|prefix| {
                    matches!(prefix.shape, StructuralTypeShape::ElementView { .. })
                })
        });
        indirect_contents_contain_slot(self, types, selected.id, behind_view, &mut Vec::new())
    }

    pub fn overwritten_slots(
        self,
        types: &[StructuralTypeDeclaration],
        root: PlaceId,
        structural_type: StructuralTypeId,
        path: &[StructuralPathSegment],
        field: Option<semantic_vocabulary::StructuralFieldId>,
        transfers: &[DescriptorContentsTransfer],
    ) -> Option<Vec<DescriptorLocation>> {
        let mut destination = path.to_vec();
        if let Some(field) = field {
            let declaration =
                crate::projected_field_declaration(types.iter(), structural_type, path, field)?;
            destination.push(StructuralPathSegment::Field(declaration.identity));
        } else {
            runtime_structural_path_tip(types.iter(), structural_type, path)?;
        }
        let mut overwritten = Vec::new();
        let inventory = self.inventory(types, root, structural_type)?;
        if inventory
            .unknown_contents
            .iter()
            .any(|packet| packet.kind != UnknownContentsKind::Value)
        {
            return None;
        }
        for slot in inventory.into_observations() {
            // The packet describes loans in this value. The store overlaps
            // its containing value at the same address as any other field.
            let carrier = slot
                .path
                .strip_suffix(&[DescriptorPathSegment::UnknownContents])
                .unwrap_or(&slot.path);
            let resident = descriptor_path(types, structural_type, carrier)?;
            let mut overlaps = true;
            for (position, selected) in destination.iter().enumerate() {
                if matches!(selected, StructuralPathSegment::RepresentationView { .. }) {
                    break;
                }
                if !resident.get(position).is_some_and(|stored| {
                    stored == selected
                        || matches!(
                            (selected, stored),
                            (
                                StructuralPathSegment::RuntimeIndex { .. },
                                StructuralPathSegment::FixedIndex(_)
                            )
                        )
                }) {
                    overlaps = false;
                    break;
                }
            }
            // A symbolic write selects one element and keeps its alternatives
            // in the contents table. Its fixed siblings still hold their entry
            // loans on paths where the selector names another element.
            if overlaps
                && !transfers
                    .iter()
                    .any(|transfer| transfer.destination.selects_inline_slot(&slot))
            {
                overwritten.push(slot);
            }
        }
        Some(overwritten)
    }
}

fn indirect_contents_contain_slot(
    kind: DescriptorSlotKind,
    types: &[StructuralTypeDeclaration],
    structural_type: StructuralTypeId,
    behind_view: bool,
    active: &mut Vec<StructuralTypeId>,
) -> bool {
    if behind_view && kind.is_slot(types, structural_type) {
        return true;
    }
    if active.contains(&structural_type) {
        return true;
    }
    let Some(declaration) = find_structural_type(types, structural_type) else {
        return true;
    };
    active.push(structural_type);
    let mut fields_contain = |fields: &[terminal_psi::StructuralFieldDeclaration]| {
        fields.iter().any(|field| match field.field_type {
            terminal_psi::StructuralFieldType::Structural(child) => {
                indirect_contents_contain_slot(kind, types, child, behind_view, active)
            }
            _ => behind_view && kind.is_view_field_slot(&field.field_type),
        })
    };
    let contains = match &declaration.shape {
        StructuralTypeShape::ElementView { element, .. } => {
            indirect_contents_contain_slot(kind, types, *element, true, active)
        }
        StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::Reference {
            referent: element, ..
        } => indirect_contents_contain_slot(kind, types, *element, behind_view, active),
        StructuralTypeShape::Record { fields, .. } => fields_contain(fields),
        StructuralTypeShape::Mixed { fields, cases } => {
            fields_contain(fields) || cases.iter().any(|case| fields_contain(&case.fields))
        }
        StructuralTypeShape::Sum { cases } => cases.iter().any(|case| fields_contain(&case.fields)),
        StructuralTypeShape::TypeParameter | StructuralTypeShape::BorrowingOpaque { .. } => true,
        _ => false,
    };
    active.pop();
    contains
}

impl DescriptorSlotKind {
    pub fn writable_slots(
        self,
        types: &[StructuralTypeDeclaration],
        root: PlaceId,
        structural_type: StructuralTypeId,
        access: StructuralAccess,
    ) -> Option<Vec<DescriptorLocation>> {
        let inventory = self.writable_inventory(types, root, structural_type, access)?;
        inventory
            .unknown_contents
            .is_empty()
            .then_some(inventory.slots)
    }

    fn writable_inventory(
        self,
        types: &[StructuralTypeDeclaration],
        root: PlaceId,
        structural_type: StructuralTypeId,
        access: StructuralAccess,
    ) -> Option<DescriptorSlotInventory> {
        if access == StructuralAccess::SharedBorrow {
            return Some(DescriptorSlotInventory::default());
        }
        if self.tracks_views()
            && matches!(
                find_structural_type(types, structural_type)?.shape,
                StructuralTypeShape::ByteSequence(
                    ByteSequenceCarrier::BorrowedView { access: None }
                        | ByteSequenceCarrier::BoundedView { access: None, .. }
                ) | StructuralTypeShape::ElementView { access: None, .. }
            )
        {
            return Some(DescriptorSlotInventory::default());
        }
        let inventory = self.inventory(types, root, structural_type)?;
        let writable = |path: &[DescriptorPathSegment]| -> Option<bool> {
            let mut external = access != StructuralAccess::Owned;
            let mut permission = access;
            for (index, segment) in path.iter().enumerate() {
                if *segment == DescriptorPathSegment::Referent {
                    if matches!(
                        permission,
                        StructuralAccess::SharedBorrow | StructuralAccess::WriteOnlyBorrow
                    ) {
                        return Some(false);
                    }
                    let ty = crate::descriptors::descriptor_lifetimes::descriptor_location_type(
                        types,
                        structural_type,
                        &path[..index],
                    )?;
                    let StructuralTypeShape::Reference { access, .. } =
                        find_structural_type(types, ty)?.shape
                    else {
                        return None;
                    };
                    external = true;
                    permission = access;
                }
            }
            Some(external && matches!(permission, terminal_psi::exclusive_borrow_pair_pattern!()))
        };
        let mut result = DescriptorSlotInventory::default();
        for opaque in inventory.unknown_contents {
            if writable(&opaque.location.path)? {
                result.unknown_contents.push(opaque);
            }
        }
        for slot in inventory.slots {
            if writable(&slot.path)? {
                result.slots.push(slot);
            }
        }
        Some(result)
    }
}

#[derive(Default)]
pub struct DescriptorSlotInventory {
    pub slots: Vec<DescriptorLocation>, // Enumerated concrete descriptor slots within the 4096-entry cap.
    pub unknown_contents: Vec<UnknownDescriptorContents>, // Opaque type parameters, recursive referents, or symbolic-length arrays that carry unenumerated loans.
}

impl DescriptorSlotInventory {
    /// Coordinates whose contents the inventory observes, including the
    /// outstanding loans carried inside a value of unknown concrete type.
    pub(crate) fn into_observations(self) -> impl Iterator<Item = DescriptorLocation> {
        self.slots.into_iter().chain(
            self.unknown_contents
                .into_iter()
                .map(|contents| contents.location),
        )
    }

    fn fully_enumerated(self) -> Option<Self> {
        self.unknown_contents
            .iter()
            .all(|item| item.kind != UnknownContentsKind::SymbolicArray)
            .then_some(self)
    }
}

/// An owned value's unknown contents travel with the value. A pointer's
/// unknown referent remains separate storage and is never an owned payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnknownContentsKind {
    Value,
    Referent,
    /// The caller supplies an array whose length is a parameter. Its
    /// elements cannot be enumerated when the machine starts.
    SymbolicArray,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnknownDescriptorContents {
    pub location: DescriptorLocation,
    pub kind: UnknownContentsKind,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DescriptorStorageScope {
    Owned,
    Reachable,
    /// Traversal crossed a reference. Its descendants belong to the
    /// referent's storage even when their declarations are represented.
    Referent,
}

fn slot_inventory(
    kind: DescriptorSlotKind,
    scope: DescriptorStorageScope,
    types: &[StructuralTypeDeclaration],
    root: PlaceId,
    structural_type: StructuralTypeId,
) -> Option<DescriptorSlotInventory> {
    fn walk(
        kind: DescriptorSlotKind,
        scope: DescriptorStorageScope,
        types: &[StructuralTypeDeclaration],
        ty: StructuralTypeId,
        location: DescriptorLocation,
        active: &mut Vec<StructuralTypeId>,
        result: &mut DescriptorSlotInventory,
    ) -> Option<()> {
        if active.contains(&ty) || result.slots.len() + result.unknown_contents.len() > 4096 {
            return None;
        }
        let declaration = exactly_one(types.iter(), |declaration| declaration.id == ty)?;
        active.push(ty);
        if kind.is_slot_declaration(declaration) {
            result.slots.push(location.clone());
            if !kind.tracks_references()
                || (scope == DescriptorStorageScope::Owned && !declaration.has_erased_lifetimes)
            {
                active.pop();
                return Some(());
            }
        }
        match &declaration.shape {
            StructuralTypeShape::TypeParameter | StructuralTypeShape::BorrowingOpaque { .. } => {
                let mut contents = location.clone();
                contents.path.push(DescriptorPathSegment::UnknownContents);
                result.unknown_contents.push(UnknownDescriptorContents {
                    location: contents,
                    kind: if scope == DescriptorStorageScope::Referent {
                        UnknownContentsKind::Referent
                    } else {
                        UnknownContentsKind::Value
                    },
                });
            }
            StructuralTypeShape::Reference { referent, .. }
                if scope != DescriptorStorageScope::Owned =>
            {
                let mut child = location.clone();
                child.path.push(DescriptorPathSegment::Referent);
                if active.contains(referent) || find_structural_type(types, *referent).is_none() {
                    result.unknown_contents.push(UnknownDescriptorContents {
                        location: child,
                        kind: UnknownContentsKind::Referent,
                    });
                } else {
                    walk(
                        kind,
                        DescriptorStorageScope::Referent,
                        types,
                        *referent,
                        child,
                        active,
                        result,
                    )?;
                }
            }
            terminal_psi::record_or_mixed_shape_pattern!(fields) => {
                for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                    let mut child = location.clone();
                    child.path.push(DescriptorPathSegment::Field(field.id));
                    match field.field_type {
                        terminal_psi::StructuralFieldType::Structural(ty) => {
                            walk(kind, scope, types, ty, child, active, result)?
                        }
                        _ if kind.is_view_field_slot(&field.field_type) => result.slots.push(child),
                        _ => {}
                    }
                }
            }
            StructuralTypeShape::FixedArray { element, length } => {
                if !may_contain_descriptor(kind, scope, types, *element, &mut Vec::new()) {
                    active.pop();
                    return Some(());
                }
                let Some(length) = length.literal() else {
                    if scope == DescriptorStorageScope::Referent {
                        return None;
                    }
                    let mut contents = location;
                    contents.path.push(DescriptorPathSegment::UnknownContents);
                    result.unknown_contents.push(UnknownDescriptorContents {
                        location: contents,
                        kind: UnknownContentsKind::SymbolicArray,
                    });
                    active.pop();
                    return Some(());
                };
                if length > 4096 {
                    return None;
                }
                for index in 0..length {
                    let mut child = location.clone();
                    child.path.push(DescriptorPathSegment::FixedIndex(index));
                    walk(kind, scope, types, *element, child, active, result)?;
                }
            }
            _ => {}
        }
        if let terminal_psi::sum_or_mixed_shape_pattern!(cases) = &declaration.shape {
            for case in cases {
                for field in case
                    .fields
                    .iter()
                    .filter(|field| !field.relevance.is_erased())
                {
                    let mut child = location.clone();
                    child.path.extend([
                        DescriptorPathSegment::Case(case.id),
                        DescriptorPathSegment::Field(field.id),
                    ]);
                    match field.field_type {
                        terminal_psi::StructuralFieldType::Structural(ty) => {
                            walk(kind, scope, types, ty, child, active, result)?
                        }
                        _ if kind.is_view_field_slot(&field.field_type) => result.slots.push(child),
                        _ => {}
                    }
                }
            }
        }
        active.pop();
        Some(())
    }
    let mut result = DescriptorSlotInventory {
        slots: Vec::new(),
        unknown_contents: Vec::new(),
    };
    walk(
        kind,
        scope,
        types,
        structural_type,
        DescriptorLocation::whole(root),
        &mut Vec::new(),
        &mut result,
    )?;
    Some(result)
}

fn may_contain_descriptor_indexed(
    kind: DescriptorSlotKind,
    scope: DescriptorStorageScope,
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    ty: StructuralTypeId,
    active: &mut Vec<StructuralTypeId>,
) -> bool {
    if active.contains(&ty) {
        return true;
    }
    active.push(ty);
    let Some(declaration) = types.find(ty) else {
        active.pop();
        return true;
    };
    let mut fields_contain = |fields: &[terminal_psi::StructuralFieldDeclaration]| {
        fields.iter().any(|field| match field.field_type {
            terminal_psi::StructuralFieldType::Structural(ty) => {
                may_contain_descriptor_indexed(kind, scope, types, ty, active)
            }
            _ => kind.is_view_field_slot(&field.field_type),
        })
    };
    let contains = match &declaration.shape {
        StructuralTypeShape::Record { fields, .. } => fields_contain(fields),
        StructuralTypeShape::Mixed { fields, cases } => {
            fields_contain(fields) || cases.iter().any(|case| fields_contain(&case.fields))
        }
        StructuralTypeShape::Sum { cases } => cases.iter().any(|case| fields_contain(&case.fields)),
        StructuralTypeShape::Reference { referent, .. } => {
            kind.is_slot_indexed(types, ty)
                || (scope != DescriptorStorageScope::Owned
                    && may_contain_descriptor_indexed(kind, scope, types, *referent, active))
        }
        StructuralTypeShape::FixedArray { element, .. } => {
            may_contain_descriptor_indexed(kind, scope, types, *element, active)
        }
        StructuralTypeShape::TypeParameter | StructuralTypeShape::BorrowingOpaque { .. } => true,
        _ => kind.is_slot_indexed(types, ty),
    };
    active.pop();
    contains
}

fn indirect_contents_contain_slot_indexed(
    kind: DescriptorSlotKind,
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    structural_type: StructuralTypeId,
    behind_view: bool,
    active: &mut Vec<StructuralTypeId>,
) -> bool {
    if behind_view && kind.is_slot_indexed(types, structural_type) {
        return true;
    }
    if active.contains(&structural_type) {
        return true;
    }
    active.push(structural_type);
    let Some(declaration) = types.find(structural_type) else {
        active.pop();
        return true;
    };
    let mut fields_contain = |fields: &[terminal_psi::StructuralFieldDeclaration]| {
        fields.iter().any(|field| match field.field_type {
            terminal_psi::StructuralFieldType::Structural(child) => {
                indirect_contents_contain_slot_indexed(kind, types, child, behind_view, active)
            }
            _ => behind_view && kind.is_view_field_slot(&field.field_type),
        })
    };
    let contains = match &declaration.shape {
        StructuralTypeShape::ElementView { element, .. } => {
            indirect_contents_contain_slot_indexed(kind, types, *element, true, active)
        }
        StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::Reference {
            referent: element, ..
        } => indirect_contents_contain_slot_indexed(kind, types, *element, behind_view, active),
        StructuralTypeShape::Record { fields, .. } => fields_contain(fields),
        StructuralTypeShape::Mixed { fields, cases } => {
            fields_contain(fields) || cases.iter().any(|case| fields_contain(&case.fields))
        }
        StructuralTypeShape::Sum { cases } => cases.iter().any(|case| fields_contain(&case.fields)),
        StructuralTypeShape::TypeParameter | StructuralTypeShape::BorrowingOpaque { .. } => true,
        _ => false,
    };
    active.pop();
    contains
}

fn compute_slot_inventory_template(
    kind: DescriptorSlotKind,
    scope: DescriptorStorageScope,
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    structural_type: StructuralTypeId,
) -> Option<crate::descriptor_lifetimes::locations::SlotInventoryTemplate> {
    fn walk(
        kind: DescriptorSlotKind,
        scope: DescriptorStorageScope,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        ty: StructuralTypeId,
        path: Vec<DescriptorPathSegment>,
        active: &mut Vec<StructuralTypeId>,
        result: &mut crate::descriptor_lifetimes::locations::SlotInventoryTemplate,
    ) -> Option<()> {
        if active.contains(&ty) || result.slots.len() + result.unknown_contents.len() > 4096 {
            return None;
        }
        active.push(ty);
        let declaration = types.unique(ty)?;
        if kind.is_slot_declaration(declaration) {
            result.slots.push(path.clone());
            if !kind.tracks_references()
                || (scope == DescriptorStorageScope::Owned && !declaration.has_erased_lifetimes)
            {
                active.pop();
                return Some(());
            }
        }
        match &declaration.shape {
            StructuralTypeShape::TypeParameter | StructuralTypeShape::BorrowingOpaque { .. } => {
                let mut contents = path.clone();
                contents.push(DescriptorPathSegment::UnknownContents);
                result.unknown_contents.push((
                    contents,
                    if scope == DescriptorStorageScope::Referent {
                        UnknownContentsKind::Referent
                    } else {
                        UnknownContentsKind::Value
                    },
                ));
            }
            StructuralTypeShape::Reference { referent, .. }
                if scope != DescriptorStorageScope::Owned =>
            {
                let mut child = path.clone();
                child.push(DescriptorPathSegment::Referent);
                if active.contains(referent) || types.find(*referent).is_none() {
                    result
                        .unknown_contents
                        .push((child, UnknownContentsKind::Referent));
                } else {
                    walk(
                        kind,
                        DescriptorStorageScope::Referent,
                        types,
                        *referent,
                        child,
                        active,
                        result,
                    )?;
                }
            }
            terminal_psi::record_or_mixed_shape_pattern!(fields) => {
                for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                    let mut child = path.clone();
                    child.push(DescriptorPathSegment::Field(field.id));
                    match field.field_type {
                        terminal_psi::StructuralFieldType::Structural(ty) => {
                            walk(kind, scope, types, ty, child, active, result)?
                        }
                        _ if kind.is_view_field_slot(&field.field_type) => result.slots.push(child),
                        _ => {}
                    }
                }
            }
            StructuralTypeShape::FixedArray { element, length } => {
                if !may_contain_descriptor_indexed(kind, scope, types, *element, &mut Vec::new()) {
                    active.pop();
                    return Some(());
                }
                let Some(length) = length.literal() else {
                    if scope == DescriptorStorageScope::Referent {
                        return None;
                    }
                    let mut contents = path;
                    contents.push(DescriptorPathSegment::UnknownContents);
                    result
                        .unknown_contents
                        .push((contents, UnknownContentsKind::SymbolicArray));
                    active.pop();
                    return Some(());
                };
                if length > 4096 {
                    return None;
                }
                for index in 0..length {
                    let mut child = path.clone();
                    child.push(DescriptorPathSegment::FixedIndex(index));
                    walk(kind, scope, types, *element, child, active, result)?;
                }
            }
            _ => {}
        }
        if let terminal_psi::sum_or_mixed_shape_pattern!(cases) = &declaration.shape {
            for case in cases {
                for field in case
                    .fields
                    .iter()
                    .filter(|field| !field.relevance.is_erased())
                {
                    let mut child = path.clone();
                    child.extend([
                        DescriptorPathSegment::Case(case.id),
                        DescriptorPathSegment::Field(field.id),
                    ]);
                    match field.field_type {
                        terminal_psi::StructuralFieldType::Structural(ty) => {
                            walk(kind, scope, types, ty, child, active, result)?
                        }
                        _ if kind.is_view_field_slot(&field.field_type) => result.slots.push(child),
                        _ => {}
                    }
                }
            }
        }
        active.pop();
        Some(())
    }
    let mut result = crate::descriptor_lifetimes::locations::SlotInventoryTemplate {
        slots: Vec::new(),
        sorted_slot_indices: Vec::new(),
        unknown_contents: Vec::new(),
        sorted_non_empty: Vec::new(),
        whole_unknown_value: false,
        any_path_may_redirect: false,
    };
    walk(
        kind,
        scope,
        types,
        structural_type,
        Vec::new(),
        &mut Vec::new(),
        &mut result,
    )?;
    // Build the pre-sorted, deduplicated non-empty entry list once per type
    // template. Preserve last-write-wins semantics across `unknown_contents`
    // followed by `slots`, matching `DescriptorDataflow::initial`'s sequential order.
    let mut entries: Vec<(
        &[DescriptorPathSegment],
        crate::descriptor_lifetimes::locations::InitialSlotKind,
    )> = Vec::with_capacity(result.unknown_contents.len() + result.slots.len());
    for (path, unknown_kind) in &result.unknown_contents {
        if path.is_empty() {
            result.whole_unknown_value |= *unknown_kind == UnknownContentsKind::Value;
        } else {
            let entry_kind = if *unknown_kind == UnknownContentsKind::Value {
                crate::descriptor_lifetimes::locations::InitialSlotKind::UnknownValue
            } else {
                crate::descriptor_lifetimes::locations::InitialSlotKind::UnknownOther
            };
            entries.push((path.as_slice(), entry_kind));
        }
    }
    for path in &result.slots {
        if !path.is_empty() {
            entries.push((
                path.as_slice(),
                crate::descriptor_lifetimes::locations::InitialSlotKind::Slot,
            ));
        }
    }
    // Stable sort keeps later pushes after earlier equal paths so last-write-wins
    // deduplication reproduces the exact sequential initialization result.
    if entries.len() > 1 && !entries.is_sorted_by_key(|(a, _)| *a) {
        entries.sort_by_key(|(a, _)| *a);
    }
    let mut sorted_non_empty: Vec<crate::descriptor_lifetimes::locations::SortedInitialSlot> =
        Vec::with_capacity(entries.len());
    for (path, entry_kind) in entries {
        if let Some(last) = sorted_non_empty.last_mut()
            && last.path.as_slice() == path
        {
            last.kind = entry_kind;
        } else {
            let path_may_redirect = path.contains(&DescriptorPathSegment::Referent)
                || path.last() == Some(&DescriptorPathSegment::UnknownContents);
            result.any_path_may_redirect |= path_may_redirect;
            sorted_non_empty.push(crate::descriptor_lifetimes::locations::SortedInitialSlot {
                path: path.to_vec(),
                kind: entry_kind,
                path_may_redirect,
            });
        }
    }
    let mut sorted_slot_indices: Vec<u32> = (0..result.slots.len())
        .map(|i| u32::try_from(i).expect("slot inventory index fits u32"))
        .collect();
    if sorted_slot_indices.len() > 1
        && !sorted_slot_indices.is_sorted_by(|&a, &b| {
            result.slots[a as usize].as_slice() <= result.slots[b as usize].as_slice()
        })
    {
        sorted_slot_indices.sort_by(|&a, &b| {
            result.slots[a as usize]
                .as_slice()
                .cmp(result.slots[b as usize].as_slice())
        });
    }
    result.sorted_slot_indices = sorted_slot_indices;
    result.sorted_non_empty = sorted_non_empty;
    Some(result)
}

fn slot_inventory_template_indexed<'t>(
    kind: DescriptorSlotKind,
    scope: DescriptorStorageScope,
    types: &'t crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    structural_type: StructuralTypeId,
) -> Option<&'t crate::descriptor_lifetimes::locations::SlotInventoryTemplate> {
    let key = kind.slot_inventory_key(scope)?;
    let position = types.unique_position(structural_type)?;
    types
        .slot_inventory_cell(position, key)
        .get_or_init(|| {
            compute_slot_inventory_template(kind, scope, types, structural_type).map(Box::new)
        })
        .as_deref()
}

// A mutable input of [T; N] where T is a copy parameter keeps the
// caller's storage. Each selected element carries its own loan packet.
// Only inline fields are transparent here: never cross a pointer or view.
impl crate::descriptor_lifetimes::StructuralTypeIndex<'_> {
    pub(crate) fn symbolic_copy_array(
        &self,
        root: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> bool {
        if !path
            .iter()
            .all(|step| matches!(step, DescriptorPathSegment::Field(_)))
        {
            return false;
        }
        let Some(array) = self
            .descriptor_location_type(root, path)
            .and_then(|id| self.find(id))
        else {
            return false;
        };
        let StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Parameter { .. },
        } = array.shape
        else {
            return false;
        };
        self.find(element).is_some_and(|row| {
            matches!(row.shape, StructuralTypeShape::TypeParameter) && row.is_copyable()
        })
    }

    fn supports_input_packet(
        &self,
        root: StructuralTypeId,
        access: StructuralAccess,
        path: &[DescriptorPathSegment],
        kind: UnknownContentsKind,
    ) -> bool {
        kind != UnknownContentsKind::SymbolicArray
            || access == StructuralAccess::SharedBorrow
            || (access == StructuralAccess::MutableBorrow
                && path
                    .strip_suffix(&[DescriptorPathSegment::UnknownContents])
                    .is_some_and(|parent| self.symbolic_copy_array(root, parent)))
    }
}

fn slot_inventory_indexed(
    kind: DescriptorSlotKind,
    scope: DescriptorStorageScope,
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    root: PlaceId,
    structural_type: StructuralTypeId,
) -> Option<DescriptorSlotInventory> {
    let template = slot_inventory_template_indexed(kind, scope, types, structural_type)?;
    Some(DescriptorSlotInventory {
        slots: template
            .slots
            .iter()
            .map(|path| DescriptorLocation {
                root,
                path: path.clone(),
            })
            .collect(),
        unknown_contents: template
            .unknown_contents
            .iter()
            .map(|(path, kind)| UnknownDescriptorContents {
                location: DescriptorLocation {
                    root,
                    path: path.clone(),
                },
                kind: *kind,
            })
            .collect(),
    })
}

impl DescriptorSlotKind {
    fn slot_inventory_key(self, scope: DescriptorStorageScope) -> Option<usize> {
        let scope_offset = match scope {
            DescriptorStorageScope::Owned => 0,
            DescriptorStorageScope::Reachable => 4,
            DescriptorStorageScope::Referent => return None,
        };
        let kind_index = match self {
            Self::Views => 0,
            Self::References => 1,
            Self::BorrowedStorage => 2,
            Self::AccessOrigins => 3,
        };
        Some(scope_offset + kind_index)
    }

    pub fn is_slot_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        ty: StructuralTypeId,
    ) -> bool {
        match self {
            Self::Views => types
                .unique(ty)
                .is_some_and(|declaration| declaration.shape.is_view_descriptor()),
            Self::AccessOrigins => types.find(ty).is_some_and(|declaration| {
                matches!(
                    declaration.shape,
                    StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::Record {
                            storage: terminal_psi::StructuralRecordStorage::AccessView(_)
                                | terminal_psi::StructuralRecordStorage::Accessor(_),
                            ..
                        }
                )
            }),
            Self::References => types.find(ty).is_some_and(|declaration| {
                matches!(declaration.shape, StructuralTypeShape::Reference { .. })
            }),
            Self::BorrowedStorage => types.find(ty).is_some_and(|declaration| {
                declaration.shape.is_borrowed_descriptor() || declaration.has_erased_lifetimes
            }),
        }
    }

    pub(crate) fn parameter_is_incoming_slot_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        ty: StructuralTypeId,
    ) -> bool {
        match self {
            Self::BorrowedStorage => {
                Self::References.is_slot_indexed(types, ty)
                    || types
                        .find(ty)
                        .is_some_and(|declaration| declaration.has_erased_lifetimes)
            }
            Self::Views => false,
            Self::References | Self::AccessOrigins => self.is_slot_indexed(types, ty),
        }
    }

    pub fn owned_inventory_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        root: PlaceId,
        structural_type: StructuralTypeId,
    ) -> Option<DescriptorSlotInventory> {
        slot_inventory_indexed(
            self,
            DescriptorStorageScope::Owned,
            types,
            root,
            structural_type,
        )?
        .fully_enumerated()
    }

    pub fn tracks_returned_value_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        _place: PlaceId,
        structural_type: StructuralTypeId,
    ) -> bool {
        self.owned_inventory_template_indexed(types, structural_type)
            .is_some_and(|template| {
                !template.slots.is_empty() || !template.unknown_contents.is_empty()
            })
            || case_flow::contains_case(types, structural_type, &mut Vec::new(), &mut Vec::new())
    }

    pub fn inventory_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        root: PlaceId,
        structural_type: StructuralTypeId,
    ) -> Option<DescriptorSlotInventory> {
        slot_inventory_indexed(
            self,
            DescriptorStorageScope::Reachable,
            types,
            root,
            structural_type,
        )?
        .fully_enumerated()
    }

    pub(crate) fn handback_inventory(
        self,
        types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
        root: PlaceId,
        structural_type: StructuralTypeId,
        access: StructuralAccess,
    ) -> Option<DescriptorSlotInventory> {
        let inventory = slot_inventory_indexed(
            self,
            DescriptorStorageScope::Reachable,
            types,
            root,
            structural_type,
        )?;
        for packet in &inventory.unknown_contents {
            if !types.supports_input_packet(
                structural_type,
                access,
                &packet.location.path,
                packet.kind,
            ) {
                return None;
            }
        }
        Some(inventory)
    }

    pub fn slots_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        root: PlaceId,
        structural_type: StructuralTypeId,
    ) -> Option<Vec<DescriptorLocation>> {
        let template = self.inventory_template_indexed(types, structural_type)?;
        template.unknown_contents.is_empty().then(|| {
            template
                .slots
                .iter()
                .map(|path| DescriptorLocation {
                    root,
                    path: path.clone(),
                })
                .collect()
        })
    }

    pub(crate) fn entry_inventory_template_indexed<'t>(
        self,
        types: &'t crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        machine: &DescriptorMachine,
        root: PlaceId,
    ) -> Option<&'t crate::descriptor_lifetimes::locations::SlotInventoryTemplate> {
        let structural_type = *machine.place_types.get(&root)?;
        let definition = machine.place_definition(root)?;
        self.entry_inventory_template_for_place_indexed(types, structural_type, definition)
    }

    pub(crate) fn entry_inventory_template_for_place_indexed<'t>(
        self,
        types: &'t crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        structural_type: StructuralTypeId,
        definition: &DescriptorDefinition,
    ) -> Option<&'t crate::descriptor_lifetimes::locations::SlotInventoryTemplate> {
        let access = match definition {
            DescriptorDefinition::Parameter { access, .. } => *access,
            _ => StructuralAccess::Owned,
        };
        let scope = if self.tracks_references() {
            DescriptorStorageScope::Owned
        } else {
            DescriptorStorageScope::Reachable
        };
        let template = slot_inventory_template_indexed(self, scope, types, structural_type)?;
        template
            .unknown_contents
            .iter()
            .all(|(path, kind)| types.supports_input_packet(structural_type, access, path, *kind))
            .then_some(template)
    }

    pub(crate) fn owned_inventory_template_indexed<'t>(
        self,
        types: &'t crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        structural_type: StructuralTypeId,
    ) -> Option<&'t crate::descriptor_lifetimes::locations::SlotInventoryTemplate> {
        let template = slot_inventory_template_indexed(
            self,
            DescriptorStorageScope::Owned,
            types,
            structural_type,
        )?;
        template
            .unknown_contents
            .iter()
            .all(|(_, kind)| *kind != UnknownContentsKind::SymbolicArray)
            .then_some(template)
    }

    pub(crate) fn inventory_template_indexed<'t>(
        self,
        types: &'t crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        structural_type: StructuralTypeId,
    ) -> Option<&'t crate::descriptor_lifetimes::locations::SlotInventoryTemplate> {
        let template = slot_inventory_template_indexed(
            self,
            DescriptorStorageScope::Reachable,
            types,
            structural_type,
        )?;
        template
            .unknown_contents
            .iter()
            .all(|(_, kind)| *kind != UnknownContentsKind::SymbolicArray)
            .then_some(template)
    }

    pub(crate) fn has_owned_inventory_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        structural_type: StructuralTypeId,
    ) -> bool {
        slot_inventory_template_indexed(self, DescriptorStorageScope::Owned, types, structural_type)
            .is_some_and(|template| {
                template
                    .unknown_contents
                    .iter()
                    .all(|(_, kind)| *kind != UnknownContentsKind::SymbolicArray)
            })
    }

    pub fn borrows_inline_storage_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        _place: PlaceId,
        structural_type: StructuralTypeId,
    ) -> bool {
        let erased_lifetime_aggregate = self == Self::BorrowedStorage
            && types.find(structural_type).is_some_and(|declaration| {
                declaration.has_erased_lifetimes
                    && matches!(
                        declaration.shape,
                        StructuralTypeShape::Record { .. }
                            | StructuralTypeShape::Sum { .. }
                            | StructuralTypeShape::Mixed { .. }
                    )
            });
        slot_inventory_template_indexed(self, DescriptorStorageScope::Owned, types, structural_type)
            .is_some_and(|template| {
                erased_lifetime_aggregate
                    || (!template.slots.iter().any(Vec::is_empty)
                        && !template
                            .unknown_contents
                            .iter()
                            .any(|(path, _)| path.is_empty()))
            })
    }

    /// Test one path without materializing a location for every owned slot.
    /// As with owned_slots_indexed, unknown contents prevent an exact answer.
    pub(crate) fn contains_owned_slot_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        structural_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> Option<bool> {
        let template = self.owned_inventory_template_indexed(types, structural_type)?;
        if !template.unknown_contents.is_empty() {
            return None;
        }
        Some(
            template
                .sorted_slot_indices
                .binary_search_by(|&index| template.slots[index as usize].as_slice().cmp(path))
                .is_ok(),
        )
    }

    pub fn owned_slots_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        root: PlaceId,
        structural_type: StructuralTypeId,
    ) -> Option<Vec<DescriptorLocation>> {
        let template = self.owned_inventory_template_indexed(types, structural_type)?;
        template.unknown_contents.is_empty().then(|| {
            template
                .slots
                .iter()
                .map(|path| DescriptorLocation {
                    root,
                    path: path.clone(),
                })
                .collect()
        })
    }

    pub(crate) fn overwritten_slots_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        root: PlaceId,
        structural_type: StructuralTypeId,
        path: &[StructuralPathSegment],
        field: Option<semantic_vocabulary::StructuralFieldId>,
        transfers: &[DescriptorContentsTransfer],
    ) -> Option<Vec<DescriptorLocation>> {
        let destination: std::borrow::Cow<'_, [StructuralPathSegment]> = if let Some(field) = field
        {
            let declaration =
                crate::projected_field_declaration(types, structural_type, path, field)?;
            let mut destination = Vec::with_capacity(path.len() + 1);
            destination.extend_from_slice(path);
            destination.push(StructuralPathSegment::Field(declaration.identity));
            std::borrow::Cow::Owned(destination)
        } else {
            runtime_structural_path_tip(types, structural_type, path)?;
            std::borrow::Cow::Borrowed(path)
        };
        let template = slot_inventory_template_indexed(
            self,
            DescriptorStorageScope::Owned,
            types,
            structural_type,
        )?;
        // There are no fixed slots to kill for a symbolic array. Require
        // the transfer of its selected element's entire loan packet.
        for (path, kind) in &template.unknown_contents {
            if *kind == UnknownContentsKind::Value {
                continue;
            }
            let parent = path.strip_suffix(&[DescriptorPathSegment::UnknownContents])?;
            if *kind != UnknownContentsKind::SymbolicArray
                || !types.symbolic_copy_array(structural_type, parent)
            {
                return None;
            }
            let resident = types.descriptor_path(structural_type, parent)?;
            if destination.starts_with(&resident)
                && !transfers
                    .iter()
                    .any(|transfer| transfer.destination.selects_packet(root, parent))
            {
                return None;
            }
        }
        if template.slots.is_empty() && template.unknown_contents.is_empty() {
            return Some(Vec::new());
        }
        let mut overwritten = Vec::new();
        for slot_path in template
            .slots
            .iter()
            .chain(template.unknown_contents.iter().map(|(path, _)| path))
        {
            let carrier = slot_path
                .strip_suffix(&[DescriptorPathSegment::UnknownContents])
                .unwrap_or(slot_path);
            let resident = types.descriptor_path(structural_type, carrier)?;
            let mut overlaps = true;
            for (position, selected) in destination.iter().enumerate() {
                if matches!(selected, StructuralPathSegment::RepresentationView { .. }) {
                    break;
                }
                if !resident.get(position).is_some_and(|stored| {
                    stored == selected
                        || matches!(
                            (selected, stored),
                            (
                                StructuralPathSegment::RuntimeIndex { .. },
                                StructuralPathSegment::FixedIndex(_)
                            )
                        )
                }) {
                    overlaps = false;
                    break;
                }
            }
            if overlaps {
                let slot = DescriptorLocation {
                    root,
                    path: slot_path.clone(),
                };
                if !transfers
                    .iter()
                    .any(|transfer| transfer.destination.selects_inline_slot(&slot))
                {
                    overwritten.push(slot);
                }
            }
        }
        Some(overwritten)
    }

    pub(crate) fn may_write_indirect_contents_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        root_type: StructuralTypeId,
        argument: &StructuralArgument,
    ) -> bool {
        if argument.access == StructuralAccess::SharedBorrow {
            return false;
        }
        let Some(selected) = runtime_structural_path_tip(types, root_type, &argument.path) else {
            return true;
        };
        let behind_view = argument.path.iter().enumerate().any(|(position, segment)| {
            matches!(
                segment,
                StructuralPathSegment::RuntimeIndex { .. } | StructuralPathSegment::FixedIndex(_)
            ) && runtime_structural_path_tip(types, root_type, &argument.path[..position])
                .is_none_or(|prefix| {
                    matches!(prefix.shape, StructuralTypeShape::ElementView { .. })
                })
        });
        indirect_contents_contain_slot_indexed(
            self,
            types,
            selected.id,
            behind_view,
            &mut Vec::new(),
        )
    }

    pub(crate) fn writable_slots_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        root: PlaceId,
        structural_type: StructuralTypeId,
        access: StructuralAccess,
    ) -> Option<Vec<DescriptorLocation>> {
        let inventory = self.writable_inventory_indexed(types, root, structural_type, access)?;
        inventory
            .unknown_contents
            .is_empty()
            .then_some(inventory.slots)
    }

    pub(crate) fn writable_inventory_indexed(
        self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        root: PlaceId,
        structural_type: StructuralTypeId,
        access: StructuralAccess,
    ) -> Option<DescriptorSlotInventory> {
        let mut inventory = DescriptorSlotInventory::default();
        self.visit_writable_paths_indexed(types, structural_type, access, |path, unknown| {
            let location = DescriptorLocation {
                root,
                path: path.to_vec(),
            };
            match unknown {
                Some(kind) => inventory
                    .unknown_contents
                    .push(UnknownDescriptorContents { location, kind }),
                None => inventory.slots.push(location),
            }
            Some(())
        })?;
        Some(inventory)
    }

    pub(crate) fn visit_writable_paths_indexed<'t>(
        self,
        types: &'t crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        structural_type: StructuralTypeId,
        access: StructuralAccess,
        mut visit: impl FnMut(&'t [DescriptorPathSegment], Option<UnknownContentsKind>) -> Option<()>,
    ) -> Option<()> {
        if access == StructuralAccess::SharedBorrow {
            return Some(());
        }
        if self.tracks_views()
            && matches!(
                types.find(structural_type)?.shape,
                StructuralTypeShape::ByteSequence(
                    ByteSequenceCarrier::BorrowedView { access: None }
                        | ByteSequenceCarrier::BoundedView { access: None, .. }
                ) | StructuralTypeShape::ElementView { access: None, .. }
            )
        {
            return Some(());
        }
        let template = slot_inventory_template_indexed(
            self,
            DescriptorStorageScope::Reachable,
            types,
            structural_type,
        )?;
        for (path, kind) in &template.unknown_contents {
            if !types.supports_input_packet(structural_type, access, path, *kind) {
                return None;
            }
        }
        let writable = |path: &[DescriptorPathSegment]| -> Option<bool> {
            let mut external = access != StructuralAccess::Owned;
            let mut permission = access;
            for (index, segment) in path.iter().enumerate() {
                if *segment == DescriptorPathSegment::Referent {
                    if matches!(
                        permission,
                        StructuralAccess::SharedBorrow | StructuralAccess::WriteOnlyBorrow
                    ) {
                        return Some(false);
                    }
                    let ty = types.descriptor_location_type(structural_type, &path[..index])?;
                    let StructuralTypeShape::Reference { access, .. } = types.find(ty)?.shape
                    else {
                        return None;
                    };
                    external = true;
                    permission = access;
                }
            }
            Some(external && matches!(permission, terminal_psi::exclusive_borrow_pair_pattern!()))
        };
        for (path, kind) in &template.unknown_contents {
            if writable(path)? {
                visit(path, Some(*kind))?;
            }
        }
        for path in &template.slots {
            if writable(path)? {
                visit(path, None)?;
            }
        }
        Some(())
    }
}
