//! Unified compositional origin algebra for Stage 06 view, reference, and loan
//! provenance.
//!
//! Every view, reference, or loan region in Stage 06 is represented as a
//! normalized (sorted, deduplicated) [`OriginSet`] of [`OriginAtom`]s:
//!
//! `(RootStorageVersion, Vec<OriginStep>, OriginPermission)`
//!
//! The algebra is closed under three compositional operators:
//! - [`OriginSet::project`]: appends field, static index, runtime index, or
//!   subslice window steps to every atom in the set.
//! - [`OriginSet::join`]: normalized set union across branch arms, array
//!   element expansions, or mixed storage/literal/provider joins.
//! - [`OriginSet::call_transfer`]: transfers callee formal projections, image
//!   literals, and provider permissions onto caller actual [`OriginSet`]s.
//!
//! Reborrow containment (`OriginSet::covered_by`) is judged by induction over
//! atoms rather than by shape-keyed branches for direct lenders, returned
//! fields, branch-joined views, indexed elements, subslices, or provider calls.

use super::super::{Lineage, Segment};
use super::backing::{Backing, CapturedRegion};
use language_core::ReferenceAccess;
use semantic_vocabulary::{
    MachineId, PlaceId, ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId, ValueId,
};
use terminal_psi::StructuralAccess;
use terminal_semantics::borrowed_storage::Projection;
use terminal_semantics::descriptor_lifetimes::DescriptorPosition;
use terminal_semantics::descriptor_results::DescriptorCallOrigin;

/// Permission carried by an origin atom.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::storage::places) enum OriginPermission {
    Shared,
    Mutable,
    WriteOnly,
}

#[allow(dead_code)]
impl OriginPermission {
    pub(in crate::storage::places) fn from_structural_access(
        access: StructuralAccess,
    ) -> Option<Self> {
        match access {
            StructuralAccess::SharedBorrow => Some(Self::Shared),
            StructuralAccess::MutableBorrow => Some(Self::Mutable),
            StructuralAccess::WriteOnlyBorrow => Some(Self::WriteOnly),
            StructuralAccess::Owned => None,
        }
    }

    pub(in crate::storage::places) fn from_reference_access(access: ReferenceAccess) -> Self {
        match access {
            ReferenceAccess::Shared => Self::Shared,
            ReferenceAccess::Mutable => Self::Mutable,
            ReferenceAccess::WriteOnly => Self::WriteOnly,
        }
    }

    pub(in crate::storage::places) fn permits_child(
        self,
        child: Self,
        upgrades_shared: bool,
    ) -> bool {
        match self {
            Self::Mutable => true,
            Self::Shared => child == Self::Shared || (upgrades_shared && child == Self::Mutable),
            Self::WriteOnly => child == Self::WriteOnly,
        }
    }

    pub(in crate::storage::places) fn attenuate(self, requested: Self) -> Self {
        match (self, requested) {
            (Self::Mutable, other) => other,
            (Self::Shared, _) => Self::Shared,
            (Self::WriteOnly, _) => Self::WriteOnly,
        }
    }
}

/// Root storage identity and capture version of an [`OriginAtom`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::storage::places) enum RootStorageVersion {
    /// Local, incoming-parameter, or native-allocation storage root.
    Storage {
        root: PlaceId,
        native_storage: bool,
        captured_at: Option<DescriptorPosition>,
        reentry_unstable: bool,
    },
    /// Immutable program-image bytes (string/byte literals).
    ImmutableImage { machine: MachineId, place: PlaceId },
    /// Admitted external provider permission (no local storage address).
    Provider,
}

/// One structural or window step in a compositional origin path.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::storage::places) enum OriginStep {
    Field(StructuralFieldId),
    Case(StructuralCaseId),
    StaticIndex(u64),
    FixedRange {
        start: u64,
        end: u64,
    },
    RuntimeIndex {
        selector: ValueId,
        capture_id: Option<DescriptorPosition>,
    },
    AnyElement,
    UnknownContents,
    Referent,
    Extent,
    RepresentationView {
        structural_type: StructuralTypeId,
        stored_scalar: Option<ScalarType>,
    },
    Subslice {
        start: ValueId,
        end: ValueId,
        capture_id: Option<DescriptorPosition>,
    },
    /// Non-exact enclosing window boundary (native offset or erased subslice
    /// range): bounds overlap without claiming whole-storage exactness.
    EnclosingWindow,
}

#[allow(dead_code)]
impl OriginStep {
    pub(in crate::storage::places) fn from_segment(
        segment: &Segment,
        capture_id: Option<DescriptorPosition>,
    ) -> Self {
        match *segment {
            Segment::Field(field) => Self::Field(field),
            Segment::Case(case) => Self::Case(case),
            Segment::FixedIndex(index) => Self::StaticIndex(index),
            Segment::FixedRange { start, end } => Self::FixedRange { start, end },
            Segment::RuntimeIndex { selector } => Self::RuntimeIndex {
                selector,
                capture_id,
            },
            Segment::AnyElement => Self::AnyElement,
            Segment::UnknownContents => Self::UnknownContents,
            Segment::Referent => Self::Referent,
            Segment::Extent => Self::Extent,
            Segment::RepresentationView {
                structural_type,
                stored_scalar,
            } => Self::RepresentationView {
                structural_type,
                stored_scalar,
            },
        }
    }

    pub(in crate::storage::places) fn to_segment(&self) -> Option<Segment> {
        match *self {
            Self::Field(field) => Some(Segment::Field(field)),
            Self::Case(case) => Some(Segment::Case(case)),
            Self::StaticIndex(index) => Some(Segment::FixedIndex(index)),
            Self::FixedRange { start, end } => Some(Segment::FixedRange { start, end }),
            Self::RuntimeIndex { selector, .. } => Some(Segment::RuntimeIndex { selector }),
            Self::AnyElement => Some(Segment::AnyElement),
            Self::UnknownContents => Some(Segment::UnknownContents),
            Self::Referent => Some(Segment::Referent),
            Self::Extent => Some(Segment::Extent),
            Self::RepresentationView {
                structural_type,
                stored_scalar,
            } => Some(Segment::RepresentationView {
                structural_type,
                stored_scalar,
            }),
            Self::Subslice { .. } | Self::EnclosingWindow => None,
        }
    }
}

/// One normalized provenance atom `(RootStorageVersion, Path, Permission)`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::storage::places) struct OriginAtom {
    pub(in crate::storage::places) root: RootStorageVersion,
    pub(in crate::storage::places) path: Vec<OriginStep>,
    pub(in crate::storage::places) permission: OriginPermission,
}

#[allow(dead_code)]
impl OriginAtom {
    pub(super) fn storage_from_region(
        region: &CapturedRegion,
        permission: OriginPermission,
    ) -> Self {
        let captured_at = region.capture_position();
        let mut path = Vec::with_capacity(region.place.segments.len() + 2);
        let mut capture_iter = region.runtime_index_captures();
        for segment in &region.place.segments {
            let step_capture = match segment {
                Segment::RuntimeIndex { .. } => capture_iter.next().flatten().or(captured_at),
                _ => None,
            };
            path.push(OriginStep::from_segment(segment, step_capture));
        }
        if let Some((start, end, window_capture)) = region.subslice_window() {
            path.push(OriginStep::Subslice {
                start,
                end,
                capture_id: window_capture,
            });
        }
        if !region.place_is_exact {
            path.push(OriginStep::EnclosingWindow);
        }
        Self {
            root: RootStorageVersion::Storage {
                root: region.place.root,
                native_storage: region.native_storage,
                captured_at,
                reentry_unstable: region.index_can_change_on_reentry,
            },
            path,
            permission,
        }
    }

    pub(in crate::storage::places) fn immutable_image(machine: MachineId, place: PlaceId) -> Self {
        Self {
            root: RootStorageVersion::ImmutableImage { machine, place },
            path: Vec::new(),
            permission: OriginPermission::Shared,
        }
    }

    pub(in crate::storage::places) fn provider(permission: OriginPermission) -> Self {
        Self {
            root: RootStorageVersion::Provider,
            path: Vec::new(),
            permission,
        }
    }

    pub(in crate::storage::places) fn is_exact_storage(&self) -> bool {
        matches!(self.root, RootStorageVersion::Storage { .. })
            && !self
                .path
                .iter()
                .any(|step| matches!(step, OriginStep::EnclosingWindow))
    }

    /// Compositional projection on one atom: appends `steps` to a storage path
    /// while preserving `EnclosingWindow` non-exactness and leaving immutable
    /// image / provider atoms invariant.
    pub(in crate::storage::places) fn project(&self, steps: &[OriginStep]) -> Self {
        match &self.root {
            RootStorageVersion::ImmutableImage { .. } | RootStorageVersion::Provider => {
                self.clone()
            }
            RootStorageVersion::Storage { .. } => {
                let mut next = self.clone();
                let had_enclosing = next
                    .path
                    .last()
                    .is_some_and(|step| matches!(step, OriginStep::EnclosingWindow));
                if had_enclosing {
                    next.path.pop();
                }
                for step in steps {
                    if !matches!(step, OriginStep::EnclosingWindow) {
                        next.path.push(step.clone());
                    }
                }
                if had_enclosing
                    || steps
                        .iter()
                        .any(|step| matches!(step, OriginStep::EnclosingWindow))
                {
                    next.path.push(OriginStep::EnclosingWindow);
                }
                next
            }
        }
    }

    /// Inductive atom-level reborrow containment: whether `self` (the parent
    /// atom) covers `child` in a descriptor-proven reborrow.
    pub(in crate::storage::places) fn covers_reborrow(
        &self,
        child: &Self,
        upgrades_shared: bool,
    ) -> bool {
        if !self
            .permission
            .permits_child(child.permission, upgrades_shared)
        {
            return false;
        }
        match (&self.root, &child.root) {
            (
                RootStorageVersion::ImmutableImage {
                    machine: left_machine,
                    place: left_place,
                },
                RootStorageVersion::ImmutableImage {
                    machine: right_machine,
                    place: right_place,
                },
            ) => left_machine == right_machine && left_place == right_place,
            (RootStorageVersion::Provider, RootStorageVersion::Provider) => true,
            (
                RootStorageVersion::Storage {
                    root: parent_root,
                    native_storage: parent_native,
                    captured_at: parent_capture,
                    reentry_unstable: parent_unstable,
                },
                RootStorageVersion::Storage {
                    root: child_root,
                    native_storage: child_native,
                    captured_at: child_capture,
                    reentry_unstable: child_unstable,
                },
            ) => {
                if parent_root != child_root || parent_native != child_native {
                    return false;
                }
                // A non-exact window parent can never authorize an exact whole-storage child.
                let parent_exact = self.is_exact_storage();
                let child_exact = child.is_exact_storage();
                if !parent_exact && child_exact {
                    return false;
                }
                let parent_steps = strip_enclosing(&self.path);
                let child_steps = strip_enclosing(&child.path);
                if child_steps.len() < parent_steps.len() {
                    return false;
                }
                // If the parent is non-exact (window), both must share capture
                // provenance when either is unstable or has a distinct capture.
                if !parent_exact
                    && *parent_unstable
                    && (parent_capture != child_capture || parent_capture.is_none())
                {
                    return false;
                }
                for (parent_step, child_step) in parent_steps.iter().zip(child_steps.iter()) {
                    if !step_covers_reborrow(
                        parent_step,
                        child_step,
                        *parent_unstable,
                        *child_unstable,
                        *parent_native,
                    ) {
                        return false;
                    }
                }
                true
            }
            _ => false,
        }
    }
}

#[allow(dead_code)]
fn strip_enclosing(path: &[OriginStep]) -> &[OriginStep] {
    if matches!(path.last(), Some(OriginStep::EnclosingWindow)) {
        &path[..path.len() - 1]
    } else {
        path
    }
}

#[allow(dead_code)]
fn step_covers_reborrow(
    parent: &OriginStep,
    child: &OriginStep,
    parent_unstable: bool,
    child_unstable: bool,
    native_storage: bool,
) -> bool {
    match (parent, child) {
        (OriginStep::Field(left), OriginStep::Field(right)) => left == right,
        (OriginStep::Case(left), OriginStep::Case(right)) => left == right,
        (OriginStep::StaticIndex(left), OriginStep::StaticIndex(right)) => left == right,
        (
            OriginStep::FixedRange {
                start: left_start,
                end: left_end,
            },
            OriginStep::FixedRange {
                start: right_start,
                end: right_end,
            },
        ) => left_start <= right_start && right_end <= left_end,
        (OriginStep::UnknownContents, OriginStep::UnknownContents) => true,
        (OriginStep::Referent, OriginStep::Referent) | (OriginStep::Extent, OriginStep::Extent) => {
            true
        }
        (
            OriginStep::RepresentationView {
                structural_type: left_type,
                stored_scalar: left_scalar,
            },
            OriginStep::RepresentationView {
                structural_type: right_type,
                stored_scalar: right_scalar,
            },
        ) => left_type == right_type && left_scalar == right_scalar,
        (
            OriginStep::RuntimeIndex {
                selector: left_selector,
                capture_id: left_capture,
            },
            OriginStep::RuntimeIndex {
                selector: right_selector,
                capture_id: right_capture,
            },
        ) => {
            if left_selector != right_selector {
                return false;
            }
            match (left_capture, right_capture) {
                (None, None) => true,
                (Some(left_pos), Some(right_pos)) => left_pos == right_pos,
                // Direct lender -> captured view (or captured lender -> direct
                // projection) is sound only when the index is reentry-stable
                // and in local inline storage.
                (None, Some(_)) => !child_unstable && !native_storage,
                (Some(_), None) => !parent_unstable && !child_unstable && !native_storage,
            }
        }
        // Descriptor-proven fixed-array expansion refines a runtime index or
        // wildcard element to a concrete fixed element (or vice versa).
        (
            OriginStep::RuntimeIndex {
                capture_id: None, ..
            },
            OriginStep::StaticIndex(_) | OriginStep::AnyElement,
        ) => !parent_unstable && !child_unstable,
        (
            OriginStep::AnyElement,
            OriginStep::RuntimeIndex { .. } | OriginStep::StaticIndex(_) | OriginStep::AnyElement,
        ) => !parent_unstable && !child_unstable,
        (
            OriginStep::Subslice {
                start: left_start,
                end: left_end,
                capture_id: left_capture,
            },
            OriginStep::Subslice {
                start: right_start,
                end: right_end,
                capture_id: right_capture,
            },
        ) => left_start == right_start && left_end == right_end && left_capture == right_capture,
        _ => false,
    }
}

/// One callee return-origin summary term for [`OriginSet::call_transfer`].
#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(dead_code)]
pub(in crate::storage::places) enum CalleeReturnOrigin {
    FormalProjection {
        parameter_index: usize,
        steps: Vec<OriginStep>,
        permission: OriginPermission,
    },
    ImmutableImage {
        machine: MachineId,
        place: PlaceId,
    },
    Provider {
        permission: OriginPermission,
    },
}

/// Normalized (sorted, deduplicated) set of [`OriginAtom`]s closed under
/// `project`, `join`, and `call_transfer`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(in crate::storage::places) struct OriginSet {
    atoms: Vec<OriginAtom>,
}

#[allow(dead_code)]
impl OriginSet {
    pub(in crate::storage::places) fn normalize(mut atoms: Vec<OriginAtom>) -> Self {
        if atoms.len() > 1 {
            if !atoms.is_sorted() {
                atoms.sort();
            }
            atoms.dedup();
        }
        Self { atoms }
    }

    pub(in crate::storage::places) fn singleton(atom: OriginAtom) -> Self {
        Self { atoms: vec![atom] }
    }

    pub(in crate::storage::places) fn atoms(&self) -> &[OriginAtom] {
        &self.atoms
    }

    /// Compositional operator 1: project every atom by `steps`.
    pub(in crate::storage::places) fn project(&self, steps: &[OriginStep]) -> Self {
        if steps.is_empty() {
            return self.clone();
        }
        let projected = self.atoms.iter().map(|atom| atom.project(steps)).collect();
        Self::normalize(projected)
    }

    /// Compositional operator 2: normalized set union of origin sets.
    pub(in crate::storage::places) fn join(parts: impl IntoIterator<Item = Self>) -> Self {
        let mut combined = Vec::new();
        for part in parts {
            combined.extend(part.atoms);
        }
        Self::normalize(combined)
    }

    /// Compositional operator 3: transfer callee return origins onto caller
    /// actual argument origin sets.
    pub(in crate::storage::places) fn call_transfer(
        callee_origins: &[CalleeReturnOrigin],
        argument_origins: &[Self],
    ) -> Self {
        let mut transferred = Vec::new();
        for callee in callee_origins {
            match callee {
                CalleeReturnOrigin::FormalProjection {
                    parameter_index,
                    steps,
                    permission,
                } => {
                    if let Some(actual) = argument_origins.get(*parameter_index) {
                        for atom in &actual.atoms {
                            let mut projected = atom.project(steps);
                            projected.permission = atom.permission.attenuate(*permission);
                            transferred.push(projected);
                        }
                    }
                }
                CalleeReturnOrigin::ImmutableImage { machine, place } => {
                    transferred.push(OriginAtom::immutable_image(*machine, *place));
                }
                CalleeReturnOrigin::Provider { permission } => {
                    transferred.push(OriginAtom::provider(*permission));
                }
            }
        }
        Self::normalize(transferred)
    }

    /// Unified inductive reborrow coverage check over normalized [`OriginSet`]s.
    ///
    /// Every borrowed atom in `self` (every `Storage` and `Provider` atom, and
    /// every `ImmutableImage` atom when `self` has no storage/provider atoms)
    /// must be covered by at least one owner in `owners`. When
    /// `require_bijective_owners` is true (branch-joined `Lender::Selected`),
    /// every owner must also account for at least one atom in `self`.
    pub(in crate::storage::places) fn covered_by<E>(
        &self,
        owners: &[&Self],
        require_bijective_owners: bool,
        upgrades_shared: bool,
        mut fixed_array_length: impl FnMut(&Lineage) -> Result<Option<u64>, E>,
    ) -> Result<bool, E> {
        if self.atoms.is_empty() || owners.is_empty() {
            return Ok(false);
        }
        let has_borrowed_atoms = self
            .atoms
            .iter()
            .any(|atom| !matches!(atom.root, RootStorageVersion::ImmutableImage { .. }));

        let mut owner_matched = vec![false; owners.len()];
        for child in &self.atoms {
            // Static immutable image bytes joined with borrowed storage do not
            // borrow from any parent loan; they remain shared-only.
            if has_borrowed_atoms && matches!(child.root, RootStorageVersion::ImmutableImage { .. })
            {
                if child.permission != OriginPermission::Shared {
                    return Ok(false);
                }
                continue;
            }
            let mut matched_any = false;
            for (owner_index, owner) in owners.iter().enumerate() {
                if owner_covers_atom(owner, child, upgrades_shared, &mut fixed_array_length)? {
                    owner_matched[owner_index] = true;
                    matched_any = true;
                }
            }
            if !matched_any {
                return Ok(false);
            }
        }
        Ok(!require_bijective_owners || owner_matched.into_iter().all(|matched| matched))
    }
}

#[allow(dead_code)]
fn owner_covers_atom<E>(
    owner: &OriginSet,
    child: &OriginAtom,
    upgrades_shared: bool,
    fixed_array_length: &mut impl FnMut(&Lineage) -> Result<Option<u64>, E>,
) -> Result<bool, E> {
    if owner
        .atoms
        .iter()
        .any(|parent| parent.covers_reborrow(child, upgrades_shared))
    {
        return Ok(true);
    }
    // Complete fixed-array expansion: a callee returning an element of a
    // fixed-size array expands to `a[0..N]`, while a windowed view reborrowed
    // from that element names the enclosing array `a`.
    let RootStorageVersion::Storage {
        root: child_root,
        native_storage: child_native,
        ..
    } = child.root
    else {
        return Ok(false);
    };
    let child_steps = strip_enclosing(&child.path);
    if child_steps.iter().any(|step| {
        matches!(
            step,
            OriginStep::RuntimeIndex { .. } | OriginStep::Subslice { .. }
        )
    }) {
        return Ok(false);
    }
    let Some(segments): Option<Vec<Segment>> =
        child_steps.iter().map(OriginStep::to_segment).collect()
    else {
        return Ok(false);
    };
    let lineage = Lineage {
        root: child_root,
        segments,
    };
    let Some(length) = fixed_array_length(&lineage)? else {
        return Ok(false);
    };
    let Ok(count) = usize::try_from(length) else {
        return Ok(false);
    };
    if count == 0 || owner.atoms.len() < count {
        return Ok(false);
    }
    let prefix_len = child_steps.len();
    let mut covered = vec![false; count];
    for parent in &owner.atoms {
        let RootStorageVersion::Storage {
            root: parent_root,
            native_storage: parent_native,
            ..
        } = parent.root
        else {
            continue;
        };
        if !parent.is_exact_storage()
            || !parent
                .permission
                .permits_child(child.permission, upgrades_shared)
            || parent_root != child_root
            || parent_native != child_native
            || parent.path.len() != prefix_len + 1
            || parent.path[..prefix_len] != child_steps[..]
        {
            continue;
        }
        if let OriginStep::StaticIndex(index) = parent.path[prefix_len]
            && let Ok(slot) = usize::try_from(index)
            && let Some(entry) = covered.get_mut(slot)
        {
            *entry = true;
        }
    }
    Ok(covered.into_iter().all(|seen| seen))
}

/// Checks whether `child` extends `parent`'s captured array window by an
/// inline member selection on the same root source.
pub(in crate::storage::places) fn projection_extends_window(
    parent: &Projection,
    child: &Projection,
    is_valid_position: impl Fn(DescriptorPosition) -> bool,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root_type: StructuralTypeId,
) -> bool {
    let Some(original) = parent.captured_array_window(type_index, root_type, &is_valid_position)
    else {
        return false;
    };
    let Some(selected) = child.captured_array_window(type_index, root_type, &is_valid_position)
    else {
        return false;
    };
    let Some(suffix) = selected.selection().strip_prefix(original.selection()) else {
        return false;
    };
    parent.then(&Projection::new(suffix)) == *child
}

/// Checks whether a single storage `owner` covers at least one region in `child`.
pub(in crate::storage::places) fn backing_owner_covers_any<E>(
    owner: &Backing,
    child: &Backing,
    fixed_array_length: &mut impl FnMut(&Lineage) -> Result<Option<u64>, E>,
    window_extends: &mut impl FnMut(PlaceId, &Projection, &Projection) -> Result<bool, E>,
) -> Result<bool, E> {
    for child_region in child.regions_slice() {
        if owner
            .regions_slice()
            .iter()
            .any(|parent_region| Backing::region_covers_reborrow(parent_region, child_region))
            || owner.covers_complete_fixed_array_region(child_region, fixed_array_length)?
        {
            return Ok(true);
        }
        if let Some(DescriptorCallOrigin::Argument {
            source: child_source,
            projection: child_proj,
        }) = &child_region.origin
        {
            for parent_region in owner.regions_slice() {
                if let Some(DescriptorCallOrigin::Argument {
                    source: parent_source,
                    projection: parent_proj,
                }) = &parent_region.origin
                    && parent_source == child_source
                    && window_extends(*parent_source, parent_proj, child_proj)?
                {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// Checks whether every region in `child` is covered by `owners` under the
/// unified compositional origin algebra (including window narrowing, captured
/// selector prefixing, runtime-to-fixed expansion, and complete fixed-array
/// coverage).
pub(in crate::storage::places) fn backing_covered_by_owners<E>(
    child: &Backing,
    owners: &[&Backing],
    require_bijective_owners: bool,
    mut fixed_array_length: impl FnMut(&Lineage) -> Result<Option<u64>, E>,
    mut window_extends: impl FnMut(PlaceId, &Projection, &Projection) -> Result<bool, E>,
) -> Result<bool, E> {
    if child.regions_slice().is_empty() || owners.is_empty() {
        return Ok(false);
    }
    let mut owner_matched = vec![false; owners.len()];
    for child_region in child.regions_slice() {
        let mut matched_any = false;
        for (owner_index, owner) in owners.iter().enumerate() {
            let direct_or_window = owner
                .regions_slice()
                .iter()
                .any(|parent_region| Backing::region_covers_reborrow(parent_region, child_region));
            let extended_window = if !direct_or_window
                && let Some(DescriptorCallOrigin::Argument {
                    source: child_source,
                    projection: child_proj,
                }) = &child_region.origin
            {
                let mut found = false;
                for parent_region in owner.regions_slice() {
                    if let Some(DescriptorCallOrigin::Argument {
                        source: parent_source,
                        projection: parent_proj,
                    }) = &parent_region.origin
                        && parent_source == child_source
                        && window_extends(*parent_source, parent_proj, child_proj)?
                    {
                        found = true;
                        break;
                    }
                }
                found
            } else {
                false
            };
            let complete_array = if !direct_or_window && !extended_window {
                owner.covers_complete_fixed_array_region(child_region, &mut fixed_array_length)?
            } else {
                false
            };
            if direct_or_window || extended_window || complete_array {
                owner_matched[owner_index] = true;
                matched_any = true;
            }
        }
        if !matched_any {
            return Ok(false);
        }
    }
    Ok(!require_bijective_owners || owner_matched.into_iter().all(|matched| matched))
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BlockId, StructuralFieldId};

    #[test]
    fn origin_algebra_composes_project_join_and_call_transfer_over_four_layers() {
        let root_a = PlaceId::new(1).unwrap();
        let root_b = PlaceId::new(2).unwrap();
        let rows_field = StructuralFieldId::new(10).unwrap();
        let bytes_field = StructuralFieldId::new(11).unwrap();
        let idx = ValueId::new(1).unwrap();
        let start = ValueId::new(2).unwrap();
        let end = ValueId::new(3).unwrap();
        let capture = Some((BlockId::new(1).unwrap(), 4));
        let subslice_capture = Some((BlockId::new(2).unwrap(), 7));

        // Layer 1: two root storage origins (e.g. two tables)
        let table_a = OriginSet::singleton(OriginAtom {
            root: RootStorageVersion::Storage {
                root: root_a,
                native_storage: false,
                captured_at: capture,
                reentry_unstable: false,
            },
            path: vec![OriginStep::Field(rows_field)],
            permission: OriginPermission::Mutable,
        });
        let table_b = OriginSet::singleton(OriginAtom {
            root: RootStorageVersion::Storage {
                root: root_b,
                native_storage: false,
                captured_at: capture,
                reentry_unstable: false,
            },
            path: vec![OriginStep::Field(rows_field)],
            permission: OriginPermission::Mutable,
        });

        // Layer 2: branch join of table_a and table_b
        let joined = OriginSet::join([table_a.clone(), table_b.clone()]);
        assert_eq!(joined.atoms().len(), 2);

        // Layer 3: call_transfer selecting runtime index + field + subslice,
        // joined with an immutable image fallback literal.
        let callee_summary = vec![
            CalleeReturnOrigin::FormalProjection {
                parameter_index: 0,
                steps: vec![
                    OriginStep::RuntimeIndex {
                        selector: idx,
                        capture_id: capture,
                    },
                    OriginStep::Field(bytes_field),
                    OriginStep::Subslice {
                        start,
                        end,
                        capture_id: subslice_capture,
                    },
                    OriginStep::EnclosingWindow,
                ],
                permission: OriginPermission::Shared,
            },
            CalleeReturnOrigin::ImmutableImage {
                machine: MachineId::new(1).unwrap(),
                place: PlaceId::new(99).unwrap(),
            },
        ];
        let returned = OriginSet::call_transfer(&callee_summary, std::slice::from_ref(&joined));
        assert_eq!(returned.atoms().len(), 3);

        // Layer 4: further subslice projection on the returned joined view.
        let narrowed = returned.project(&[OriginStep::Subslice {
            start,
            end,
            capture_id: Some((BlockId::new(3).unwrap(), 2)),
        }]);

        // Induction: narrowed is covered by returned, and returned is covered by [table_a, table_b].
        let no_fixed_len = |_: &Lineage| -> Result<Option<u64>, ()> { Ok(None) };
        assert!(
            narrowed
                .covered_by(&[&returned], false, false, no_fixed_len)
                .unwrap()
        );
        assert!(
            returned
                .covered_by(&[&table_a, &table_b], true, false, no_fixed_len)
                .unwrap()
        );

        // Soundness negative twin 1: missing one branch owner fails closed!
        assert!(
            !returned
                .covered_by(&[&table_a], true, false, no_fixed_len)
                .unwrap()
        );

        // Soundness negative twin 2: escalating Shared -> Mutable without upgrade fails closed!
        let escalated = OriginSet::singleton(OriginAtom {
            root: RootStorageVersion::Storage {
                root: root_a,
                native_storage: false,
                captured_at: capture,
                reentry_unstable: false,
            },
            path: vec![
                OriginStep::Field(rows_field),
                OriginStep::RuntimeIndex {
                    selector: idx,
                    capture_id: capture,
                },
                OriginStep::Field(bytes_field),
                OriginStep::EnclosingWindow,
            ],
            permission: OriginPermission::Mutable,
        });
        assert!(
            !escalated
                .covered_by(&[&returned], false, false, no_fixed_len)
                .unwrap()
        );

        // Soundness negative twin 3: stale capture (different capture_id on RuntimeIndex) fails closed!
        let stale = OriginSet::singleton(OriginAtom {
            root: RootStorageVersion::Storage {
                root: root_a,
                native_storage: false,
                captured_at: Some((BlockId::new(9).unwrap(), 0)),
                reentry_unstable: true,
            },
            path: vec![
                OriginStep::Field(rows_field),
                OriginStep::RuntimeIndex {
                    selector: idx,
                    capture_id: Some((BlockId::new(9).unwrap(), 0)),
                },
                OriginStep::Field(bytes_field),
                OriginStep::EnclosingWindow,
            ],
            permission: OriginPermission::Shared,
        });
        assert!(
            !stale
                .covered_by(&[&returned], false, false, no_fixed_len)
                .unwrap()
        );
    }
}
