// Windowed, access-checked element-view descriptors (`ElementView`) over the interpreter's six
// collection backings: live structural arrays (`Structural`), projected aggregate views
// (`SharedAggregate`), immutable element lists (`ImmutableSequence`), provider-backed element
// sequences (`ProviderElements`), cross-type scalar-leaf reinterpretation (`Typed`), and
// byte-layout reinterpretation (`Representation`).
//
// Each view carries a half-open element `window` into its backing and an `access` authority
// (`SharedBorrow` or `MutableBorrow`). Sub-slicing narrows `window` relative to `window.start`
// without copying elements and requires the requested access to be admitted by the parent view.
// When a view is bound to a live structural descriptor value, `descriptor_home` pins it to that
// value's `(opaque_identity, path, structural_type)` tuple while ignoring later checked
// qualification additions; detaching clears `descriptor_home` when a view is wrapped inside
// another backing (such as a `RepresentationView` over typed elements).
//
// Scope boundary: this anchor owns `ElementView` geometry, bounds checking, access checks,
// descriptor-home matching, and storage retention. Operation execution (`EstablishElementView`,
// reads, writes, lengths, fixed-array loans, and subslices) lives in `execution.rs`; byte-layout
// decoding lives in `representation.rs`; cross-element-type leaf reinterpretation lives in
// `typed.rs`; and lease-accounted immutable sequences live in `immutable_sequence.rs`.
//
// Provenance: unit tests for descriptor-home matching and relocation live in `tests.rs`;
// provider-window and representation-layout geometry tests live in `representation.rs`.

mod execution;
pub(crate) mod immutable_sequence;
pub(crate) mod representation;
#[cfg(test)]
pub(crate) mod tests;
pub(crate) mod typed;

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralScalarRuntimeField;
use crate::boundary::values::TerminalScalarValue;
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::custody::literal_fixed_array;
use crate::engine::execution::{OperationFlow, TerminalExecution, operation_kind};
use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
use crate::storage::runtime_rows::RuntimeRows;
use semantic_vocabulary::IntegerSign;
use semantic_vocabulary::IntegerType;
use semantic_vocabulary::IntegerValue;
use semantic_vocabulary::ScalarType;
use semantic_vocabulary::StructuralPlaceKind;
use semantic_vocabulary::ValueId;
use std::ops::Range;
use std::sync::Arc;
use terminal_psi::ElementViewRegion;
use terminal_psi::Operation;
use terminal_psi::OperationKind;
use terminal_psi::OperationResult;
use terminal_psi::StructuralAccess;
use terminal_psi::StructuralMultiplicity;
use terminal_psi::StructuralPathSegment;
use terminal_psi::StructuralTypeDeclaration;
use terminal_psi::StructuralTypeShape;

#[derive(Clone)]
pub(crate) struct ElementViewHome {
    pub(crate) storage: crate::storage::primitive_storage::PrimitiveStorageHome, // Frame or runtime home owning the underlying scalar slots.
    pub(crate) path: Vec<StructuralPathSegment>, // Path from `storage`'s root to the collection that `window` indexes into.
}

pub(crate) struct CollectionStorage {
    pub(crate) collection: Option<TerminalStructuralValue>,
    pub(crate) home: Option<ElementViewHome>,
    pub(crate) view: Option<crate::storage::reference::AggregateViewTip>,
    pub(crate) byte_region: Option<crate::storage::reference::ReferenceByteRegion>,
}

impl ElementViewHome {
    fn with_selected_path<ResultValue>(
        &self,
        position: usize,
        suffix: &[StructuralPathSegment],
        access: impl FnOnce(&[StructuralPathSegment]) -> Result<ResultValue, TerminalInterpretError>,
    ) -> Result<ResultValue, TerminalInterpretError> {
        if self.path.is_empty() && suffix.is_empty() {
            let index = u64::try_from(position).map_err(|_| malformed())?;
            return access(&[StructuralPathSegment::FixedIndex(index)]);
        }
        access(&self.selected_path(position, suffix)?)
    }

    fn selected_path(
        &self,
        position: usize,
        suffix: &[StructuralPathSegment],
    ) -> Result<Vec<StructuralPathSegment>, TerminalInterpretError> {
        let mut path = Vec::with_capacity(self.path.len() + 1 + suffix.len());
        path.extend_from_slice(&self.path);
        path.push(StructuralPathSegment::FixedIndex(
            u64::try_from(position).map_err(|_| malformed())?,
        ));
        path.extend_from_slice(suffix);
        Ok(path)
    }
}

#[derive(Clone)]
pub(crate) struct ElementView {
    diagnostic_source: semantic_vocabulary::PlaceId, // Originating place reported in primitive-storage diagnostics.
    backing: ElementViewBacking,
    window: Range<usize>, // Half-open element index range within `backing` (never byte offsets).
    home: Option<Arc<ElementViewHome>>, // Direct primitive-storage shortcut when the backing lives in a frame/runtime scalar array.
    descriptor_home: Option<TerminalStructuralValue>, // When bound, pins this view to a specific runtime descriptor's identity, path, and type.
    access: StructuralAccess, // Read/write authority granted by this view; subslices may only narrow it.
}

#[derive(Clone)]
enum ElementViewBacking {
    Structural { collection: TerminalStructuralValue },
    SharedAggregate(std::sync::Arc<SharedAggregateArray>),
    ImmutableSequence(Arc<immutable_sequence::ImmutableStructuralSequence>),
    ProviderElements(crate::storage_providers::windowed_sequence::PlainElementSequence),
    Typed(Arc<typed::TypedElementView>),
    Representation(Arc<representation::RepresentationView>),
}

pub(crate) enum ElementViewImmutableIter<'a> {
    Slice(std::slice::Iter<'a, TerminalStructuralValue>),
    Provider(crate::storage_providers::windowed_sequence::PlainElementIter<'a>),
}

impl<'a> Iterator for ElementViewImmutableIter<'a> {
    type Item = &'a TerminalStructuralValue;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Slice(iter) => iter.next(),
            Self::Provider(iter) => iter.next().map(|(_, value)| value),
        }
    }
}

impl ElementView {
    pub(crate) fn immutable_elements(&self) -> ElementViewImmutableIter<'_> {
        match &self.backing {
            ElementViewBacking::ImmutableSequence(sequence) => {
                let start = self.window.start.min(sequence.elements.len());
                let end = self.window.end.min(sequence.elements.len()).max(start);
                ElementViewImmutableIter::Slice(sequence.elements[start..end].iter())
            }
            ElementViewBacking::ProviderElements(sequence) => {
                ElementViewImmutableIter::Provider(sequence.iter_range(self.window.clone()))
            }
            ElementViewBacking::Structural { .. }
            | ElementViewBacking::SharedAggregate(_)
            | ElementViewBacking::Typed(_)
            | ElementViewBacking::Representation(_) => ElementViewImmutableIter::Slice([].iter()),
        }
    }
}

/// A checked array presentation of another aggregate. Each read selects
/// the original scalar cells through the existing reference projection.
struct SharedAggregateArray {
    collection: TerminalStructuralValue,
    view: crate::storage::reference::AggregateViewTip,
    home: Option<ElementViewHome>,
}

impl ElementView {
    pub(crate) fn representation_element_byte_region(
        &self,
        element_index: usize,
        descriptor: TerminalStructuralValue,
    ) -> Result<Option<crate::storage::reference::ReferenceByteRegion>, TerminalInterpretError>
    {
        let ElementViewBacking::Representation(representation) = &self.backing else {
            return Ok(None);
        };
        let absolute_index = self
            .window
            .start
            .checked_add(element_index)
            .ok_or(malformed())?;
        if absolute_index >= self.window.end {
            return Err(malformed());
        }
        representation.element_byte_region(
            absolute_index,
            descriptor,
            self.access,
            self.diagnostic_source,
        )
    }

    pub(crate) fn retain_storage(
        &self,
        retained: &mut crate::storage::structural_storage::StorageLoans,
    ) {
        self.retain_projection_storage(retained, &[]);
    }

    pub(crate) fn retain_projection_storage(
        &self,
        retained: &mut crate::storage::structural_storage::StorageLoans,
        projection: &[terminal_psi::ReferenceOriginProjection],
    ) {
        if let Some(home) = &self.home {
            retained.primitive_home(home.storage);
        }
        match &self.backing {
            ElementViewBacking::SharedAggregate(array) => {
                retained.value(&array.collection);
                if let Some(home) = &array.home {
                    retained.primitive_home(home.storage);
                }
            }
            ElementViewBacking::Typed(view) => view.retain_storage(retained),
            ElementViewBacking::Representation(view) => view.retain_storage(retained),
            ElementViewBacking::ImmutableSequence(elements) => {
                for position in self.window.clone() {
                    if let Some(element) = elements.element(position) {
                        retained.value(element);
                    }
                }
                return;
            }
            // The resident address owns each cell for the duration of the
            // provider loan. Slicing the view does not transfer those owners.
            ElementViewBacking::ProviderElements(_) => return,
            ElementViewBacking::Structural { .. } => {}
        }
        let ElementViewBacking::Structural { collection } = &self.backing else {
            return;
        };
        let (window, suffix) = match projection.split_first() {
            None => (self.window.clone(), &[][..]),
            Some((terminal_psi::ReferenceOriginProjection::Element, suffix)) => {
                (self.window.clone(), suffix)
            }
            Some((
                terminal_psi::ReferenceOriginProjection::Exact(StructuralPathSegment::FixedIndex(
                    index,
                )),
                suffix,
            )) => {
                let Ok(index) = usize::try_from(*index) else {
                    return;
                };
                let Some(selected) = self
                    .window
                    .start
                    .checked_add(index)
                    .filter(|selected| *selected < self.window.end)
                else {
                    return;
                };
                let Some(end) = selected.checked_add(1) else {
                    return;
                };
                (selected..end, suffix)
            }
            _ => return,
        };
        retained.elements(collection, window, suffix);
    }

    pub(crate) fn retained_bytes(
        &self,
    ) -> Option<&crate::storage::byte_sequences::ByteSequenceView> {
        match &self.backing {
            ElementViewBacking::Representation(view) => view.retained_bytes(),
            ElementViewBacking::Structural { .. }
            | ElementViewBacking::SharedAggregate(_)
            | ElementViewBacking::ImmutableSequence(_)
            | ElementViewBacking::ProviderElements(_)
            | ElementViewBacking::Typed(_) => None,
        }
    }

    pub(crate) fn captured_storage_home(
        &self,
        types: &crate::embedding::program::ProgramDeclarations<
            '_,
            terminal_psi::StructuralTypeDeclaration,
        >,
        path: &[StructuralPathSegment],
    ) -> Result<Option<ElementViewHome>, TerminalInterpretError> {
        if path.is_empty() {
            // A window's indices can name storage even when the whole
            // window has no structural array home.
            return Ok(self
                .whole_structural_backing(types)?
                .and_then(|_| self.home.as_deref().cloned()));
        }
        if let ElementViewBacking::Representation(_) = &self.backing {
            // A representation window lives in byte storage, not in a
            // structural home; only its bounds are checked here.
            return match path {
                [StructuralPathSegment::FixedIndex(index)]
                    if usize::try_from(*index).is_ok_and(|index| index < self.len()) =>
                {
                    Ok(None)
                }
                _ => Err(malformed()),
            };
        }
        let Some((StructuralPathSegment::FixedIndex(element_index), suffix)) = path.split_first()
        else {
            return Err(malformed());
        };
        let element_index = usize::try_from(*element_index).map_err(|_| malformed())?;
        if element_index >= self.len() {
            return Err(malformed());
        }
        self.structural_projection(types, path, self.access != StructuralAccess::SharedBorrow)?;
        self.home
            .as_ref()
            .map(|home| {
                Ok(ElementViewHome {
                    storage: home.storage,
                    path: home.selected_path(
                        self.window
                            .start
                            .checked_add(element_index)
                            .ok_or(malformed())?,
                        suffix,
                    )?,
                })
            })
            .transpose()
    }

    pub(crate) fn structural(
        collection: TerminalStructuralValue,
        length: usize,
        access: StructuralAccess,
        home: Option<ElementViewHome>,
        diagnostic_source: semantic_vocabulary::PlaceId,
    ) -> Self {
        Self {
            diagnostic_source,
            backing: ElementViewBacking::Structural { collection },
            window: 0..length,
            home: home.map(Arc::new),
            descriptor_home: None,
            access,
        }
    }

    pub(crate) fn shared_aggregate_array(
        collection: TerminalStructuralValue,
        view: crate::storage::reference::AggregateViewTip,
        home: Option<ElementViewHome>,
        length: usize,
        diagnostic_source: semantic_vocabulary::PlaceId,
    ) -> Self {
        Self {
            diagnostic_source,
            backing: ElementViewBacking::SharedAggregate(Arc::new(SharedAggregateArray {
                collection,
                view,
                home,
            })),
            window: 0..length,
            home: None,
            descriptor_home: None,
            access: StructuralAccess::SharedBorrow,
        }
    }

    pub(crate) fn immutable_sequence(
        elements: immutable_sequence::ImmutableStructuralSequence,
        descriptor: TerminalStructuralValue,
        diagnostic_source: semantic_vocabulary::PlaceId,
    ) -> Self {
        let length = elements.len();
        Self {
            diagnostic_source,
            backing: ElementViewBacking::ImmutableSequence(Arc::new(elements)),
            window: 0..length,
            home: None,
            descriptor_home: Some(descriptor),
            access: StructuralAccess::SharedBorrow,
        }
    }

    pub(crate) fn pending_resident(
        &self,
        index: usize,
    ) -> Option<(
        crate::storage_providers::windowed_sequence::PlainElementSequence,
        usize,
    )> {
        let ElementViewBacking::ProviderElements(elements) = &self.backing else {
            return None;
        };
        let position = self.window.start.checked_add(index)?;
        (self.window.contains(&position) && elements.element(position).is_none())
            .then(|| (elements.clone(), position))
    }

    pub(crate) fn provider_elements(
        elements: crate::storage_providers::windowed_sequence::PlainElementSequence,
        descriptor: TerminalStructuralValue,
        access: StructuralAccess,
        diagnostic_source: semantic_vocabulary::PlaceId,
    ) -> Self {
        let length = elements.len();
        Self {
            diagnostic_source,
            backing: ElementViewBacking::ProviderElements(elements),
            window: 0..length,
            home: None,
            descriptor_home: Some(descriptor),
            access,
        }
    }

    pub(crate) fn representation(
        representation: representation::RepresentationView,
        descriptor: TerminalStructuralValue,
        access: StructuralAccess,
        diagnostic_source: semantic_vocabulary::PlaceId,
    ) -> Self {
        let length = representation.length;
        Self {
            diagnostic_source,
            backing: ElementViewBacking::Representation(Arc::new(representation)),
            window: 0..length,
            home: None,
            descriptor_home: Some(descriptor),
            access,
        }
    }

    fn indexed_path<'path>(
        &self,
        path: &'path [StructuralPathSegment],
    ) -> Result<(usize, &'path [StructuralPathSegment]), TerminalInterpretError> {
        let Some((StructuralPathSegment::FixedIndex(index), suffix)) = path.split_first() else {
            return Err(malformed());
        };
        let index = usize::try_from(*index).map_err(|_| malformed())?;
        if index >= self.len() {
            return Err(malformed());
        }
        let position = self.window.start.checked_add(index).ok_or(malformed())?;
        Ok((position, suffix))
    }

    pub(crate) fn whole_structural_backing(
        &self,
        types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    ) -> Result<Option<&TerminalStructuralValue>, TerminalInterpretError> {
        let ElementViewBacking::Structural { collection } = &self.backing else {
            return Ok(None);
        };
        let descriptor = self.descriptor_home.as_ref().ok_or(malformed())?;
        if descriptor.structural_type != collection.structural_type {
            return Ok(None);
        }
        let (_, length) = literal_fixed_array(types, collection.structural_type)?;
        Ok(
            (self.window.start == 0 && u64::try_from(self.window.end).ok() == Some(length))
                .then_some(collection),
        )
    }

    pub(crate) fn structural_projection(
        &self,
        types: &crate::embedding::program::ProgramDeclarations<
            '_,
            terminal_psi::StructuralTypeDeclaration,
        >,
        path: &[StructuralPathSegment],
        writing: bool,
    ) -> Result<(TerminalStructuralValue, Vec<StructuralPathSegment>), TerminalInterpretError> {
        if let ElementViewBacking::ImmutableSequence(elements) = &self.backing {
            if writing || self.access != StructuralAccess::SharedBorrow {
                return Err(malformed());
            }
            let (selected, suffix) = self.indexed_path(path)?;
            return Ok((
                elements.element(selected).ok_or(malformed())?.clone(),
                suffix.to_vec(),
            ));
        }
        if let ElementViewBacking::ProviderElements(elements) = &self.backing {
            let requested = if writing {
                StructuralAccess::WriteOnlyBorrow
            } else {
                StructuralAccess::SharedBorrow
            };
            if !requested.admits_referent(self.access) {
                return Err(malformed());
            }
            let (selected, suffix) = self.indexed_path(path)?;
            return Ok((
                elements.element(selected).ok_or(malformed())?.clone(),
                suffix.to_vec(),
            ));
        }
        let ElementViewBacking::Structural { collection } = &self.backing else {
            return Err(malformed());
        };
        let requested = if writing {
            StructuralAccess::WriteOnlyBorrow
        } else {
            StructuralAccess::SharedBorrow
        };
        if !requested.admits_referent(self.access) {
            return Err(malformed());
        }
        if path.is_empty() {
            return self
                .whole_structural_backing(types)?
                .map(|backing| (backing.clone(), Vec::new()))
                .ok_or(malformed());
        }
        let (selected, suffix) = self.indexed_path(path)?;
        let mut path = Vec::with_capacity(path.len());
        path.push(StructuralPathSegment::FixedIndex(
            u64::try_from(selected).map_err(|_| malformed())?,
        ));
        path.extend_from_slice(suffix);
        Ok((collection.clone(), path))
    }

    pub(crate) fn is_representation(&self) -> bool {
        matches!(self.backing, ElementViewBacking::Representation(_))
    }

    pub(crate) fn provider_byte_window(
        &self,
    ) -> Result<
        Option<(
            arena::Handle<crate::storage_providers::ProviderStorageSlot>,
            usize,
            usize,
        )>,
        TerminalInterpretError,
    > {
        match &self.backing {
            ElementViewBacking::Representation(rep) => {
                rep.provider_byte_window(self.window.clone())
            }
            ElementViewBacking::Structural { .. }
            | ElementViewBacking::SharedAggregate(_)
            | ElementViewBacking::ImmutableSequence(_)
            | ElementViewBacking::ProviderElements(_)
            | ElementViewBacking::Typed(_) => Ok(None),
        }
    }

    pub(crate) fn with_descriptor_home(mut self, home: TerminalStructuralValue) -> Self {
        self.descriptor_home = Some(home);
        self
    }

    pub(crate) fn relocated_descriptor(
        &self,
        source: &crate::boundary::values::StructuralRuntimePlace,
        destination: &crate::boundary::values::StructuralRuntimePlace,
    ) -> Result<Self, TerminalInterpretError> {
        let home = self.descriptor_home.as_ref().ok_or(malformed())?;
        if home.opaque_identity != source.opaque_identity || home.path != source.path {
            return Err(malformed());
        }
        let mut descriptor = home.clone();
        descriptor.opaque_identity = destination.opaque_identity;
        descriptor.path = destination.path.clone();
        Ok(self.clone().with_descriptor_home(descriptor))
    }

    pub(crate) fn project_array(
        &self,
        types: &crate::embedding::program::ProgramDeclarations<
            '_,
            terminal_psi::StructuralTypeDeclaration,
        >,
        path: &[StructuralPathSegment],
        selected: &TerminalStructuralValue,
    ) -> Result<Self, TerminalInterpretError> {
        if path.is_empty() {
            if !self.matches_descriptor_home(selected) {
                return Err(malformed());
            }
            return Ok(self.clone());
        }
        let (collection, projection) =
            self.structural_projection(types, path, self.access != StructuralAccess::SharedBorrow)?;
        let projected =
            crate::engine::custody::project_structural_value(types, &collection, &projection)?;
        let StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Literal(length),
            ..
        } = types.declaration(&selected.structural_type)?.shape
        else {
            return Err(malformed());
        };
        if !Self::same_descriptor_home(&projected, selected) {
            return Err(malformed());
        }
        let home = self.home.as_ref().map(|home| {
            let mut home_path = Vec::with_capacity(home.path.len() + projection.len());
            home_path.extend_from_slice(&home.path);
            home_path.extend(projection);
            ElementViewHome {
                storage: home.storage,
                path: home_path,
            }
        });
        Ok(Self::structural(
            selected.clone(),
            usize::try_from(length).map_err(|_| malformed())?,
            self.access,
            home,
            self.diagnostic_source,
        )
        .with_descriptor_home(selected.clone()))
    }

    pub(crate) fn lends_same_array_storage(&self, returned: &Self) -> bool {
        let (
            ElementViewBacking::Structural {
                collection: expected,
            },
            ElementViewBacking::Structural { collection: actual },
        ) = (&self.backing, &returned.backing)
        else {
            return false;
        };
        expected.opaque_identity == actual.opaque_identity
            && expected.structural_type == actual.structural_type
            && self.window == returned.window
            && returned.access.admits_referent(self.access)
            && expected.path == actual.path
            && match (&self.home, &returned.home) {
                (Some(expected), Some(actual)) => {
                    expected.storage == actual.storage && expected.path == actual.path
                }
                (None, None) => true,
                _ => false,
            }
    }

    pub(crate) fn detached_descriptor(&self) -> Self {
        let mut descriptor = self.clone();
        descriptor.descriptor_home = None;
        descriptor
    }

    pub(crate) fn descriptor_home(&self) -> Option<&TerminalStructuralValue> {
        self.descriptor_home.as_ref()
    }

    pub(crate) fn matches_descriptor_home(&self, value: &TerminalStructuralValue) -> bool {
        self.descriptor_home
            .as_ref()
            .is_some_and(|home| Self::same_descriptor_home(home, value))
    }

    fn same_descriptor_home(
        left: &TerminalStructuralValue,
        right: &TerminalStructuralValue,
    ) -> bool {
        left.opaque_identity == right.opaque_identity
            && left.path == right.path
            && left.structural_type == right.structural_type
    }

    pub(crate) fn matches_bound_descriptor_home(
        &self,
        binding: &TerminalStructuralValue,
        selected: &TerminalStructuralValue,
    ) -> bool {
        Self::same_descriptor_home(binding, selected) && self.matches_descriptor_home(selected)
    }

    pub(crate) fn len(&self) -> usize {
        self.window.end - self.window.start
    }

    pub(crate) fn complete_scalar_array_frame(
        &self,
        types: &crate::embedding::program::ProgramDeclarations<
            '_,
            terminal_psi::StructuralTypeDeclaration,
        >,
    ) -> Option<(
        usize,
        semantic_vocabulary::PlaceId,
        semantic_vocabulary::StructuralTypeId,
    )> {
        let home = self.home.as_ref()?;
        let ElementViewBacking::Structural { collection } = &self.backing else {
            return None;
        };
        let (depth, place, root) = home.storage.scalar_array_frame();
        let selected = terminal_semantics::runtime_structural_path_tip(types, root, &home.path)?;
        let StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Literal(length),
            ..
        } = selected.shape
        else {
            return None;
        };
        (selected.id == collection.structural_type
            && self.window.start == 0
            && u64::try_from(self.window.end).ok() == Some(length))
        .then_some((depth, place, root))
    }

    pub(crate) fn access(&self) -> StructuralAccess {
        self.access
    }

    pub(crate) fn owned_multiplicity(
        &self,
        declaration: &StructuralTypeDeclaration,
    ) -> Option<StructuralMultiplicity> {
        match self.access {
            // Shared access is the immutable backing's read authority.
            // The stored-length descriptor itself has the declared custody.
            StructuralAccess::SharedBorrow
                if matches!(self.backing, ElementViewBacking::ImmutableSequence(_))
                    && matches!(
                        declaration.shape,
                        StructuralTypeShape::ElementView { access: None, .. }
                    ) =>
            {
                let multiplicity = terminal_semantics::plain_affine::declared_multiplicity(
                    declaration,
                    StructuralAccess::Owned,
                );
                (multiplicity != StructuralMultiplicity::Linear).then_some(multiplicity)
            }
            StructuralAccess::SharedBorrow => Some(StructuralMultiplicity::Unrestricted),
            StructuralAccess::MutableBorrow => Some(StructuralMultiplicity::Affine),
            StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => None,
        }
    }

    pub(crate) fn lends_structural_storage(&self, selected: &TerminalStructuralValue) -> bool {
        if let ElementViewBacking::ProviderElements(elements) = &self.backing {
            return self.access == StructuralAccess::MutableBorrow
                && elements
                    .iter_range(self.window.clone())
                    .any(|(_, element)| {
                        element.opaque_identity == selected.opaque_identity
                            && selected.path.starts_with(&element.path)
                    });
        }
        let ElementViewBacking::Structural { collection } = &self.backing else {
            return false;
        };
        if self.access != StructuralAccess::MutableBorrow
            || selected.opaque_identity != collection.opaque_identity
        {
            return false;
        }
        let Some(path) = selected.path.strip_prefix(collection.path.as_slice()) else {
            return false;
        };
        let Some(StructuralPathSegment::FixedIndex(element_index)) = path.first() else {
            return false;
        };
        usize::try_from(*element_index)
            .is_ok_and(|element_index| self.window.contains(&element_index))
    }

    pub(crate) fn captured_structural_index(
        &self,
        selected: &TerminalStructuralValue,
    ) -> Option<u64> {
        if let ElementViewBacking::ImmutableSequence(elements) = &self.backing {
            return self.window.clone().find_map(|position| {
                let element = elements.element(position)?;
                (element.opaque_identity == selected.opaque_identity
                    && selected.path.starts_with(&element.path))
                .then(|| u64::try_from(position - self.window.start).ok())
                .flatten()
            });
        }
        if let ElementViewBacking::ProviderElements(elements) = &self.backing {
            return elements
                .iter_range(self.window.clone())
                .find_map(|(position, element)| {
                    (element.opaque_identity == selected.opaque_identity
                        && selected.path.starts_with(&element.path))
                    .then(|| u64::try_from(position - self.window.start).ok())
                    .flatten()
                });
        }
        let ElementViewBacking::Structural { collection } = &self.backing else {
            return None;
        };
        if selected.opaque_identity != collection.opaque_identity {
            return None;
        }
        let suffix = selected.path.strip_prefix(collection.path.as_slice())?;
        let StructuralPathSegment::FixedIndex(index) = suffix.first()? else {
            return None;
        };
        let index = usize::try_from(*index).ok()?;
        self.window
            .contains(&index)
            .then(|| u64::try_from(index - self.window.start).ok())
            .flatten()
    }

    pub(crate) fn initialized_empty_scalar_array(
        &self,
        execution: &TerminalExecution,
        path: &[StructuralPathSegment],
        expected: semantic_vocabulary::StructuralTypeId,
    ) -> Result<bool, TerminalInterpretError> {
        if !StructuralAccess::SharedBorrow.admits_referent(self.access) {
            return Err(malformed());
        }
        let types = execution.structural_types();
        let (collection, projection) = if path.is_empty() {
            let ElementViewBacking::Structural { collection } = &self.backing else {
                return Err(malformed());
            };
            let (_, length) = literal_fixed_array(&types, collection.structural_type)?;
            if self.window.start != 0 || u64::try_from(self.window.end).ok() != Some(length) {
                return Err(malformed());
            }
            (collection.clone(), Vec::new())
        } else {
            self.structural_projection(&types, path, false)?
        };
        if let Some(home) = &self.home {
            if projection.is_empty() {
                execution.initialized_empty_array_in_frame(home.storage, &home.path, expected)
            } else {
                let mut selected = Vec::with_capacity(home.path.len() + projection.len());
                selected.extend_from_slice(&home.path);
                selected.extend(projection);
                execution.initialized_empty_array_in_frame(home.storage, &selected, expected)
            }
        } else {
            let selected =
                crate::engine::custody::project_structural_value(&types, &collection, &projection)?;
            if selected.structural_type != expected {
                return Err(malformed());
            }
            execution.initialized_empty_scalar_array(
                &crate::boundary::values::StructuralRuntimePlace::from(&selected),
                expected,
            )
        }
    }

    pub(crate) fn scalar_storage(
        &self,
        execution: &TerminalExecution,
        path: &[StructuralPathSegment],
        writing: bool,
    ) -> Result<
        (
            crate::storage::primitive_storage::PrimitiveStorage,
            ScalarType,
            bool,
        ),
        TerminalInterpretError,
    > {
        let requested = if writing {
            StructuralAccess::WriteOnlyBorrow
        } else {
            StructuralAccess::SharedBorrow
        };
        if !requested.admits_referent(self.access) {
            return Err(malformed());
        }
        let (position, suffix) = self.indexed_path(path)?;
        if let ElementViewBacking::ImmutableSequence(elements) = &self.backing {
            if writing || self.access != StructuralAccess::SharedBorrow {
                return Err(malformed());
            }
            let element = elements.element(position).ok_or(malformed())?;
            let scalar = terminal_semantics::primitive_read_projection_type(
                execution.structural_types(),
                element.structural_type,
                suffix,
            )
            .ok_or(malformed())?;
            let path = terminal_semantics::canonical_primitive_read_path(
                execution.structural_types(),
                element.structural_type,
                suffix,
            )
            .ok_or(malformed())?;
            return execution.primitive_view_access(element, &path, scalar, true);
        }
        if let ElementViewBacking::ProviderElements(elements) = &self.backing {
            let element = elements.element(position).ok_or(malformed())?;
            let scalar = if writing {
                terminal_semantics::primitive_projection_type
            } else {
                terminal_semantics::primitive_read_projection_type
            }(
                execution.structural_types(),
                element.structural_type,
                suffix,
            )
            .ok_or(malformed())?;
            let path = if writing {
                terminal_semantics::canonical_primitive_path
            } else {
                terminal_semantics::canonical_primitive_read_path
            }(
                execution.structural_types(),
                element.structural_type,
                suffix,
            )
            .ok_or(malformed())?;
            return execution.primitive_view_access(element, &path, scalar, !writing);
        }
        if let ElementViewBacking::Representation(representation) = &self.backing {
            if !suffix.is_empty() {
                return Err(malformed());
            }
            let (endpoint, scalar) =
                representation.element_byte_endpoint(self, position, writing)?;
            return Ok((
                crate::storage::primitive_storage::PrimitiveStorage {
                    endpoint,
                    encoding: None,
                },
                scalar,
                !writing,
            ));
        }
        if let Some(home) = &self.home {
            home.with_selected_path(position, suffix, |selected| {
                execution.primitive_home_access(home.storage, writing, selected)
            })
        } else {
            let ElementViewBacking::Structural { collection } = &self.backing else {
                return Err(malformed());
            };
            let mut selected = Vec::with_capacity(1 + suffix.len());
            selected.push(StructuralPathSegment::FixedIndex(
                u64::try_from(position).map_err(|_| malformed())?,
            ));
            selected.extend_from_slice(suffix);
            let scalar = if writing {
                terminal_semantics::primitive_projection_type
            } else {
                terminal_semantics::primitive_read_projection_type
            }(
                execution.structural_types(),
                collection.structural_type,
                &selected,
            )
            .ok_or(malformed())?;
            execution.resident_element_storage(collection, position, suffix, scalar, !writing)
        }
    }

    pub(crate) fn exclusive_reborrow(&self) -> Result<Self, TerminalInterpretError> {
        if self.access != StructuralAccess::SharedBorrow
            || !matches!(self.backing, ElementViewBacking::Structural { .. })
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "upgrade_mutability requires an array with writable elements",
            ));
        }
        let mut exclusive = self.clone();
        exclusive.access = StructuralAccess::MutableBorrow;
        Ok(exclusive)
    }

    pub(crate) fn subslice(
        &self,
        start: usize,
        end: usize,
        access: StructuralAccess,
    ) -> Option<Self> {
        if start > end || end > self.len() || !access.admits_referent(self.access) {
            return None;
        }
        let window_start = self.window.start.checked_add(start)?;
        let window_end = self.window.start.checked_add(end)?;
        Some(Self {
            diagnostic_source: self.diagnostic_source,
            backing: self.backing.clone(),
            window: window_start..window_end,
            home: self.home.clone(),
            descriptor_home: None,
            access,
        })
    }
}

fn count(
    operand: &ValueId,
    values: &crate::storage::scalar_slots::ScalarSlots,
) -> Result<usize, TerminalInterpretError> {
    let count_type = IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| malformed())?;
    let TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Unsigned(value),
    } = values
        .get(operand)
        .ok_or(TerminalInterpretError::VerifiedValueMissing(*operand))?
    else {
        return Err(malformed());
    };
    if *scalar_type != count_type {
        return Err(malformed());
    }
    let value = u64::try_from(*value).map_err(|_| malformed())?;
    usize::try_from(value).map_err(|_| malformed())
}
