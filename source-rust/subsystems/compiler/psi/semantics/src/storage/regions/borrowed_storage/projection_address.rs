// Projection constructors, captured address validation, window presentation, and
// element enclosure queries.

use super::*;

impl Projection {
    /// The fixed array presents the view's payload at the same address. Keep
    /// the original descriptor path when recording the type used for reads.
    pub(crate) fn fixed_array_presentation(array: semantic_vocabulary::StructuralTypeId) -> Self {
        let mut projection = Self::new(&[]);
        projection.address = Some(vec![AddressStep::Path(
            vec![StructuralPathSegment::RepresentationView {
                structural_type: array,
                stored_scalar: None,
            }],
            None,
        )]);
        projection
    }

    pub(crate) fn only_presents_array(&self) -> bool {
        self.path.is_empty()
            && self.exact
            && !self.upgraded_mutability
            && !self.native_enclosing_storage
            && !self.within_region_enclosing_storage
            && !self.resident_extent_view
            && matches!(self.address.as_deref(), Some([AddressStep::Path(path, None)])
                if matches!(path.as_slice(), [StructuralPathSegment::RepresentationView { stored_scalar: None, .. }]))
    }

    pub fn new(path: &[StructuralPathSegment]) -> Self {
        Self::from_storage_path(path.to_vec())
    }

    pub(super) fn from_storage_path(path: Vec<StructuralPathSegment>) -> Self {
        let mut projection = Self::storage_bound(&path);
        if projection.exact {
            projection.descriptor = DescriptorPrefix::Open(path.clone());
        }
        projection.address = Some(if path.is_empty() {
            Vec::new()
        } else {
            vec![AddressStep::Path(path, None)]
        });
        projection
    }

    // A selector can bound the storage without determining its address.
    // The caller supplies either a capture or a declared descriptor.
    pub(super) fn storage_bound(path: &[StructuralPathSegment]) -> Self {
        let static_length = path
            .iter()
            .position(|segment| {
                !matches!(
                    segment,
                    StructuralPathSegment::Field(_)
                        | StructuralPathSegment::Case(_)
                        | StructuralPathSegment::FixedIndex(_)
                        | StructuralPathSegment::RepresentationView { .. }
                )
            })
            .unwrap_or(path.len());
        let bounded_length = static_length
            + usize::from(matches!(
                path.get(static_length),
                Some(
                    StructuralPathSegment::FixedRange { .. }
                        | StructuralPathSegment::RuntimeIndex { .. }
                )
            ));
        Self {
            upgraded_mutability: false,
            native_enclosing_storage: false,
            within_region_enclosing_storage: false,
            resident_extent_view: false,
            descriptor: DescriptorPrefix::Unknown,
            path: path[..bounded_length].to_vec(),
            exact: static_length == path.len(),
            indirect: static_length < path.len() && crate::crosses_unaliased_reference(path),
            address: None,
            window: None,
            captured_at: None,
        }
    }

    /// An exclusive reborrow of exactly the same storage, formed by the
    /// checked mutability upgrade operation.
    pub fn upgraded() -> Self {
        Self {
            upgraded_mutability: true,
            ..Self::new(&[])
        }
    }

    pub(crate) fn erased_element() -> Self {
        Self {
            upgraded_mutability: false,
            native_enclosing_storage: false,
            within_region_enclosing_storage: false,
            resident_extent_view: false,
            descriptor: DescriptorPrefix::Unknown,
            address: Some(vec![AddressStep::ErasedElement { captured: false }]),
            path: Vec::new(),
            exact: false,
            indirect: false,
            window: None,
            captured_at: None,
        }
    }

    /// The selected address within an admitted invocation's region is unknown,
    /// while the typed path named by the public header is retained in full.
    #[cfg(test)]
    pub(crate) fn declared_reference_region(path: &[StructuralPathSegment]) -> Self {
        Self {
            descriptor: DescriptorPrefix::Closed(path.to_vec()),
            exact: false,
            ..Self::storage_bound(path)
        }
    }

    pub(crate) fn declared_reference_path(&self) -> Option<&[StructuralPathSegment]> {
        match &self.descriptor {
            DescriptorPrefix::Closed(path) | DescriptorPrefix::Converted { path, .. } => Some(path),
            _ => None,
        }
    }

    pub(crate) fn into_native_enclosing_storage(mut self) -> Self {
        self.native_enclosing_storage = true;
        self
    }

    pub fn is_native_enclosing_storage(&self) -> bool {
        self.native_enclosing_storage
    }

    pub(crate) fn into_within_region_enclosing_storage(mut self) -> Self {
        self.within_region_enclosing_storage = true;
        self
    }

    /// True when this projection bounds a `WithinRegion` public call result to
    /// its enclosing input descriptor path (`!indirect && !exact`).
    pub fn is_within_region_enclosing_storage(&self) -> bool {
        self.within_region_enclosing_storage
            && self.address.is_none()
            && self.original_descriptor_path().is_some()
    }

    pub(crate) fn into_resident_extent_view(mut self) -> Self {
        self.resident_extent_view = true;
        self
    }

    pub fn is_resident_extent_view(&self) -> bool {
        self.resident_extent_view
    }

    pub fn at(mut self, position: Position) -> Self {
        if let Some(steps) = &mut self.address {
            for step in steps {
                if let AddressStep::Path(path, captured @ None) = step
                    && path.iter().any(|segment| segment.runtime_index().is_some())
                {
                    *captured = Some(position);
                }
            }
        }
        if self.window.is_some()
            || self
                .path
                .iter()
                .any(|segment| segment.runtime_index().is_some())
        {
            self.captured_at = Some(position);
        }
        self
    }

    pub(crate) fn is_captured_element(&self) -> bool {
        matches!(self.address.as_deref(), Some([AddressStep::Path(steps, Some(_))])
            if matches!(steps.as_slice(), [StructuralPathSegment::RuntimeIndex { .. }]))
    }

    /// Recover the complete captured address, including fields after a
    /// dynamic selector. A widened region or a window has no single such
    /// path; a dynamic coordinate must retain its formation point.
    pub fn captured_storage_path(&self) -> Option<Vec<StructuralPathSegment>> {
        if self.indirect || self.window.is_some() {
            return None;
        }
        let mut result = Vec::new();
        for step in self.address.as_ref()? {
            let AddressStep::Path(path, at) = step else {
                return None;
            };
            if path.iter().any(|segment| segment.runtime_index().is_some()) && at.is_none() {
                return None;
            }
            result.extend_from_slice(path);
        }
        Some(result)
    }

    /// Access rules name the field that an operation uses. A case payload
    /// retains this address even though its alias bound includes the whole sum.
    pub(crate) fn static_access_path(
        &self,
    ) -> Option<std::borrow::Cow<'_, [StructuralPathSegment]>> {
        if self.window.is_some()
            || self.captured_at.is_some()
            || self.is_native_enclosing_storage()
            || self.is_within_region_enclosing_storage()
            || self.is_resident_extent_view()
        {
            return None;
        }
        if !self.indirect && self.exact {
            return Some(std::borrow::Cow::Borrowed(&self.path));
        }
        let mut path = Vec::new();
        for step in self.address.as_ref()? {
            let AddressStep::Path(segments, at) = step else {
                return None;
            };
            if segments
                .iter()
                .any(|segment| segment.runtime_index().is_some())
                && at.is_none()
            {
                return None;
            }
            path.extend_from_slice(segments);
        }
        path.iter()
            .all(|step| {
                matches!(
                    step,
                    StructuralPathSegment::Field(_)
                        | StructuralPathSegment::Case(_)
                        | StructuralPathSegment::FixedIndex(_)
                        | StructuralPathSegment::Referent
                        | StructuralPathSegment::RepresentationView { .. }
                )
            })
            .then_some(std::borrow::Cow::Owned(path))
    }

    /// A window changes the origin of an index but preserves its element
    /// type. Its selections can inventory carriers without identifying a
    /// physical location. The depth of the last window distinguishes a
    /// subview from a complete element selected within it. A reference
    /// crossing may introduce another lender.
    pub(crate) fn captured_window_carrier_path(
        &self,
    ) -> Option<(Vec<StructuralPathSegment>, usize)> {
        let mut path = Vec::new();
        let mut window_depth = None;
        for step in self.address.as_ref()? {
            match step {
                AddressStep::Path(segments, _)
                    if !segments.contains(&StructuralPathSegment::Referent) =>
                {
                    path.extend_from_slice(segments);
                }
                AddressStep::Window { .. } | AddressStep::ErasedWindow { .. } => {
                    window_depth = Some(path.len())
                }
                _ => return None,
            }
        }
        Some((path, window_depth?))
    }

    /// Recover the declared array on each side of a view-to-array conversion.
    /// Only inline selections can use the backing array's initialization.
    pub fn captured_array_window<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        root: semantic_vocabulary::StructuralTypeId,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<CapturedArrayWindow> {
        let window = self.window_presentation(types, root, position_exists)?;
        let WindowCarrier::FixedArray {
            byte_recast,
            element_offsets,
        } = window.carrier
        else {
            return None;
        };
        Some(CapturedArrayWindow {
            element_offsets,
            byte_recast,
            presentation: window.presentation,
            path: window.path.into_owned(),
            depth: window.depth,
        })
    }

    pub(super) fn window_presentation<'types>(
        &self,
        types: impl crate::StructuralDeclarations<'types>,
        root: semantic_vocabulary::StructuralTypeId,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<WindowPresentation<'_, 'types>> {
        use terminal_psi::{ArrayExtent, StructuralTypeShape};

        self.window?;
        self.captured_at?;
        if self.indirect
            || self.native_enclosing_storage
            || self.within_region_enclosing_storage
            || self.resident_extent_view
        {
            return None;
        }
        let address = self.validated_address(position_exists).ok()?;
        if address.shape != CapturedAddressShape::InteriorWindow {
            return None;
        }
        let depth = address.last_window_depth;
        let path = address.segments();
        if path.contains(&StructuralPathSegment::Referent) {
            return None;
        }
        let (backing, presented) = path.split_at(depth);
        let (
            StructuralPathSegment::RepresentationView {
                structural_type,
                stored_scalar,
            },
            selection,
        ) = presented.split_first()?
        else {
            return None;
        };
        let source = crate::runtime_structural_path_tip(types.clone(), root, backing)?;
        let mut windows = address
            .steps
            .iter()
            .filter(|step| !matches!(step, AddressStep::Path(..)));
        let last_window = windows.next_back();
        let byte_recast = matches!(last_window, Some(AddressStep::Window { referent: Some(referent), .. }) if referent == structural_type);
        let typed_window = if byte_recast {
            types
                .representation_view(*structural_type, *stored_scalar)
                .is_some()
                && matches!(source.shape, StructuralTypeShape::FixedArray { .. })
                && crate::representation_byte_extent(types.clone(), source.id).is_some()
        } else {
            stored_scalar.is_none()
                && matches!(crate::structural_shape(types.clone(), *structural_type)?, StructuralTypeShape::FixedArray { element, length: ArrayExtent::Literal(length) }
                if source.shape.fixed_range_element(0, *length) == Some(*element))
        };
        if !crate::projection_stays_in_inline_storage(types.clone(), root, backing)
            || !crate::projection_stays_in_inline_storage(
                types.clone(),
                *structural_type,
                selection,
            )
        {
            return None;
        }
        let carrier = if typed_window {
            let element_offsets = match last_window {
                Some(AddressStep::Window {
                    start,
                    end,
                    referent,
                    repeated: false,
                    ..
                }) if windows.next().is_none()
                    && (referent.is_none()
                        || (byte_recast
                            && crate::fixed_byte_extent(types.clone(), source.id).is_some())) =>
                {
                    Some((*start, *end))
                }
                _ => None,
            };
            WindowCarrier::FixedArray {
                byte_recast,
                element_offsets,
            }
        } else if stored_scalar.is_none()
            && matches!(
                source.shape,
                StructuralTypeShape::ByteSequence(_) | StructuralTypeShape::ElementView { .. }
            )
        {
            WindowCarrier::View(&source.shape)
        } else {
            return None;
        };
        Some(WindowPresentation {
            carrier,
            presentation: *structural_type,
            path,
            depth,
        })
    }

    /// Recover the underlying carrier path for a checked view-to-array cast.
    /// Inline fixed arrays and bounded owned byte fields belong to `root`;
    /// borrowed views and element views only resolve when `direct_view_access`
    /// supplies the parameter authority of a direct incoming view parameter.
    pub(crate) fn captured_window_reference_backing<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        root: semantic_vocabulary::StructuralTypeId,
        reference: semantic_vocabulary::StructuralTypeId,
        direct_view_access: Option<terminal_psi::StructuralAccess>,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<(Vec<StructuralPathSegment>, bool)> {
        let window = self.window_presentation(types.clone(), root, position_exists)?;
        let selection = &window.path[window.depth + 1..];
        if !crate::reference_source_projection_compatible(
            types.clone(),
            window.presentation,
            selection,
            reference,
        ) {
            return None;
        }
        let source = match window.carrier {
            WindowCarrier::FixedArray { byte_recast, .. } => {
                return Some((window.into_backing(), byte_recast));
            }
            WindowCarrier::View(source) => source,
        };
        let Some(terminal_psi::StructuralTypeShape::Reference {
            access: reference_access,
            ..
        }) = crate::structural_shape(types.clone(), reference)
        else {
            return None;
        };
        let needs_writable = matches!(
            reference_access,
            terminal_psi::StructuralAccess::MutableBorrow
                | terminal_psi::StructuralAccess::WriteOnlyBorrow
        );
        let access_permits_write = |access: Option<terminal_psi::StructuralAccess>| {
            matches!(
                access.or(direct_view_access),
                Some(
                    terminal_psi::StructuralAccess::Owned
                        | terminal_psi::StructuralAccess::MutableBorrow
                        | terminal_psi::StructuralAccess::WriteOnlyBorrow
                )
            )
        };
        let Some(terminal_psi::StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(_),
        }) = crate::structural_shape(types.clone(), window.presentation)
        else {
            return None;
        };
        let compatible = match *source {
            terminal_psi::StructuralTypeShape::ByteSequence(carrier) => {
                let inline_bounded = matches!(
                    carrier,
                    terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                );
                let carrier_allowed =
                    inline_bounded || (direct_view_access.is_some() && window.depth == 0);
                let access_allowed = !needs_writable
                    || match carrier {
                        terminal_psi::ByteSequenceCarrier::BoundedOwned { .. } => true,
                        terminal_psi::ByteSequenceCarrier::BorrowedView { access }
                        | terminal_psi::ByteSequenceCarrier::BoundedView { access, .. } => {
                            access_permits_write(access)
                        }
                    };
                let is_byte = matches!(
                    crate::structural_shape(types.clone(), *element),
                    Some(terminal_psi::StructuralTypeShape::PrimitiveScalar(
                        semantic_vocabulary::ScalarType::Integer(integer)
                    )) if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && integer.bits() == Some(8)
                );
                carrier_allowed && access_allowed && is_byte
            }
            terminal_psi::StructuralTypeShape::ElementView {
                element: view_element,
                access: view_access,
            } => {
                let access_allowed = !needs_writable || access_permits_write(view_access);
                direct_view_access.is_some()
                    && window.depth == 0
                    && access_allowed
                    && *element == view_element
            }
            _ => false,
        };
        compatible.then(|| (window.into_backing(), false))
    }

    pub(super) fn validated_address(
        &self,
        mut position_exists: impl FnMut(Position) -> bool,
    ) -> Result<ValidatedAddress<'_>, &'static str> {
        use CapturedAddressShape::{Finite, InteriorWindow, TrailingWindows};
        let steps = self
            .address
            .as_deref()
            .ok_or("captured storage address was forgotten")?;
        let mut shape = Finite;
        let mut last_window_depth = 0;
        let mut first_path: &[StructuralPathSegment] = &[];
        let mut segment_count = 0usize;
        for step in steps {
            match step {
                AddressStep::Path(segments, at) => {
                    if at.is_none()
                        && segments
                            .iter()
                            .any(|segment| segment.runtime_index().is_some())
                    {
                        return Err("captured storage selector has no formation position");
                    }
                    if at.is_some_and(|position| !position_exists(position)) {
                        return Err("captured storage selector formation position is stale");
                    }
                    if shape == TrailingWindows {
                        shape = InteriorWindow;
                    }
                    if first_path.is_empty() {
                        first_path = segments;
                    }
                    segment_count = segment_count
                        .checked_add(segments.len())
                        .ok_or("captured storage address is too long")?;
                }
                AddressStep::Window { at, .. } if !position_exists(*at) => {
                    return Err("captured storage window formation position is stale");
                }
                AddressStep::Window { .. } | AddressStep::ErasedWindow { .. } => {
                    last_window_depth = segment_count;
                    if shape == Finite {
                        shape = TrailingWindows;
                    }
                }
                AddressStep::ErasedElement { .. } => {
                    return Err("captured storage address has an erased element selector");
                }
            }
        }
        Ok(ValidatedAddress {
            steps,
            shape,
            first_path,
            segment_count,
            last_window_depth,
        })
    }

    pub(crate) fn finite_captured_path(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Result<Option<std::borrow::Cow<'_, [StructuralPathSegment]>>, &'static str> {
        let address = self.validated_address(position_exists)?;
        Ok((address.shape == CapturedAddressShape::Finite).then(|| address.segments()))
    }

    /// Validate the complete retained address without erasing dynamic
    /// capture coordinates. A window is complete but not a single path. An
    /// erased window is one too: it lies in the storage named before it,
    /// whichever part it selects. An erased element selector or a forgotten
    /// address never forms a complete storage family.
    pub fn validate_captured_storage_address(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Result<Option<Vec<StructuralPathSegment>>, &'static str> {
        Ok(self
            .finite_captured_path(position_exists)?
            .map(std::borrow::Cow::into_owned))
    }

    /// Validate a captured path optionally narrowed by trailing windows on that
    /// inline backing. Trailing `Window` / `ErasedWindow` steps return the path
    /// before those windows; any path or erased element after a window returns
    /// `None`. Borrow a single path and join distinct captures only after
    /// validating the complete address.
    pub(crate) fn captured_window_or_storage_address(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<std::borrow::Cow<'_, [StructuralPathSegment]>> {
        if self.indirect
            || self.native_enclosing_storage
            || self.within_region_enclosing_storage
            || self.resident_extent_view
        {
            return None;
        }
        let address = self.validated_address(position_exists).ok()?;
        (address.shape != CapturedAddressShape::InteriorWindow).then(|| address.segments())
    }

    /// A window into an indexed inline field is still backed by that
    /// particular field. Preserve each selector's original capture point
    /// when removing the trailing windows, including callee-erased bounds.
    /// This describes the array holding the view, never its byte coverage.
    pub fn captured_indexed_window_backing(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<Self> {
        let steps = self.address.as_ref()?;
        let depth = steps
            .iter()
            .position(|step| !matches!(step, AddressStep::Path(..)))?;
        let (_, first) = self.index_captures().next()?;
        let path = self.captured_window_or_storage_address(position_exists)?;
        if !path.iter().all(|segment| {
            matches!(
                segment,
                StructuralPathSegment::Field(_)
                    | StructuralPathSegment::Case(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. }
            )
        }) {
            return None;
        }
        Some(Self {
            address: Some(steps[..depth].to_vec()),
            captured_at: Some(first),
            upgraded_mutability: self.upgraded_mutability,
            ..Self::new(&path)
        })
    }

    /// A callee may return a window from some element of an array whose
    /// enclosing row was selected by the caller. Keep only the captured
    /// prefix up to that array. It bounds the loan, but does not identify
    /// the erased element or the array that stores the window's bytes.
    pub fn captured_window_element_enclosure(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<Self> {
        use terminal_psi::ReferenceOriginProjection::{Element, Exact};

        let steps = self.address.as_ref()?;
        let depth = steps
            .iter()
            .position(|step| !matches!(step, AddressStep::Path(..)))?;
        if !matches!(steps[depth], AddressStep::ErasedElement { captured: true }) {
            return None;
        }
        let bound = self.captured_window_element_bound_path(position_exists)?;
        if !bound.iter().all(|step| {
            matches!(
                step,
                Element
                    | Exact(
                        StructuralPathSegment::Field(_)
                            | StructuralPathSegment::Case(_)
                            | StructuralPathSegment::FixedIndex(_)
                    )
            )
        }) {
            return None;
        }
        let mut prefix = Self::new(&[]);
        prefix.address = Some(steps[..depth].to_vec());
        let (_, first) = prefix.index_captures().next()?;
        let path = prefix.captured_address_path().ok()?;
        Some(Self {
            address: prefix.address,
            captured_at: Some(first),
            upgraded_mutability: self.upgraded_mutability,
            ..Self::new(&path)
        })
    }

    /// Reference completeness must inspect every captured crossing. The
    /// overlap-oriented `indirect` flag intentionally skips a leading
    /// Referent and cannot authenticate that descriptor's entry identity.
    pub(crate) fn has_captured_reference_crossing(&self) -> Result<bool, &'static str> {
        let address = self.validated_address(|_| true)?;
        Ok(address.steps.iter().any(|step| {
            matches!(step, AddressStep::Path(path, _) if path.contains(&StructuralPathSegment::Referent))
        }))
    }

    /// The complete finite captured path, including Referent crossings.
    /// Unlike captured_storage_path, this grants no inline-storage or loan
    /// permission. Windows retain an address account but are not one path.
    pub fn captured_address_path(&self) -> Result<Vec<StructuralPathSegment>, &'static str> {
        self.validate_captured_storage_address(|_| true)?
            .ok_or("captured storage window is not a finite structural path")
    }

    pub(super) fn validate_captured_element_steps(
        &self,
        mut position_exists: impl FnMut(Position) -> bool,
    ) -> Option<()> {
        if self.indirect
            || self.native_enclosing_storage
            || self.within_region_enclosing_storage
            || self.resident_extent_view
        {
            return None;
        }
        for step in self.address.as_ref()? {
            match step {
                AddressStep::Path(segments, at) => {
                    if segments
                        .iter()
                        .any(|segment| segment.runtime_index().is_some())
                        && at.is_none()
                    {
                        return None;
                    }
                    if at.is_some_and(|at| !position_exists(at)) {
                        return None;
                    }
                }
                AddressStep::Window { at, .. } => {
                    if !position_exists(*at) {
                        return None;
                    }
                }
                AddressStep::ErasedElement { captured: true }
                | AddressStep::ErasedWindow { .. } => {}
                AddressStep::ErasedElement { captured: false } => return None,
            }
        }
        Some(())
    }

    /// An exported element selector has lost its runtime coordinate, while its
    /// captured origin remains bounded by the enclosing array or view and any
    /// trailing inline field or case selection stays exact.
    /// The result bounds all possible elements, not their individual addresses.
    pub fn captured_element_bound_path(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<Vec<terminal_psi::ReferenceOriginProjection>> {
        self.validate_captured_element_steps(position_exists)?;
        // A window can be followed by an element and its inline fields.
        // The origin walk consumes the window at the index and rejects
        // any trailing window that still needs an array access bound.
        self.origin_path_with(|_, _| None)
    }

    /// A captured slice over an indexed element or nested field stays within
    /// the enclosing array, byte sequence, or view before the trailing window.
    pub(crate) fn captured_window_element_bound_path(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<Vec<terminal_psi::ReferenceOriginProjection>> {
        self.validate_captured_element_steps(position_exists)?;
        let mut path = Vec::new();
        let has_trailing_window = self.append_origin_path_with(&mut path, |_, _| None)?;
        has_trailing_window.then_some(path)
    }

    /// The type of the backing array when a window selects an inline
    /// field of an indexed element. A call can erase the index while
    /// retaining the element and field types. This is not an address or
    /// evidence that two calls selected the same element.
    pub fn indexed_inline_window_array<'types>(
        &self,
        types: impl crate::StructuralDeclarations<'types>,
        root: semantic_vocabulary::StructuralTypeId,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<(
        semantic_vocabulary::StructuralTypeId,
        &'types terminal_psi::ArrayExtent,
    )> {
        use terminal_psi::{ReferenceOriginProjection, StructuralTypeShape};

        // Ordinary windows without an index already have a static backing.
        if !self.address.as_ref()?.iter().any(|step| match step {
            AddressStep::ErasedElement { .. } => true,
            AddressStep::Path(path, _) => path.iter().any(|part| part.runtime_index().is_some()),
            _ => false,
        }) {
            return None;
        }
        let path = self.captured_window_element_bound_path(position_exists)?;
        let mut selected = root;
        let mut fields = Vec::new();
        for step in path {
            match step {
                ReferenceOriginProjection::Exact(
                    segment @ (StructuralPathSegment::Field(_) | StructuralPathSegment::Case(_)),
                ) => fields.push(segment),
                ReferenceOriginProjection::Element
                | ReferenceOriginProjection::Exact(StructuralPathSegment::FixedIndex(_)) => {
                    let collection =
                        crate::runtime_structural_path_tip(types.clone(), selected, &fields)?;
                    let StructuralTypeShape::FixedArray { element, length } = &collection.shape
                    else {
                        return None;
                    };
                    if let ReferenceOriginProjection::Exact(StructuralPathSegment::FixedIndex(
                        index,
                    )) = step
                        && length.literal().is_some_and(|extent| index >= extent)
                    {
                        return None;
                    }
                    selected = *element;
                    fields.clear();
                }
                _ => return None,
            }
        }
        let array = crate::runtime_structural_path_tip(types, selected, &fields)?;
        match &array.shape {
            StructuralTypeShape::FixedArray { element, length } => Some((*element, length)),
            _ => None,
        }
    }

    /// A checked fixed array supplies its declared length. Each subsequent
    /// captured slice supplies its own length within the preceding window.
    pub(crate) fn fixed_byte_view_extent(
        &self,
        types: &[terminal_psi::StructuralTypeDeclaration],
        root_type: semantic_vocabulary::StructuralTypeId,
    ) -> Option<u64> {
        if self.indirect || self.native_enclosing_storage {
            return None;
        }
        let mut prefix = Vec::new();
        let mut extent = None;
        for step in self.address.as_ref()? {
            let captured;
            let segments = match step {
                AddressStep::Path(path, _) => path.as_slice(),
                AddressStep::ErasedWindow {
                    interval: Some((start, end)),
                } => {
                    captured = StructuralPathSegment::FixedRange {
                        start: *start,
                        end: *end,
                    };
                    std::slice::from_ref(&captured)
                }
                _ => return None,
            };
            for segment in segments {
                match segment {
                    StructuralPathSegment::FixedRange { start, end } => {
                        let size = extent
                            .or_else(|| fixed_byte_array_length(types, root_type, &prefix))?;
                        if *end > size {
                            return None;
                        }
                        extent = Some(end.checked_sub(*start)?);
                    }
                    StructuralPathSegment::Case(_)
                    | StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
                        if extent.is_none() =>
                    {
                        prefix.push(segment.clone())
                    }
                    _ => return None,
                }
            }
        }
        extent.or_else(|| fixed_byte_array_length(types, root_type, &prefix))
    }

    /// A callee returned one element of this finite input region. Keep the
    /// suffix selecting storage inside that element, and enforce each nested
    /// slice's original bounds before translating its offset.
    pub(crate) fn returned_element_addresses(
        &self,
        types: &[terminal_psi::StructuralTypeDeclaration],
        source: PlaceId,
        root_type: semantic_vocabulary::StructuralTypeId,
    ) -> Option<SegmentPool<StructuralPathSegment>> {
        let mut prefix = Vec::new();
        let mut suffix = None;
        let mut interval: Option<std::ops::Range<u64>> = None;
        for step in self.address.as_ref()? {
            let window;
            let segments = match step {
                AddressStep::ErasedElement { captured: true } if suffix.is_none() => {
                    suffix = Some(Vec::new());
                    continue;
                }
                AddressStep::ErasedWindow {
                    interval: Some((start, end)),
                } => {
                    window = StructuralPathSegment::FixedRange {
                        start: *start,
                        end: *end,
                    };
                    std::slice::from_ref(&window)
                }
                AddressStep::Path(segments, _) => segments.as_slice(),
                _ => return None,
            };
            for segment in segments {
                match segment {
                    StructuralPathSegment::FixedRange { start, end }
                        if suffix.is_none() && start <= end =>
                    {
                        interval = Some(match interval {
                            Some(enclosing) if *end <= enclosing.end - enclosing.start => {
                                enclosing.start + *start..enclosing.start + *end
                            }
                            None => *start..*end,
                            _ => return None,
                        });
                    }
                    StructuralPathSegment::Case(_)
                    | StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RepresentationView { .. } => {
                        if let Some(suffix) = &mut suffix {
                            suffix.push(segment.clone());
                        } else if interval.is_none() {
                            prefix.push(segment.clone());
                        } else {
                            return None;
                        }
                    }
                    _ => return None,
                }
            }
        }
        let suffix = suffix?;
        let paths = crate::descriptor_lifetimes::locations::fixed_element_paths(
            types, source, root_type, &prefix, &suffix, interval,
        )?;
        // A bounded descriptor can describe the extent of another object's
        // storage. Only an inline member belongs to this captured source.
        let mut collected = SegmentPool::default();
        for path in paths {
            if !crate::projection_stays_in_inline_storage(types.iter(), root_type, &path) {
                return None;
            }
            collected.push(&path)?;
        }
        Some(collected)
    }

    /// Each runtime index keeps the instruction that captured it, including
    /// indices inherited from a parent projection.
    pub fn index_captures(&self) -> impl Iterator<Item = (ValueId, Position)> + '_ {
        self.address
            .iter()
            .flatten()
            .filter_map(|step| match step {
                AddressStep::Path(path, Some(at)) => Some((path, *at)),
                _ => None,
            })
            .flat_map(|(path, at)| {
                path.iter()
                    .filter_map(move |step| step.runtime_index().map(|(value, _)| (value, at)))
            })
    }

    /// Compare complete addresses while keeping each runtime selector's
    /// capture position. A loop can execute a position more than once. Callers
    /// comparing physical addresses must account for the lifetime of those indices.
    pub fn captured_address_is_prefix_of(&self, other: &Self) -> bool {
        let (Some(parent), Some(child)) = (&self.address, &other.address) else {
            return false;
        };
        let complete = |steps: &[AddressStep]| {
            steps.iter().all(|step| match step {
                AddressStep::Path(path, at) => path.iter().all(|segment| match segment {
                    StructuralPathSegment::RuntimeIndex { .. } => at.is_some(),
                    StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::Case(_)
                    | StructuralPathSegment::RepresentationView { .. }
                    | StructuralPathSegment::Referent => true,
                    StructuralPathSegment::AllElements
                    | StructuralPathSegment::FixedRange { .. } => false,
                }),
                AddressStep::Window { .. }
                | AddressStep::ErasedElement { .. }
                | AddressStep::ErasedWindow { .. } => false,
            })
        };
        if !complete(parent) || !complete(child) {
            return false;
        }
        // Step boundaries can differ after composition. Compare the retained
        // segments directly; both lists were checked as complete paths above.
        fn segments(
            steps: &[AddressStep],
        ) -> impl Iterator<Item = (&StructuralPathSegment, Option<Position>)> {
            steps
                .iter()
                .filter_map(|step| match step {
                    AddressStep::Path(path, at) => Some((path.as_slice(), *at)),
                    _ => None,
                })
                .flat_map(|(path, at)| path.iter().map(move |segment| (segment, at)))
        }
        let mut child = segments(child);
        segments(parent).all(|(segment, at)| {
            child.next().is_some_and(|(selected, captured)| {
                segment == selected && (segment.runtime_index().is_none() || at == captured)
            })
        })
    }
}
