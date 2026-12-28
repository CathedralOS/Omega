// Projection window inputs, coordinate erasure, origin-path reconstruction, and
// projection composition (`Projection::then`).

use super::*;

impl Projection {
    pub fn window(start: ValueId, end: ValueId, position: Position) -> Self {
        Self::new(&[]).with_window(start, end, position)
    }

    /// The input field still bounds every byte in a checked slice. Selecting
    /// another field or element after slicing no longer denotes that field.
    pub(crate) fn captured_window_input_path(
        &self,
        mut position_exists: impl FnMut(Position) -> bool,
    ) -> Option<&[StructuralPathSegment]> {
        self.input_before_windows(
            |step| matches!(step, AddressStep::Window { at, .. } if position_exists(*at)),
        )
    }

    /// An exported window has lost its bounds in the caller, but every byte
    /// still belongs to the enclosing input. Use this only to check permissions
    /// on that entire backing after its inline storage type is established.
    pub(crate) fn enclosing_window_input_path(
        &self,
        mut position_exists: impl FnMut(Position) -> bool,
    ) -> Option<&[StructuralPathSegment]> {
        self.input_before_windows(|step| match step {
            AddressStep::Window { at, .. } => position_exists(*at),
            AddressStep::ErasedWindow { .. } => true,
            _ => false,
        })
    }

    /// Recover the inline backing path before any window when the remaining
    /// steps only narrow through captured windows and fixed-array window
    /// presentations (`[T; N]`) whose elements have plain owned shapes.
    pub fn window_presentation_input_path<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        mut position_exists: impl FnMut(Position) -> bool,
    ) -> Option<&[StructuralPathSegment]> {
        let mut presentation_index_allowed = false;
        self.input_before_windows(|step| match step {
            AddressStep::Window { at, .. } => {
                presentation_index_allowed = false;
                position_exists(*at)
            }
            AddressStep::ErasedWindow { .. } => {
                presentation_index_allowed = false;
                true
            }
            AddressStep::ErasedElement { captured: true } if presentation_index_allowed => true,
            AddressStep::Path(segments, captured)
                if !captured.is_some_and(|value| !(position_exists)(value)) =>
            {
                segments.iter().all(|segment| match segment {
                    StructuralPathSegment::RepresentationView {
                        structural_type,
                        stored_scalar: None,
                    } => {
                        let allowed = matches!(
                            crate::structural_shape(types.clone(), *structural_type),
                            Some(terminal_psi::StructuralTypeShape::FixedArray {
                                element,
                                length: terminal_psi::ArrayExtent::Literal(_),
                            }) if crate::descriptor_results::plain_owned_shape(
                                types.clone(),
                                *element,
                            )
                        );
                        presentation_index_allowed = allowed;
                        allowed
                    }
                    StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. }
                        if presentation_index_allowed =>
                    {
                        true
                    }
                    _ => false,
                })
            }
            _ => false,
        })
    }

    pub(super) fn input_before_windows(
        &self,
        accepts: impl FnMut(&AddressStep) -> bool,
    ) -> Option<&[StructuralPathSegment]> {
        if self.indirect || self.is_native_enclosing_storage() {
            return None;
        }
        let address = self.address.as_deref()?;
        let start = address.iter().position(|step| {
            matches!(
                step,
                AddressStep::Window { .. } | AddressStep::ErasedWindow { .. }
            )
        })?;
        let (first, windows) = address.split_at(start);
        if !windows.iter().all(accepts) {
            return None;
        }
        match first {
            [] => Some(&[]),
            [AddressStep::Path(path, None)]
                if path.iter().all(|step| {
                    matches!(
                        step,
                        StructuralPathSegment::Field(_)
                            | StructuralPathSegment::Case(_)
                            | StructuralPathSegment::FixedIndex(_)
                    )
                }) =>
            {
                Some(path)
            }
            _ => None,
        }
    }

    pub(crate) fn is_captured_whole_descriptor_window(&self) -> bool {
        self.original_descriptor_path() == Some(&[])
            && self.captured_window_input_path(|_| true) == Some(&[])
    }

    /// Two captured subslice projections from the same deterministic base
    /// sequence that diverge at non-repeated windows and stay inline afterward.
    pub fn competing_windows(
        &self,
        other: &Self,
    ) -> Option<((ValueId, ValueId), (ValueId, ValueId))> {
        if self.indirect
            || other.indirect
            || self.is_native_enclosing_storage()
            || other.is_native_enclosing_storage()
            || self.within_region_enclosing_storage
            || other.within_region_enclosing_storage
            || self.resident_extent_view
            || other.resident_extent_view
        {
            return None;
        }
        let left_address = self.address.as_deref()?;
        let right_address = other.address.as_deref()?;
        let divergence_index = left_address
            .iter()
            .zip(right_address)
            .position(|(left, right)| left != right)?;
        let prefix_is_deterministic = |step: &AddressStep| match step {
            AddressStep::Path(segments, _) => segments.iter().all(|segment| {
                matches!(
                    segment,
                    StructuralPathSegment::Field(_)
                        | StructuralPathSegment::Case(_)
                        | StructuralPathSegment::FixedIndex(_)
                )
            }),
            AddressStep::Window { repeated, .. } => !*repeated,
            AddressStep::ErasedElement { .. } | AddressStep::ErasedWindow { .. } => false,
        };
        if !left_address[..divergence_index]
            .iter()
            .all(prefix_is_deterministic)
        {
            return None;
        }
        let (
            AddressStep::Window {
                start: left_start,
                end: left_end,
                repeated: false,
                ..
            },
            AddressStep::Window {
                start: right_start,
                end: right_end,
                repeated: false,
                ..
            },
        ) = (
            &left_address[divergence_index],
            &right_address[divergence_index],
        )
        else {
            return None;
        };
        let stays_inline = |step: &AddressStep| match step {
            AddressStep::Path(segments, _) => !segments
                .iter()
                .any(|segment| matches!(segment, StructuralPathSegment::Referent)),
            AddressStep::Window { .. }
            | AddressStep::ErasedElement { .. }
            | AddressStep::ErasedWindow { .. } => true,
        };
        if !left_address[divergence_index + 1..]
            .iter()
            .all(stays_inline)
            || !right_address[divergence_index + 1..]
                .iter()
                .all(stays_inline)
        {
            return None;
        }
        Some(((*left_start, *left_end), (*right_start, *right_end)))
    }

    pub fn with_window(self, start: ValueId, end: ValueId, position: Position) -> Self {
        self.with_presented_window(start, end, position, None)
    }
    pub(crate) fn with_presented_window(
        mut self,
        start: ValueId,
        end: ValueId,
        position: Position,
        referent: Option<semantic_vocabulary::StructuralTypeId>,
    ) -> Self {
        self.close_descriptor();
        if let Some(steps) = &mut self.address {
            steps.push(AddressStep::Window {
                start,
                end,
                at: position,
                referent,
                repeated: false,
            });
        }
        self.exact = false;
        self.window = Some((start, end));
        self.captured_at = Some(position);
        self
    }

    pub fn without_runtime_coordinates(self) -> Self {
        self.without_runtime_coordinates_checked(|_| None, |_| false, None)
    }

    #[cfg(test)]
    pub(crate) fn without_runtime_coordinates_with(
        self,
        known_index: impl Fn(ValueId) -> Option<u64>,
        producer_position: impl Fn(Position) -> bool,
    ) -> Self {
        self.without_runtime_coordinates_checked(known_index, producer_position, None)
    }

    pub(crate) fn without_runtime_coordinates_in_type(
        self,
        known_index: impl Fn(ValueId) -> Option<u64>,
        producer_position: impl Fn(Position) -> bool,
        bounds: Option<(
            &[terminal_psi::StructuralTypeDeclaration],
            semantic_vocabulary::StructuralTypeId,
        )>,
    ) -> Self {
        self.without_runtime_coordinates_checked(known_index, producer_position, bounds)
    }

    pub(super) fn without_runtime_coordinates_checked(
        mut self,
        known_index: impl Fn(ValueId) -> Option<u64>,
        producer_position: impl Fn(Position) -> bool,
        bounds: Option<(
            &[terminal_psi::StructuralTypeDeclaration],
            semantic_vocabulary::StructuralTypeId,
        )>,
    ) -> Self {
        use terminal_psi::ReferenceOriginProjection;
        let has_window = self.window.is_some()
            || self
                .path
                .iter()
                .any(|step| matches!(step, StructuralPathSegment::FixedRange { .. }));
        if has_window
            && let Some(path) = self.fixed_storage_path_with(|at, index| {
                producer_position(at).then(|| known_index(index)).flatten()
            })
            && fixed_path_within_extents(bounds, &path)
        {
            // A sequence of slices followed by selection names one offset in
            // the original backing. Each window and element still owes its
            // own bounds check. The descriptor that supplied it stays intact.
            let fixed = Self::new(&path);
            self.address = fixed.address;
            self.path = fixed.path;
            self.exact = fixed.exact;
            self.window = None;
            self.captured_at = None;
            return self;
        }
        let mut resolved_index = false;
        let mut prefix = Vec::new();
        let mut in_window = false;
        if let Some(steps) = self.address.take() {
            let mut erased = Vec::with_capacity(steps.len());
            for step in steps {
                match step {
                    AddressStep::Window {
                        start,
                        end,
                        at,
                        repeated,
                        ..
                    } => {
                        in_window = true;
                        let interval = (!repeated && producer_position(at))
                            .then(|| known_index(start).zip(known_index(end)))
                            .flatten();
                        erased.push(AddressStep::ErasedWindow { interval });
                    }
                    AddressStep::Path(path, at) => {
                        let mut run = Vec::new();
                        for segment in path {
                            if let Some((value, _)) = segment.runtime_index() {
                                if !in_window
                                    && at.is_some_and(&producer_position)
                                    && let Some(index) = known_index(value)
                                    && index_within_fixed_extent(bounds, &prefix, index)
                                {
                                    resolved_index = true;
                                    let fixed = StructuralPathSegment::FixedIndex(index);
                                    prefix.push(ReferenceOriginProjection::Exact(fixed.clone()));
                                    run.push(fixed);
                                    continue;
                                }
                                in_window = false;
                                prefix.push(ReferenceOriginProjection::Element);
                                if !run.is_empty() {
                                    erased.push(AddressStep::Path(std::mem::take(&mut run), None));
                                }
                                erased.push(AddressStep::ErasedElement {
                                    captured: at.is_some_and(&producer_position),
                                });
                            } else {
                                if matches!(segment, StructuralPathSegment::FixedRange { .. }) {
                                    in_window = true;
                                } else {
                                    prefix.push(ReferenceOriginProjection::Exact(segment.clone()));
                                }
                                run.push(segment);
                            }
                        }
                        if !run.is_empty() {
                            erased.push(AddressStep::Path(run, None));
                        }
                    }
                    step @ AddressStep::ErasedWindow { .. } => {
                        in_window = true;
                        erased.push(step);
                    }
                    step @ AddressStep::ErasedElement { .. } => {
                        in_window = false;
                        prefix.push(ReferenceOriginProjection::Element);
                        erased.push(step);
                    }
                }
            }
            self.address = Some(erased);
        }
        if resolved_index && let Ok(path) = self.captured_address_path() {
            // All selectors in this address survived as fixed ordinals. Publish
            // the resulting child path using the ordinary static-path rules.
            let fixed = Self::new(&path);
            self.path = fixed.path;
            self.exact = fixed.exact;
        } else if let Some(position) = self
            .path
            .iter()
            .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
        {
            self.path.truncate(position);
            self.exact = false;
        }
        self.window = None;
        self.captured_at = None;
        self
    }

    pub fn enclosing_storage(&self) -> Option<Self> {
        if self.indirect {
            return None;
        }
        let mut length = self
            .path
            .iter()
            .take_while(|segment| {
                matches!(
                    segment,
                    StructuralPathSegment::Field(_)
                        | StructuralPathSegment::Case(_)
                        | StructuralPathSegment::FixedIndex(_)
                )
            })
            .count();
        while length > 0 && matches!(self.path[length - 1], StructuralPathSegment::Case(_)) {
            length -= 1;
        }
        Some(Self::new(&self.path[..length]))
    }

    pub(crate) fn without_captured_address(mut self) -> Self {
        self.address = None;
        self
    }

    pub(super) fn close_descriptor(&mut self) {
        if self.original_descriptor_path().is_none() {
            self.descriptor = DescriptorPrefix::Unknown;
        } else if let DescriptorPrefix::Open(path) = &mut self.descriptor {
            self.descriptor = DescriptorPrefix::Closed(std::mem::take(path));
        }
    }

    /// A shared WholeRepresentation formation keeps the lifetime of its
    /// source. Its element change is independent of address precision.
    pub(crate) fn convert_view(&mut self, source: StructuralTypeId, target: StructuralTypeId) {
        self.forget_address();
        if let DescriptorPrefix::Closed(path) = &mut self.descriptor {
            self.descriptor = DescriptorPrefix::Converted {
                path: std::mem::take(path),
                source,
                target,
            };
        }
    }

    pub fn converted_view_elements(&self) -> Option<(StructuralTypeId, StructuralTypeId)> {
        let DescriptorPrefix::Converted { source, target, .. } = &self.descriptor else {
            return None;
        };
        if self.upgraded_mutability
            || self.native_enclosing_storage
            || self.within_region_enclosing_storage
            || self.resident_extent_view
        {
            return None;
        }
        self.original_descriptor_path()?;
        Some((*source, *target))
    }

    pub fn forget_address(&mut self) {
        self.close_descriptor();
        self.exact = false;
        self.address = None;
    }

    /// Keep the input field that supplied a view after its address is
    /// forgotten. Selecting another field after slicing loses that
    /// identity, even though `path` still describes overlapping storage.
    pub(crate) fn original_descriptor_path(&self) -> Option<&[StructuralPathSegment]> {
        match &self.descriptor {
            DescriptorPrefix::Open(path) if self.exact && *path == self.path && !self.indirect => {
                Some(path)
            }
            DescriptorPrefix::Closed(path) | DescriptorPrefix::Converted { path, .. }
                if !self.exact && *path == self.path && !self.indirect =>
            {
                Some(path)
            }
            _ => None,
        }
    }

    /// The coordinate-free origin of a projection whose runtime
    /// coordinates were stripped: each erased element selector becomes
    /// `Element`, and the storage named after it stays exact. `None` for
    /// a projection with no erased coordinate, an unaddressed (forgotten)
    /// region, or a stripped window not narrowed back to one element,
    /// whose start is unknown.
    #[cfg(test)]
    pub fn stripped_origin_path(&self) -> Option<Vec<terminal_psi::ReferenceOriginProjection>> {
        let mut path = Vec::new();
        self.append_stripped_origin_path(&mut path).then_some(path)
    }

    /// Append into the caller's path. A failed capture must leave the original
    /// prefix intact for the enclosing-region fallback.
    pub(crate) fn append_stripped_origin_path(
        &self,
        path: &mut Vec<terminal_psi::ReferenceOriginProjection>,
    ) -> bool {
        if !self.address.iter().flatten().any(|step| {
            matches!(
                step,
                AddressStep::ErasedElement { .. } | AddressStep::ErasedWindow { .. }
            )
        }) {
            return false;
        }
        let prefix_len = path.len();
        match self.append_origin_path_with(path, |_, _| None) {
            Some(false) => true,
            Some(true) | None => {
                path.truncate(prefix_len);
                false
            }
        }
    }

    /// Coordinate-free origin path for an erased-element projection that
    /// crosses a reference stored inside a collection element.
    pub fn stripped_reference_origin_path(
        &self,
    ) -> Option<Vec<terminal_psi::ReferenceOriginProjection>> {
        use terminal_psi::ReferenceOriginProjection::{Element, Exact};
        let steps = self.address.as_ref()?;
        if !steps
            .iter()
            .any(|step| matches!(step, AddressStep::ErasedElement { .. }))
        {
            return None;
        }
        let mut result = Vec::new();
        for step in steps {
            match step {
                AddressStep::ErasedElement { .. } => result.push(Element),
                AddressStep::Path(path, _) => {
                    for segment in path {
                        match segment {
                            StructuralPathSegment::Field(_)
                            | StructuralPathSegment::Case(_)
                            | StructuralPathSegment::FixedIndex(_)
                            | StructuralPathSegment::Referent
                            | StructuralPathSegment::RepresentationView { .. } => {
                                result.push(Exact(segment.clone()))
                            }
                            StructuralPathSegment::RuntimeIndex { .. } => result.push(Element),
                            _ => return None,
                        }
                    }
                }
                AddressStep::Window { .. } | AddressStep::ErasedWindow { .. } => return None,
            }
        }
        Some(result)
    }

    /// Resolve every coordinate of one captured address. A window must select
    /// an element, and both its start and its selector must have fixed values
    /// at their capture points. Bounds are judged on the original descriptor.
    pub fn fixed_storage_path_with(
        &self,
        known_unsigned: impl Fn(Position, ValueId) -> Option<u64>,
    ) -> Option<Vec<StructuralPathSegment>> {
        self.origin_path_with(known_unsigned)?
            .into_iter()
            .map(|segment| match segment {
                terminal_psi::ReferenceOriginProjection::Exact(step) => Some(step),
                terminal_psi::ReferenceOriginProjection::Element => None,
            })
            .collect()
    }

    pub(super) fn origin_path_with(
        &self,
        known_unsigned: impl Fn(Position, ValueId) -> Option<u64>,
    ) -> Option<Vec<terminal_psi::ReferenceOriginProjection>> {
        let mut result = Vec::new();
        let has_trailing_window = self.append_origin_path_with(&mut result, known_unsigned)?;
        (!has_trailing_window).then_some(result)
    }

    /// Returns whether the path ends in an unconsumed window. A failed walk
    /// can leave partial steps in the destination.
    pub(super) fn append_origin_path_with(
        &self,
        result: &mut Vec<terminal_psi::ReferenceOriginProjection>,
        known_unsigned: impl Fn(Position, ValueId) -> Option<u64>,
    ) -> Option<bool> {
        use terminal_psi::ReferenceOriginProjection::{Element, Exact};
        if self.indirect {
            return None;
        }
        let mut window: Option<(Option<u64>, Option<u64>)> = None;
        let append_window = |window: &mut Option<(Option<u64>, Option<u64>)>,
                             start: Option<u64>,
                             end: Option<u64>|
         -> Option<()> {
            let length = match (start, end) {
                (Some(start), Some(end)) => Some(end.checked_sub(start)?),
                _ => None,
            };
            let (enclosing_start, enclosing_length) = window.unwrap_or((Some(0), None));
            if let Some(enclosing_length) = enclosing_length {
                if let Some(end) = end
                    && end > enclosing_length
                {
                    return None;
                }
                if let Some(start) = start
                    && start > enclosing_length
                {
                    return None;
                }
            }
            let next_start = match (enclosing_start, start) {
                (Some(left), Some(right)) => Some(left.checked_add(right)?),
                _ => None,
            };
            let next_length = match (length, enclosing_length, start) {
                (Some(length), _, _) => Some(length),
                (None, Some(enclosing_length), Some(start)) => {
                    Some(enclosing_length.checked_sub(start)?)
                }
                _ => None,
            };
            *window = Some((next_start, next_length));
            Some(())
        };
        for step in self.address.as_ref()? {
            match step {
                AddressStep::Window {
                    start,
                    end,
                    at,
                    repeated,
                    ..
                } => {
                    let start = (!repeated).then(|| known_unsigned(*at, *start)).flatten();
                    let end = (!repeated).then(|| known_unsigned(*at, *end)).flatten();
                    append_window(&mut window, start, end)?
                }
                AddressStep::ErasedWindow { .. } => append_window(&mut window, None, None)?,
                AddressStep::ErasedElement { .. } => {
                    window = None;
                    result.push(Element);
                }
                AddressStep::Path(path, at) => {
                    for segment in path {
                        match segment {
                            StructuralPathSegment::FixedRange { start, end } => {
                                append_window(&mut window, Some(*start), Some(*end))?
                            }
                            StructuralPathSegment::FixedIndex(_)
                            | StructuralPathSegment::RuntimeIndex { .. } => {
                                let index = match segment {
                                    StructuralPathSegment::FixedIndex(index) => Some(*index),
                                    StructuralPathSegment::RuntimeIndex { index, .. } => {
                                        known_unsigned((*at)?, *index)
                                    }
                                    _ => unreachable!(),
                                };
                                let (start, length) = window.take().unwrap_or((Some(0), None));
                                if let (Some(index), Some(length)) = (index, length)
                                    && index >= length
                                {
                                    return None;
                                }
                                result.push(match (start, index) {
                                    (Some(start), Some(index)) => {
                                        Exact(StructuralPathSegment::FixedIndex(
                                            start.checked_add(index)?,
                                        ))
                                    }
                                    _ => Element,
                                });
                            }
                            StructuralPathSegment::Field(_)
                            | StructuralPathSegment::Case(_)
                            | StructuralPathSegment::RepresentationView { .. }
                                if window.is_none() =>
                            {
                                result.push(Exact(segment.clone()))
                            }
                            _ => return None,
                        }
                    }
                }
            }
        }
        Some(window.is_some())
    }

    pub fn then(&self, suffix: &Self) -> Self {
        if self.native_enclosing_storage {
            return self.clone();
        }
        if suffix.upgraded_mutability && suffix == &Self::upgraded() {
            // An access upgrade preserves the captured descriptor and window.
            return Self {
                upgraded_mutability: true,
                ..self.clone()
            };
        }

        // Once a selection is inexact, later steps still affect the address
        // but cannot extend the storage path or replace its window.
        let (path, window_owner) = if self.exact {
            (
                [self.path.as_slice(), suffix.path.as_slice()].concat(),
                suffix,
            )
        } else {
            (self.path.clone(), self)
        };
        let descriptor = self.composed_descriptor(suffix, &path);
        let address = self.composed_address(suffix);
        let repeated_window = address.as_ref().is_some_and(|steps| {
            steps
                .iter()
                .any(|step| matches!(step, AddressStep::Window { repeated: true, .. }))
        });
        Self {
            address,
            descriptor,
            upgraded_mutability: self.upgraded_mutability || suffix.upgraded_mutability,
            native_enclosing_storage: suffix.native_enclosing_storage,
            within_region_enclosing_storage: self.within_region_enclosing_storage
                || suffix.within_region_enclosing_storage,
            resident_extent_view: self.resident_extent_view || suffix.resident_extent_view,
            path,
            exact: self.exact && suffix.exact,
            indirect: self.indirect || suffix.indirect,
            window: window_owner.window,
            // A later pass can give the same instruction different bounds.
            captured_at: if repeated_window {
                None
            } else {
                window_owner.captured_at
            },
        }
    }

    pub(super) fn composed_descriptor(
        &self,
        suffix: &Self,
        path: &[StructuralPathSegment],
    ) -> DescriptorPrefix {
        // Both original paths must still agree with their storage bounds.
        // Keep a separate snapshot so later edits cannot retarget the descriptor.
        if self.original_descriptor_path().is_none() || suffix.original_descriptor_path().is_none()
        {
            return DescriptorPrefix::Unknown;
        }
        if self.exact && suffix.exact {
            return DescriptorPrefix::Open(path.to_vec());
        }
        if !self.exact && !suffix.path.is_empty() {
            return DescriptorPrefix::Unknown;
        }
        let conversion = match (
            self.converted_view_elements(),
            suffix.converted_view_elements(),
        ) {
            (Some((source, middle)), Some((next, target))) if middle == next => {
                Some((source, target))
            }
            (None, Some(pair)) => Some(pair),
            (Some(pair), None)
                if suffix.address.as_deref().is_some_and(|steps| {
                    steps.iter().all(|step| {
                        matches!(
                            step,
                            AddressStep::Window { referent: None, .. }
                                | AddressStep::ErasedWindow { .. }
                        )
                    })
                }) =>
            {
                Some(pair)
            }
            _ => None,
        };
        match conversion {
            Some((source, target)) => DescriptorPrefix::Converted {
                path: path.to_vec(),
                source,
                target,
            },
            None => DescriptorPrefix::Closed(path.to_vec()),
        }
    }

    pub(super) fn composed_address(&self, suffix: &Self) -> Option<Vec<AddressStep>> {
        let prefix = self.address.as_deref()?;
        let suffix = suffix.address.as_deref()?;
        let work = prefix.iter().chain(suffix).try_fold(0usize, |used, step| {
            used.checked_add(match step {
                AddressStep::Path(path, _) => path.len(),
                AddressStep::Window { .. }
                | AddressStep::ErasedElement { .. }
                | AddressStep::ErasedWindow { .. } => 1,
            })
        })?;
        if work > 4096 {
            return None;
        }
        // Two uncaptured paths always coalesce. Allocate the joined path
        // once instead of cloning the prefix and growing it for the suffix.
        if let ([AddressStep::Path(left, None)], [AddressStep::Path(right, None)]) =
            (prefix, suffix)
        {
            return Some(vec![AddressStep::Path(
                [left.as_slice(), right.as_slice()].concat(),
                None,
            )]);
        }
        let mut steps = Vec::with_capacity(prefix.len() + suffix.len());
        steps.extend_from_slice(prefix);
        for step in suffix {
            if let AddressStep::Window { start, end, at, .. } = step {
                if let Some(AddressStep::Window {
                    start: previous_start,
                    end: previous_end,
                    at: previous_at,
                    repeated,
                    ..
                }) = steps.last_mut()
                    && (*previous_start, *previous_end, *previous_at) == (*start, *end, *at)
                {
                    *repeated = true;
                    continue;
                }
                if let Some(prior_index) = steps.iter().position(|prior| {
                    matches!(prior, AddressStep::Window { at: previous, .. } if previous == at)
                }) {
                    if matches!(
                        steps[prior_index],
                        AddressStep::Window {
                            start: previous_start,
                            end: previous_end,
                            ..
                        } if (previous_start, previous_end) == (*start, *end)
                    ) && steps[prior_index..].iter().all(|prior| {
                        matches!(
                            prior,
                            AddressStep::Window { .. }
                                | AddressStep::ErasedWindow { .. }
                        )
                    }) {
                        // Mutual recursion across multiple slice sites visits windows
                        // in alternating order. Keep each site once and mark the whole
                        // cyclic window run repeated so bounds stay unknown.
                        for prior in &mut steps[prior_index..] {
                            if let AddressStep::Window { repeated, .. } = prior {
                                *repeated = true;
                            }
                        }
                        continue;
                    }
                    return None;
                }
            }
            if let AddressStep::Path(path, Some(at)) = step
                && steps.iter().any(|prior| {
                    let AddressStep::Path(previous, Some(before)) = prior else {
                        return false;
                    };
                    at == before
                        && path
                            .iter()
                            .filter_map(StructuralPathSegment::runtime_index)
                            .any(|selector| {
                                previous
                                    .iter()
                                    .any(|segment| segment.runtime_index() == Some(selector))
                            })
                })
            {
                return None;
            }
            if let AddressStep::Path(path, at) = step
                && let Some(AddressStep::Path(previous, captured)) = steps.last_mut()
                && (captured == at
                    || captured.is_none()
                        && !previous
                            .iter()
                            .any(|segment| segment.runtime_index().is_some())
                    || at.is_none()
                        && !path.iter().any(|segment| segment.runtime_index().is_some()))
            {
                previous.extend_from_slice(path);
                *captured = (*captured).or(*at);
            } else {
                steps.push(step.clone());
            }
        }
        Some(steps)
    }
}
