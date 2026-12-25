// Lowers fixed structural arrays and local/projected element views (two-word
// pointer+length descriptors) into Alpha instruction sequences.

use super::*;

impl Selector<'_> {
    pub(super) fn structural_array_layout(
        &self,
        place: PlaceId,
    ) -> Result<StructuralArrayLayout, String> {
        self.structural_arrays
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .map(|position| self.structural_arrays[position].1)
            .map_err(|_| format!("unsupported Alpha non-local structural array {place:?}"))
    }

    pub(super) fn establish_structural_array(
        &mut self,
        place: PlaceId,
        elements: &[terminal_psi::StructuralArgument],
        byte_size: u32,
    ) -> Result<(), String> {
        let layout = self.structural_array_layout(place)?;
        if u64::try_from(elements.len()) != Ok(layout.length) {
            return Err("Alpha structural array initializer length mismatch".into());
        }
        self.zero_local_words(place, byte_size)?;
        for (ordinal, element) in elements.iter().enumerate() {
            let offset = u32::try_from(ordinal)
                .ok()
                .and_then(|index| index.checked_mul(layout.stride))
                .ok_or("Alpha structural array element offset overflow")?;
            self.copy_projected_into_local(
                place,
                offset,
                element.place,
                &element.path,
                layout.element_byte_size,
            )?;
        }
        Ok(())
    }

    pub(super) fn element_view_layout(&self, place: PlaceId) -> Result<LocalElementView, String> {
        self.element_views
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .map(|position| self.element_views[position].1)
            .map_err(|_| format!("unsupported Alpha non-local element view {place:?}"))
    }

    fn emit_backing_pointer_from_scratch(
        &mut self,
        mut ty: StructuralTypeId,
    ) -> Result<(), String> {
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha view window")?;
        if let Ok(decl) = resolver.declaration(ty)
            && let StructuralTypeShape::Reference { referent, .. } = decl.shape
        {
            self.code.push(Instruction::Load(SCRATCH, SCRATCH));
            ty = referent;
        }
        let decl = resolver
            .declaration(ty)
            .map_err(|error| format!("unknown Alpha view window source type {ty:?}: {error:?}"))?;
        match decl.shape {
            StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. }) => {
                self.code.push(Instruction::Load(SCRATCH, SCRATCH));
            }
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. }) => {
                self.code.push(Instruction::Add(SCRATCH, STRIDE));
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {}
        }
        Ok(())
    }

    fn destination_reference_access(&self, destination: PlaceId) -> Option<StructuralAccess> {
        let dst_ty = self.place_type(destination).ok()?;
        let resolver = self.resolver.as_ref()?;
        let decl = resolver.declaration(dst_ty).ok()?;
        match decl.shape {
            StructuralTypeShape::Reference { access, .. } => Some(access),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => None,
        }
    }

    pub(super) fn element_view_fixed_array(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        length: ValueId,
    ) -> Result<(), String> {
        if let Some(access) = self.destination_reference_access(destination) {
            if access == StructuralAccess::MutableBorrow
                && self.readonly_param_places.binary_search(&source).is_ok()
            {
                return Err(
                    "Alpha cannot derive a mutable fixed-array window from a shared parameter"
                        .into(),
                );
            }
            let src_ty = self.place_type(source)?;
            self.local_address(source)?;
            self.emit_backing_pointer_from_scratch(src_ty)?;
            self.code.push(Instruction::Mov(TEMP1, SCRATCH));
            self.local_address(destination)?;
            self.code.push(Instruction::Store(SCRATCH, TEMP1));
            return Ok(());
        }
        let view = self.element_view_layout(destination)?;
        if view.writable && self.readonly_param_places.binary_search(&source).is_ok() {
            return Err(
                "Alpha cannot derive a mutable element view from a shared parameter".into(),
            );
        }
        if let Ok(array) = self.array_storage(source) {
            if view.element_scalar != Some(array.element()) {
                return Err("Alpha element view scalar type mismatch".into());
            }
            if let Some((_, elem_width)) = array.element_offset(0)
                && view.element_width != Some(elem_width)
            {
                return Err("Alpha element view element width mismatch".into());
            }
            if let Some(array_stride) = array.element_byte_offset(1)
                && array_stride != view.stride
            {
                return Err("Alpha element view stride mismatch".into());
            }
        } else {
            let layout = self.structural_array_layout(source)?;
            if layout.stride != view.stride {
                return Err("Alpha structural element view stride mismatch".into());
            }
        }
        self.local_address(source)?;
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, Value(length)),
        ]);
        Ok(())
    }

    pub(super) fn establish_element_view(
        &mut self,
        result_place: PlaceId,
        result_type: StructuralTypeId,
        destination: PlaceId,
        source: &terminal_psi::StructuralArgument,
        element: StructuralTypeId,
        region: ElementViewRegion,
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(), String> {
        if result_place != destination {
            return Err("Alpha EstablishElementView destination place mismatch".into());
        }
        let (dst_writable, dst_stride) = {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha EstablishElementView")?;
            let decl = resolver
                .declaration(result_type)
                .map_err(|error| format!("unknown Alpha element view type: {error:?}"))?;
            match decl.shape {
                StructuralTypeShape::ElementView {
                    element: view_elem,
                    access,
                } if view_elem == element => {
                    let effective = access.unwrap_or(source.access);
                    let view = resolve_local_element_view_with_access(
                        resolver,
                        result_type,
                        Some(effective),
                    )?;
                    (effective == StructuralAccess::MutableBorrow, view.stride)
                }
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
                    let elem_decl = resolver
                        .declaration(element)
                        .map_err(|error| format!("unknown Alpha byte view element: {error:?}"))?;
                    if !matches!(
                        elem_decl.shape,
                        StructuralTypeShape::PrimitiveScalar(
                            semantic_vocabulary::ScalarType::Integer(int)
                        ) if int.sign() == IntegerSign::Unsigned && int.bits() == Some(8)
                    ) {
                        return Err("Alpha byte view requires u8 elements".into());
                    }
                    (access == Some(StructuralAccess::MutableBorrow), 1)
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => {
                    return Err(format!(
                        "unsupported Alpha EstablishElementView result shape {result_type:?}"
                    ));
                }
            }
        };
        if dst_writable
            && (source.access == StructuralAccess::SharedBorrow
                || self
                    .readonly_param_places
                    .binary_search(&source.place)
                    .is_ok())
        {
            return Err("Alpha cannot derive a mutable view from a shared borrow".into());
        }
        let projected = self.resolve_local_path(source.place, &source.path, indices)?;
        let src_type = projected
            .leaf_type
            .ok_or("Alpha EstablishElementView source must be structural")?;
        enum SourceKind {
            FixedArray {
                length: u64,
                elem: StructuralTypeId,
                stride: u32,
            },
            BoundedBytes,
            BorrowedView {
                elem: Option<StructuralTypeId>,
                stride: u32,
                writable: bool,
            },
        }
        let src_kind = {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha EstablishElementView")?;
            let src_decl = resolver.declaration(src_type).map_err(|error| {
                format!("unknown Alpha view source type {src_type:?}: {error:?}")
            })?;
            match src_decl.shape {
                StructuralTypeShape::FixedArray {
                    element: arr_elem,
                    length,
                } => {
                    let extent = length
                        .literal()
                        .ok_or("unclosed Alpha fixed array length in EstablishElementView")?;
                    let shape = resolver.shape(arr_elem).map_err(|error| {
                        format!("invalid Alpha source element shape: {error:?}")
                    })?;
                    let stride = calling_conventions::terminal_layout::checked_align_up_u32(
                        shape.byte_size,
                        u32::from(shape.alignment),
                    )
                    .filter(|&stride| stride != 0)
                    .ok_or("invalid Alpha source element stride")?;
                    SourceKind::FixedArray {
                        length: extent,
                        elem: arr_elem,
                        stride,
                    }
                }
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. }) => {
                    SourceKind::BoundedBytes
                }
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
                    SourceKind::BorrowedView {
                        elem: None,
                        stride: 1,
                        writable: access.unwrap_or(source.access)
                            == StructuralAccess::MutableBorrow
                            && self
                                .readonly_param_places
                                .binary_search(&source.place)
                                .is_err(),
                    }
                }
                StructuralTypeShape::ElementView {
                    element: src_elem,
                    access,
                } => {
                    let shape = resolver.shape(src_elem).map_err(|error| {
                        format!("invalid Alpha source view element shape: {error:?}")
                    })?;
                    let stride = calling_conventions::terminal_layout::checked_align_up_u32(
                        shape.byte_size,
                        u32::from(shape.alignment),
                    )
                    .filter(|&stride| stride != 0)
                    .ok_or("invalid Alpha source view element stride")?;
                    SourceKind::BorrowedView {
                        elem: Some(src_elem),
                        stride,
                        writable: access.unwrap_or(source.access)
                            == StructuralAccess::MutableBorrow
                            && self
                                .readonly_param_places
                                .binary_search(&source.place)
                                .is_err(),
                    }
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => {
                    return Err(format!(
                        "unsupported Alpha EstablishElementView source shape {src_type:?}"
                    ));
                }
            }
        };
        let (src_stride, fixed_len) = match src_kind {
            SourceKind::FixedArray {
                length,
                elem,
                stride,
            } => {
                if matches!(region, ElementViewRegion::WholeCollection) && elem != element {
                    return Err("Alpha WholeCollection element view type mismatch".into());
                }
                self.code.push(Instruction::Mov(TEMP1, SCRATCH));
                (stride, Some(length))
            }
            SourceKind::BoundedBytes => {
                if matches!(region, ElementViewRegion::WholeCollection) && dst_stride != 1 {
                    return Err("Alpha bounded byte view requires byte elements".into());
                }
                // BoundedOwned stores its current byte length in word 0 and
                // its inline byte payload starting at +STRIDE (8 bytes).
                self.code.extend([
                    Instruction::Load(TEMP2, SCRATCH),
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Add(TEMP1, STRIDE),
                ]);
                (1, None)
            }
            SourceKind::BorrowedView {
                elem,
                stride,
                writable,
            } => {
                if dst_writable && !writable {
                    return Err(
                        "Alpha cannot derive a mutable view from a shared view in EstablishElementView"
                            .into(),
                    );
                }
                if matches!(region, ElementViewRegion::WholeCollection)
                    && let Some(src_elem) = elem
                    && src_elem != element
                {
                    return Err("Alpha WholeCollection element view type mismatch".into());
                }
                self.code.extend([
                    Instruction::Load(TEMP1, SCRATCH),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Load(TEMP2, SCRATCH),
                ]);
                (stride, None)
            }
        };
        match region {
            ElementViewRegion::WholeCollection => {
                if let Some(len) = fixed_len {
                    self.code.push(Instruction::Imm(TEMP2, len));
                }
            }
            ElementViewRegion::WholeRepresentation { source_length, .. } => {
                if src_stride < dst_stride || src_stride % dst_stride != 0 {
                    return Err("Alpha WholeRepresentation element stride mismatch".into());
                }
                let scale = u64::from(src_stride / dst_stride);
                self.code
                    .push(Instruction::Mov(TEMP2, Value(source_length)));
                if scale != 1 {
                    self.code.extend([
                        Instruction::Imm(AUXILIARY, scale),
                        Instruction::Mul(TEMP2, AUXILIARY),
                    ]);
                }
            }
            ElementViewRegion::RepresentationBytes { start, end, .. } => {
                if dst_stride != 1 {
                    return Err("Alpha RepresentationBytes requires byte elements".into());
                }
                self.code.extend([
                    Instruction::Add(TEMP1, Value(start)),
                    Instruction::Mov(TEMP2, Value(end)),
                    Instruction::Sub(TEMP2, Value(start)),
                ]);
            }
        }
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP2),
        ]);
        Ok(())
    }

    pub(super) fn element_view_subslice(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        start: ValueId,
        end: ValueId,
    ) -> Result<(), String> {
        let dst_view = self.element_view_layout(destination)?;
        let src_view = self.element_view_layout(source)?;
        if dst_view.stride != src_view.stride
            || dst_view.element_width != src_view.element_width
            || dst_view.element_scalar != src_view.element_scalar
        {
            return Err("Alpha element view subslice geometry mismatch".into());
        }
        if dst_view.writable && !src_view.writable {
            return Err("Alpha cannot derive a mutable element view from a shared view".into());
        }
        self.local_address(source)?;
        self.code.extend([
            Instruction::Load(TEMP1, SCRATCH),
            Instruction::Mov(RIGHT_SCRATCH, Value(start)),
        ]);
        if src_view.stride != 1 {
            self.code.extend([
                Instruction::Imm(AUXILIARY, u64::from(src_view.stride)),
                Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
            ]);
        }
        self.code.extend([
            Instruction::Add(TEMP1, RIGHT_SCRATCH),
            Instruction::Mov(TEMP2, Value(end)),
            Instruction::Sub(TEMP2, Value(start)),
        ]);
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP2),
        ]);
        Ok(())
    }

    pub(super) fn element_view_length(
        &mut self,
        place: PlaceId,
        length_byte_offset: u32,
        destination: ValueId,
    ) -> Result<(), String> {
        let _ = self.element_view_layout(place)?;
        if length_byte_offset != 8 {
            return Err("Alpha element view length offset mismatch".into());
        }
        self.local_address(place)?;
        self.code.extend([
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(destination), SCRATCH),
        ]);
        Ok(())
    }

    pub(super) fn element_view_element_address(
        &mut self,
        place: PlaceId,
        stride: u32,
        index: ValueId,
    ) -> Result<(), String> {
        self.local_address(place)?;
        self.code.extend([
            Instruction::Load(SCRATCH, SCRATCH),
            Instruction::Mov(RIGHT_SCRATCH, Value(index)),
        ]);
        if stride != 1 {
            self.code.extend([
                Instruction::Imm(AUXILIARY, u64::from(stride)),
                Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
            ]);
        }
        self.code.push(Instruction::Add(SCRATCH, RIGHT_SCRATCH));
        Ok(())
    }

    pub(super) fn element_view_read(
        &mut self,
        place: PlaceId,
        index: ValueId,
        scalar_type: ClosedScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        let view = self.element_view_layout(place)?;
        let (Some(element_width), Some(element_scalar)) = (view.element_width, view.element_scalar)
        else {
            return Err("Alpha scalar element view read on non-scalar view".into());
        };
        if scalar_type != element_scalar {
            return Err("Alpha element view read scalar mismatch".into());
        }
        self.element_view_element_address(place, view.stride, index)?;
        self.load_le_bytes(destination, element_width, element_scalar)
    }

    pub(super) fn element_view_write(
        &mut self,
        place: PlaceId,
        index: ValueId,
        value: ValueId,
    ) -> Result<(), String> {
        let view = self.element_view_layout(place)?;
        if !view.writable {
            return Err("Alpha cannot write to a shared element view".into());
        }
        let (Some(element_width), Some(element_scalar)) = (view.element_width, view.element_scalar)
        else {
            return Err("Alpha scalar element view write on non-scalar view".into());
        };
        let value_type = self
            .value_types
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|position| self.value_types[position].1);
        if value_type != Some(element_scalar) {
            return Err("Alpha element view write scalar mismatch".into());
        }
        self.element_view_element_address(place, view.stride, index)?;
        self.store_value_le_bytes(value, element_width)
    }

    pub(super) fn element_view_element_type(
        &self,
        place: PlaceId,
    ) -> Result<StructuralTypeId, String> {
        let view_type = self.place_type(place)?;
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha projected element view")?;
        let decl = resolver
            .declaration(view_type)
            .map_err(|error| format!("unknown Alpha element view type {view_type:?}: {error:?}"))?;
        let StructuralTypeShape::ElementView { element, .. } = decl.shape else {
            return Err(format!("expected Alpha element view type for {place:?}"));
        };
        Ok(element)
    }

    pub(super) fn element_view_projected_read(
        &mut self,
        place: PlaceId,
        index: ValueId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        scalar_type: ClosedScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        let view = self.element_view_layout(place)?;
        let elem_type = self.element_view_element_type(place)?;
        self.element_view_element_address(place, view.stride, index)?;
        let projected = self.resolve_path_from_address(elem_type, path, indices)?;
        if projected.leaf_scalar != Some(scalar_type) {
            return Err("Alpha projected element view read scalar mismatch".into());
        }
        let width = u8::try_from(projected.leaf_byte_size)
            .ok()
            .filter(|width| matches!(width, 1 | 2 | 4 | 8 | 16))
            .ok_or("unsupported Alpha projected element view read width")?;
        self.load_le_bytes(destination, width, scalar_type)
    }

    pub(super) fn element_view_projected_write(
        &mut self,
        place: PlaceId,
        index: ValueId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        value: ValueId,
    ) -> Result<(), String> {
        let view = self.element_view_layout(place)?;
        if !view.writable {
            return Err("Alpha cannot write to a shared element view".into());
        }
        let elem_type = self.element_view_element_type(place)?;
        self.element_view_element_address(place, view.stride, index)?;
        let projected = self.resolve_path_from_address(elem_type, path, indices)?;
        let value_type = self
            .value_types
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|position| self.value_types[position].1);
        if value_type != projected.leaf_scalar {
            return Err("Alpha projected element view write scalar mismatch".into());
        }
        let width = u8::try_from(projected.leaf_byte_size)
            .ok()
            .filter(|width| matches!(width, 1 | 2 | 4 | 8 | 16))
            .ok_or("unsupported Alpha projected element view write width")?;
        self.store_value_le_bytes(value, width)
    }

    pub(super) fn resolve_element_view_target(
        &mut self,
        argument: &terminal_psi::StructuralArgument,
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(LocalElementView, StructuralTypeId), String> {
        let projected = self.resolve_local_path(argument.place, &argument.path, indices)?;
        let view_ty = projected
            .leaf_type
            .ok_or("Alpha projected element view target is not structural")?;
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha projected element view")?;
        let decl = resolver
            .declaration(view_ty)
            .map_err(|error| format!("unknown Alpha element view type {view_ty:?}: {error:?}"))?;
        let StructuralTypeShape::ElementView { element, .. } = decl.shape else {
            return Err(format!(
                "Alpha projected target {view_ty:?} is not an element view"
            ));
        };
        let view =
            resolve_local_element_view_with_access(resolver, view_ty, Some(argument.access))?;
        Ok((view, element))
    }

    pub(super) fn projected_element_view_fixed_array(
        &mut self,
        destination: PlaceId,
        source: &terminal_psi::StructuralArgument,
        indices: &[LegalizedRuntimeIndexOperand],
        length: ValueId,
    ) -> Result<(), String> {
        if let Some(access) = self.destination_reference_access(destination) {
            if access == StructuralAccess::MutableBorrow
                && (source.access == StructuralAccess::SharedBorrow
                    || self
                        .readonly_param_places
                        .binary_search(&source.place)
                        .is_ok())
            {
                return Err(
                    "Alpha cannot derive a mutable fixed-array window from a shared borrow".into(),
                );
            }
            let projected = self.resolve_local_path(source.place, &source.path, indices)?;
            let src_ty = projected
                .leaf_type
                .ok_or("Alpha projected fixed-array window source is not structural")?;
            self.emit_backing_pointer_from_scratch(src_ty)?;
            self.code.push(Instruction::Mov(TEMP1, SCRATCH));
            self.local_address(destination)?;
            self.code.push(Instruction::Store(SCRATCH, TEMP1));
            return Ok(());
        }
        let view = self.element_view_layout(destination)?;
        if view.writable
            && (source.access == StructuralAccess::SharedBorrow
                || self
                    .readonly_param_places
                    .binary_search(&source.place)
                    .is_ok())
        {
            return Err("Alpha cannot derive a mutable element view from a shared borrow".into());
        }
        let projected = self.resolve_local_path(source.place, &source.path, indices)?;
        let arr_ty = projected
            .leaf_type
            .ok_or("Alpha projected fixed array view source is not structural")?;
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha projected fixed array view")?;
        let layout = resolve_structural_array_layout(resolver, arr_ty)?;
        if layout.stride != view.stride {
            return Err("Alpha projected fixed array element view stride mismatch".into());
        }
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, Value(length)),
        ]);
        Ok(())
    }

    pub(super) fn projected_element_view_subslice(
        &mut self,
        destination: PlaceId,
        source: &terminal_psi::StructuralArgument,
        indices: &[LegalizedRuntimeIndexOperand],
        start: ValueId,
        end: ValueId,
    ) -> Result<(), String> {
        let dst_view = self.element_view_layout(destination)?;
        if dst_view.writable
            && (source.access == StructuralAccess::SharedBorrow
                || self
                    .readonly_param_places
                    .binary_search(&source.place)
                    .is_ok())
        {
            return Err("Alpha cannot derive a mutable element view from a shared borrow".into());
        }
        let (src_view, _) = self.resolve_element_view_target(source, indices)?;
        if dst_view.stride != src_view.stride
            || dst_view.element_width != src_view.element_width
            || dst_view.element_scalar != src_view.element_scalar
        {
            return Err("Alpha projected element view subslice geometry mismatch".into());
        }
        if dst_view.writable && !src_view.writable {
            return Err("Alpha cannot derive a mutable element view from a shared view".into());
        }
        self.code.extend([
            Instruction::Load(TEMP1, SCRATCH),
            Instruction::Mov(RIGHT_SCRATCH, Value(start)),
        ]);
        if src_view.stride != 1 {
            self.code.extend([
                Instruction::Imm(AUXILIARY, u64::from(src_view.stride)),
                Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
            ]);
        }
        self.code.extend([
            Instruction::Add(TEMP1, RIGHT_SCRATCH),
            Instruction::Mov(TEMP2, Value(end)),
            Instruction::Sub(TEMP2, Value(start)),
        ]);
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP2),
        ]);
        Ok(())
    }

    pub(super) fn projected_element_view_length(
        &mut self,
        source: &terminal_psi::StructuralArgument,
        indices: &[LegalizedRuntimeIndexOperand],
        length_byte_offset: u32,
        destination: ValueId,
    ) -> Result<(), String> {
        let _ = self.resolve_element_view_target(source, indices)?;
        if length_byte_offset != 8 {
            return Err("Alpha projected element view length offset mismatch".into());
        }
        self.code.extend([
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(destination), SCRATCH),
        ]);
        Ok(())
    }

    pub(super) fn projected_element_view_read(
        &mut self,
        source: &terminal_psi::StructuralArgument,
        index: ValueId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        scalar_type: ClosedScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        // `indices` concatenates runtime indices for locating the view field
        // itself followed by any runtime indices inside the indexed element.
        let src_runtime_count = source
            .path
            .iter()
            .filter(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
            .count();
        if src_runtime_count > indices.len() {
            return Err("Alpha projected element view read missing runtime index".into());
        }
        let (view, elem_type) =
            self.resolve_element_view_target(source, &indices[..src_runtime_count])?;
        self.code.extend([
            Instruction::Load(SCRATCH, SCRATCH),
            Instruction::Mov(RIGHT_SCRATCH, Value(index)),
        ]);
        if view.stride != 1 {
            self.code.extend([
                Instruction::Imm(AUXILIARY, u64::from(view.stride)),
                Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
            ]);
        }
        self.code.push(Instruction::Add(SCRATCH, RIGHT_SCRATCH));
        let elem_indices = &indices[src_runtime_count..];
        if path.is_empty() && elem_indices.is_empty() {
            let (Some(width), Some(element_scalar)) = (view.element_width, view.element_scalar)
            else {
                return Err("Alpha projected scalar element view read on non-scalar view".into());
            };
            if scalar_type != element_scalar {
                return Err("Alpha projected element view read scalar mismatch".into());
            }
            self.load_le_bytes(destination, width, element_scalar)
        } else {
            let projected = self.resolve_path_from_address(elem_type, path, elem_indices)?;
            if projected.leaf_scalar != Some(scalar_type) {
                return Err("Alpha projected element view read scalar mismatch".into());
            }
            let width = u8::try_from(projected.leaf_byte_size)
                .ok()
                .filter(|width| matches!(width, 1 | 2 | 4 | 8 | 16))
                .ok_or("unsupported Alpha projected element view read width")?;
            self.load_le_bytes(destination, width, scalar_type)
        }
    }

    pub(super) fn projected_element_view_write(
        &mut self,
        destination: &terminal_psi::StructuralArgument,
        index: ValueId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        value: ValueId,
    ) -> Result<(), String> {
        if destination.access == StructuralAccess::SharedBorrow
            || self
                .readonly_param_places
                .binary_search(&destination.place)
                .is_ok()
        {
            return Err("Alpha cannot write to a shared element view field".into());
        }
        let dst_runtime_count = destination
            .path
            .iter()
            .filter(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. }))
            .count();
        if dst_runtime_count > indices.len() {
            return Err("Alpha projected element view write missing runtime index".into());
        }
        let (view, elem_type) =
            self.resolve_element_view_target(destination, &indices[..dst_runtime_count])?;
        if !view.writable {
            return Err("Alpha cannot write to a shared element view field".into());
        }
        self.code.extend([
            Instruction::Load(SCRATCH, SCRATCH),
            Instruction::Mov(RIGHT_SCRATCH, Value(index)),
        ]);
        if view.stride != 1 {
            self.code.extend([
                Instruction::Imm(AUXILIARY, u64::from(view.stride)),
                Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
            ]);
        }
        self.code.push(Instruction::Add(SCRATCH, RIGHT_SCRATCH));
        let elem_indices = &indices[dst_runtime_count..];
        let value_type = self
            .value_types
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|position| self.value_types[position].1);
        if path.is_empty() && elem_indices.is_empty() {
            let (Some(width), Some(element_scalar)) = (view.element_width, view.element_scalar)
            else {
                return Err("Alpha projected scalar element view write on non-scalar view".into());
            };
            if value_type != Some(element_scalar) {
                return Err("Alpha projected element view write scalar mismatch".into());
            }
            self.store_value_le_bytes(value, width)
        } else {
            let projected = self.resolve_path_from_address(elem_type, path, elem_indices)?;
            if value_type != projected.leaf_scalar {
                return Err("Alpha projected element view write scalar mismatch".into());
            }
            let width = u8::try_from(projected.leaf_byte_size)
                .ok()
                .filter(|width| matches!(width, 1 | 2 | 4 | 8 | 16))
                .ok_or("unsupported Alpha projected element view write width")?;
            self.store_value_le_bytes(value, width)
        }
    }
}
