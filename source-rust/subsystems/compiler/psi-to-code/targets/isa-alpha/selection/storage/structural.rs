// Lowers local frame-slot addressing, projected structural paths, scalar
// arrays, record/sum field access, and tagged/zero-sentinel case dispatch for
// Alpha selection.

use super::*;

fn resolve_container_field(
    resolver: &StructuralLayoutResolver<'_>,
    ty: StructuralTypeId,
    case: Option<StructuralCaseId>,
    matches: impl Fn(&terminal_psi::StructuralFieldDeclaration) -> bool,
) -> Result<layout::ResolvedField, String> {
    let declaration = resolver
        .declaration(ty)
        .map_err(|error| format!("unknown Alpha container type {ty:?}: {error:?}"))?;
    if declaration.shape.sum_members().is_some() {
        resolve_sum_field(resolver, ty, case, matches)
    } else if case.is_some() {
        Err("Alpha case-qualified field on non-sum container".into())
    } else {
        resolve_record_field(resolver, ty, matches)
    }
}

fn push_scratch_offset(code: &mut Vec<Instruction>, offset: u32) {
    code.extend([
        Instruction::Imm(RIGHT_SCRATCH, u64::from(offset)),
        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
    ]);
}

fn u8_closed_scalar() -> ClosedScalarType {
    ClosedScalarType::try_from(semantic_vocabulary::ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
    ))
    .expect("u8 is a closed scalar")
}

enum IndexedContainer {
    Element {
        element: StructuralTypeId,
        stride: u32,
        element_byte_size: u32,
        extent: Option<u64>,
        is_view: bool,
        inline_data_offset: u32,
    },
    Byte {
        extent: Option<u64>,
        is_view: bool,
        inline_data_offset: u32,
    },
}

fn resolve_byte_sequence_container(carrier: ByteSequenceCarrier) -> IndexedContainer {
    match carrier {
        ByteSequenceCarrier::BoundedOwned { capacity } => IndexedContainer::Byte {
            extent: Some(capacity),
            is_view: false,
            inline_data_offset: WORD_BYTES as u32,
        },
        ByteSequenceCarrier::BoundedView { capacity, .. } => IndexedContainer::Byte {
            extent: Some(capacity),
            is_view: true,
            inline_data_offset: 0,
        },
        ByteSequenceCarrier::BorrowedView { .. } => IndexedContainer::Byte {
            extent: None,
            is_view: true,
            inline_data_offset: 0,
        },
    }
}

fn resolve_indexed_container(
    resolver: &StructuralLayoutResolver<'_>,
    native_geometry: Option<&NativeGeometry<'_>>,
    current_type: Option<StructuralTypeId>,
    leaf_byte_carrier: Option<ByteSequenceCarrier>,
    segment_name: &str,
    require_fixed_extent: bool,
) -> Result<IndexedContainer, String> {
    let Some(ty) = current_type else {
        return match leaf_byte_carrier {
            Some(carrier) => Ok(resolve_byte_sequence_container(carrier)),
            None => Err("Alpha path continues past a scalar leaf".into()),
        };
    };
    let decl = resolver
        .declaration(ty)
        .map_err(|error| format!("unknown Alpha array type {ty:?}: {error:?}"))?;
    let (element, extent, is_view, inline_data_offset) = match decl.shape {
        StructuralTypeShape::FixedArray { element, length } => {
            let extent = if require_fixed_extent {
                Some(
                    length
                        .literal()
                        .ok_or("unclosed Alpha fixed array extent in path")?,
                )
            } else {
                length.literal()
            };
            (element, extent, false, 0)
        }
        StructuralTypeShape::ElementView { element, access } => {
            if access.is_none()
                && let Some(geometry) = native_geometry
                && let Ok(layout) = geometry.owned_sequence(ty)
            {
                (
                    element,
                    Some(layout.capacity),
                    false,
                    layout.elements_offset,
                )
            } else {
                (element, None, true, 0)
            }
        }
        StructuralTypeShape::ByteSequence(carrier) => {
            return Ok(resolve_byte_sequence_container(carrier));
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {
            return Err(format!("Alpha {segment_name} on non-array type {ty:?}"));
        }
    };
    let elem_shape = resolver
        .shape(element)
        .map_err(|error| format!("invalid Alpha array element shape: {error:?}"))?;
    let stride = calling_conventions::terminal_layout::checked_align_up_u32(
        elem_shape.byte_size,
        u32::from(elem_shape.alignment),
    )
    .ok_or("Alpha array stride overflow")?;
    Ok(IndexedContainer::Element {
        element,
        stride,
        element_byte_size: elem_shape.byte_size,
        extent,
        is_view,
        inline_data_offset,
    })
}

fn resolved_type_byte_size(
    resolver: &StructuralLayoutResolver<'_>,
    ty: StructuralTypeId,
    label: &str,
) -> Result<u32, String> {
    if let Ok(shape) = resolver.shape(ty) {
        return Ok(shape.byte_size);
    }
    if resolver.declaration(ty).ok().is_some_and(|decl| {
        matches!(
            decl.shape,
            StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
        )
    }) {
        return Ok(16);
    }
    resolver
        .shape(ty)
        .map(|shape| shape.byte_size)
        .map_err(|error| format!("invalid Alpha {label} shape for {ty:?}: {error:?}"))
}

impl Selector<'_> {
    pub(super) fn raw_local_slot_address(&mut self, place: PlaceId) -> Result<(), String> {
        let index = self
            .place_meta(place)
            .and_then(|meta| meta.slot)
            .ok_or_else(|| {
                format!(
                    "unknown Alpha primitive local {place:?} in {:?}",
                    self.machine
                )
            })?;
        self.code.push(Instruction::LocalAddress(index));
        Ok(())
    }

    pub(super) fn local_address(&mut self, place: PlaceId) -> Result<(), String> {
        let meta = self.place_meta(place).copied();
        let slot = meta.and_then(|meta| meta.slot).ok_or_else(|| {
            format!(
                "unknown Alpha primitive local {place:?} in {:?}",
                self.machine
            )
        })?;
        self.code.push(Instruction::LocalAddress(slot));
        // Borrowed structural parameters store a pointer to the caller's
        // storage in their local slot, so one extra load reaches the value.
        if meta.is_some_and(|meta| meta.param_pointer) {
            self.code.push(Instruction::Load(SCRATCH, SCRATCH));
        }
        Ok(())
    }

    pub(super) fn place_type(&self, place: PlaceId) -> Result<StructuralTypeId, String> {
        self.place_meta(place)
            .and_then(|meta| meta.structural_type)
            .ok_or_else(|| format!("unknown Alpha structural place type {place:?}"))
    }

    pub(super) fn resolve_local_path(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<ProjectedPath, String> {
        let root_type = self.place_type(place)?;
        self.local_address(place)?;
        self.resolve_path_from_address(root_type, path, indices)
    }

    pub(super) fn resolve_path_from_address(
        &mut self,
        root_type: StructuralTypeId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<ProjectedPath, String> {
        let Some(resolver) = self.resolver.as_ref() else {
            return Err("missing structural contract for Alpha local path projection".into());
        };
        let mut current_type: Option<StructuralTypeId> = Some(root_type);
        let mut leaf_scalar: Option<ClosedScalarType> = None;
        let mut leaf_byte_carrier: Option<ByteSequenceCarrier> =
            resolver.declaration(root_type).ok().and_then(|decl| {
                let StructuralTypeShape::ByteSequence(carrier) = decl.shape else {
                    return None;
                };
                Some(carrier)
            });
        let mut leaf_byte_size = resolved_type_byte_size(resolver, root_type, "root")?;
        // Accumulate consecutive static offsets in `pending_static` and flush
        // them as one add before any dynamic index, pointer dereference, or
        // path end.
        let mut pending_static: u32 = 0;
        let mut total_static: u32 = 0;
        let mut has_dynamic = false;
        let mut active_case: Option<StructuralCaseId> = None;
        let mut runtime_cursor = 0usize;

        for segment in path {
            match segment {
                StructuralPathSegment::Case(case_id) => {
                    let ty = current_type.ok_or_else(|| {
                        if leaf_byte_carrier.is_some() {
                            "Alpha Case segment on byte sequence".to_owned()
                        } else {
                            "Alpha path continues past a scalar leaf".to_owned()
                        }
                    })?;
                    let decl = resolver
                        .declaration(ty)
                        .map_err(|error| format!("unknown Alpha sum type {ty:?}: {error:?}"))?;
                    if decl.shape.sum_members().is_none() {
                        return Err(format!("Alpha Case segment on non-sum type {ty:?}"));
                    }
                    if active_case.replace(*case_id).is_some() {
                        return Err("Alpha consecutive Case segments without Field".into());
                    }
                }
                StructuralPathSegment::Field(identity) => {
                    let ty = current_type.ok_or_else(|| {
                        if leaf_byte_carrier.is_some() {
                            "Alpha Field segment on byte sequence".to_owned()
                        } else {
                            "Alpha path continues past a scalar leaf".to_owned()
                        }
                    })?;
                    let resolved =
                        resolve_container_field(resolver, ty, active_case.take(), |field| {
                            field.identity == *identity
                        })?;
                    pending_static = pending_static
                        .checked_add(resolved.offset)
                        .ok_or("Alpha projected path static offset overflow")?;
                    total_static = total_static
                        .checked_add(resolved.offset)
                        .ok_or("Alpha projected path total offset overflow")?;
                    current_type = resolved.structural_type;
                    leaf_scalar = resolved.scalar_type;
                    leaf_byte_carrier = resolved.byte_carrier;
                    leaf_byte_size = resolved.byte_size;
                }
                StructuralPathSegment::FixedIndex(ordinal) => {
                    if active_case.is_some() {
                        return Err("Alpha Case segment followed by FixedIndex".into());
                    }
                    let container = resolve_indexed_container(
                        resolver,
                        self.native_geometry.as_ref(),
                        current_type,
                        leaf_byte_carrier,
                        "FixedIndex",
                        true,
                    )?;
                    let (stride, extent, is_view, inline_data_offset) = match container {
                        IndexedContainer::Element {
                            stride,
                            extent,
                            is_view,
                            inline_data_offset,
                            ..
                        } => (stride, extent, is_view, inline_data_offset),
                        IndexedContainer::Byte {
                            extent,
                            is_view,
                            inline_data_offset,
                        } => (1, extent, is_view, inline_data_offset),
                    };
                    if let Some(limit) = extent
                        && *ordinal >= limit
                    {
                        return Err("Alpha FixedIndex out of bounds".into());
                    }
                    let delta = u32::try_from(*ordinal)
                        .ok()
                        .and_then(|index| index.checked_mul(stride))
                        .ok_or("Alpha FixedIndex byte offset overflow")?;
                    if is_view {
                        if pending_static != 0 {
                            push_scratch_offset(&mut self.code, pending_static);
                        }
                        self.code.push(Instruction::Load(SCRATCH, SCRATCH));
                        has_dynamic = true;
                        pending_static = delta;
                    } else {
                        let step_offset = inline_data_offset
                            .checked_add(delta)
                            .ok_or("Alpha FixedIndex byte offset overflow")?;
                        pending_static = pending_static
                            .checked_add(step_offset)
                            .ok_or("Alpha projected path static offset overflow")?;
                        total_static = total_static
                            .checked_add(step_offset)
                            .ok_or("Alpha projected path total offset overflow")?;
                    }
                    match container {
                        IndexedContainer::Element {
                            element,
                            element_byte_size,
                            ..
                        } => {
                            current_type = Some(element);
                            leaf_scalar =
                                resolver.declaration(element).ok().and_then(|elem_decl| {
                                    let StructuralTypeShape::PrimitiveScalar(scalar) =
                                        elem_decl.shape
                                    else {
                                        return None;
                                    };
                                    ClosedScalarType::try_from(scalar).ok()
                                });
                            leaf_byte_carrier =
                                resolver.declaration(element).ok().and_then(|elem_decl| {
                                    let StructuralTypeShape::ByteSequence(carrier) =
                                        elem_decl.shape
                                    else {
                                        return None;
                                    };
                                    Some(carrier)
                                });
                            leaf_byte_size = element_byte_size;
                        }
                        IndexedContainer::Byte { .. } => {
                            current_type = None;
                            leaf_scalar = Some(u8_closed_scalar());
                            leaf_byte_carrier = None;
                            leaf_byte_size = 1;
                        }
                    }
                }
                StructuralPathSegment::RuntimeIndex { index, .. } => {
                    if active_case.is_some() {
                        return Err("Alpha Case segment followed by RuntimeIndex".into());
                    }
                    let Some(runtime) = indices.get(runtime_cursor) else {
                        return Err("Alpha RuntimeIndex missing legalized index operand".into());
                    };
                    runtime_cursor += 1;
                    if runtime.operand.value != *index {
                        return Err("Alpha RuntimeIndex operand mismatch".into());
                    }
                    let container = resolve_indexed_container(
                        resolver,
                        self.native_geometry.as_ref(),
                        current_type,
                        leaf_byte_carrier,
                        "RuntimeIndex",
                        false,
                    )?;
                    let (stride, is_view, inline_data_offset) = match container {
                        IndexedContainer::Element {
                            stride,
                            is_view,
                            inline_data_offset,
                            ..
                        } => (stride, is_view, inline_data_offset),
                        IndexedContainer::Byte {
                            is_view,
                            inline_data_offset,
                            ..
                        } => (1, is_view, inline_data_offset),
                    };
                    if runtime.stride != stride {
                        return Err("Alpha RuntimeIndex stride mismatch".into());
                    }
                    if is_view {
                        if pending_static != 0 {
                            push_scratch_offset(&mut self.code, pending_static);
                            pending_static = 0;
                        }
                        self.code.push(Instruction::Load(SCRATCH, SCRATCH));
                    } else {
                        pending_static = pending_static
                            .checked_add(inline_data_offset)
                            .ok_or("Alpha projected path static offset overflow")?;
                        if pending_static != 0 {
                            push_scratch_offset(&mut self.code, pending_static);
                            pending_static = 0;
                        }
                    }
                    self.code
                        .push(Instruction::Mov(RIGHT_SCRATCH, Value(*index)));
                    if runtime.stride != 1 {
                        self.code.extend([
                            Instruction::Imm(AUXILIARY, u64::from(runtime.stride)),
                            Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
                        ]);
                    }
                    self.code.push(Instruction::Add(SCRATCH, RIGHT_SCRATCH));
                    has_dynamic = true;
                    match container {
                        IndexedContainer::Element {
                            element,
                            element_byte_size,
                            ..
                        } => {
                            current_type = Some(element);
                            leaf_scalar =
                                resolver.declaration(element).ok().and_then(|elem_decl| {
                                    let StructuralTypeShape::PrimitiveScalar(scalar) =
                                        elem_decl.shape
                                    else {
                                        return None;
                                    };
                                    ClosedScalarType::try_from(scalar).ok()
                                });
                            leaf_byte_carrier =
                                resolver.declaration(element).ok().and_then(|elem_decl| {
                                    let StructuralTypeShape::ByteSequence(carrier) =
                                        elem_decl.shape
                                    else {
                                        return None;
                                    };
                                    Some(carrier)
                                });
                            leaf_byte_size = element_byte_size;
                        }
                        IndexedContainer::Byte { .. } => {
                            current_type = None;
                            leaf_scalar = Some(u8_closed_scalar());
                            leaf_byte_carrier = None;
                            leaf_byte_size = 1;
                        }
                    }
                }
                StructuralPathSegment::Referent => {
                    if active_case.is_some() {
                        return Err("Alpha Case segment followed by Referent".into());
                    }
                    let ty = current_type.ok_or_else(|| {
                        if leaf_byte_carrier.is_some() {
                            "Alpha Referent on byte sequence".to_owned()
                        } else {
                            "Alpha path continues past a scalar leaf".to_owned()
                        }
                    })?;
                    let decl = resolver.declaration(ty).map_err(|error| {
                        format!("unknown Alpha reference type {ty:?}: {error:?}")
                    })?;
                    let StructuralTypeShape::Reference { referent, .. } = decl.shape else {
                        return Err(format!("Alpha Referent on non-reference type {ty:?}"));
                    };
                    if pending_static != 0 {
                        push_scratch_offset(&mut self.code, pending_static);
                        pending_static = 0;
                    }
                    self.code.push(Instruction::Load(SCRATCH, SCRATCH));
                    has_dynamic = true;
                    current_type = Some(referent);
                    leaf_scalar = None;
                    leaf_byte_carrier = resolver.declaration(referent).ok().and_then(|ref_decl| {
                        let StructuralTypeShape::ByteSequence(carrier) = ref_decl.shape else {
                            return None;
                        };
                        Some(carrier)
                    });
                    leaf_byte_size = resolved_type_byte_size(resolver, referent, "referent")?;
                }
                other @ StructuralPathSegment::AllElements
                | other @ StructuralPathSegment::FixedRange { .. }
                | other @ StructuralPathSegment::RepresentationView { .. } => {
                    return Err(format!("unsupported Alpha path segment {other:?}"));
                }
            }
        }
        if active_case.is_some() {
            return Err("Alpha trailing Case segment without Field".into());
        }
        if runtime_cursor != indices.len() {
            return Err("Alpha unused runtime index operand in projected path".into());
        }
        if pending_static != 0 {
            push_scratch_offset(&mut self.code, pending_static);
        }
        if leaf_scalar.is_none()
            && let Some(ty) = current_type
            && let Ok(decl) = resolver.declaration(ty)
        {
            let scalar = match decl.shape {
                StructuralTypeShape::PrimitiveScalar(scalar) => Some(scalar),
                StructuralTypeShape::AtomicCell(cell) => Some(cell.scalar_type()),
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::TypeParameter => None,
            };
            if let Some(scalar) = scalar
                && let Ok(closed) = ClosedScalarType::try_from(scalar)
            {
                leaf_scalar = Some(closed);
            }
        }
        Ok(ProjectedPath {
            leaf_type: current_type,
            leaf_scalar,
            leaf_byte_carrier,
            leaf_byte_size,
            static_offset: (!has_dynamic).then_some(total_static),
        })
    }

    pub(super) fn read_local_projected_scalar(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        storage_scalar: semantic_vocabulary::ScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        if self.resolver.is_none() {
            return self.read_local_scalar_array(place, path, indices, destination);
        }
        let projected = self.resolve_local_path(place, path, indices)?;
        let closed = projected
            .leaf_scalar
            .ok_or_else(|| format!("Alpha projected scalar read landed on non-scalar {place:?}"))?;
        if closed.as_checking() != storage_scalar {
            return Err("Alpha projected scalar read storage type mismatch".into());
        }
        let width = u8::try_from(projected.leaf_byte_size)
            .ok()
            .filter(|width| matches!(width, 1 | 2 | 4 | 8 | 16))
            .ok_or("unsupported Alpha projected scalar read width")?;
        self.load_le_bytes(destination, width, closed)
    }

    pub(super) fn store_local_projected_scalar(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        value: ValueId,
        byte_offset: u32,
        byte_size: u8,
    ) -> Result<(), String> {
        if self.resolver.is_none() {
            return self.store_local_scalar_array(
                place,
                path,
                indices,
                value,
                byte_offset,
                byte_size,
            );
        }
        let projected = self.resolve_local_path(place, path, indices)?;
        if projected.leaf_scalar.is_none()
            || projected.leaf_byte_size != u32::from(byte_size)
            || !matches!(byte_size, 1 | 2 | 4 | 8 | 16)
        {
            return Err("Alpha projected scalar store geometry mismatch".into());
        }
        if let Some(static_offset) = projected.static_offset
            && static_offset != byte_offset
        {
            return Err("Alpha projected scalar store offset mismatch".into());
        }
        self.store_value_le_bytes(value, byte_size)
    }

    pub(super) fn array_storage(&self, place: PlaceId) -> Result<ScalarArrayStorage, String> {
        self.place_meta(place)
            .and_then(|meta| meta.array_local)
            .ok_or_else(|| format!("unsupported Alpha non-local scalar array {place:?}"))
    }

    pub(super) fn establish_scalar_array(
        &mut self,
        place: PlaceId,
        elements: &[ValueId],
        storage: ScalarArrayStorage,
    ) -> Result<(), String> {
        for (ordinal, &element) in elements.iter().enumerate() {
            let (offset, width) = storage
                .element_offset(ordinal)
                .ok_or("Alpha scalar array initializer element out of bounds")?;
            self.local_address(place)?;
            if offset != 0 {
                push_scratch_offset(&mut self.code, offset);
            }
            self.store_value_le_bytes(element, width)?;
        }
        Ok(())
    }

    pub(super) fn array_element_address(
        &mut self,
        place: PlaceId,
        storage: ScalarArrayStorage,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(u32, u8), String> {
        self.local_address(place)?;
        match path {
            [StructuralPathSegment::FixedIndex(ordinal)] if indices.is_empty() => {
                let ordinal = usize::try_from(*ordinal)
                    .map_err(|_| "Alpha array fixed index exceeds addressable range")?;
                let (offset, width) = storage
                    .element_offset(ordinal)
                    .ok_or("Alpha array fixed index out of bounds")?;
                if offset != 0 {
                    push_scratch_offset(&mut self.code, offset);
                }
                Ok((offset, width))
            }
            [StructuralPathSegment::RuntimeIndex { index, .. }] => {
                let [runtime] = indices else {
                    return Err("Alpha runtime array access requires one index operand".into());
                };
                if runtime.operand.value != *index {
                    return Err("Alpha runtime array index operand mismatch".into());
                }
                let (_, width) = storage
                    .element_offset(0)
                    .ok_or("Alpha runtime array access on empty scalar array")?;
                if let Some(expected_stride) = storage.element_byte_offset(1) {
                    if runtime.stride != expected_stride {
                        return Err("Alpha runtime array stride mismatch".into());
                    }
                } else if runtime.stride < u32::from(width) {
                    return Err("Alpha runtime array stride narrower than element".into());
                }
                self.code
                    .push(Instruction::Mov(RIGHT_SCRATCH, Value(*index)));
                if runtime.stride != 1 {
                    self.code.extend([
                        Instruction::Imm(AUXILIARY, u64::from(runtime.stride)),
                        Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
                    ]);
                }
                self.code.push(Instruction::Add(SCRATCH, RIGHT_SCRATCH));
                Ok((0, width))
            }
            _ => Err(format!("unsupported Alpha array access path: {path:?}")),
        }
    }

    pub(super) fn read_local_scalar_array(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        destination: ValueId,
    ) -> Result<(), String> {
        let storage = self.array_storage(place)?;
        let (_, width) = self.array_element_address(place, storage, path, indices)?;
        self.load_le_bytes(destination, width, storage.element())
    }

    pub(super) fn store_local_scalar_array(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        value: ValueId,
        byte_offset: u32,
        byte_size: u8,
    ) -> Result<(), String> {
        let storage = self.array_storage(place)?;
        let (resolved_offset, resolved_width) =
            self.array_element_address(place, storage, path, indices)?;
        if resolved_offset != byte_offset || resolved_width != byte_size {
            return Err("Alpha scalar array store geometry mismatch".into());
        }
        self.store_value_le_bytes(value, byte_size)
    }

    pub(super) fn field_layout(
        &self,
        place: PlaceId,
        case: Option<StructuralCaseId>,
        field: StructuralFieldId,
    ) -> Result<FieldLayout, String> {
        self.record_fields
            .binary_search_by_key(&(place, case, field), |&(key, _)| key)
            .map(|position| self.record_fields[position].1)
            .map_err(|_| {
                format!("unsupported Alpha local structural field ({place:?}, {case:?}, {field:?})")
            })
    }

    pub(super) fn sum_case_ordinal(
        &self,
        place: PlaceId,
        case: StructuralCaseId,
    ) -> Result<usize, String> {
        self.sum_cases
            .binary_search_by_key(&(place, case), |&(key, _)| key)
            .map(|position| self.sum_cases[position].1)
            .map_err(|_| format!("unknown Alpha local sum case ({place:?}, {case:?})"))
    }

    pub(super) fn establish_fields(
        &mut self,
        place: PlaceId,
        case: Option<StructuralCaseId>,
        fields: &[RecordFieldInitializer],
    ) -> Result<(), String> {
        for init in fields {
            let layout = match &init.value {
                RecordFieldValue::Uninitialized => continue,
                RecordFieldValue::Scalar { .. }
                | RecordFieldValue::PendingScalar { .. }
                | RecordFieldValue::Structural(_) => self
                    .field_layout(place, case, init.field)
                    .or_else(|error| {
                        if case.is_some() {
                            self.field_layout(place, None, init.field)
                        } else {
                            Err(error)
                        }
                    })?,
            };
            match &init.value {
                RecordFieldValue::Uninitialized => continue,
                RecordFieldValue::Scalar { value, .. }
                | RecordFieldValue::PendingScalar { value } => {
                    if layout.scalar_type.is_none() {
                        return Err(format!(
                            "Alpha scalar initializer for non-scalar field {:?}",
                            init.field
                        ));
                    }
                    let width = u8::try_from(layout.byte_size)
                        .map_err(|_| "Alpha scalar field width exceeds 8 bytes")?;
                    self.local_address(place)?;
                    if layout.offset != 0 {
                        push_scratch_offset(&mut self.code, layout.offset);
                    }
                    self.store_value_le_bytes(*value, width)?;
                }
                RecordFieldValue::Structural(arg) => {
                    self.copy_projected_into_local(
                        place,
                        layout.offset,
                        arg.place,
                        &arg.path,
                        layout.byte_size,
                    )?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn copy_projected_into_local(
        &mut self,
        destination_place: PlaceId,
        destination_offset: u32,
        source_place: PlaceId,
        source_path: &[StructuralPathSegment],
        byte_size: u32,
    ) -> Result<(), String> {
        if source_path.is_empty() {
            return self.copy_local_bytes(
                destination_place,
                destination_offset,
                source_place,
                0,
                byte_size,
            );
        }
        let projected = self.resolve_local_path(source_place, source_path, &[])?;
        if projected.leaf_byte_size != byte_size {
            return Err(format!(
                "Alpha projected structural initializer width mismatch: expected {byte_size}, got {}",
                projected.leaf_byte_size
            ));
        }
        self.code.push(Instruction::Mov(TEMP2, SCRATCH));
        self.local_address(destination_place)?;
        if destination_offset != 0 {
            push_scratch_offset(&mut self.code, destination_offset);
        }
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.emit_copy_ptr_bytes(byte_size);
        Ok(())
    }

    pub(super) fn establish_case(
        &mut self,
        place: PlaceId,
        result_case: StructuralCaseId,
        fields: &[RecordFieldInitializer],
        layout: &ConventionalSumLayout,
    ) -> Result<(), String> {
        self.zero_local_words(place, layout.shape.byte_size)?;
        let ordinal = self.sum_case_ordinal(place, result_case)?;
        match layout.discriminant {
            SumDiscriminantEncoding::Tagged => {
                let selector = layout
                    .case_selector(ordinal)
                    .ok_or("Alpha sum case selector out of range")?;
                let tag_width = u8::try_from(layout.tag_shape.byte_size)
                    .map_err(|_| "Alpha sum tag width exceeds 8 bytes")?;
                if !matches!(tag_width, 1 | 2 | 4 | 8) {
                    return Err(format!("unsupported Alpha sum tag width {tag_width}"));
                }
                self.local_address(place)?;
                if layout.tag_byte_offset != 0 {
                    push_scratch_offset(&mut self.code, layout.tag_byte_offset);
                }
                self.code.push(Instruction::Imm(TEMP5, selector));
                self.store_le_bytes(TEMP5, tag_width)?;
            }
            SumDiscriminantEncoding::ZeroSentinel => {
                if ordinal > 1 {
                    return Err("Alpha ZeroSentinel sum case ordinal exceeds 1".into());
                }
            }
        }
        self.establish_fields(place, Some(result_case), fields)
    }

    pub(super) fn emit_scale_runtime_index_into_scratch(
        &mut self,
        index: &LegalizedRuntimeIndexOperand,
    ) {
        self.code
            .push(Instruction::Mov(RIGHT_SCRATCH, Value(index.operand.value)));
        if index.stride != 1 {
            self.code.extend([
                Instruction::Imm(AUXILIARY, u64::from(index.stride)),
                Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
            ]);
        }
        self.code.push(Instruction::Add(SCRATCH, RIGHT_SCRATCH));
    }

    pub(super) fn emit_case_base_address(
        &mut self,
        place: PlaceId,
        pointer_slots: &[target_vocabulary::TargetCasePointerSlot],
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(), String> {
        self.local_address(place)?;
        let mut leaf_index = 0usize;
        for slot in pointer_slots {
            if slot.scalar_descriptor {
                return Err("Alpha case projection cannot dereference scalar descriptor".into());
            }
            let start = usize::try_from(slot.index_start)
                .map_err(|_| "Alpha case pointer slot start overflows usize")?;
            let end = usize::try_from(slot.index_end)
                .map_err(|_| "Alpha case pointer slot end overflows usize")?;
            if start != leaf_index || start > end || end > indices.len() {
                return Err("Alpha case pointer slot index range is invalid".into());
            }
            for index in &indices[start..end] {
                self.emit_scale_runtime_index_into_scratch(index);
            }
            if slot.byte_offset != 0 {
                push_scratch_offset(&mut self.code, slot.byte_offset);
            }
            self.code.push(Instruction::Load(SCRATCH, SCRATCH));
            leaf_index = end;
        }
        for index in &indices[leaf_index..] {
            self.emit_scale_runtime_index_into_scratch(index);
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn case_membership(
        &mut self,
        place: PlaceId,
        case_tag: u64,
        tag_byte_offset: u32,
        tag_byte_size: u8,
        discriminant: SumDiscriminantEncoding,
        destination: ValueId,
    ) -> Result<(), String> {
        self.case_membership_projected(
            place,
            &[],
            &[],
            case_tag,
            tag_byte_offset,
            tag_byte_size,
            discriminant,
            destination,
        )
    }

    pub(super) fn case_membership_projected(
        &mut self,
        place: PlaceId,
        pointer_slots: &[target_vocabulary::TargetCasePointerSlot],
        indices: &[LegalizedRuntimeIndexOperand],
        case_tag: u64,
        tag_byte_offset: u32,
        tag_byte_size: u8,
        discriminant: SumDiscriminantEncoding,
        destination: ValueId,
    ) -> Result<(), String> {
        if !matches!(tag_byte_size, 1 | 2 | 4 | 8) {
            return Err(format!("unsupported Alpha sum tag width {tag_byte_size}"));
        }
        self.emit_case_base_address(place, pointer_slots, indices)?;
        if tag_byte_offset != 0 {
            push_scratch_offset(&mut self.code, tag_byte_offset);
        }
        self.load_le_bytes_to(TEMP5, tag_byte_size, false)?;
        match discriminant {
            SumDiscriminantEncoding::Tagged => {
                let matched = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::Imm(RIGHT_SCRATCH, case_tag),
                    Instruction::JumpEqual(TEMP5, RIGHT_SCRATCH, matched),
                    Instruction::Jump(done),
                    Instruction::Label(matched),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
            SumDiscriminantEncoding::ZeroSentinel => match case_tag {
                0 => {
                    let matched = self.label();
                    let done = self.label();
                    self.code.extend([
                        Instruction::Imm(SCRATCH, 0),
                        Instruction::JumpZero(TEMP5, matched),
                        Instruction::Jump(done),
                        Instruction::Label(matched),
                        Instruction::Imm(SCRATCH, 1),
                        Instruction::Label(done),
                        Instruction::Mov(Value(destination), SCRATCH),
                    ]);
                    Ok(())
                }
                1 => {
                    let not_matched = self.label();
                    let done = self.label();
                    self.code.extend([
                        Instruction::Imm(SCRATCH, 1),
                        Instruction::JumpZero(TEMP5, not_matched),
                        Instruction::Jump(done),
                        Instruction::Label(not_matched),
                        Instruction::Imm(SCRATCH, 0),
                        Instruction::Label(done),
                        Instruction::Mov(Value(destination), SCRATCH),
                    ]);
                    Ok(())
                }
                _ => Err("Alpha ZeroSentinel case_tag must be 0 or 1".into()),
            },
        }
    }

    pub(super) fn structural_case_terminator(
        &mut self,
        place: PlaceId,
        pointer_slots: &[target_vocabulary::TargetCasePointerSlot],
        indices: &[LegalizedRuntimeIndexOperand],
        byte_offset: u32,
        layout: &ConventionalSumLayout,
        cases: &[LegalizedStructuralCaseSuccessor],
    ) -> Result<(), String> {
        let mut branches = Vec::with_capacity(cases.len());
        for case in cases {
            let payloads = case
                .payloads
                .iter()
                .map(|payload| CasePayloadLoad {
                    field_byte_offset: payload.field_byte_offset,
                    destination: payload.parameter.value,
                    scalar_type: payload.parameter.scalar_type,
                })
                .collect();
            branches.push(CaseBranch {
                target: case.target,
                case_tag: case.case_tag,
                payloads,
                structural_bindings: &case.structural_bindings,
                cleanup_calls: &case.cleanup_calls,
            });
        }
        self.emit_case_dispatch_projected(
            place,
            pointer_slots,
            indices,
            byte_offset,
            layout,
            &branches,
        )
    }

    #[cfg(test)]
    pub(super) fn emit_case_dispatch(
        &mut self,
        place: PlaceId,
        byte_offset: u32,
        layout: &ConventionalSumLayout,
        branches: &[CaseBranch<'_>],
    ) -> Result<(), String> {
        self.emit_case_dispatch_projected(place, &[], &[], byte_offset, layout, branches)
    }

    pub(super) fn emit_case_dispatch_projected(
        &mut self,
        place: PlaceId,
        pointer_slots: &[target_vocabulary::TargetCasePointerSlot],
        indices: &[LegalizedRuntimeIndexOperand],
        byte_offset: u32,
        layout: &ConventionalSumLayout,
        branches: &[CaseBranch<'_>],
    ) -> Result<(), String> {
        let tag_width = u8::try_from(layout.tag_shape.byte_size)
            .map_err(|_| "Alpha sum tag width exceeds 8 bytes")?;
        if !matches!(tag_width, 1 | 2 | 4 | 8) {
            return Err(format!("unsupported Alpha sum tag width {tag_width}"));
        }
        let tag_offset = byte_offset
            .checked_add(layout.tag_byte_offset)
            .ok_or("Alpha sum tag offset overflow")?;
        self.emit_case_base_address(place, pointer_slots, indices)?;
        if tag_offset != 0 {
            push_scratch_offset(&mut self.code, tag_offset);
        }
        self.load_le_bytes_to(TEMP6, tag_width, false)?;
        let arm_labels: Vec<Label> = (0..branches.len()).map(|_| self.label()).collect();
        for (case, &arm_label) in branches.iter().zip(&arm_labels) {
            match layout.discriminant {
                SumDiscriminantEncoding::Tagged => {
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, case.case_tag),
                        Instruction::JumpEqual(TEMP6, RIGHT_SCRATCH, arm_label),
                    ]);
                }
                SumDiscriminantEncoding::ZeroSentinel => match case.case_tag {
                    0 => {
                        self.code.push(Instruction::JumpZero(TEMP6, arm_label));
                    }
                    1 => {
                        let skip = self.label();
                        self.code.extend([
                            Instruction::JumpZero(TEMP6, skip),
                            Instruction::Jump(arm_label),
                            Instruction::Label(skip),
                        ]);
                    }
                    _ => return Err("Alpha ZeroSentinel case_tag must be 0 or 1".into()),
                },
            }
        }
        self.code.push(Instruction::Trap);
        for (case, arm_label) in branches.iter().zip(arm_labels) {
            if case.payloads.len() > 256 - usize::from(FIRST_STAGING) {
                return Err("Alpha staging register bank exhausted".into());
            }
            self.code.push(Instruction::Label(arm_label));
            for (_, cleanup) in case.cleanup_calls {
                self.call(cleanup, None, None)?;
            }
            let mut writes = Vec::with_capacity(case.payloads.len());
            let mut narrow_staging_count = 0u8;
            for payload in &case.payloads {
                let shape = calling_conventions::terminal_layout::scalar_shape(
                    payload.scalar_type.as_checking(),
                )
                .map_err(|error| format!("invalid Alpha case payload scalar shape: {error:?}"))?;
                let width = u8::try_from(shape.byte_size)
                    .map_err(|_| "Alpha case payload exceeds 16 bytes")?;
                self.emit_case_base_address(place, pointer_slots, indices)?;
                if payload.field_byte_offset != 0 {
                    push_scratch_offset(&mut self.code, payload.field_byte_offset);
                }
                if width == 16 && self.is_wide_value(payload.destination) {
                    self.load_wide_from_scratch(payload.destination)?;
                } else {
                    let signed = matches!(
                        payload.scalar_type,
                        ClosedScalarType::Integer(integer)
                            if integer.as_checking().sign() == IntegerSign::Signed
                    );
                    let staging = Fixed(FIRST_STAGING + narrow_staging_count);
                    narrow_staging_count += 1;
                    self.load_le_bytes_to(staging, width, signed)?;
                    writes.push(Instruction::Mov(Value(payload.destination), staging));
                }
            }
            if !case.structural_bindings.is_empty() {
                self.emit_structural_bindings(case.structural_bindings, narrow_staging_count)?;
            }
            self.code.extend(writes);
            self.code
                .push(Instruction::Jump(Label::Block(self.machine, case.target)));
        }
        Ok(())
    }

    pub(super) fn read_local_field(
        &mut self,
        place: PlaceId,
        case: Option<StructuralCaseId>,
        field: StructuralFieldId,
        destination: ValueId,
    ) -> Result<(), String> {
        let layout = self.field_layout(place, case, field)?;
        let Some(scalar_type) = layout.scalar_type else {
            return Err(format!("Alpha scalar read on non-scalar field {field:?}"));
        };
        let width = u8::try_from(layout.byte_size)
            .map_err(|_| "Alpha scalar field width exceeds 8 bytes")?;
        self.local_address(place)?;
        if layout.offset != 0 {
            push_scratch_offset(&mut self.code, layout.offset);
        }
        self.load_le_bytes(destination, width, scalar_type)
    }

    pub(super) fn store_local_field(
        &mut self,
        place: PlaceId,
        field: StructuralFieldId,
        value: ValueId,
        byte_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        let layout = self.field_layout(place, None, field)?;
        if layout.scalar_type.is_none()
            || layout.offset != byte_offset
            || layout.byte_size != byte_size
        {
            return Err("Alpha local record field store geometry mismatch".into());
        }
        let width = u8::try_from(layout.byte_size)
            .map_err(|_| "Alpha scalar field width exceeds 8 bytes")?;
        self.local_address(place)?;
        if layout.offset != 0 {
            push_scratch_offset(&mut self.code, layout.offset);
        }
        self.store_value_le_bytes(value, width)
    }

    pub(super) fn store_local_structural_field(
        &mut self,
        destination: PlaceId,
        field: Option<StructuralFieldId>,
        value: PlaceId,
        byte_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        match field {
            None => {
                if byte_offset != 0 {
                    return Err("Alpha whole-local structural store requires zero offset".into());
                }
                self.copy_local_bytes(destination, 0, value, 0, byte_size)
            }
            Some(field_id) => {
                let layout = self.field_layout(destination, None, field_id)?;
                if layout.offset != byte_offset || layout.byte_size != byte_size {
                    return Err("Alpha local structural field store geometry mismatch".into());
                }
                self.copy_local_bytes(destination, byte_offset, value, 0, byte_size)
            }
        }
    }

    // In a field operation the terminal field ID lives outside the path.
    // Its case can be the last path segment (stores) or a read operand.
    // Whole-value projections still require every Case to have a Field.
    pub(super) fn resolve_local_field(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        case: Option<StructuralCaseId>,
        field: StructuralFieldId,
    ) -> Result<ProjectedPath, String> {
        let (prefix, case) = match path.split_last() {
            Some((StructuralPathSegment::Case(id), prefix)) => {
                if case.is_some() {
                    return Err("Alpha field has two case selectors".into());
                }
                (prefix, Some(*id))
            }
            _ => (path, case),
        };
        let container = self.resolve_local_path(place, prefix, indices)?;
        let value_type = container
            .leaf_type
            .ok_or("Alpha projected field requires a structural container")?;
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha projected field")?;
        let resolved =
            resolve_container_field(resolver, value_type, case, |member| member.id == field)?;
        let static_offset = container
            .static_offset
            .map(|base| {
                base.checked_add(resolved.offset)
                    .ok_or("Alpha projected field offset overflow")
            })
            .transpose()?;
        if resolved.offset != 0 {
            push_scratch_offset(&mut self.code, resolved.offset);
        }
        Ok(ProjectedPath {
            leaf_type: resolved.structural_type,
            leaf_scalar: resolved.scalar_type,
            leaf_byte_carrier: resolved.byte_carrier,
            leaf_byte_size: resolved.byte_size,
            static_offset,
        })
    }

    pub(super) fn read_projected_field(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        case: Option<StructuralCaseId>,
        field: StructuralFieldId,
        destination: ValueId,
    ) -> Result<(), String> {
        let projected = self.resolve_local_field(place, path, &[], case, field)?;
        let scalar_type = projected
            .leaf_scalar
            .ok_or_else(|| format!("Alpha scalar read on non-scalar field {field:?}"))?;
        let width = u8::try_from(projected.leaf_byte_size)
            .map_err(|_| "Alpha scalar field width exceeds 8 bytes")?;
        self.load_le_bytes(destination, width, scalar_type)
    }

    pub(super) fn store_projected_field(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        field: StructuralFieldId,
        value: ValueId,
        byte_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        let projected = self.resolve_local_field(place, path, indices, None, field)?;
        if projected.leaf_scalar.is_none() || projected.leaf_byte_size != byte_size {
            return Err("Alpha projected field store geometry mismatch".into());
        }
        if let Some(static_offset) = projected.static_offset
            && static_offset != byte_offset
        {
            return Err("Alpha projected field store offset mismatch".into());
        }
        let width =
            u8::try_from(byte_size).map_err(|_| "Alpha scalar field width exceeds 8 bytes")?;
        self.store_value_le_bytes(value, width)
    }

    pub(super) fn copy_projected_leaf(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        byte_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        let projected = self.resolve_local_path(source, path, indices)?;
        if projected.leaf_byte_size != byte_size {
            return Err("Alpha projected leaf copy size mismatch".into());
        }
        if let Some(static_offset) = projected.static_offset
            && static_offset != byte_offset
        {
            return Err("Alpha projected leaf copy offset mismatch".into());
        }
        if byte_size == 0 {
            return Ok(());
        }
        self.code.push(Instruction::Mov(TEMP2, SCRATCH));
        self.local_address(destination)?;
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.emit_copy_ptr_bytes(byte_size);
        Ok(())
    }

    pub(super) fn store_projected_structural_field(
        &mut self,
        destination: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        field: Option<StructuralFieldId>,
        value: PlaceId,
        byte_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        let projected = match field {
            Some(id) => self.resolve_local_field(destination, path, indices, None, id)?,
            None => self.resolve_local_path(destination, path, indices)?,
        };
        if projected.leaf_byte_size != byte_size {
            return Err("Alpha projected structural store size mismatch".into());
        }
        if let Some(static_offset) = projected.static_offset
            && static_offset != byte_offset
        {
            return Err("Alpha projected structural store offset mismatch".into());
        }
        if byte_size == 0 {
            return Ok(());
        }
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.local_address(value)?;
        self.code.push(Instruction::Mov(TEMP2, SCRATCH));
        self.emit_copy_ptr_bytes(byte_size);
        Ok(())
    }
}
