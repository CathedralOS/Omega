// Lowers RV64GC structural storage, records, sums/cases, arrays, references,
// byte sequences, element views, and projected path addressing.

use super::*;
use abstract_operations::StructuralCopyPath;
use calling_conventions::{ConventionalSumLayout, SumDiscriminantEncoding};
use legalized_operations::{
    LegalizedRuntimeIndexOperand, LegalizedStructuralBinding, LegalizedStructuralCaseSource,
    LegalizedStructuralCaseSuccessor,
};
use semantic_vocabulary::{CanonicalStructuralPathSegment, StructuralFieldId};
use terminal_psi::{
    ByteSequenceCarrier, ByteSequencePredicate, ElementViewRegion, RecordFieldInitializer,
    RecordFieldValue, StorageLocationQuery, StructuralFieldType, StructuralPathSegment,
    StructuralTypeShape, TerminalIdentityIndex, control_flow::ByteSequenceOperand,
};

const fn scalar_load_access(bits: u16, is_signed: bool) -> Access {
    match (bits, is_signed) {
        (1..=8, true) => Access::ByteSigned,
        (1..=8, false) => Access::Byte,
        (9..=16, true) => Access::HalfSigned,
        (9..=16, false) => Access::Half,
        (17..=32, true) => Access::WordSigned,
        (17..=32, false) => Access::Word,
        _ => Access::Double,
    }
}

const fn scalar_store_access(bits: u16) -> Access {
    match bits {
        1..=8 => Access::Byte,
        9..=16 => Access::Half,
        17..=32 => Access::Word,
        _ => Access::Double,
    }
}

const fn tag_access_for_bytes(byte_size: u32) -> Option<Access> {
    match byte_size {
        1 => Some(Access::Byte),
        2 => Some(Access::Half),
        4 => Some(Access::Word),
        8 => Some(Access::Double),
        _ => None,
    }
}

impl Selector<'_> {
    fn is_view_descriptor_type(&self, type_id: StructuralTypeId) -> bool {
        let Some(resolver) = &self.resolver else {
            return false;
        };
        matches!(
            resolver.declaration(type_id).ok().map(|decl| &decl.shape),
            Some(
                StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::ByteSequence(
                        ByteSequenceCarrier::BorrowedView { .. }
                            | ByteSequenceCarrier::BoundedView { .. }
                    )
            )
        )
    }

    pub(super) fn deref_if_view_descriptor(
        &mut self,
        type_id: StructuralTypeId,
        address: Register,
    ) {
        if self.is_view_descriptor_type(type_id) {
            self.unary(Operation::Load(Access::Double, 0), address, address);
        }
    }

    pub(super) fn is_view_or_byte_sequence_place(&self, slot: LocalSlot) -> bool {
        slot.structural_type
            .is_some_and(|ty| self.is_view_descriptor_type(ty))
    }

    /// Compute the base address of `place` into `destination`.
    pub(super) fn address_of_place(
        &mut self,
        place: PlaceId,
        destination: Register,
    ) -> Result<LocalSlot, String> {
        let slot = self.local_slot(place)?;
        match slot.kind {
            PlaceKind::Owned => {
                self.unary(Operation::AddressLocal(slot.slot_index), destination, NONE);
            }
            PlaceKind::IndirectPointer => {
                self.unary(Operation::LoadLocal(slot.slot_index), destination, NONE);
            }
        }
        Ok(slot)
    }

    /// Compute `destination += index * stride` using shift/add strength reduction for
    /// power-of-two strides and unit strides, falling back to `mul` otherwise.
    fn add_scaled_index(&mut self, destination: Register, index: Register, stride: u32) {
        if stride == 0 {
            return;
        }
        if stride == 1 {
            self.emit(Operation::Binary(Alu::Add), destination, destination, index);
        } else if stride.is_power_of_two() {
            self.unary(
                Operation::ShiftLeft(stride.trailing_zeros() as u8),
                THIRD,
                index,
            );
            self.emit(Operation::Binary(Alu::Add), destination, destination, THIRD);
        } else {
            self.constant(THIRD, i64::from(stride));
            self.emit(Operation::Binary(Alu::Mul), THIRD, index, THIRD);
            self.emit(Operation::Binary(Alu::Add), destination, destination, THIRD);
        }
    }

    /// Compute unsigned `reg /= stride`, strength-reducing power-of-two strides to `srli`.
    fn div_unsigned_by_stride(&mut self, register: Register, stride: u32) {
        if stride <= 1 {
            return;
        }
        if stride.is_power_of_two() {
            self.unary(
                Operation::ShiftRight(stride.trailing_zeros() as u8, false),
                register,
                register,
            );
        } else {
            self.constant(TEMP, i64::from(stride));
            self.emit(Operation::Binary(Alu::Divu), register, register, TEMP);
        }
    }

    fn flush_addr_offset(&mut self, destination: Register, pending_offset: &mut i64) {
        if *pending_offset != 0 {
            self.unary(
                Operation::AddImmediate(*pending_offset),
                destination,
                destination,
            );
            *pending_offset = 0;
        }
    }

    /// Compute the address of `place` followed by `path` and `indices` into `destination`.
    /// Note: uses `TEMP` and `THIRD` as scratch; `destination` should not be `TEMP` or `THIRD`
    /// if `path` is non-empty (or caller can pass `SECOND` / `Fixed(A0+1)`).
    pub(super) fn address_of_path(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        destination: Register,
    ) -> Result<Option<StructuralTypeId>, String> {
        let slot = self.address_of_place(place, destination)?;
        if path.is_empty() {
            return Ok(slot.structural_type);
        }
        let mut current_type = slot.structural_type;
        let mut current_case: Option<semantic_vocabulary::StructuralCaseId> = None;
        let mut runtime_iter = indices.iter();
        let mut pending_offset = 0i64;
        for segment in path {
            match *segment {
                StructuralPathSegment::Field(field_identity) => {
                    let (offset, field_type) = self.resolve_field_by_identity(
                        current_type.ok_or("missing structural type for field projection")?,
                        current_case,
                        field_identity,
                    )?;
                    let delta = i64::from(offset);
                    if let Some(sum) = pending_offset.checked_add(delta) {
                        pending_offset = sum;
                    } else {
                        self.flush_addr_offset(destination, &mut pending_offset);
                        pending_offset = delta;
                    }
                    current_type = field_type;
                    current_case = None;
                }
                StructuralPathSegment::Case(case_id) => {
                    current_case = Some(case_id);
                }
                StructuralPathSegment::FixedIndex(index) => {
                    let value_type =
                        current_type.ok_or("missing structural type for index projection")?;
                    if self.is_view_descriptor_type(value_type) {
                        self.flush_addr_offset(destination, &mut pending_offset);
                        self.unary(Operation::Load(Access::Double, 0), destination, destination);
                    }
                    let (stride, elem_ty) = self.resolve_array_stride_and_element(value_type)?;
                    let byte_offset = index
                        .checked_mul(u64::from(stride))
                        .and_then(|value| i64::try_from(value).ok())
                        .ok_or("RISC-V fixed index byte offset overflow")?;
                    if let Some(sum) = pending_offset.checked_add(byte_offset) {
                        pending_offset = sum;
                    } else {
                        self.flush_addr_offset(destination, &mut pending_offset);
                        pending_offset = byte_offset;
                    }
                    current_type = elem_ty;
                    current_case = None;
                }
                StructuralPathSegment::RuntimeIndex { .. } => {
                    let runtime = runtime_iter
                        .next()
                        .ok_or("missing runtime index operand in RISC-V path")?;
                    self.flush_addr_offset(destination, &mut pending_offset);
                    if let Some(value_type) = current_type {
                        self.deref_if_view_descriptor(value_type, destination);
                    }
                    let elem_ty = current_type.and_then(|value_type| {
                        self.resolve_array_stride_and_element(value_type)
                            .ok()
                            .and_then(|(_, elem)| elem)
                    });
                    self.add_scaled_index(
                        destination,
                        Value(runtime.operand.value),
                        runtime.stride,
                    );
                    current_type = elem_ty;
                    current_case = None;
                }
                StructuralPathSegment::Referent => {
                    self.flush_addr_offset(destination, &mut pending_offset);
                    self.unary(Operation::Load(Access::Double, 0), destination, destination);
                    current_type =
                        current_type.and_then(|value_type| self.resolve_referent_type(value_type));
                    current_case = None;
                }
                StructuralPathSegment::AllElements
                | StructuralPathSegment::RepresentationView { .. } => {}
                StructuralPathSegment::FixedRange { start, .. } => {
                    let value_type =
                        current_type.ok_or("missing structural type for range projection")?;
                    if self.is_view_descriptor_type(value_type) {
                        self.flush_addr_offset(destination, &mut pending_offset);
                        self.unary(Operation::Load(Access::Double, 0), destination, destination);
                    }
                    let (stride, _) = self.resolve_array_stride_and_element(value_type)?;
                    let byte_offset = start
                        .checked_mul(u64::from(stride))
                        .and_then(|value| i64::try_from(value).ok())
                        .ok_or("RISC-V fixed range byte offset overflow")?;
                    if let Some(sum) = pending_offset.checked_add(byte_offset) {
                        pending_offset = sum;
                    } else {
                        self.flush_addr_offset(destination, &mut pending_offset);
                        pending_offset = byte_offset;
                    }
                    current_case = None;
                }
            }
        }
        self.flush_addr_offset(destination, &mut pending_offset);
        Ok(current_type)
    }

    fn address_of_canonical_path(
        &mut self,
        place: PlaceId,
        segments: &[CanonicalStructuralPathSegment],
        destination: Register,
    ) -> Result<Option<StructuralTypeId>, String> {
        let slot = self.address_of_place(place, destination)?;
        let mut current_type = slot.structural_type;
        let mut current_case = None;
        let mut pending_offset = 0i64;
        for segment in segments {
            match *segment {
                CanonicalStructuralPathSegment::Field(field_id) => {
                    let (offset, field_type) = self.resolve_field_offset_and_type(
                        current_type.ok_or("missing structural type for canonical field")?,
                        current_case,
                        field_id,
                    )?;
                    let delta = i64::from(offset);
                    if let Some(sum) = pending_offset.checked_add(delta) {
                        pending_offset = sum;
                    } else {
                        self.flush_addr_offset(destination, &mut pending_offset);
                        pending_offset = delta;
                    }
                    current_type = field_type;
                    current_case = None;
                }
                CanonicalStructuralPathSegment::Case(case_id) => {
                    current_case = Some(case_id);
                }
                CanonicalStructuralPathSegment::FixedIndex(index) => {
                    let (stride, element_type) = self.resolve_array_stride_and_element(
                        current_type.ok_or("missing structural type for canonical index")?,
                    )?;
                    let byte_offset = (index as i64) * i64::from(stride);
                    if let Some(sum) = pending_offset.checked_add(byte_offset) {
                        pending_offset = sum;
                    } else {
                        self.flush_addr_offset(destination, &mut pending_offset);
                        pending_offset = byte_offset;
                    }
                    current_type = element_type;
                    current_case = None;
                }
                CanonicalStructuralPathSegment::Referent => {
                    self.flush_addr_offset(destination, &mut pending_offset);
                    self.unary(Operation::Load(Access::Double, 0), destination, destination);
                    current_type = current_type.and_then(|ty| self.resolve_referent_type(ty));
                    current_case = None;
                }
            }
        }
        self.flush_addr_offset(destination, &mut pending_offset);
        Ok(current_type)
    }

    fn resolve_referent_type(&self, type_id: StructuralTypeId) -> Option<StructuralTypeId> {
        let resolver = self.resolver.as_ref()?;
        match &resolver.declaration(type_id).ok()?.shape {
            StructuralTypeShape::Reference { referent, .. } => Some(*referent),
            StructuralTypeShape::ElementView { element, .. } => Some(*element),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => None,
        }
    }

    fn resolve_array_stride_and_element(
        &self,
        type_id: StructuralTypeId,
    ) -> Result<(u32, Option<StructuralTypeId>), String> {
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural layout resolver for array")?;
        if let Some(layouts) = &self.layouts
            && let Some(scalar_array) = layouts.scalar_array_storage(type_id)
        {
            let stride = scalar_array
                .element_byte_offset(1)
                .unwrap_or(scalar_array.shape().byte_size);
            return Ok((stride, None));
        }
        let declaration = resolver
            .declaration(type_id)
            .map_err(|error| format!("unknown RISC-V array type: {error:?}"))?;
        match &declaration.shape {
            StructuralTypeShape::FixedArray { element, .. }
            | StructuralTypeShape::ElementView { element, .. } => {
                let elem_shape = resolver
                    .shape(*element)
                    .map_err(|error| format!("unknown RISC-V element shape: {error:?}"))?;
                let align = u32::from(elem_shape.alignment.max(1));
                let stride = elem_shape.byte_size.div_ceil(align) * align;
                Ok((stride, Some(*element)))
            }
            StructuralTypeShape::ByteSequence(_) => Ok((1, None)),
            other @ StructuralTypeShape::Opaque
            | other @ StructuralTypeShape::BorrowingOpaque { .. }
            | other @ StructuralTypeShape::Reference { .. }
            | other @ StructuralTypeShape::PrimitiveScalar(_)
            | other @ StructuralTypeShape::Record { .. }
            | other @ StructuralTypeShape::Sum { .. }
            | other @ StructuralTypeShape::Mixed { .. }
            | other @ StructuralTypeShape::TargetSum { .. }
            | other @ StructuralTypeShape::AtomicCell(_)
            | other @ StructuralTypeShape::TypeParameter => {
                Err(format!("RISC-V cannot index into {other:?}"))
            }
        }
    }

    fn resolve_field_by_identity(
        &self,
        type_id: StructuralTypeId,
        case: Option<semantic_vocabulary::StructuralCaseId>,
        identity: TerminalIdentityIndex,
    ) -> Result<(u32, Option<StructuralTypeId>), String> {
        self.resolve_field_matching(type_id, case, |field| field.identity == identity)
    }

    fn resolve_field_offset_and_type(
        &self,
        type_id: StructuralTypeId,
        case: Option<semantic_vocabulary::StructuralCaseId>,
        field: StructuralFieldId,
    ) -> Result<(u32, Option<StructuralTypeId>), String> {
        self.resolve_field_matching(type_id, case, |member| member.id == field)
    }

    fn resolve_field_matching(
        &self,
        type_id: StructuralTypeId,
        case: Option<semantic_vocabulary::StructuralCaseId>,
        matches_field: impl Fn(&terminal_psi::StructuralFieldDeclaration) -> bool,
    ) -> Result<(u32, Option<StructuralTypeId>), String> {
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural layout resolver for field")?;
        let declaration = resolver
            .declaration(type_id)
            .map_err(|error| format!("unknown RISC-V structural type: {error:?}"))?;
        let field_structural_type =
            |field: &terminal_psi::StructuralFieldDeclaration| match field.field_type {
                StructuralFieldType::Structural(id) => Some(id),
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Erased { .. } => None,
            };
        if let Some(case_id) = case {
            let sum = resolver
                .sum_layout(type_id)
                .map_err(|error| format!("unknown RISC-V sum layout: {error:?}"))?;
            let (common_decls, case_decls) = declaration
                .shape
                .sum_members()
                .ok_or("expected sum shape for case field")?;
            if let Some(position) = common_decls
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .position(&matches_field)
            {
                let f_decl = common_decls
                    .iter()
                    .filter(|field| !field.relevance.is_erased())
                    .nth(position)
                    .unwrap();
                return Ok((
                    sum.common_fields[position].byte_offset,
                    field_structural_type(f_decl),
                ));
            }
            let case_ordinal = case_decls
                .iter()
                .position(|case| case.id == case_id)
                .ok_or("missing RISC-V sum case declaration")?;
            let case_declaration = &case_decls[case_ordinal];
            let case_layout = &sum.cases[case_ordinal];
            let field_ordinal = case_declaration
                .fields
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .position(&matches_field)
                .ok_or("missing RISC-V sum case field")?;
            let f_decl = case_declaration
                .fields
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .nth(field_ordinal)
                .unwrap();
            return Ok((
                case_layout.fields[field_ordinal].byte_offset,
                field_structural_type(f_decl),
            ));
        }
        // Record or common sum field: compute conventional offset walking fields in declaration order.
        if let Some((common_decls, _)) = declaration.shape.sum_members() {
            let sum = resolver
                .sum_layout(type_id)
                .map_err(|error| format!("unknown RISC-V sum layout: {error:?}"))?;
            let position = common_decls
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .position(&matches_field)
                .ok_or("missing RISC-V common sum field")?;
            let f_decl = common_decls
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .nth(position)
                .unwrap();
            return Ok((
                sum.common_fields[position].byte_offset,
                field_structural_type(f_decl),
            ));
        }
        let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
            return Err(format!(
                "RISC-V cannot project field from {:?}",
                declaration.shape
            ));
        };
        let mut conventional_offset = 0u32;
        for f_decl in fields {
            if f_decl.relevance.is_erased() {
                continue;
            }
            let placement = resolver
                .field_placement(f_decl, type_id, conventional_offset)
                .map_err(|error| format!("unknown RISC-V field placement: {error:?}"))?;
            let align = u32::from(placement.shape.alignment.max(1));
            let aligned_offset = conventional_offset.div_ceil(align) * align;
            let next_conventional = aligned_offset
                .checked_add(placement.shape.byte_size)
                .ok_or("RISC-V record offset overflow")?;
            if matches_field(f_decl) {
                return Ok((placement.byte_offset, field_structural_type(f_decl)));
            }
            conventional_offset = next_conventional;
        }
        Err("missing RISC-V record field".into())
    }

    pub(super) fn load_scalar_from_addr(
        &mut self,
        destination: Register,
        base: Register,
        offset: i64,
        value_type: ClosedScalarType,
    ) {
        match value_type {
            ClosedScalarType::UnsizedBoolean => {
                unreachable!("unsized bool has no memory storage layout")
            }
            ClosedScalarType::BooleanBits(width) => {
                self.unary(
                    Operation::Load(scalar_load_access(width.bits(), false), offset),
                    destination,
                    base,
                );
                if width.bits() < 64 {
                    self.unary(
                        Operation::ShiftLeft(64 - width.bits() as u8),
                        destination,
                        destination,
                    );
                }
                self.emit(Operation::Binary(Alu::Sub), TEMP, NONE, destination);
                self.emit(Operation::Binary(Alu::Or), destination, TEMP, destination);
                self.unary(Operation::ShiftRight(63, false), destination, destination);
            }
            ClosedScalarType::Integer(integer) => {
                let bits = integer.bits();
                let is_signed = integer.sign() == IntegerSign::Signed;
                let access = scalar_load_access(bits, is_signed);
                if matches!(bits, 8 | 16 | 32 | 64) {
                    self.unary(Operation::Load(access, offset), destination, base);
                } else {
                    self.unary(Operation::Load(access, offset), TEMP, base);
                    self.normalize(destination, TEMP, value_type);
                }
            }
            ClosedScalarType::IeeeFloat(format) => {
                self.unary(
                    Operation::FloatLoad(float::precision(format), offset),
                    destination,
                    base,
                );
            }
            ClosedScalarType::Callable(_) => {
                self.unary(Operation::Load(Access::Double, offset), destination, base);
            }
        }
    }

    pub(super) fn store_scalar_to_addr(
        &mut self,
        base: Register,
        offset: i64,
        source: Register,
        value_type: ClosedScalarType,
    ) {
        match value_type {
            ClosedScalarType::UnsizedBoolean => {
                unreachable!("unsized bool has no memory storage layout")
            }
            ClosedScalarType::BooleanBits(width) => {
                self.emit(
                    Operation::Store(scalar_store_access(width.bits()), offset),
                    NONE,
                    base,
                    source,
                );
            }
            ClosedScalarType::Integer(integer) => {
                let access = scalar_store_access(integer.bits());
                self.emit(Operation::Store(access, offset), NONE, base, source);
            }
            ClosedScalarType::IeeeFloat(format) => {
                self.emit(
                    Operation::FloatStore(float::precision(format), offset),
                    NONE,
                    base,
                    source,
                );
            }
            ClosedScalarType::Callable(_) => {
                self.emit(Operation::Store(Access::Double, offset), NONE, base, source);
            }
        }
    }

    fn copy_tail_bytes(
        &mut self,
        destination: Register,
        source: Register,
        mut offset: i64,
        total: i64,
    ) {
        if offset + 4 <= total {
            self.unary(Operation::Load(Access::Word, offset), THIRD, source);
            self.emit(
                Operation::Store(Access::Word, offset),
                NONE,
                destination,
                THIRD,
            );
            offset += 4;
        }
        if offset + 2 <= total {
            self.unary(Operation::Load(Access::Half, offset), THIRD, source);
            self.emit(
                Operation::Store(Access::Half, offset),
                NONE,
                destination,
                THIRD,
            );
            offset += 2;
        }
        if offset < total {
            self.unary(Operation::Load(Access::Byte, offset), THIRD, source);
            self.emit(
                Operation::Store(Access::Byte, offset),
                NONE,
                destination,
                THIRD,
            );
        }
    }

    fn zero_tail_bytes(&mut self, destination: Register, mut offset: i64, total: i64) {
        if offset + 4 <= total {
            self.emit(
                Operation::Store(Access::Word, offset),
                NONE,
                destination,
                NONE,
            );
            offset += 4;
        }
        if offset + 2 <= total {
            self.emit(
                Operation::Store(Access::Half, offset),
                NONE,
                destination,
                NONE,
            );
            offset += 2;
        }
        if offset < total {
            self.emit(
                Operation::Store(Access::Byte, offset),
                NONE,
                destination,
                NONE,
            );
        }
    }

    /// Copy `byte_size` bytes from `*source` to `*destination`. Preserves `destination` and `source` if they are
    /// not `THIRD` / `AUX` / `AUX2`.
    pub(super) fn copy_bytes(&mut self, destination: Register, source: Register, byte_size: u32) {
        if byte_size == 0 {
            return;
        }
        if byte_size <= 64 {
            let mut offset = 0i64;
            let total = i64::from(byte_size);
            while offset + 8 <= total {
                self.unary(Operation::Load(Access::Double, offset), THIRD, source);
                self.emit(
                    Operation::Store(Access::Double, offset),
                    NONE,
                    destination,
                    THIRD,
                );
                offset += 8;
            }
            self.copy_tail_bytes(destination, source, offset, total);
            return;
        }
        // Bottom-tested word loop for bulk 8-byte chunks (`byte_size > 64` guarantees
        // `word_bytes >= 64 > 0`) + inline power-of-two tail copy.
        let word_bytes = i64::from(byte_size & !7);
        let tail_bytes = i64::from(byte_size & 7);
        self.copy(AUX, source);
        self.copy(AUX2, destination);
        self.constant(THIRD, word_bytes);
        let loop_head = self.label();
        self.simple(Operation::Label(loop_head));
        self.unary(Operation::Load(Access::Double, 0), TEMP, AUX);
        self.emit(Operation::Store(Access::Double, 0), NONE, AUX2, TEMP);
        self.unary(Operation::AddImmediate(8), AUX, AUX);
        self.unary(Operation::AddImmediate(8), AUX2, AUX2);
        self.unary(Operation::AddImmediate(-8), THIRD, THIRD);
        self.emit(
            Operation::Branch(Condition::NotEqual, loop_head),
            NONE,
            THIRD,
            NONE,
        );
        if tail_bytes > 0 {
            self.copy_tail_bytes(AUX2, AUX, 0, tail_bytes);
        }
    }

    pub(super) fn zero_bytes(&mut self, destination: Register, byte_size: u32) {
        if byte_size == 0 {
            return;
        }
        if byte_size <= 64 {
            let mut offset = 0i64;
            let total = i64::from(byte_size);
            while offset + 8 <= total {
                self.emit(
                    Operation::Store(Access::Double, offset),
                    NONE,
                    destination,
                    NONE,
                );
                offset += 8;
            }
            self.zero_tail_bytes(destination, offset, total);
            return;
        }
        // Bottom-tested word loop (`byte_size > 64` guarantees `word_bytes >= 64 > 0`).
        let word_bytes = i64::from(byte_size & !7);
        let tail_bytes = i64::from(byte_size & 7);
        self.copy(AUX2, destination);
        self.constant(THIRD, word_bytes);
        let loop_head = self.label();
        self.simple(Operation::Label(loop_head));
        self.emit(Operation::Store(Access::Double, 0), NONE, AUX2, NONE);
        self.unary(Operation::AddImmediate(8), AUX2, AUX2);
        self.unary(Operation::AddImmediate(-8), THIRD, THIRD);
        self.emit(
            Operation::Branch(Condition::NotEqual, loop_head),
            NONE,
            THIRD,
            NONE,
        );
        if tail_bytes > 0 {
            self.zero_tail_bytes(AUX2, 0, tail_bytes);
        }
    }

    fn init_record_fields(
        &mut self,
        destination_address: Register,
        owner_type: StructuralTypeId,
        case: Option<semantic_vocabulary::StructuralCaseId>,
        fields: &[RecordFieldInitializer],
    ) -> Result<(), String> {
        for field in fields {
            let (offset, field_type) =
                self.resolve_field_offset_and_type(owner_type, case, field.field)?;
            match &field.value {
                RecordFieldValue::Uninitialized => {}
                RecordFieldValue::Scalar { value, .. }
                | RecordFieldValue::PendingScalar { value } => {
                    let value_type = self
                        .value_type(*value)
                        .ok_or("missing scalar type for record field initializer")?;
                    self.store_scalar_to_addr(
                        destination_address,
                        i64::from(offset),
                        Value(*value),
                        value_type,
                    );
                }
                RecordFieldValue::Structural(arg) => {
                    let byte_size = field_type
                        .and_then(|value_type| self.resolver.as_ref()?.shape(value_type).ok())
                        .map(|shape| shape.byte_size)
                        .ok_or("missing structural field byte size")?;
                    if byte_size > 0 {
                        // Save dest_addr + offset into AUX, compute src addr into TEMP (via SECOND if needed).
                        // Use AUX2 for dest+offset so address_of_path can freely use TEMP/THIRD!
                        self.unary(
                            Operation::AddImmediate(i64::from(offset)),
                            AUX2,
                            destination_address,
                        );
                        // Temporarily stash dest_addr? No — dest_addr is in a local slot!
                        // Wait: if we pass dest_addr as Fixed(A1) or reload it, let's check:
                        // Copy from arg to AUX2 using SECOND for src!
                        self.address_of_path(arg.place, &arg.path, &[], SECOND)?;
                        self.copy_bytes(AUX2, SECOND, byte_size);
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn apply_structural_bindings(
        &mut self,
        bindings: &[LegalizedStructuralBinding],
    ) -> Result<(), String> {
        if bindings.is_empty() {
            return Ok(());
        }
        // Stage each binding into its own temporary slot first so cyclic/permuted block bindings are safe.
        let mut staged: Vec<(LocalSlot, usize, u32)> = Vec::with_capacity(bindings.len());
        for (stage_pos, binding) in bindings.iter().enumerate() {
            let destination_slot = self.local_slot(binding.semantic.parameter)?;
            let source_place = binding.semantic.argument.place;
            let source_path = &binding.semantic.argument.path;
            match destination_slot.kind {
                PlaceKind::IndirectPointer => {
                    let temp_slot = self.ensure_parallel_structural_slot(stage_pos, 8, 8);
                    self.address_of_path(source_place, source_path, &binding.indices, SECOND)?;
                    self.emit(Operation::StoreLocal(temp_slot), NONE, NONE, SECOND);
                    staged.push((destination_slot, temp_slot, 8));
                }
                PlaceKind::Owned => {
                    let byte_size = destination_slot.byte_size;
                    let temp_slot = self.ensure_parallel_structural_slot(
                        stage_pos,
                        byte_size,
                        destination_slot.alignment,
                    );
                    self.address_of_path(source_place, source_path, &binding.indices, SECOND)?;
                    self.unary(Operation::AddressLocal(temp_slot), TEMP, NONE);
                    self.copy_bytes(TEMP, SECOND, byte_size);
                    staged.push((destination_slot, temp_slot, byte_size));
                }
            }
        }
        for (destination_slot, temp_slot, byte_size) in staged {
            match destination_slot.kind {
                PlaceKind::IndirectPointer => {
                    self.unary(Operation::LoadLocal(temp_slot), TEMP, NONE);
                    self.emit(
                        Operation::StoreLocal(destination_slot.slot_index),
                        NONE,
                        NONE,
                        TEMP,
                    );
                }
                PlaceKind::Owned => {
                    self.unary(Operation::AddressLocal(temp_slot), SECOND, NONE);
                    self.unary(
                        Operation::AddressLocal(destination_slot.slot_index),
                        TEMP,
                        NONE,
                    );
                    self.copy_bytes(TEMP, SECOND, byte_size);
                }
            }
        }
        Ok(())
    }

    pub(super) fn structural_case(
        &mut self,
        source: &LegalizedStructuralCaseSource,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        byte_offset: u32,
        layout: &ConventionalSumLayout,
        cases: &[LegalizedStructuralCaseSuccessor],
    ) -> Result<(), String> {
        let base_slot = self.alloc_temp_structural_slot(8, 8);
        self.address_of_path(source.place(), path, indices, SECOND)?;
        if byte_offset != 0 {
            self.unary(
                Operation::AddImmediate(i64::from(byte_offset)),
                SECOND,
                SECOND,
            );
        }
        self.emit(Operation::StoreLocal(base_slot), NONE, NONE, SECOND);

        let tag_access = tag_access_for_bytes(layout.tag_shape.byte_size)
            .ok_or("unsupported RISC-V sum tag width")?;

        for case in cases {
            let next_case = self.label();
            self.unary(Operation::LoadLocal(base_slot), SECOND, NONE);
            self.unary(
                Operation::Load(tag_access, i64::from(layout.tag_byte_offset)),
                TEMP,
                SECOND,
            );
            match layout.discriminant {
                SumDiscriminantEncoding::Tagged => {
                    if case.case_tag == 0 {
                        self.emit(
                            Operation::Branch(Condition::NotEqual, next_case),
                            NONE,
                            TEMP,
                            NONE,
                        );
                    } else {
                        self.constant(THIRD, case.case_tag as i64);
                        self.emit(
                            Operation::Branch(Condition::NotEqual, next_case),
                            NONE,
                            TEMP,
                            THIRD,
                        );
                    }
                }
                SumDiscriminantEncoding::ZeroSentinel => {
                    if case.case_tag == 0 {
                        self.emit(
                            Operation::Branch(Condition::NotEqual, next_case),
                            NONE,
                            TEMP,
                            NONE,
                        );
                    } else {
                        self.emit(
                            Operation::Branch(Condition::Equal, next_case),
                            NONE,
                            TEMP,
                            NONE,
                        );
                    }
                }
            }
            for (_, call) in case.cleanup_calls.iter() {
                self.call(call, None)?;
            }
            for payload in case.payloads.iter() {
                self.unary(Operation::LoadLocal(base_slot), SECOND, NONE);
                self.load_scalar_from_addr(
                    Parameter(payload.parameter.value),
                    SECOND,
                    i64::from(payload.field_byte_offset),
                    payload.parameter.scalar_type,
                );
            }
            self.apply_structural_bindings(&case.structural_bindings)?;
            self.simple(Operation::Jump(Label::Block(self.machine, case.target)));
            self.simple(Operation::Label(next_case));
        }
        self.simple(Operation::Trap);
        Ok(())
    }

    pub(super) fn try_structural(
        &mut self,
        kind: &Kind,
        result: Option<legalized_operations::LegalizedValueDefinition>,
    ) -> Result<bool, String> {
        match kind {
            Kind::EstablishStructuralLocal { .. }
            | Kind::DecomposeStructuralValue { .. }
            | Kind::EstablishTrivialAffineLocal { .. }
            | Kind::ReleaseReference { .. } => Ok(true),

            Kind::EstablishZeroedStructural { result, shape } => {
                let slot = self.local(result.place)?;
                self.unary(Operation::AddressLocal(slot), SECOND, NONE);
                self.zero_bytes(SECOND, shape.byte_size);
                Ok(true)
            }

            Kind::EstablishPrimitiveLocal { result, value, .. } => {
                let slot = self.local(result.place)?;
                let value_type = ClosedScalarType::try_from(value.scalar_type)
                    .map_err(|_| "open scalar type in EstablishPrimitiveLocal")?;
                self.unary(Operation::AddressLocal(slot), SECOND, NONE);
                self.store_scalar_to_addr(SECOND, 0, Value(value.value), value_type);
                Ok(true)
            }

            Kind::PrimitiveLocalStore { destination, value } => {
                let value_type = ClosedScalarType::try_from(value.scalar_type)
                    .map_err(|_| "open scalar type in PrimitiveLocalStore")?;
                self.address_of_place(*destination, SECOND)?;
                self.store_scalar_to_addr(SECOND, 0, Value(value.value), value_type);
                Ok(true)
            }

            Kind::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                byte_offset,
                indices,
                ..
            } => {
                let value_type = ClosedScalarType::try_from(value.scalar_type)
                    .map_err(|_| "open scalar type in WriteOnlyPrimitiveStore")?;
                self.address_of_path(destination.place(), path, indices, SECOND)?;
                self.store_scalar_to_addr(
                    SECOND,
                    i64::from(*byte_offset),
                    Value(value.value),
                    value_type,
                );
                Ok(true)
            }

            Kind::PrimitiveScalarRead {
                source,
                path,
                indices,
                ..
            } => {
                let result = result.ok_or("missing local read result")?;
                self.address_of_path(*source, path, indices, SECOND)?;
                self.load_scalar_from_addr(Value(result.value), SECOND, 0, result.scalar_type);
                Ok(true)
            }

            Kind::EstablishRecord {
                result: res,
                fields,
                shape,
                ..
            } => {
                let slot = self.local(res.place)?;
                self.unary(Operation::AddressLocal(slot), Fixed(A0), NONE);
                self.zero_bytes(Fixed(A0), shape.byte_size);
                self.init_record_fields(Fixed(A0), res.structural_type, None, fields)?;
                Ok(true)
            }

            Kind::EstablishCase {
                result: res,
                result_case,
                fields,
                layout,
            } => {
                let slot = self.local(res.place)?;
                self.unary(Operation::AddressLocal(slot), Fixed(A0), NONE);
                self.zero_bytes(Fixed(A0), layout.shape.byte_size);
                let resolver = self
                    .resolver
                    .as_ref()
                    .ok_or("missing structural resolver for EstablishCase")?;
                let declaration = resolver
                    .declaration(res.structural_type)
                    .map_err(|error| format!("unknown RISC-V EstablishCase type: {error:?}"))?;
                let (_, case_decls) = declaration
                    .shape
                    .sum_members()
                    .ok_or("expected sum shape in EstablishCase")?;
                let case_ordinal = case_decls
                    .iter()
                    .position(|case| case.id == *result_case)
                    .ok_or("missing RISC-V EstablishCase ordinal")?;
                let tag_value = layout
                    .case_tag_values
                    .as_ref()
                    .and_then(|tags| tags.get(case_ordinal).copied())
                    .unwrap_or(case_ordinal as u64);
                let tag_access = tag_access_for_bytes(layout.tag_shape.byte_size)
                    .ok_or("unsupported RISC-V case tag width")?;
                if tag_value != 0 {
                    self.constant(TEMP, tag_value as i64);
                    self.emit(
                        Operation::Store(tag_access, i64::from(layout.tag_byte_offset)),
                        NONE,
                        Fixed(A0),
                        TEMP,
                    );
                }
                self.init_record_fields(
                    Fixed(A0),
                    res.structural_type,
                    Some(*result_case),
                    fields,
                )?;
                Ok(true)
            }

            Kind::StructuralCaseMembership {
                source,
                path,
                case_tag,
                tag_byte_offset,
                tag_byte_size,
                discriminant,
                indices,
                ..
            } => {
                let result = result.ok_or("missing case membership result")?;
                self.address_of_path(*source, path, indices, SECOND)?;
                let tag_access = tag_access_for_bytes(u32::from(*tag_byte_size))
                    .ok_or("unsupported RISC-V case membership tag width")?;
                self.unary(
                    Operation::Load(tag_access, i64::from(*tag_byte_offset)),
                    SECOND,
                    SECOND,
                );
                let done = self.label();
                self.constant(TEMP, 0);
                match discriminant {
                    SumDiscriminantEncoding::Tagged => {
                        if *case_tag == 0 {
                            self.emit(
                                Operation::Branch(Condition::NotEqual, done),
                                NONE,
                                SECOND,
                                NONE,
                            );
                        } else {
                            self.constant(THIRD, *case_tag as i64);
                            self.emit(
                                Operation::Branch(Condition::NotEqual, done),
                                NONE,
                                SECOND,
                                THIRD,
                            );
                        }
                    }
                    SumDiscriminantEncoding::ZeroSentinel => {
                        let reject = if *case_tag == 0 {
                            Condition::NotEqual
                        } else {
                            Condition::Equal
                        };
                        self.emit(Operation::Branch(reject, done), NONE, SECOND, NONE);
                    }
                }
                self.constant(TEMP, 1);
                self.simple(Operation::Label(done));
                self.copy(Value(result.value), TEMP);
                Ok(true)
            }

            Kind::StructuralScalarFieldRead {
                source,
                case,
                field,
            } => {
                let result = result.ok_or("missing structural scalar field read result")?;
                let value_type = self
                    .address_of_path(source.place, &source.path, &[], SECOND)?
                    .ok_or("missing structural type for field read")?;
                let (offset, _) = self.resolve_field_offset_and_type(value_type, *case, *field)?;
                self.load_scalar_from_addr(
                    Value(result.value),
                    SECOND,
                    i64::from(offset),
                    result.scalar_type,
                );
                Ok(true)
            }

            Kind::StructuralScalarFieldStore {
                destination,
                path,
                value,
                byte_offset,
                indices,
                ..
            } => {
                let value_type = ClosedScalarType::try_from(value.scalar_type)
                    .map_err(|_| "open scalar type in StructuralScalarFieldStore")?;
                self.address_of_path(destination.place(), path, indices, SECOND)?;
                self.store_scalar_to_addr(
                    SECOND,
                    i64::from(*byte_offset),
                    Value(value.value),
                    value_type,
                );
                Ok(true)
            }

            Kind::StructuralLeafCopy {
                result: res,
                source,
                path,
                byte_offset,
                shape,
                indices,
            } => {
                let destination_slot = self.local(res.place)?;
                match path {
                    StructuralCopyPath::Ordinary(segments) => {
                        self.address_of_path(*source, segments, indices, SECOND)?;
                    }
                    StructuralCopyPath::Case(segments) => {
                        self.address_of_canonical_path(*source, segments, SECOND)?;
                    }
                }
                if *byte_offset != 0 {
                    self.unary(
                        Operation::AddImmediate(i64::from(*byte_offset)),
                        SECOND,
                        SECOND,
                    );
                }
                self.unary(Operation::AddressLocal(destination_slot), TEMP, NONE);
                self.copy_bytes(TEMP, SECOND, shape.byte_size);
                Ok(true)
            }

            Kind::StoreStructuralField {
                destination,
                path,
                value,
                byte_offset,
                shape,
                indices,
                ..
            } => {
                self.address_of_path(destination.place(), path, indices, Fixed(A0))?;
                if *byte_offset != 0 {
                    self.unary(
                        Operation::AddImmediate(i64::from(*byte_offset)),
                        Fixed(A0),
                        Fixed(A0),
                    );
                }
                self.address_of_place(*value, SECOND)?;
                self.copy_bytes(Fixed(A0), SECOND, shape.byte_size);
                Ok(true)
            }

            Kind::EstablishScalarArray {
                result: res,
                elements,
                storage,
            } => {
                let destination_slot = self.local(res.place)?;
                let shape = storage.shape();
                let element_type = storage.element();
                self.unary(Operation::AddressLocal(destination_slot), SECOND, NONE);
                self.zero_bytes(SECOND, shape.byte_size);
                for (ordinal, &element) in elements.iter().enumerate() {
                    let offset = storage
                        .element_byte_offset(ordinal)
                        .ok_or("RISC-V scalar array element offset out of range")?;
                    self.store_scalar_to_addr(
                        SECOND,
                        i64::from(offset),
                        Value(element),
                        element_type,
                    );
                }
                Ok(true)
            }

            Kind::EstablishStructuralArray {
                result: res,
                elements,
                shape,
            } => {
                let destination_slot = self.local(res.place)?;
                let (stride, element_type) =
                    self.resolve_array_stride_and_element(res.structural_type)?;
                let elem_size = element_type
                    .and_then(|value_type| self.resolver.as_ref()?.shape(value_type).ok())
                    .map(|shape| shape.byte_size)
                    .unwrap_or(stride);
                self.unary(Operation::AddressLocal(destination_slot), Fixed(A0), NONE);
                self.zero_bytes(Fixed(A0), shape.byte_size);
                for (ordinal, element) in elements.iter().enumerate() {
                    let offset = (ordinal as i64) * i64::from(stride);
                    self.address_of_path(element.place, &element.path, &[], SECOND)?;
                    self.unary(Operation::AddressLocal(destination_slot), Fixed(A0), NONE);
                    if offset != 0 {
                        self.unary(Operation::AddImmediate(offset), Fixed(A0), Fixed(A0));
                    }
                    self.copy_bytes(Fixed(A0), SECOND, elem_size);
                }
                Ok(true)
            }

            Kind::EstablishReference {
                result: res,
                source,
                indices,
                ..
            } => {
                let destination_slot = self.local(res.place)?;
                self.address_of_path(source.place, &source.path, indices, SECOND)?;
                self.emit(Operation::StoreLocal(destination_slot), NONE, NONE, SECOND);
                Ok(true)
            }

            Kind::EstablishByteSequenceLiteral {
                destination, bytes, ..
            } => {
                let destination_slot = self.local(destination.id)?;
                let data_index = self.intern_data(bytes);
                self.unary(Operation::AddressLocal(destination_slot), SECOND, NONE);
                self.unary(Operation::AddressData(data_index), TEMP, NONE);
                self.emit(Operation::Store(Access::Double, 0), NONE, SECOND, TEMP);
                self.constant(TEMP, bytes.len() as i64);
                self.emit(Operation::Store(Access::Double, 8), NONE, SECOND, TEMP);
                Ok(true)
            }

            Kind::ByteSequenceLength {
                source,
                indices,
                length_byte_offset,
            } => {
                let result = result.ok_or("missing ByteSequenceLength result")?;
                self.address_of_path(source.place, &source.path, indices, SECOND)?;
                self.unary(
                    Operation::Load(Access::Double, i64::from(*length_byte_offset)),
                    Value(result.value),
                    SECOND,
                );
                Ok(true)
            }

            Kind::ByteSequenceRead {
                source,
                indices,
                index,
                ..
            } => {
                let result = result.ok_or("missing ByteSequenceRead result")?;
                self.byte_sequence_data_ptr(source.place, &source.path, indices, SECOND)?;
                self.emit(Operation::Binary(Alu::Add), SECOND, SECOND, Value(*index));
                self.unary(
                    Operation::Load(Access::Byte, 0),
                    Value(result.value),
                    SECOND,
                );
                Ok(true)
            }

            Kind::ByteSequenceWrite {
                destination,
                indices,
                index,
                value,
                ..
            } => {
                self.byte_sequence_data_ptr(destination.place, &destination.path, indices, SECOND)?;
                self.emit(Operation::Binary(Alu::Add), SECOND, SECOND, Value(*index));
                self.emit(
                    Operation::Store(Access::Byte, 0),
                    NONE,
                    SECOND,
                    Value(*value),
                );
                Ok(true)
            }

            Kind::ByteSequenceSubslice {
                result: res,
                source,
                indices,
                start,
                end,
                ..
            } => {
                let destination_slot = self.local(res.place)?;
                self.byte_sequence_data_ptr(source.place, &source.path, indices, SECOND)?;
                self.emit(Operation::Binary(Alu::Add), SECOND, SECOND, Value(*start));
                self.emit(
                    Operation::Binary(Alu::Sub),
                    THIRD,
                    Value(*end),
                    Value(*start),
                );
                self.unary(Operation::AddressLocal(destination_slot), TEMP, NONE);
                self.emit(Operation::Store(Access::Double, 0), NONE, TEMP, SECOND);
                self.emit(Operation::Store(Access::Double, 8), NONE, TEMP, THIRD);
                Ok(true)
            }

            Kind::ByteSequenceEqual { left, right } => {
                let result = result.ok_or("missing ByteSequenceEqual result")?;
                let (l_len, r_len) = (
                    self.byte_sequence_operand_ptr(left, AUX)?,
                    self.byte_sequence_operand_ptr(right, AUX2)?,
                );
                let not_equal = self.label();
                let loop_head = self.label();
                let equal = self.label();
                let done = self.label();
                self.emit(
                    Operation::Branch(Condition::NotEqual, not_equal),
                    NONE,
                    Value(l_len),
                    Value(r_len),
                );
                self.copy(THIRD, Value(l_len));
                self.simple(Operation::Label(loop_head));
                self.emit(
                    Operation::Branch(Condition::Equal, equal),
                    NONE,
                    THIRD,
                    NONE,
                );
                self.unary(Operation::Load(Access::Byte, 0), TEMP, AUX);
                self.unary(Operation::Load(Access::Byte, 0), SECOND, AUX2);
                self.emit(
                    Operation::Branch(Condition::NotEqual, not_equal),
                    NONE,
                    TEMP,
                    SECOND,
                );
                self.unary(Operation::AddImmediate(1), AUX, AUX);
                self.unary(Operation::AddImmediate(1), AUX2, AUX2);
                self.unary(Operation::AddImmediate(-1), THIRD, THIRD);
                self.simple(Operation::Jump(loop_head));
                self.simple(Operation::Label(equal));
                self.constant(TEMP, 1);
                self.simple(Operation::Jump(done));
                self.simple(Operation::Label(not_equal));
                self.constant(TEMP, 0);
                self.simple(Operation::Label(done));
                self.copy(Value(result.value), TEMP);
                Ok(true)
            }

            Kind::ByteSequencePredicate { operand, predicate } => {
                let result = result.ok_or("missing ByteSequencePredicate result")?;
                let len = self.byte_sequence_operand_ptr(operand, AUX)?;
                self.byte_sequence_predicate(Value(result.value), AUX, Value(len), *predicate)?;
                Ok(true)
            }

            Kind::ElementViewFixedArray {
                result: res,
                source,
                indices,
                length,
                ..
            } => {
                let destination_slot = self.local(res.place)?;
                self.address_of_path(source.place, &source.path, indices, SECOND)?;
                self.unary(Operation::AddressLocal(destination_slot), TEMP, NONE);
                self.emit(Operation::Store(Access::Double, 0), NONE, TEMP, SECOND);
                self.emit(
                    Operation::Store(Access::Double, 8),
                    NONE,
                    TEMP,
                    Value(*length),
                );
                Ok(true)
            }

            Kind::EstablishElementView {
                indices,
                result: res,
                source,
                region,
                ..
            } => {
                let destination_slot = self.local(res.place)?;
                let source_type =
                    self.address_of_path(source.place, &source.path, indices, SECOND)?;
                let (stride, _) = self.resolve_array_stride_and_element(res.structural_type)?;
                let (pointer_register, length_register) = match region {
                    ElementViewRegion::WholeCollection => {
                        let length = source_type
                            .and_then(|type_id| self.resolver.as_ref()?.declaration(type_id).ok())
                            .and_then(|declaration| match &declaration.shape {
                                StructuralTypeShape::FixedArray {
                                    length: terminal_psi::ArrayExtent::Literal(n),
                                    ..
                                } => Some(*n as i64),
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
                                | StructuralTypeShape::TypeParameter => None,
                            })
                            .ok_or("RISC-V WholeCollection requires fixed-length array")?;
                        self.constant(THIRD, length);
                        (SECOND, THIRD)
                    }
                    ElementViewRegion::WholeRepresentation { source_length, .. } => {
                        (SECOND, Value(*source_length))
                    }
                    ElementViewRegion::RepresentationBytes { start, end, .. } => {
                        self.emit(Operation::Binary(Alu::Add), SECOND, SECOND, Value(*start));
                        self.emit(
                            Operation::Binary(Alu::Sub),
                            THIRD,
                            Value(*end),
                            Value(*start),
                        );
                        self.div_unsigned_by_stride(THIRD, stride);
                        (SECOND, THIRD)
                    }
                };
                self.unary(Operation::AddressLocal(destination_slot), TEMP, NONE);
                self.emit(
                    Operation::Store(Access::Double, 0),
                    NONE,
                    TEMP,
                    pointer_register,
                );
                self.emit(
                    Operation::Store(Access::Double, 8),
                    NONE,
                    TEMP,
                    length_register,
                );
                Ok(true)
            }

            Kind::ElementViewLength {
                source,
                indices,
                length_byte_offset,
            } => {
                let result = result.ok_or("missing ElementViewLength result")?;
                self.address_of_path(source.place, &source.path, indices, SECOND)?;
                self.unary(
                    Operation::Load(Access::Double, i64::from(*length_byte_offset)),
                    Value(result.value),
                    SECOND,
                );
                Ok(true)
            }

            Kind::ElementViewSubslice {
                result: res,
                source,
                indices,
                start,
                end,
                ..
            } => {
                let destination_slot = self.local(res.place)?;
                let (stride, _) = self.resolve_array_stride_and_element(res.structural_type)?;
                self.address_of_path(source.place, &source.path, indices, SECOND)?;
                self.unary(Operation::Load(Access::Double, 0), SECOND, SECOND);
                self.add_scaled_index(SECOND, Value(*start), stride);
                self.emit(
                    Operation::Binary(Alu::Sub),
                    THIRD,
                    Value(*end),
                    Value(*start),
                );
                self.unary(Operation::AddressLocal(destination_slot), TEMP, NONE);
                self.emit(Operation::Store(Access::Double, 0), NONE, TEMP, SECOND);
                self.emit(Operation::Store(Access::Double, 8), NONE, TEMP, THIRD);
                Ok(true)
            }

            Kind::ElementViewRead {
                source,
                index,
                path,
                indices,
                ..
            } => {
                let result = result.ok_or("missing ElementViewRead result")?;
                let view_type = self
                    .address_of_path(source.place, &source.path, indices, SECOND)?
                    .ok_or("missing ElementView type")?;
                let (stride, element_type) = self.resolve_array_stride_and_element(view_type)?;
                // Dereference view pointer at +0 and add index * stride.
                self.unary(Operation::Load(Access::Double, 0), SECOND, SECOND);
                self.add_scaled_index(SECOND, Value(*index), stride);
                // Apply any trailing field path within the element.
                self.apply_subpath(SECOND, element_type, path)?;
                self.load_scalar_from_addr(Value(result.value), SECOND, 0, result.scalar_type);
                Ok(true)
            }

            Kind::ElementViewWrite {
                path,
                destination,
                indices,
                index,
                value,
                ..
            } => {
                let view_type = self
                    .address_of_path(destination.place, &destination.path, indices, SECOND)?
                    .ok_or("missing ElementView type")?;
                let (stride, element_type) = self.resolve_array_stride_and_element(view_type)?;
                self.unary(Operation::Load(Access::Double, 0), SECOND, SECOND);
                self.add_scaled_index(SECOND, Value(*index), stride);
                self.apply_subpath(SECOND, element_type, path)?;
                let stored_value_type = self
                    .value_type(*value)
                    .ok_or("missing ElementViewWrite value scalar type")?;
                self.store_scalar_to_addr(SECOND, 0, Value(*value), stored_value_type);
                Ok(true)
            }

            Kind::ObserveStorageLocation {
                query,
                source,
                path,
                indices,
            } => {
                let result = result.ok_or("missing ObserveStorageLocation result")?;
                match query {
                    StorageLocationQuery::Address => {
                        self.address_of_path(*source, path, indices, Value(result.value))?;
                    }
                    StorageLocationQuery::Alignment => {
                        let value_type = self.address_of_path(*source, path, indices, SECOND)?;
                        let align = value_type
                            .and_then(|type_id| self.resolver.as_ref()?.shape(type_id).ok())
                            .map(|shape| i64::from(shape.alignment))
                            .unwrap_or(1);
                        self.constant(Value(result.value), align);
                    }
                }
                Ok(true)
            }

            Kind::InstallStaticInterrupt { .. }
            | Kind::StaticInterrupt { .. }
            | Kind::AccessLifecycle { .. }
            | Kind::EstablishActivationClaim { .. }
            | Kind::ReleaseActivationClaim { .. }
            | Kind::SplitActivationClaim { .. }
            | Kind::MergeActivationClaim { .. }
            | Kind::CoreResidentStore { .. }
            | Kind::CoreResidentLoad { .. }
            | Kind::CoreResidentProject { .. }
            | Kind::EstablishNativeCodeLayout { .. }
            | Kind::ProgramImageAddress { .. }
            | Kind::MachineAddress { .. }
            | Kind::ActivateTaskRegister { .. }
            | Kind::ReloadSegmentDescriptors { .. }
            | Kind::ReadSegmentSelector { .. }
            | Kind::ReadTaskRegister { .. }
            | Kind::GlobalDescriptorTable { .. }
            | Kind::FxState { .. }
            | Kind::RegisterAccess { .. }
            | Kind::PortWrite { .. }
            | Kind::AccessorScalarAccess { .. }
            | Kind::AtomicFence { .. }
            | Kind::SelectMachine { .. }
            | Kind::FloatResultPolicy { .. }
            | Kind::AtomicAccess { .. }
            | Kind::IeeeFloatCompare { .. }
            | Kind::IeeeFloatClassify { .. }
            | Kind::NearestIeeeFloatArithmetic { .. }
            | Kind::EstablishByteSequenceConcatenation { .. }
            | Kind::PackedIntegerUnary { .. }
            | Kind::PackedIntegerBinary { .. }
            | Kind::PackedFloatUnary { .. }
            | Kind::PackedFloatBinary { .. }
            | Kind::PackedIntegerTernary { .. }
            | Kind::PackedFloatTernary { .. }
            | Kind::EstablishAccessReference { .. }
            | Kind::BorrowAt { .. }
            | Kind::UpgradeMutability { .. }
            | Kind::StructuralByteSequenceFieldRead { .. }
            | Kind::StructuralByteSequenceFieldLength { .. }
            | Kind::ByteSequenceStore { .. }
            | Kind::StructuralByteSequenceFieldStore { .. }
            | Kind::StructuralByteViewFieldStore { .. }
            | Kind::StructuralByteSequenceFieldByteStore { .. }
            | Kind::HostedWriteByteI32 { .. }
            | Kind::AlphaConsoleReadByte { .. }
            | Kind::AlphaConsoleWriteByte { .. }
            | Kind::Constant(_)
            | Kind::WideIntegerConstant { .. }
            | Kind::BooleanNot { .. }
            | Kind::IntegerWiden { .. }
            | Kind::ScalarRepresentationView { .. }
            | Kind::ScalarSelect { .. }
            | Kind::ScalarClassify { .. }
            | Kind::ScalarDeclassify { .. }
            | Kind::IntegerExactCast { .. }
            | Kind::Call(_)
            | Kind::BoundarySettlement(_)
            | Kind::NormalizedForeignCall(_)
            | Kind::SaturatingBinary { .. }
            | Kind::TrappingBinary { .. }
            | Kind::TrappingConvert { .. }
            | Kind::WrappingRemainder { .. }
            | Kind::WrappingDivide { .. }
            | Kind::WrappingAdd { .. }
            | Kind::WrappingSubtract { .. }
            | Kind::WrappingMultiply { .. }
            | Kind::WrappingShiftLeft { .. }
            | Kind::WrappingShiftRight { .. }
            | Kind::ExactShiftLeft { .. }
            | Kind::ExactShiftRight { .. }
            | Kind::ExactBinary { .. }
            | Kind::BitwiseAnd { .. }
            | Kind::BitwiseOr { .. }
            | Kind::BitwiseXor { .. }
            | Kind::BitwiseNot { .. }
            | Kind::BitOp { .. }
            | Kind::Compare { .. } => Ok(false),
        }
    }

    fn apply_subpath(
        &mut self,
        address: Register,
        mut current_type: Option<StructuralTypeId>,
        path: &[StructuralPathSegment],
    ) -> Result<(), String> {
        let mut current_case = None;
        let mut pending_offset = 0i64;
        for segment in path {
            match *segment {
                StructuralPathSegment::Field(field_identity) => {
                    let (offset, field_type) = self.resolve_field_by_identity(
                        current_type.ok_or("missing type for element view subpath")?,
                        current_case,
                        field_identity,
                    )?;
                    let delta = i64::from(offset);
                    if let Some(sum) = pending_offset.checked_add(delta) {
                        pending_offset = sum;
                    } else {
                        self.flush_addr_offset(address, &mut pending_offset);
                        pending_offset = delta;
                    }
                    current_type = field_type;
                    current_case = None;
                }
                StructuralPathSegment::Case(case_id) => {
                    current_case = Some(case_id);
                }
                StructuralPathSegment::FixedIndex(index) => {
                    let (stride, element_type) = self.resolve_array_stride_and_element(
                        current_type.ok_or("missing type for element view fixed index")?,
                    )?;
                    let offset = (index as i64) * i64::from(stride);
                    if let Some(sum) = pending_offset.checked_add(offset) {
                        pending_offset = sum;
                    } else {
                        self.flush_addr_offset(address, &mut pending_offset);
                        pending_offset = offset;
                    }
                    current_type = element_type;
                    current_case = None;
                }
                StructuralPathSegment::Referent => {
                    self.flush_addr_offset(address, &mut pending_offset);
                    self.unary(Operation::Load(Access::Double, 0), address, address);
                    current_type = current_type.and_then(|ty| self.resolve_referent_type(ty));
                    current_case = None;
                }
                StructuralPathSegment::RuntimeIndex { .. } => {
                    return Err("unsupported runtime index inside element view subpath".into());
                }
                StructuralPathSegment::AllElements
                | StructuralPathSegment::RepresentationView { .. } => {}
                StructuralPathSegment::FixedRange { start, .. } => {
                    let (stride, _) = self.resolve_array_stride_and_element(
                        current_type.ok_or("missing type for element view range")?,
                    )?;
                    let offset = (start as i64) * i64::from(stride);
                    if let Some(sum) = pending_offset.checked_add(offset) {
                        pending_offset = sum;
                    } else {
                        self.flush_addr_offset(address, &mut pending_offset);
                        pending_offset = offset;
                    }
                    current_case = None;
                }
            }
        }
        self.flush_addr_offset(address, &mut pending_offset);
        Ok(())
    }

    fn byte_sequence_data_ptr(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        destination: Register,
    ) -> Result<(), String> {
        let value_type = self.address_of_path(place, path, indices, destination)?;
        let is_bounded_owned = value_type
            .and_then(|type_id| self.resolver.as_ref()?.declaration(type_id).ok())
            .is_some_and(|decl| {
                matches!(
                    decl.shape,
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. })
                )
            });
        if is_bounded_owned {
            self.unary(Operation::AddImmediate(8), destination, destination);
        } else {
            self.unary(Operation::Load(Access::Double, 0), destination, destination);
        }
        Ok(())
    }

    fn byte_sequence_operand_ptr(
        &mut self,
        operand: &ByteSequenceOperand,
        destination: Register,
    ) -> Result<ValueId, String> {
        match operand {
            ByteSequenceOperand::Whole { source, length } => {
                self.byte_sequence_data_ptr(source.place, &source.path, &[], destination)?;
                Ok(*length)
            }
            ByteSequenceOperand::Field {
                source,
                field,
                length,
            } => {
                let owner_type = self
                    .address_of_path(source.place, &source.path, &[], destination)?
                    .ok_or("missing owner type for ByteSequenceOperand::Field")?;
                let (offset, field_type) =
                    self.resolve_field_offset_and_type(owner_type, None, *field)?;
                if offset != 0 {
                    self.unary(
                        Operation::AddImmediate(i64::from(offset)),
                        destination,
                        destination,
                    );
                }
                let is_bounded_owned = field_type
                    .and_then(|type_id| self.resolver.as_ref()?.declaration(type_id).ok())
                    .is_some_and(|decl| {
                        matches!(
                            decl.shape,
                            StructuralTypeShape::ByteSequence(
                                ByteSequenceCarrier::BoundedOwned { .. }
                            )
                        )
                    });
                if is_bounded_owned {
                    self.unary(Operation::AddImmediate(8), destination, destination);
                } else {
                    self.unary(Operation::Load(Access::Double, 0), destination, destination);
                }
                Ok(*length)
            }
        }
    }

    fn byte_sequence_predicate(
        &mut self,
        destination: Register,
        pointer: Register,
        len: Register,
        predicate: ByteSequencePredicate,
    ) -> Result<(), String> {
        match predicate {
            ByteSequencePredicate::NonEmpty => {
                let done = self.label();
                self.constant(TEMP, 0);
                self.emit(Operation::Branch(Condition::Equal, done), NONE, len, NONE);
                self.constant(TEMP, 1);
                self.simple(Operation::Label(done));
                self.copy(destination, TEMP);
            }
            ByteSequencePredicate::NoNul | ByteSequencePredicate::AsciiOnly => {
                self.copy(THIRD, len);
                if predicate == ByteSequencePredicate::AsciiOnly {
                    self.constant(SECOND, 128);
                }
                let loop_head = self.label();
                let fail = self.label();
                let ok = self.label();
                let done = self.label();
                self.simple(Operation::Label(loop_head));
                self.emit(Operation::Branch(Condition::Equal, ok), NONE, THIRD, NONE);
                self.unary(Operation::Load(Access::Byte, 0), TEMP, pointer);
                if predicate == ByteSequencePredicate::NoNul {
                    self.emit(Operation::Branch(Condition::Equal, fail), NONE, TEMP, NONE);
                } else {
                    self.emit(
                        Operation::Branch(Condition::GreaterEqualUnsigned, fail),
                        NONE,
                        TEMP,
                        SECOND,
                    );
                }
                self.unary(Operation::AddImmediate(1), pointer, pointer);
                self.unary(Operation::AddImmediate(-1), THIRD, THIRD);
                self.simple(Operation::Jump(loop_head));
                self.simple(Operation::Label(ok));
                self.constant(TEMP, 1);
                self.simple(Operation::Jump(done));
                self.simple(Operation::Label(fail));
                self.constant(TEMP, 0);
                self.simple(Operation::Label(done));
                self.copy(destination, TEMP);
            }
            // @Incomplete: emit UTF-8 byte-sequence validation loop for RV64GC.
            ByteSequencePredicate::ValidUtf8 => {
                return Err("RISC-V ValidUtf8 predicate not yet implemented".into());
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn structural_access_tables_match_rv64() {
        assert_eq!(scalar_load_access(1, false), Access::Byte);
        assert_eq!(scalar_load_access(8, true), Access::ByteSigned);
        assert_eq!(scalar_load_access(16, false), Access::Half);
        assert_eq!(scalar_load_access(16, true), Access::HalfSigned);
        assert_eq!(scalar_load_access(32, false), Access::Word);
        assert_eq!(scalar_load_access(32, true), Access::WordSigned);
        assert_eq!(scalar_load_access(64, true), Access::Double);

        assert_eq!(scalar_store_access(8), Access::Byte);
        assert_eq!(scalar_store_access(16), Access::Half);
        assert_eq!(scalar_store_access(32), Access::Word);
        assert_eq!(scalar_store_access(64), Access::Double);

        assert_eq!(tag_access_for_bytes(1), Some(Access::Byte));
        assert_eq!(tag_access_for_bytes(2), Some(Access::Half));
        assert_eq!(tag_access_for_bytes(4), Some(Access::Word));
        assert_eq!(tag_access_for_bytes(8), Some(Access::Double));
        assert_eq!(tag_access_for_bytes(3), None);
    }

    #[test]
    fn stride_strength_reduction_and_bottom_tested_bulk_loops_work() {
        let mut data = Vec::new();
        let machine = MachineId::new(1).unwrap();
        let mut selector = Selector {
            machine,
            code: Vec::new(),
            locals: Vec::new(),
            local_layouts: Vec::new(),
            sret_slot: None,
            parallel_scalar_slots: Vec::new(),
            parallel_structural_slots: Vec::new(),
            float_values: Vec::new(),
            value_types: Vec::new(),
            resolver: None,
            layouts: None,
            data: &mut data,
            label_count: 0,
        };
        let index = Value(ValueId::new(1).unwrap());
        selector.add_scaled_index(SECOND, index, 1);
        assert_eq!(selector.code.len(), 1);
        assert_eq!(selector.code[0].operation, Operation::Binary(Alu::Add));

        selector.code.clear();
        selector.add_scaled_index(SECOND, index, 8);
        assert_eq!(selector.code.len(), 2);
        assert_eq!(selector.code[0].operation, Operation::ShiftLeft(3));
        assert_eq!(selector.code[1].operation, Operation::Binary(Alu::Add));

        selector.code.clear();
        selector.div_unsigned_by_stride(THIRD, 16);
        assert_eq!(selector.code.len(), 1);
        assert_eq!(selector.code[0].operation, Operation::ShiftRight(4, false));

        selector.code.clear();
        selector.zero_bytes(Fixed(A0), 75);
        // Bottom-tested 7-inst word loop + 2-byte + 1-byte inline tail = 9 insts, 0 Jumps.
        assert_eq!(selector.code.len(), 9);
        assert!(
            !selector
                .code
                .iter()
                .any(|inst| matches!(inst.operation, Operation::Jump(_)))
        );
        assert!(matches!(
            selector.code[6].operation,
            Operation::Branch(Condition::NotEqual, _)
        ));
    }
}
