// Lowers scalar/structural references (including 16-byte `{address, codec}`
// scalar descriptors), raw borrows, byte runs, and activation-storage claims
// for Alpha selection.

use super::*;

impl Selector<'_> {
    pub(super) fn is_scalar_ref_descriptor(&self, place: PlaceId) -> bool {
        self.place_meta(place)
            .is_some_and(|meta| meta.scalar_ref_descriptor)
    }

    pub(super) fn primitive_local_scalar(&self, place: PlaceId) -> Option<ClosedScalarType> {
        self.place_meta(place)
            .and_then(|meta| meta.primitive_scalar)
    }

    pub(super) fn scalar_type_for_place(&self, place: PlaceId) -> Result<ClosedScalarType, String> {
        if let Some(closed) = self.primitive_local_scalar(place) {
            return Ok(closed);
        }
        let ty = self.place_type(place)?;
        let Some(resolver) = self.resolver.as_ref() else {
            return Err(format!(
                "missing structural contract for scalar place {place:?}"
            ));
        };
        let declaration = resolver
            .declaration(ty)
            .map_err(|error| format!("unknown Alpha scalar type {ty:?}: {error:?}"))?;
        let StructuralTypeShape::PrimitiveScalar(scalar) = declaration.shape else {
            return Err(format!("Alpha place {place:?} is not a primitive scalar"));
        };
        ClosedScalarType::try_from(scalar)
            .map_err(|_| format!("unclosed Alpha scalar type for place {place:?}"))
    }

    pub(super) fn type_is_wide_scalar(&self, type_id: StructuralTypeId) -> bool {
        let Some(resolver) = self.resolver.as_ref() else {
            return false;
        };
        resolver.declaration(type_id).ok().is_some_and(|decl| {
            matches!(
                decl.shape,
                StructuralTypeShape::PrimitiveScalar(scalar)
                    if ClosedScalarType::try_from(scalar)
                        .ok()
                        .is_some_and(integer::is_wide_integer)
            )
        })
    }

    pub(super) fn type_is_wide_scalar_reference(&self, type_id: StructuralTypeId) -> bool {
        let Some(resolver) = self.resolver.as_ref() else {
            return false;
        };
        resolver.declaration(type_id).ok().is_some_and(|decl| {
            matches!(
                decl.shape,
                StructuralTypeShape::Reference { referent, .. }
                    if self.type_is_wide_scalar(referent)
            )
        })
    }

    pub(super) fn type_is_scalar_reference(&self, type_id: StructuralTypeId) -> bool {
        let Some(resolver) = self.resolver.as_ref() else {
            return false;
        };
        resolver.declaration(type_id).ok().is_some_and(|decl| {
            matches!(
                decl.shape,
                StructuralTypeShape::Reference { referent, .. }
                    if resolver
                        .declaration(referent)
                        .ok()
                        .is_some_and(|inner| matches!(
                            inner.shape,
                            StructuralTypeShape::PrimitiveScalar(scalar)
                                if !ClosedScalarType::try_from(scalar)
                                    .ok()
                                    .is_some_and(integer::is_wide_integer)
                        ))
            )
        })
    }

    pub(super) fn prefix_ends_at_scalar_reference(
        &self,
        place: PlaceId,
        prefix: &[StructuralPathSegment],
    ) -> bool {
        if prefix.is_empty() {
            return self.is_scalar_ref_descriptor(place);
        }
        let Some(resolver) = self.resolver.as_ref() else {
            return false;
        };
        let Ok(mut current_type) = self.place_type(place) else {
            return false;
        };
        let mut active_case: Option<StructuralCaseId> = None;
        for segment in prefix {
            match segment {
                StructuralPathSegment::Case(case_id) => {
                    active_case = Some(*case_id);
                }
                StructuralPathSegment::Field(identity) => {
                    let Ok(decl) = resolver.declaration(current_type) else {
                        return false;
                    };
                    let resolved = if decl.shape.sum_members().is_some() {
                        resolve_sum_field(resolver, current_type, active_case.take(), |field| {
                            field.identity == *identity
                        })
                    } else {
                        if active_case.is_some() {
                            return false;
                        }
                        resolve_record_field(resolver, current_type, |field| {
                            field.identity == *identity
                        })
                    };
                    let Ok(resolved) = resolved else {
                        return false;
                    };
                    let Some(next) = resolved.structural_type else {
                        return false;
                    };
                    current_type = next;
                }
                StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::RuntimeIndex { .. } => {
                    if active_case.is_some() {
                        return false;
                    }
                    let Ok(decl) = resolver.declaration(current_type) else {
                        return false;
                    };
                    match decl.shape {
                        StructuralTypeShape::FixedArray { element, .. }
                        | StructuralTypeShape::ElementView { element, .. } => {
                            current_type = element;
                        }
                        // Indexing a byte sequence yields a `u8` scalar byte,
                        // never a scalar reference descriptor.
                        StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::Record { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => return false,
                    }
                }
                StructuralPathSegment::Referent => {
                    if active_case.is_some() {
                        return false;
                    }
                    let Ok(decl) = resolver.declaration(current_type) else {
                        return false;
                    };
                    let StructuralTypeShape::Reference { referent, .. } = decl.shape else {
                        return false;
                    };
                    current_type = referent;
                }
                StructuralPathSegment::AllElements
                | StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::RepresentationView { .. } => return false,
            }
        }
        active_case.is_none() && self.type_is_scalar_reference(current_type)
    }

    // If `path` ends with `Referent` on a scalar-reference descriptor, resolves
    // the descriptor's address into `SCRATCH` and returns `Ok(true)`.
    pub(super) fn try_resolve_scalar_ref_descriptor_prefix(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<bool, String> {
        let Some((StructuralPathSegment::Referent, prefix)) = path.split_last() else {
            return Ok(false);
        };
        if !self.prefix_ends_at_scalar_reference(place, prefix) {
            return Ok(false);
        }
        if prefix.is_empty() {
            if !indices.is_empty() {
                return Err("Alpha unused runtime index on scalar reference referent".into());
            }
            self.local_address(place)?;
        } else {
            self.resolve_local_path(place, prefix, indices)?;
        }
        Ok(true)
    }

    // Loads a scalar through the 16-byte `{ address, codec }` descriptor pointed
    // to by `SCRATCH`, honoring the runtime `ScalarStorageCodec` byte width and
    // signedness without modifying `STRIDE`.
    pub(super) fn emit_load_encoded_scalar(&mut self, destination: ValueId) {
        self.call_helper(AlphaRuntimeHelper::LoadEncodedScalar);
        self.code.push(Instruction::Mov(Value(destination), TEMP4));
    }

    // Stores `source` through the 16-byte `{ address, codec }` descriptor pointed
    // to by `SCRATCH`, writing `codec % 256` little-endian bytes.
    pub(super) fn emit_store_encoded_scalar(&mut self, source: Register) {
        self.code.push(Instruction::Mov(TEMP4, source));
        self.call_helper(AlphaRuntimeHelper::StoreEncodedScalar);
    }

    pub(super) fn establish_reference(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        allow_upgrade: bool,
    ) -> Result<(), String> {
        if !allow_upgrade
            && let Ok(dest_ty) = self.place_type(destination)
            && let Some(resolver) = self.resolver.as_ref()
            && let Ok(decl) = resolver.declaration(dest_ty)
            && matches!(
                decl.shape,
                StructuralTypeShape::Reference {
                    access: StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow,
                    ..
                }
            )
            && self.is_readonly_param(source)
        {
            return Err("Alpha cannot establish a mutable reference from a shared borrow".into());
        }
        if self.is_scalar_ref_descriptor(destination) {
            if path.is_empty() && indices.is_empty() && self.is_scalar_ref_descriptor(source) {
                self.local_address(source)?;
                self.code.push(Instruction::Mov(TEMP2, SCRATCH));
                self.local_address(destination)?;
                self.code.push(Instruction::Mov(TEMP1, SCRATCH));
                self.emit_copy_ptr_bytes(16);
                return Ok(());
            }
            if self.try_resolve_scalar_ref_descriptor_prefix(source, path, indices)? {
                self.code.push(Instruction::Mov(TEMP2, SCRATCH));
                self.local_address(destination)?;
                self.code.push(Instruction::Mov(TEMP1, SCRATCH));
                self.emit_copy_ptr_bytes(16);
                return Ok(());
            }
            let closed = if path.is_empty() && indices.is_empty() {
                self.local_address(source)?;
                self.scalar_type_for_place(source)?
            } else {
                let projected = self.resolve_local_path(source, path, indices)?;
                projected
                    .leaf_scalar
                    .ok_or("Alpha scalar reference target is not a scalar")?
            };
            let codec = scalar_codec_for_closed(closed)?;
            self.code.push(Instruction::Mov(TEMP1, SCRATCH));
            self.local_address(destination)?;
            self.code.extend([
                Instruction::Store(SCRATCH, TEMP1),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Imm(TEMP2, codec),
                Instruction::Store(SCRATCH, TEMP2),
            ]);
            return Ok(());
        }
        let copy_local_ref_pointer = path.is_empty()
            && indices.is_empty()
            && !self.is_param_pointer(source)
            && self
                .place_type(source)
                .ok()
                .zip(self.place_type(destination).ok())
                .is_some_and(|(src_ty, dst_ty)| {
                    self.resolver.as_ref().is_some_and(|resolver| {
                        matches!(
                            (
                                resolver.declaration(src_ty).map(|decl| &decl.shape),
                                resolver.declaration(dst_ty).map(|decl| &decl.shape),
                            ),
                            (
                                Ok(StructuralTypeShape::Reference {
                                    referent: src_ref,
                                    ..
                                }),
                                Ok(StructuralTypeShape::Reference {
                                    referent: dst_ref,
                                    ..
                                }),
                            ) if src_ref == dst_ref
                        )
                    })
                });
        if path.is_empty() && indices.is_empty() {
            self.local_address(source)?;
        } else {
            self.resolve_local_path(source, path, indices)?;
        }
        if copy_local_ref_pointer {
            self.code.push(Instruction::Load(TEMP1, SCRATCH));
        } else {
            self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        }
        self.local_address(destination)?;
        self.code.push(Instruction::Store(SCRATCH, TEMP1));
        Ok(())
    }

    pub(super) fn establish_storage_reference(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        path: &[StructuralPathSegment],
        storage: terminal_psi::ReferenceStorageView,
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(), String> {
        let destination_type = self.place_type(destination)?;
        let (access, referent) = {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha storage reference")?;
            let declaration = resolver
                .declaration(destination_type)
                .map_err(|error| format!("unknown Alpha storage reference type: {error:?}"))?;
            match declaration.shape {
                StructuralTypeShape::Reference { access, referent } => (access, referent),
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
                | StructuralTypeShape::TypeParameter => {
                    return Err("Alpha storage reference result is not a reference type".into());
                }
            }
        };
        if matches!(
            access,
            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
        ) && self.is_readonly_param(source)
        {
            return Err(
                "Alpha cannot establish a mutable storage reference from a shared borrow".into(),
            );
        }
        if let Some(offset_type) = self.value_type(storage.byte_offset)
            && !matches!(
                offset_type,
                ClosedScalarType::Integer(integer)
                    if integer.sign() == IntegerSign::Unsigned && integer.bits() == 64
            )
        {
            return Err("Alpha storage reference byte offset must be u64".into());
        }
        if path.is_empty() && indices.is_empty() {
            let deref_local_ref = self.is_scalar_ref_descriptor(source)
                || (!self.is_param_pointer(source)
                    && self.place_type(source).ok().is_some_and(|src_ty| {
                        self.resolver.as_ref().is_some_and(|resolver| {
                            matches!(
                                resolver
                                    .declaration(src_ty)
                                    .map(|declaration| &declaration.shape),
                                Ok(StructuralTypeShape::Reference { .. })
                            )
                        })
                    }));
            self.local_address(source)?;
            if deref_local_ref {
                self.code.push(Instruction::Load(SCRATCH, SCRATCH));
            }
        } else {
            self.resolve_local_path(source, path, indices)?;
        }
        self.code
            .push(Instruction::Add(SCRATCH, Value(storage.byte_offset)));
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        if self.is_scalar_ref_descriptor(destination) {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha scalar storage reference")?;
            let referent_declaration = resolver
                .declaration(referent)
                .map_err(|error| format!("unknown Alpha storage referent type: {error:?}"))?;
            let stored = storage
                .projection_scalar(&referent_declaration.shape)
                .ok_or("Alpha scalar storage reference missing stored scalar type")?;
            let effective = match referent_declaration.shape {
                StructuralTypeShape::PrimitiveScalar(logical)
                    if terminal_semantics::reference_storage_byte_width(stored)
                        == terminal_semantics::reference_storage_byte_width(logical) =>
                {
                    logical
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
                | StructuralTypeShape::TypeParameter => stored,
            };
            let closed = ClosedScalarType::try_from(effective)
                .map_err(|_| "Alpha storage reference scalar type is not closed")?;
            let codec = scalar_codec_for_closed(closed)?;
            self.local_address(destination)?;
            self.code.extend([
                Instruction::Store(SCRATCH, TEMP1),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Imm(TEMP2, codec),
                Instruction::Store(SCRATCH, TEMP2),
            ]);
            return Ok(());
        }
        self.local_address(destination)?;
        self.code.push(Instruction::Store(SCRATCH, TEMP1));
        Ok(())
    }

    pub(super) fn establish_access_reference(
        &mut self,
        destination: PlaceId,
        source: &terminal_psi::StructuralArgument,
        correspondence: &abstract_operations::AccessReferenceBacking,
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(), String> {
        if source.access == StructuralAccess::Owned {
            return Err("Alpha EstablishAccessReference requires a borrowed source".into());
        }
        let destination_type = self.place_type(destination)?;
        let (access, referent) = {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha EstablishAccessReference")?;
            let declaration = resolver
                .declaration(destination_type)
                .map_err(|error| format!("unknown Alpha access reference type: {error:?}"))?;
            match declaration.shape {
                StructuralTypeShape::Reference { access, referent } => (access, referent),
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
                | StructuralTypeShape::TypeParameter => {
                    return Err("Alpha access reference result is not a reference type".into());
                }
            }
        };
        if matches!(
            access,
            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
        ) && (source.access == StructuralAccess::SharedBorrow
            || self.is_readonly_param(source.place))
        {
            return Err(
                "Alpha cannot establish a mutable access reference from a shared borrow".into(),
            );
        }
        match correspondence {
            abstract_operations::AccessReferenceBacking::OrdinaryRam(_) => {
                self.establish_reference(destination, source.place, &source.path, indices, false)
            }
            abstract_operations::AccessReferenceBacking::Resident(backing) => {
                let base_identity = {
                    let resolver = self
                        .resolver
                        .as_ref()
                        .ok_or("missing structural contract for Alpha resident access reference")?;
                    let owner_declaration =
                        resolver.declaration(backing.owner).map_err(|error| {
                            format!("unknown Alpha resident access owner type: {error:?}")
                        })?;
                    let StructuralTypeShape::Record { fields, .. } = &owner_declaration.shape
                    else {
                        return Err("Alpha resident access owner must be a record".into());
                    };
                    fields
                        .iter()
                        .find(|field| field.id == backing.roles.base)
                        .ok_or("Alpha resident access owner missing base field")?
                        .identity
                };
                let mut path = Vec::with_capacity(source.path.len() + 1);
                path.extend_from_slice(&source.path);
                path.push(StructuralPathSegment::Field(base_identity));
                self.resolve_local_path(source.place, &path, indices)?;
                self.code.push(Instruction::Load(TEMP1, SCRATCH));
                if self.is_scalar_ref_descriptor(destination) {
                    let resolver = self
                        .resolver
                        .as_ref()
                        .ok_or("missing structural contract for Alpha resident scalar reference")?;
                    let referent_declaration = resolver.declaration(referent).map_err(|error| {
                        format!("unknown Alpha resident scalar referent type: {error:?}")
                    })?;
                    let StructuralTypeShape::PrimitiveScalar(scalar) = referent_declaration.shape
                    else {
                        return Err(
                            "Alpha resident scalar access reference referent is not a scalar"
                                .into(),
                        );
                    };
                    let closed = ClosedScalarType::try_from(scalar)
                        .map_err(|_| "Alpha resident scalar access reference is not closed")?;
                    let codec = scalar_codec_for_closed(closed)?;
                    self.local_address(destination)?;
                    self.code.extend([
                        Instruction::Store(SCRATCH, TEMP1),
                        Instruction::Add(SCRATCH, STRIDE),
                        Instruction::Imm(TEMP2, codec),
                        Instruction::Store(SCRATCH, TEMP2),
                    ]);
                    return Ok(());
                }
                self.local_address(destination)?;
                self.code.push(Instruction::Store(SCRATCH, TEMP1));
                Ok(())
            }
            abstract_operations::AccessReferenceBacking::BorrowedExtent(_) => Err(
                "Alpha EstablishAccessReference does not allow direct BorrowedExtent backing"
                    .into(),
            ),
        }
    }

    pub(super) fn upgrade_mutability(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(), String> {
        let destination_type = self.place_type(destination)?;
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha UpgradeMutability")?;
        let declaration = resolver
            .declaration(destination_type)
            .map_err(|error| format!("unknown Alpha UpgradeMutability type: {error:?}"))?;
        if matches!(
            declaration.shape,
            StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
        ) {
            if path.is_empty() && indices.is_empty() {
                self.local_address(source)?;
            } else {
                self.resolve_local_path(source, path, indices)?;
            }
            self.code.push(Instruction::Mov(TEMP2, SCRATCH));
            self.local_address(destination)?;
            self.code.push(Instruction::Mov(TEMP1, SCRATCH));
            self.emit_copy_ptr_bytes(16);
            return Ok(());
        }
        self.establish_reference(destination, source, path, indices, true)
    }

    pub(super) fn borrow_at(
        &mut self,
        destination: PlaceId,
        address: ValueId,
        element_count: Option<ValueId>,
    ) -> Result<(), String> {
        if let Some(count) = element_count {
            self.local_address(destination)?;
            self.code.extend([
                Instruction::Store(SCRATCH, Value(address)),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Store(SCRATCH, Value(count)),
            ]);
            return Ok(());
        }
        if self.is_scalar_ref_descriptor(destination) {
            let dest_ty = self.place_type(destination)?;
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha BorrowAt")?;
            let declaration = resolver
                .declaration(dest_ty)
                .map_err(|error| format!("unknown Alpha BorrowAt type: {error:?}"))?;
            let StructuralTypeShape::Reference { referent, .. } = declaration.shape else {
                return Err(format!(
                    "Alpha BorrowAt expected reference type {dest_ty:?}"
                ));
            };
            let ref_declaration = resolver
                .declaration(referent)
                .map_err(|error| format!("unknown Alpha BorrowAt referent: {error:?}"))?;
            let StructuralTypeShape::PrimitiveScalar(scalar) = ref_declaration.shape else {
                return Err("Alpha scalar BorrowAt referent is not a primitive scalar".into());
            };
            let closed = ClosedScalarType::try_from(scalar)
                .map_err(|_| format!("unclosed Alpha BorrowAt scalar {scalar:?}"))?;
            let codec = scalar_codec_for_closed(closed)?;
            self.local_address(destination)?;
            self.code.extend([
                Instruction::Store(SCRATCH, Value(address)),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Imm(TEMP2, codec),
                Instruction::Store(SCRATCH, TEMP2),
            ]);
            return Ok(());
        }
        self.local_address(destination)?;
        self.code.push(Instruction::Store(SCRATCH, Value(address)));
        Ok(())
    }

    fn follow_resident_pointer_offsets(
        &mut self,
        place: PlaceId,
        pointer_offsets: &[u32],
    ) -> Result<(), String> {
        self.local_address(place)?;
        for &offset in pointer_offsets {
            if offset != 0 {
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(offset)),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
            self.code.push(Instruction::Load(SCRATCH, SCRATCH));
        }
        Ok(())
    }

    pub(super) fn core_resident_store(
        &mut self,
        address: ValueId,
        value: &target_vocabulary::CoreResidentValueSource,
    ) -> Result<(), String> {
        match value {
            target_vocabulary::CoreResidentValueSource::Scalar {
                value: scalar_val,
                byte_size,
                ..
            } => {
                let width = u8::try_from(*byte_size).map_err(|_| {
                    format!("unsupported Alpha CoreResidentStore width {byte_size}")
                })?;
                self.code.push(Instruction::Mov(SCRATCH, Value(address)));
                self.store_value_le_bytes(*scalar_val, width)
            }
            target_vocabulary::CoreResidentValueSource::Structural {
                source,
                pointer_offsets,
                byte_offset,
                byte_size,
            } => {
                if *byte_size > 0 {
                    self.follow_resident_pointer_offsets(source.place, pointer_offsets)?;
                    if *byte_offset != 0 {
                        self.code.extend([
                            Instruction::Imm(RIGHT_SCRATCH, u64::from(*byte_offset)),
                            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                        ]);
                    }
                    self.code.extend([
                        Instruction::Mov(TEMP2, SCRATCH),
                        Instruction::Mov(TEMP1, Value(address)),
                    ]);
                    self.emit_copy_ptr_bytes(*byte_size);
                }
                Ok(())
            }
            target_vocabulary::CoreResidentValueSource::ZeroBytes { byte_length } => {
                let word_loop = self.label();
                let byte_loop = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP1, Value(address)),
                    Instruction::Mov(TEMP2, Value(*byte_length)),
                    Instruction::Imm(TEMP3, 0),
                    Instruction::Imm(AUXILIARY, 1),
                    Instruction::Label(word_loop),
                    Instruction::JumpLess(TEMP2, STRIDE, byte_loop),
                    Instruction::Store(TEMP1, TEMP3),
                    Instruction::Add(TEMP1, STRIDE),
                    Instruction::Sub(TEMP2, STRIDE),
                    Instruction::Jump(word_loop),
                    Instruction::Label(byte_loop),
                    Instruction::JumpZero(TEMP2, done),
                    Instruction::StoreByte(TEMP1, TEMP3),
                    Instruction::Add(TEMP1, AUXILIARY),
                    Instruction::Sub(TEMP2, AUXILIARY),
                    Instruction::Jump(byte_loop),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            target_vocabulary::CoreResidentValueSource::CopyBytes {
                source_address,
                byte_length,
            } => {
                let word_loop = self.label();
                let byte_loop = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP1, Value(address)),
                    Instruction::Mov(TEMP2, Value(*source_address)),
                    Instruction::Mov(TEMP3, Value(*byte_length)),
                    Instruction::Imm(AUXILIARY, 1),
                    Instruction::Label(word_loop),
                    Instruction::JumpLess(TEMP3, STRIDE, byte_loop),
                    Instruction::Load(RIGHT_SCRATCH, TEMP2),
                    Instruction::Store(TEMP1, RIGHT_SCRATCH),
                    Instruction::Add(TEMP1, STRIDE),
                    Instruction::Add(TEMP2, STRIDE),
                    Instruction::Sub(TEMP3, STRIDE),
                    Instruction::Jump(word_loop),
                    Instruction::Label(byte_loop),
                    Instruction::JumpZero(TEMP3, done),
                    Instruction::LoadByte(RIGHT_SCRATCH, TEMP2),
                    Instruction::StoreByte(TEMP1, RIGHT_SCRATCH),
                    Instruction::Add(TEMP1, AUXILIARY),
                    Instruction::Add(TEMP2, AUXILIARY),
                    Instruction::Sub(TEMP3, AUXILIARY),
                    Instruction::Jump(byte_loop),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
        }
    }

    pub(super) fn core_resident_load(
        &mut self,
        destination: PlaceId,
        address: ValueId,
        value_offset: u32,
        value_byte_size: u32,
    ) -> Result<(), String> {
        if value_byte_size > 0 {
            self.local_address(destination)?;
            if value_offset != 0 {
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(value_offset)),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
            self.code.extend([
                Instruction::Mov(TEMP1, SCRATCH),
                Instruction::Mov(TEMP2, Value(address)),
            ]);
            self.emit_copy_ptr_bytes(value_byte_size);
        }
        Ok(())
    }

    pub(super) fn core_resident_project(
        &mut self,
        destination: PlaceId,
        address_source: &target_vocabulary::CoreResidentAddressSource,
        scalar_codec: Option<u64>,
    ) -> Result<(), String> {
        let slice_count = match address_source {
            target_vocabulary::CoreResidentAddressSource::ScalarAddress(address) => {
                self.code.push(Instruction::Mov(TEMP1, Value(*address)));
                None
            }
            target_vocabulary::CoreResidentAddressSource::Slice { base, count } => {
                self.code.push(Instruction::Mov(TEMP1, Value(*base)));
                Some(*count)
            }
            target_vocabulary::CoreResidentAddressSource::PinnedField {
                source,
                pointer_offsets,
                addr_offset,
                field_byte_offset,
            } => {
                self.follow_resident_pointer_offsets(source.place, pointer_offsets)?;
                if *addr_offset != 0 {
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, u64::from(*addr_offset)),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                }
                self.code.push(Instruction::Load(TEMP1, SCRATCH));
                if *field_byte_offset != 0 {
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, u64::from(*field_byte_offset)),
                        Instruction::Add(TEMP1, RIGHT_SCRATCH),
                    ]);
                }
                None
            }
            target_vocabulary::CoreResidentAddressSource::PlaceAddress {
                source,
                pointer_offsets,
                byte_offset,
            } => {
                self.follow_resident_pointer_offsets(source.place, pointer_offsets)?;
                if *byte_offset != 0 {
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, u64::from(*byte_offset)),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                }
                self.code.push(Instruction::Mov(TEMP1, SCRATCH));
                None
            }
        };
        self.local_address(destination)?;
        self.code.push(Instruction::Store(SCRATCH, TEMP1));
        match (slice_count, scalar_codec) {
            (Some(count), None) => {
                self.code.extend([
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, Value(count)),
                ]);
            }
            (None, Some(codec_bits)) => {
                self.code.extend([
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Imm(TEMP2, codec_bits),
                    Instruction::Store(SCRATCH, TEMP2),
                ]);
            }
            (None, None) => {}
            (Some(_), Some(_)) => {
                return Err(
                    "Alpha CoreResidentProject cannot carry both slice count and scalar codec"
                        .into(),
                );
            }
        }
        Ok(())
    }

    pub(super) fn establish_activation_claim(
        &mut self,
        destination: PlaceId,
        result_type: StructuralTypeId,
        bound: u64,
        committed: ValueId,
        established_case: StructuralCaseId,
        rejected_case: StructuralCaseId,
        layout: &ConventionalSumLayout,
    ) -> Result<(), String> {
        if let Some(resolver) = self.resolver.as_ref() {
            let declaration = resolver
                .declaration(result_type)
                .map_err(|error| format!("unknown Alpha activation claim type: {error:?}"))?;
            let StructuralTypeShape::Sum { cases } = &declaration.shape else {
                return Err("Alpha activation claim result is not a sum type".into());
            };
            if terminal_psi::structural_case_position(cases, established_case) != Some(0)
                || terminal_psi::structural_case_position(cases, rejected_case) != Some(1)
                || cases.len() != 2
                || cases[0].fields.len() != 1
                || !cases[1].fields.is_empty()
            {
                return Err("Alpha activation claim sum shape does not match fixed ABI".into());
            }
        }
        if layout.tag_shape.byte_size != 4
            || !layout.has_ordinal_case_tags()
            || layout.cases.len() != 2
            || layout.cases[0].fields.len() != 1
        {
            return Err("Alpha activation claim layout does not match fixed two-case ABI".into());
        }
        if let Some(committed_type) = self.value_type(committed)
            && !matches!(
                committed_type,
                ClosedScalarType::Integer(integer)
                    if integer.bits() == 64
                        && integer.sign() == IntegerSign::Unsigned
                        && integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed
            )
        {
            return Err("Alpha activation claim committed length must be fixed u64".into());
        }
        let bound_bytes = u32::try_from(bound)
            .map_err(|_| "Alpha activation claim bound exceeds frame geometry")?;
        // Place the claim's backing buffer inline after the sum value in the
        // same frame slot: 8-byte aligned committed-length header followed by
        // `bound` payload bytes.
        let backing_offset = layout
            .shape
            .byte_size
            .checked_add(7)
            .map(|size| size & !7)
            .ok_or("Alpha activation claim backing offset overflow")?;
        let payload_offset = backing_offset
            .checked_add(8)
            .ok_or("Alpha activation claim payload offset overflow")?;
        let total = payload_offset
            .checked_add(bound_bytes)
            .ok_or("Alpha activation claim total size overflow")?;
        let descriptor_offset = layout.cases[0].fields[0].byte_offset;
        let descriptor_len_offset = descriptor_offset
            .checked_add(8)
            .ok_or("Alpha activation claim descriptor offset overflow")?;

        self.zero_local_words(destination, total)?;

        // Tag = u64::from(bound < committed) (unsigned): 0 = Established, 1 = Rejected.
        let rejected = self.label();
        let tag_done = self.label();
        self.code.extend([
            Instruction::Imm(TEMP5, 0),
            Instruction::Imm(AUXILIARY, 1u64 << 63),
            Instruction::Imm(TEMP1, bound ^ (1u64 << 63)),
            Instruction::Mov(TEMP2, Value(committed)),
            Instruction::Add(TEMP2, AUXILIARY),
            Instruction::JumpLess(TEMP1, TEMP2, rejected),
            Instruction::Jump(tag_done),
            Instruction::Label(rejected),
            Instruction::Imm(TEMP5, 1),
            Instruction::Label(tag_done),
        ]);
        self.local_address(destination)?;
        if layout.tag_byte_offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.tag_byte_offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.store_le_bytes(TEMP5, 4)?;

        // Write backing data pointer (`&destination + payload_offset`) and committed length.
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Imm(RIGHT_SCRATCH, u64::from(payload_offset)),
            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            Instruction::Mov(TEMP6, SCRATCH),
        ]);
        self.store_place_u64(destination, descriptor_offset, TEMP6)?;
        self.store_place_u64(destination, descriptor_len_offset, Value(committed))?;
        self.store_place_u64(destination, backing_offset, Value(committed))?;
        Ok(())
    }

    pub(super) fn divide_activation_claim(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        layout: &ConventionalSumLayout,
        is_split: bool,
    ) -> Result<(), String> {
        if layout.tag_shape.byte_size != 4
            || !layout.has_ordinal_case_tags()
            || layout.cases.len() != 2
            || layout.cases[0].fields.is_empty()
        {
            return Err("Alpha activation claim division layout does not match fixed ABI".into());
        }
        self.zero_local_words(destination, layout.shape.byte_size)?;
        self.code.push(Instruction::Imm(TEMP5, 0));
        self.local_address(destination)?;
        if layout.tag_byte_offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.tag_byte_offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.store_le_bytes(TEMP5, 4)?;
        self.load_place_u64(source, 0, TEMP5)?;
        self.load_place_u64(source, WORD_BYTES as u32, TEMP6)?;
        let fields = if is_split {
            layout.cases[0].fields.as_slice()
        } else {
            &layout.cases[0].fields[..1]
        };
        for field in fields {
            let len_offset = field
                .byte_offset
                .checked_add(8)
                .ok_or("Alpha activation claim division field offset overflow")?;
            self.store_place_u64(destination, field.byte_offset, TEMP5)?;
            self.store_place_u64(destination, len_offset, TEMP6)?;
        }
        Ok(())
    }
}
