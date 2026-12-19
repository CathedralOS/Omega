// Lowers scalar/structural references (including 16-byte `{address, codec}`
// scalar descriptors), raw borrows, byte runs, and activation-storage claims
// for Alpha selection.

use super::*;

impl Selector<'_> {
    pub(super) fn is_scalar_ref_descriptor(&self, place: PlaceId) -> bool {
        self.scalar_ref_descriptors.binary_search(&place).is_ok()
    }

    pub(super) fn primitive_local_scalar(&self, place: PlaceId) -> Option<ClosedScalarType> {
        self.primitive_locals
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .ok()
            .map(|pos| self.primitive_locals[pos].1)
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
        let decl = resolver
            .declaration(ty)
            .map_err(|err| format!("unknown Alpha scalar type {ty:?}: {err:?}"))?;
        let StructuralTypeShape::PrimitiveScalar(scalar) = decl.shape else {
            return Err(format!("Alpha place {place:?} is not a primitive scalar"));
        };
        ClosedScalarType::try_from(scalar)
            .map_err(|_| format!("unclosed Alpha scalar type for place {place:?}"))
    }

    pub(super) fn type_is_scalar_reference(&self, ty: StructuralTypeId) -> bool {
        let Some(resolver) = self.resolver.as_ref() else {
            return false;
        };
        resolver.declaration(ty).ok().is_some_and(|decl| {
            matches!(
                decl.shape,
                StructuralTypeShape::Reference { referent, .. }
                    if resolver
                        .declaration(referent)
                        .ok()
                        .is_some_and(|inner| matches!(inner.shape, StructuralTypeShape::PrimitiveScalar(_)))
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
                        resolve_sum_field(resolver, current_type, active_case.take(), |f| {
                            f.identity == *identity
                        })
                    } else {
                        if active_case.is_some() {
                            return false;
                        }
                        resolve_record_field(resolver, current_type, |f| f.identity == *identity)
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
        let loop_label = self.label();
        let after_load = self.label();
        let check_width = self.label();
        let do_sext = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Load(TEMP1, SCRATCH),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(TEMP2, SCRATCH),
            Instruction::Imm(AUXILIARY, 256),
            Instruction::Mov(TEMP3, TEMP2),
            Instruction::Mod(TEMP3, AUXILIARY),
            Instruction::Div(TEMP2, AUXILIARY),
            Instruction::Imm(TEMP4, 0),
            Instruction::Imm(TEMP5, 1),
            Instruction::Mov(TEMP6, TEMP3),
            Instruction::Imm(TEMP7, 1),
            Instruction::Label(loop_label),
            Instruction::JumpZero(TEMP6, after_load),
            Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
            Instruction::Mul(RIGHT_SCRATCH, TEMP5),
            Instruction::Add(TEMP4, RIGHT_SCRATCH),
            Instruction::Add(TEMP1, TEMP7),
            Instruction::Mul(TEMP5, AUXILIARY),
            Instruction::Sub(TEMP6, TEMP7),
            Instruction::Jump(loop_label),
            Instruction::Label(after_load),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::JumpEqual(TEMP2, RIGHT_SCRATCH, check_width),
            Instruction::Jump(done),
            Instruction::Label(check_width),
            Instruction::JumpLess(TEMP3, STRIDE, do_sext),
            Instruction::Jump(done),
            Instruction::Label(do_sext),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mov(AUXILIARY, TEMP5),
            Instruction::Div(AUXILIARY, RIGHT_SCRATCH),
            Instruction::JumpLess(TEMP4, AUXILIARY, done),
            Instruction::Sub(TEMP4, TEMP5),
            Instruction::Label(done),
            Instruction::Mov(Value(destination), TEMP4),
        ]);
    }

    // Stores `source` through the 16-byte `{ address, codec }` descriptor pointed
    // to by `SCRATCH`, writing `codec % 256` little-endian bytes.
    pub(super) fn emit_store_encoded_scalar(&mut self, source: Register) {
        let loop_label = self.label();
        let shift_nonneg = self.label();
        let after_shift = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Mov(TEMP4, source),
            Instruction::Load(TEMP1, SCRATCH),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(TEMP2, SCRATCH),
            Instruction::Imm(AUXILIARY, 256),
            Instruction::Mod(TEMP2, AUXILIARY),
            Instruction::Imm(TEMP3, 1),
            Instruction::Imm(TEMP5, 0),
            Instruction::Imm(TEMP6, 1u64 << 63),
            Instruction::Imm(TEMP7, 1u64 << 55),
            Instruction::Label(loop_label),
            Instruction::JumpZero(TEMP2, done),
            Instruction::StoreByte(TEMP1, TEMP4),
            // Alpha DIV is signed; clear bit 63 before dividing by 256 so negative
            // and >= 2^63 values perform an exact unsigned logical right shift by 8.
            Instruction::JumpLess(TEMP5, TEMP4, shift_nonneg),
            Instruction::JumpEqual(TEMP4, TEMP5, shift_nonneg),
            Instruction::Sub(TEMP4, TEMP6),
            Instruction::Div(TEMP4, AUXILIARY),
            Instruction::Add(TEMP4, TEMP7),
            Instruction::Jump(after_shift),
            Instruction::Label(shift_nonneg),
            Instruction::Div(TEMP4, AUXILIARY),
            Instruction::Label(after_shift),
            Instruction::Add(TEMP1, TEMP3),
            Instruction::Sub(TEMP2, TEMP3),
            Instruction::Jump(loop_label),
            Instruction::Label(done),
        ]);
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
            && self.readonly_param_places.binary_search(&source).is_ok()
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
        let copy_local_ref_ptr = path.is_empty()
            && indices.is_empty()
            && self.param_pointers.binary_search(&source).is_err()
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
        if copy_local_ref_ptr {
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
        let dest_ty = self.place_type(destination)?;
        let (access, referent) = {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha storage reference")?;
            let decl = resolver
                .declaration(dest_ty)
                .map_err(|err| format!("unknown Alpha storage reference type: {err:?}"))?;
            match decl.shape {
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
        ) && self.readonly_param_places.binary_search(&source).is_ok()
        {
            return Err(
                "Alpha cannot establish a mutable storage reference from a shared borrow".into(),
            );
        }
        if let Ok(idx) = self
            .value_types
            .binary_search_by_key(&storage.byte_offset, |&(id, _)| id)
        {
            let offset_type = self.value_types[idx].1;
            if !matches!(
                offset_type,
                ClosedScalarType::Integer(integer)
                    if integer.sign() == IntegerSign::Unsigned && integer.bits() == 64
            ) {
                return Err("Alpha storage reference byte offset must be u64".into());
            }
        }
        if path.is_empty() && indices.is_empty() {
            let deref_local_ref = self.is_scalar_ref_descriptor(source)
                || (self.param_pointers.binary_search(&source).is_err()
                    && self.place_type(source).ok().is_some_and(|src_ty| {
                        self.resolver.as_ref().is_some_and(|resolver| {
                            matches!(
                                resolver.declaration(src_ty).map(|decl| &decl.shape),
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
            let referent_decl = resolver
                .declaration(referent)
                .map_err(|err| format!("unknown Alpha storage referent type: {err:?}"))?;
            let stored = storage
                .projection_scalar(&referent_decl.shape)
                .ok_or("Alpha scalar storage reference missing stored scalar type")?;
            let effective = match referent_decl.shape {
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
        let dest_ty = self.place_type(destination)?;
        let (access, referent) = {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha EstablishAccessReference")?;
            let decl = resolver
                .declaration(dest_ty)
                .map_err(|err| format!("unknown Alpha access reference type: {err:?}"))?;
            match decl.shape {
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
            || self
                .readonly_param_places
                .binary_search(&source.place)
                .is_ok())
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
                    let owner_decl = resolver.declaration(backing.owner).map_err(|err| {
                        format!("unknown Alpha resident access owner type: {err:?}")
                    })?;
                    let StructuralTypeShape::Record { fields, .. } = &owner_decl.shape else {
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
                    let referent_decl = resolver.declaration(referent).map_err(|err| {
                        format!("unknown Alpha resident scalar referent type: {err:?}")
                    })?;
                    let StructuralTypeShape::PrimitiveScalar(scalar) = referent_decl.shape else {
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
        let dest_ty = self.place_type(destination)?;
        let resolver = self
            .resolver
            .as_ref()
            .ok_or("missing structural contract for Alpha UpgradeMutability")?;
        let decl = resolver
            .declaration(dest_ty)
            .map_err(|err| format!("unknown Alpha UpgradeMutability type: {err:?}"))?;
        if matches!(
            decl.shape,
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
            let decl = resolver
                .declaration(dest_ty)
                .map_err(|err| format!("unknown Alpha BorrowAt type: {err:?}"))?;
            let StructuralTypeShape::Reference { referent, .. } = decl.shape else {
                return Err(format!(
                    "Alpha BorrowAt expected reference type {dest_ty:?}"
                ));
            };
            let ref_decl = resolver
                .declaration(referent)
                .map_err(|err| format!("unknown Alpha BorrowAt referent: {err:?}"))?;
            let StructuralTypeShape::PrimitiveScalar(scalar) = ref_decl.shape else {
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

    pub(super) fn initialize_byte_run(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        source_base_offset: u32,
        source_length_offset: u32,
        result_base_offset: u32,
        result_length_offset: u32,
        result_count_offset: u32,
        element_layout: Option<(u64, u32)>,
    ) -> Result<(), String> {
        self.load_place_u64(source, source_base_offset, TEMP5)?;
        self.load_place_u64(source, source_length_offset, TEMP6)?;
        self.store_place_u64(destination, result_base_offset, TEMP5)?;
        self.store_place_u64(destination, result_length_offset, TEMP6)?;
        if let Some((elem_size, elem_align)) = element_layout {
            let rejected = self.label();
            self.code.extend([
                Instruction::Imm(TEMP7, 0),
                Instruction::Imm(AUXILIARY, 1u64 << 63),
                Instruction::Mov(TEMP1, TEMP6),
                Instruction::Add(TEMP1, AUXILIARY),
                Instruction::Imm(TEMP2, elem_size ^ (1u64 << 63)),
                Instruction::JumpLess(TEMP1, TEMP2, rejected),
            ]);
            if elem_align > 1 {
                let aligned = self.label();
                self.code.extend([
                    Instruction::Mov(SCRATCH, TEMP5),
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(elem_align)),
                ]);
                self.div_rem_u64(true);
                self.code.extend([
                    Instruction::JumpZero(SCRATCH, aligned),
                    Instruction::Jump(rejected),
                    Instruction::Label(aligned),
                ]);
            }
            self.code.push(Instruction::Imm(TEMP7, 1));
            if elem_size > 0 {
                let zero_loop = self.label();
                let zero_done = self.label();
                if elem_size.is_multiple_of(WORD_BYTES) && u64::from(elem_align) >= WORD_BYTES {
                    let words = elem_size / WORD_BYTES;
                    self.code.extend([
                        Instruction::Mov(TEMP1, TEMP5),
                        Instruction::Imm(TEMP2, words),
                        Instruction::Imm(TEMP3, 0),
                        Instruction::Imm(TEMP4, 1),
                        Instruction::Label(zero_loop),
                        Instruction::JumpZero(TEMP2, zero_done),
                        Instruction::Store(TEMP1, TEMP3),
                        Instruction::Add(TEMP1, STRIDE),
                        Instruction::Sub(TEMP2, TEMP4),
                        Instruction::Jump(zero_loop),
                        Instruction::Label(zero_done),
                    ]);
                } else {
                    self.code.extend([
                        Instruction::Mov(TEMP1, TEMP5),
                        Instruction::Imm(TEMP2, elem_size),
                        Instruction::Imm(TEMP3, 0),
                        Instruction::Imm(TEMP4, 1),
                        Instruction::Label(zero_loop),
                        Instruction::JumpZero(TEMP2, zero_done),
                        Instruction::StoreByte(TEMP1, TEMP3),
                        Instruction::Add(TEMP1, TEMP4),
                        Instruction::Sub(TEMP2, TEMP4),
                        Instruction::Jump(zero_loop),
                        Instruction::Label(zero_done),
                    ]);
                }
            }
            self.code.push(Instruction::Label(rejected));
            self.store_place_u64(destination, result_count_offset, TEMP7)?;
        } else {
            self.store_place_u64(destination, result_count_offset, TEMP6)?;
        }
        Ok(())
    }

    pub(super) fn split_run(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        cut: ValueId,
        source_offsets: (u32, u32, u32),
        left_offsets: (u32, u32, u32),
        right_offsets: (u32, u32, u32),
    ) -> Result<(), String> {
        let count_zero = self.label();
        let count_ready = self.label();
        let right_empty = self.label();
        self.load_place_u64(source, source_offsets.0, TEMP5)?;
        self.load_place_u64(source, source_offsets.1, TEMP6)?;
        self.load_place_u64(source, source_offsets.2, TEMP7)?;
        self.code.extend([
            Instruction::Mov(SCRATCH, TEMP6),
            Instruction::Mov(RIGHT_SCRATCH, TEMP7),
            Instruction::JumpZero(RIGHT_SCRATCH, count_zero),
            Instruction::Jump(count_ready),
            Instruction::Label(count_zero),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Label(count_ready),
        ]);
        self.div_rem_u64(false);
        self.code.extend([
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Mul(TEMP1, Value(cut)),
            Instruction::Mov(TEMP2, TEMP6),
            Instruction::Sub(TEMP2, TEMP1),
            Instruction::Mov(TEMP3, TEMP7),
            Instruction::Sub(TEMP3, Value(cut)),
            Instruction::Mov(TEMP4, TEMP5),
            Instruction::JumpZero(TEMP2, right_empty),
            Instruction::Add(TEMP4, TEMP1),
            Instruction::Label(right_empty),
        ]);
        self.store_place_u64(destination, left_offsets.0, TEMP5)?;
        self.store_place_u64(destination, left_offsets.1, TEMP1)?;
        self.store_place_u64(destination, left_offsets.2, Value(cut))?;
        self.store_place_u64(destination, right_offsets.0, TEMP4)?;
        self.store_place_u64(destination, right_offsets.1, TEMP2)?;
        self.store_place_u64(destination, right_offsets.2, TEMP3)?;
        Ok(())
    }

    pub(super) fn merge_run(
        &mut self,
        destination: PlaceId,
        left: PlaceId,
        right: PlaceId,
        left_offsets: (u32, u32, u32),
        right_offsets: (u32, u32, u32),
        result_offsets: (u32, u32, u32),
    ) -> Result<(), String> {
        let use_right_base = self.label();
        let base_ready = self.label();
        self.load_place_u64(left, left_offsets.0, TEMP1)?;
        self.load_place_u64(left, left_offsets.1, TEMP2)?;
        self.load_place_u64(left, left_offsets.2, TEMP3)?;
        self.load_place_u64(right, right_offsets.0, TEMP4)?;
        self.load_place_u64(right, right_offsets.1, TEMP5)?;
        self.load_place_u64(right, right_offsets.2, TEMP6)?;
        self.code.extend([
            Instruction::JumpZero(TEMP2, use_right_base),
            Instruction::Jump(base_ready),
            Instruction::Label(use_right_base),
            Instruction::Mov(TEMP1, TEMP4),
            Instruction::Label(base_ready),
            Instruction::Add(TEMP2, TEMP5),
            Instruction::Add(TEMP3, TEMP6),
        ]);
        self.store_place_u64(destination, result_offsets.0, TEMP1)?;
        self.store_place_u64(destination, result_offsets.1, TEMP2)?;
        self.store_place_u64(destination, result_offsets.2, TEMP3)?;
        Ok(())
    }

    pub(super) fn establish_run_slice(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        source_base_offset: u32,
        source_count_offset: u32,
    ) -> Result<(), String> {
        self.load_place_u64(source, source_base_offset, TEMP1)?;
        self.load_place_u64(source, source_count_offset, TEMP2)?;
        self.store_place_u64(destination, 0, TEMP1)?;
        self.store_place_u64(destination, WORD_BYTES as u32, TEMP2)?;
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
                .map_err(|err| format!("unknown Alpha activation claim type: {err:?}"))?;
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
        if let Ok(idx) = self
            .value_types
            .binary_search_by_key(&committed, |&(id, _)| id)
        {
            let committed_type = self.value_types[idx].1;
            if !matches!(
                committed_type,
                ClosedScalarType::Integer(integer)
                    if integer.bits() == 64
                        && integer.sign() == IntegerSign::Unsigned
                        && integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed
            ) {
                return Err("Alpha activation claim committed length must be fixed u64".into());
            }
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
