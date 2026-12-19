// Lowers Alpha byte-sequence literals, views, buffers, subslices, concatenation,
// equality checks, and UTF-8/ASCII/NUL scan predicates.

use super::*;

impl Selector<'_> {
    pub(super) fn byte_sequence_kind(&self, place: PlaceId) -> Result<LocalByteSequence, String> {
        self.byte_locals
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .map(|pos| self.byte_locals[pos].1)
            .map_err(|_| format!("unsupported Alpha non-local byte sequence {place:?}"))
    }

    // Lays out `{ ptr_to_inline_bytes, len, inline_bytes... }` inside the local
    // frame slot, writing 8-byte LE words followed by a byte-by-byte tail.
    pub(super) fn establish_byte_sequence_literal(
        &mut self,
        place: PlaceId,
        bytes: &[u8],
    ) -> Result<(), String> {
        self.local_address(place)?;
        self.code.extend([
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Add(TEMP1, STRIDE),
            Instruction::Add(TEMP1, STRIDE),
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Imm(RIGHT_SCRATCH, bytes.len() as u64),
            Instruction::Store(SCRATCH, RIGHT_SCRATCH),
        ]);
        if bytes.is_empty() {
            return Ok(());
        }
        self.code.push(Instruction::Add(SCRATCH, STRIDE));
        let mut offset = 0usize;
        while offset + 8 <= bytes.len() {
            let mut chunk = [0u8; 8];
            chunk.copy_from_slice(&bytes[offset..offset + 8]);
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from_le_bytes(chunk)),
                Instruction::Store(SCRATCH, RIGHT_SCRATCH),
            ]);
            offset += 8;
            if offset < bytes.len() {
                self.code.push(Instruction::Add(SCRATCH, STRIDE));
            }
        }
        let tail = &bytes[offset..];
        if !tail.is_empty() {
            if tail.len() > 1 {
                self.code.push(Instruction::Imm(AUXILIARY, 1));
            }
            for (index, &byte) in tail.iter().enumerate() {
                if index > 0 {
                    self.code.push(Instruction::Add(SCRATCH, AUXILIARY));
                }
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(byte)),
                    Instruction::StoreByte(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
        }
        Ok(())
    }

    pub(super) fn byte_sequence_backing_ptr(
        &mut self,
        place: PlaceId,
        target: Register,
    ) -> Result<LocalByteSequence, String> {
        let kind = self.byte_sequence_kind(place)?;
        self.local_address(place)?;
        match kind {
            LocalByteSequence::BoundedOwned { .. } => {
                self.code.push(Instruction::Add(SCRATCH, STRIDE));
                if target != SCRATCH {
                    self.code.push(Instruction::Mov(target, SCRATCH));
                }
            }
            LocalByteSequence::ViewSlot { .. } => {
                self.code.push(Instruction::Load(target, SCRATCH));
            }
        }
        Ok(kind)
    }

    pub(super) fn emit_byte_sequence_operand_backing_ptr(
        &mut self,
        operand: &ByteSequenceOperand,
        target: Register,
    ) -> Result<ValueId, String> {
        let (source, field, length) = match operand {
            ByteSequenceOperand::Whole { source, length } => (source, None, *length),
            ByteSequenceOperand::Field {
                source,
                field,
                length,
            } => (source, Some(*field), *length),
        };
        if source.path.is_empty() && field.is_none() {
            self.byte_sequence_backing_ptr(source.place, target)?;
            return Ok(length);
        }
        match self.resolve_byte_field(source, field, &[])? {
            LocalByteSequence::BoundedOwned { .. } => {
                self.code.push(Instruction::Add(SCRATCH, STRIDE));
                if target != SCRATCH {
                    self.code.push(Instruction::Mov(target, SCRATCH));
                }
            }
            LocalByteSequence::ViewSlot { .. } => {
                self.code.push(Instruction::Load(target, SCRATCH));
            }
        }
        Ok(length)
    }

    pub(super) fn hosted_write_byte_i32(
        &mut self,
        has_result: bool,
        source: ValueId,
    ) -> Result<(), String> {
        if has_result {
            return Err("Alpha HostedWriteByteI32 must not produce a result".into());
        }
        let source_type = self
            .value_types
            .binary_search_by_key(&source, |&(id, _)| id)
            .ok()
            .map(|pos| self.value_types[pos].1);
        if !matches!(
            source_type,
            Some(ClosedScalarType::Integer(integer))
                if integer.bits() == 32 && integer.sign() == IntegerSign::Signed
        ) {
            return Err(format!(
                "Alpha HostedWriteByteI32 expects an i32 source, found {source_type:?}"
            ));
        }
        self.code.push(Instruction::Write(Value(source)));
        Ok(())
    }

    pub(super) fn alpha_console_read_byte(&mut self, destination: ValueId) -> Result<(), String> {
        let dest_type = self
            .value_types
            .binary_search_by_key(&destination, |&(id, _)| id)
            .ok()
            .map(|pos| self.value_types[pos].1);
        if !matches!(
            dest_type,
            Some(ClosedScalarType::Integer(integer))
                if integer.bits() == 32 && integer.sign() == IntegerSign::Signed
        ) {
            return Err(format!(
                "Alpha AlphaConsoleReadByte expects an i32 destination, found {dest_type:?}"
            ));
        }
        self.code.push(Instruction::Read(Value(destination)));
        Ok(())
    }

    pub(super) fn alpha_console_write_byte(
        &mut self,
        has_result: bool,
        source: ValueId,
    ) -> Result<(), String> {
        if has_result {
            return Err("Alpha AlphaConsoleWriteByte must not produce a result".into());
        }
        let source_type = self
            .value_types
            .binary_search_by_key(&source, |&(id, _)| id)
            .ok()
            .map(|pos| self.value_types[pos].1);
        if !matches!(
            source_type,
            Some(ClosedScalarType::Integer(integer))
                if integer.bits() == 8 && integer.sign() == IntegerSign::Unsigned
        ) {
            return Err(format!(
                "Alpha AlphaConsoleWriteByte expects a u8 source, found {source_type:?}"
            ));
        }
        self.code.push(Instruction::Write(Value(source)));
        Ok(())
    }

    // `BoundedOwned` stores `len` at offset 0 (inline bytes follow at +8);
    // `ViewSlot` stores `{ ptr, len }` with `len` at offset +8.
    pub(super) fn byte_sequence_length(
        &mut self,
        place: PlaceId,
        length_byte_offset: u32,
        destination: ValueId,
    ) -> Result<(), String> {
        match self.byte_sequence_kind(place)? {
            LocalByteSequence::BoundedOwned { .. } => {
                if length_byte_offset != 0 {
                    return Err("Alpha bounded byte sequence length offset mismatch".into());
                }
                self.local_address(place)?;
                self.code
                    .push(Instruction::Load(Value(destination), SCRATCH));
                Ok(())
            }
            LocalByteSequence::ViewSlot { .. } => {
                if length_byte_offset != 8 {
                    return Err("Alpha byte view length offset mismatch".into());
                }
                self.local_address(place)?;
                self.code.extend([
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Load(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
        }
    }

    pub(super) fn byte_sequence_read(
        &mut self,
        place: PlaceId,
        index: ValueId,
        scalar_type: ClosedScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        let width = byte_sequence_access_width(scalar_type)?;
        self.byte_sequence_backing_ptr(place, SCRATCH)?;
        self.code.push(Instruction::Add(SCRATCH, Value(index)));
        self.load_le_bytes(destination, width, scalar_type)
    }

    pub(super) fn byte_sequence_write(
        &mut self,
        place: PlaceId,
        index: ValueId,
        value: ValueId,
    ) -> Result<(), String> {
        let kind = self.byte_sequence_kind(place)?;
        if !matches!(
            kind,
            LocalByteSequence::BoundedOwned { .. } | LocalByteSequence::ViewSlot { writable: true }
        ) {
            return Err("Alpha cannot write to an immutable byte sequence".into());
        }
        let value_type = self
            .value_types
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|pos| self.value_types[pos].1)
            .ok_or_else(|| format!("missing Alpha byte sequence write value type {value:?}"))?;
        let width = byte_sequence_access_width(value_type)?;
        self.byte_sequence_backing_ptr(place, SCRATCH)?;
        self.code.push(Instruction::Add(SCRATCH, Value(index)));
        self.store_le_bytes(Value(value), width)
    }

    pub(super) fn emit_runtime_byte_copy_loop(&mut self, count: ValueId) {
        let loop_label = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Mov(TEMP3, Value(count)),
            Instruction::Imm(TEMP4, 1),
            Instruction::Label(loop_label),
            Instruction::JumpZero(TEMP3, done),
            Instruction::LoadByte(RIGHT_SCRATCH, TEMP2),
            Instruction::StoreByte(TEMP1, RIGHT_SCRATCH),
            Instruction::Add(TEMP1, TEMP4),
            Instruction::Add(TEMP2, TEMP4),
            Instruction::Sub(TEMP3, TEMP4),
            Instruction::Jump(loop_label),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn byte_sequence_store(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        length: ValueId,
    ) -> Result<(), String> {
        let LocalByteSequence::BoundedOwned { .. } = self.byte_sequence_kind(destination)? else {
            return Err(
                "Alpha ByteSequenceStore requires a local bounded owned destination".into(),
            );
        };
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, Value(length)),
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Add(TEMP1, STRIDE),
        ]);
        self.byte_sequence_backing_ptr(source, TEMP2)?;
        self.emit_runtime_byte_copy_loop(length);
        Ok(())
    }

    pub(super) fn resolve_byte_field(
        &mut self,
        argument: &terminal_psi::StructuralArgument,
        field: Option<StructuralFieldId>,
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<LocalByteSequence, String> {
        if argument.path.is_empty() && indices.is_empty() && field.is_none() {
            let kind = self.byte_sequence_kind(argument.place)?;
            self.local_address(argument.place)?;
            return Ok(kind);
        }
        let (container_type, projected_carrier) =
            if !argument.path.is_empty() || !indices.is_empty() {
                let projected = self.resolve_local_path(argument.place, &argument.path, indices)?;
                (projected.leaf_type, projected.leaf_byte_carrier)
            } else {
                self.local_address(argument.place)?;
                (Some(self.place_type(argument.place)?), None)
            };
        let carrier = if let Some(field_id) = field {
            let container_type = container_type
                .ok_or("Alpha byte field projection landed on non-structural value")?;
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha byte field operation")?;
            let decl = resolver.declaration(container_type).map_err(|err| {
                format!("unknown Alpha byte container {container_type:?}: {err:?}")
            })?;
            let resolved = if decl.shape.sum_members().is_some() {
                resolve_sum_field(resolver, container_type, None, |f| f.id == field_id)?
            } else {
                resolve_record_field(resolver, container_type, |f| f.id == field_id)?
            };
            if resolved.offset != 0 {
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(resolved.offset)),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
            if let Some(carrier) = resolved.byte_carrier {
                carrier
            } else if let Some(leaf_type) = resolved.structural_type {
                let leaf_decl = resolver.declaration(leaf_type).map_err(|err| {
                    format!("unknown Alpha byte field type {leaf_type:?}: {err:?}")
                })?;
                let StructuralTypeShape::ByteSequence(carrier) = leaf_decl.shape else {
                    return Err(format!(
                        "Alpha expected byte sequence field type, got {leaf_type:?}"
                    ));
                };
                carrier
            } else {
                return Err("Alpha byte field is not a structural byte sequence".into());
            }
        } else if let Some(carrier) = projected_carrier {
            carrier
        } else if let Some(leaf_type) = container_type {
            let resolver = self
                .resolver
                .as_ref()
                .ok_or("missing structural contract for Alpha byte field operation")?;
            let leaf_decl = resolver
                .declaration(leaf_type)
                .map_err(|err| format!("unknown Alpha byte field type {leaf_type:?}: {err:?}"))?;
            let StructuralTypeShape::ByteSequence(carrier) = leaf_decl.shape else {
                return Err(format!(
                    "Alpha expected byte sequence field type, got {leaf_type:?}"
                ));
            };
            carrier
        } else {
            return Err("Alpha byte field projection landed on non-byte-sequence leaf".into());
        };
        match carrier {
            ByteSequenceCarrier::BoundedOwned { capacity } => {
                Ok(LocalByteSequence::BoundedOwned { capacity })
            }
            ByteSequenceCarrier::BorrowedView { access }
            | ByteSequenceCarrier::BoundedView { access, .. } => {
                let effective = access.unwrap_or(argument.access);
                Ok(LocalByteSequence::ViewSlot {
                    writable: effective == StructuralAccess::MutableBorrow
                        && self
                            .readonly_param_places
                            .binary_search(&argument.place)
                            .is_err(),
                })
            }
        }
    }

    pub(super) fn structural_byte_sequence_field_length(
        &mut self,
        source: &terminal_psi::StructuralArgument,
        field: Option<StructuralFieldId>,
        indices: &[LegalizedRuntimeIndexOperand],
        destination: ValueId,
    ) -> Result<(), String> {
        match self.resolve_byte_field(source, field, indices)? {
            LocalByteSequence::BoundedOwned { .. } => {
                self.code
                    .push(Instruction::Load(Value(destination), SCRATCH));
            }
            LocalByteSequence::ViewSlot { .. } => {
                self.code.extend([
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Load(Value(destination), SCRATCH),
                ]);
            }
        }
        Ok(())
    }

    pub(super) fn structural_byte_sequence_field_read(
        &mut self,
        source: &terminal_psi::StructuralArgument,
        field: Option<StructuralFieldId>,
        indices: &[LegalizedRuntimeIndexOperand],
        index: ValueId,
        scalar_type: ClosedScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        let width = byte_sequence_access_width(scalar_type)?;
        match self.resolve_byte_field(source, field, indices)? {
            LocalByteSequence::BoundedOwned { .. } => {
                self.code.push(Instruction::Add(SCRATCH, STRIDE));
            }
            LocalByteSequence::ViewSlot { .. } => {
                self.code.push(Instruction::Load(SCRATCH, SCRATCH));
            }
        }
        self.code.push(Instruction::Add(SCRATCH, Value(index)));
        self.load_le_bytes(destination, width, scalar_type)
    }

    pub(super) fn structural_byte_sequence_field_write(
        &mut self,
        destination: &terminal_psi::StructuralArgument,
        field: Option<StructuralFieldId>,
        indices: &[LegalizedRuntimeIndexOperand],
        index: ValueId,
        value: ValueId,
    ) -> Result<(), String> {
        if destination.access == StructuralAccess::SharedBorrow
            || self
                .readonly_param_places
                .binary_search(&destination.place)
                .is_ok()
        {
            return Err("Alpha cannot write to a shared byte sequence field".into());
        }
        let value_type = self
            .value_types
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|pos| self.value_types[pos].1)
            .ok_or_else(|| format!("missing Alpha byte field write value type {value:?}"))?;
        let width = byte_sequence_access_width(value_type)?;
        match self.resolve_byte_field(destination, field, indices)? {
            LocalByteSequence::BoundedOwned { .. } => {
                self.code.push(Instruction::Add(SCRATCH, STRIDE));
            }
            LocalByteSequence::ViewSlot { writable: true } => {
                self.code.push(Instruction::Load(SCRATCH, SCRATCH));
            }
            LocalByteSequence::ViewSlot { writable: false } => {
                return Err("Alpha cannot write to an immutable byte view field".into());
            }
        }
        self.code.push(Instruction::Add(SCRATCH, Value(index)));
        self.store_le_bytes(Value(value), width)
    }

    pub(super) fn structural_byte_sequence_field_store(
        &mut self,
        destination: &terminal_psi::StructuralArgument,
        field: StructuralFieldId,
        source: PlaceId,
        length: ValueId,
    ) -> Result<(), String> {
        if destination.access == StructuralAccess::SharedBorrow
            || self
                .readonly_param_places
                .binary_search(&destination.place)
                .is_ok()
        {
            return Err("Alpha cannot store into a shared byte sequence field".into());
        }
        let LocalByteSequence::BoundedOwned { .. } =
            self.resolve_byte_field(destination, Some(field), &[])?
        else {
            return Err(
                "Alpha StructuralByteSequenceFieldStore requires a bounded owned field".into(),
            );
        };
        self.code.extend([
            Instruction::Store(SCRATCH, Value(length)),
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Add(TEMP1, STRIDE),
        ]);
        self.byte_sequence_backing_ptr(source, TEMP2)?;
        self.emit_runtime_byte_copy_loop(length);
        Ok(())
    }

    pub(super) fn structural_byte_view_field_store(
        &mut self,
        destination: &terminal_psi::StructuralArgument,
        field: Option<StructuralFieldId>,
        indices: &[LegalizedRuntimeIndexOperand],
        source: PlaceId,
    ) -> Result<(), String> {
        if destination.access == StructuralAccess::SharedBorrow
            || self
                .readonly_param_places
                .binary_search(&destination.place)
                .is_ok()
        {
            return Err("Alpha cannot store into a shared byte view field".into());
        }
        let LocalByteSequence::ViewSlot {
            writable: dst_writable,
        } = self.resolve_byte_field(destination, field, indices)?
        else {
            return Err("Alpha StructuralByteViewFieldStore requires a byte view field".into());
        };
        let LocalByteSequence::ViewSlot {
            writable: src_writable,
        } = self.byte_sequence_kind(source)?
        else {
            return Err("Alpha StructuralByteViewFieldStore requires a byte view source".into());
        };
        if dst_writable && !src_writable {
            return Err("Alpha cannot store a shared byte view into a mutable view field".into());
        }
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.local_address(source)?;
        self.code.push(Instruction::Mov(TEMP2, SCRATCH));
        self.emit_copy_ptr_bytes(16);
        Ok(())
    }

    pub(super) fn projected_byte_sequence_subslice(
        &mut self,
        destination: PlaceId,
        source: &terminal_psi::StructuralArgument,
        indices: &[LegalizedRuntimeIndexOperand],
        start: ValueId,
        end: ValueId,
    ) -> Result<(), String> {
        let LocalByteSequence::ViewSlot {
            writable: dst_writable,
        } = self.byte_sequence_kind(destination)?
        else {
            return Err("Alpha ByteSequenceSubslice requires a local view slot".into());
        };
        if dst_writable
            && (source.access == StructuralAccess::SharedBorrow
                || self
                    .readonly_param_places
                    .binary_search(&source.place)
                    .is_ok())
        {
            return Err("Alpha cannot derive a mutable byte view from a shared borrow".into());
        }
        match self.resolve_byte_field(source, None, indices)? {
            LocalByteSequence::BoundedOwned { .. } => {
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Add(TEMP1, STRIDE),
                ]);
            }
            LocalByteSequence::ViewSlot { writable } => {
                if dst_writable && !writable {
                    return Err(
                        "Alpha cannot derive a mutable byte view from a shared view field".into(),
                    );
                }
                self.code.push(Instruction::Load(TEMP1, SCRATCH));
            }
        }
        self.code.extend([
            Instruction::Add(TEMP1, Value(start)),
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

    pub(super) fn byte_sequence_subslice(
        &mut self,
        destination: PlaceId,
        source: PlaceId,
        start: ValueId,
        end: ValueId,
    ) -> Result<(), String> {
        let LocalByteSequence::ViewSlot {
            writable: dst_writable,
        } = self.byte_sequence_kind(destination)?
        else {
            return Err("Alpha ByteSequenceSubslice requires a local view slot".into());
        };
        let src_kind = self.byte_sequence_backing_ptr(source, TEMP1)?;
        if dst_writable && matches!(src_kind, LocalByteSequence::ViewSlot { writable: false }) {
            return Err("Alpha cannot derive a mutable byte view from a shared view".into());
        }
        self.code.extend([
            Instruction::Add(TEMP1, Value(start)),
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

    pub(super) fn byte_sequence_concat(
        &mut self,
        destination: PlaceId,
        left: &ByteSequenceOperand,
        right: &ByteSequenceOperand,
    ) -> Result<(), String> {
        let LocalByteSequence::BoundedOwned { .. } = self.byte_sequence_kind(destination)? else {
            return Err(
                "Alpha EstablishByteSequenceConcatenation requires a local bounded owned destination"
                    .into(),
            );
        };
        let left_len = left.length();
        let right_len = right.length();
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Mov(RIGHT_SCRATCH, Value(left_len)),
            Instruction::Add(RIGHT_SCRATCH, Value(right_len)),
            Instruction::Store(SCRATCH, RIGHT_SCRATCH),
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Add(TEMP1, STRIDE),
        ]);
        self.emit_byte_sequence_operand_backing_ptr(left, TEMP2)?;
        self.emit_runtime_byte_copy_loop(left_len);
        self.emit_byte_sequence_operand_backing_ptr(right, TEMP2)?;
        self.emit_runtime_byte_copy_loop(right_len);
        Ok(())
    }

    pub(super) fn byte_sequence_equal(
        &mut self,
        left: &ByteSequenceOperand,
        right: &ByteSequenceOperand,
        destination: ValueId,
    ) -> Result<(), String> {
        let left_len = left.length();
        let right_len = right.length();
        let same_len = self.label();
        let loop_label = self.label();
        let next_byte = self.label();
        let equal = self.label();
        let not_equal = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::JumpEqual(Value(left_len), Value(right_len), same_len),
            Instruction::Jump(not_equal),
            Instruction::Label(same_len),
        ]);
        self.emit_byte_sequence_operand_backing_ptr(left, TEMP1)?;
        self.emit_byte_sequence_operand_backing_ptr(right, TEMP2)?;
        self.code.extend([
            Instruction::Mov(TEMP3, Value(left_len)),
            Instruction::Imm(TEMP4, 1),
            Instruction::Label(loop_label),
            Instruction::JumpZero(TEMP3, equal),
            Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
            Instruction::LoadByte(AUXILIARY, TEMP2),
            Instruction::JumpEqual(RIGHT_SCRATCH, AUXILIARY, next_byte),
            Instruction::Jump(not_equal),
            Instruction::Label(next_byte),
            Instruction::Add(TEMP1, TEMP4),
            Instruction::Add(TEMP2, TEMP4),
            Instruction::Sub(TEMP3, TEMP4),
            Instruction::Jump(loop_label),
            Instruction::Label(equal),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Jump(done),
            Instruction::Label(not_equal),
            Instruction::Imm(SCRATCH, 0),
            Instruction::Label(done),
            Instruction::Mov(Value(destination), SCRATCH),
        ]);
        Ok(())
    }

    pub(super) fn emit_byte_range_check(
        &mut self,
        reg: Register,
        lo: u64,
        hi_exclusive: u64,
        fail: Label,
    ) {
        let ok = self.label();
        self.code.extend([
            Instruction::Imm(AUXILIARY, lo),
            Instruction::JumpLess(reg, AUXILIARY, fail),
            Instruction::Imm(AUXILIARY, hi_exclusive),
            Instruction::JumpLess(reg, AUXILIARY, ok),
            Instruction::Jump(fail),
            Instruction::Label(ok),
        ]);
    }

    pub(super) fn byte_sequence_predicate(
        &mut self,
        operand: &ByteSequenceOperand,
        predicate: ByteSequencePredicate,
        destination: ValueId,
    ) -> Result<(), String> {
        let length = operand.length();
        match predicate {
            ByteSequencePredicate::NonEmpty => {
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpZero(Value(length), done),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
            ByteSequencePredicate::NoNul => {
                self.emit_byte_sequence_operand_backing_ptr(operand, TEMP1)?;
                let loop_label = self.label();
                let fail = self.label();
                let ok = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP2, Value(length)),
                    Instruction::Imm(TEMP4, 1),
                    Instruction::Label(loop_label),
                    Instruction::JumpZero(TEMP2, ok),
                    Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
                    Instruction::JumpZero(RIGHT_SCRATCH, fail),
                    Instruction::Add(TEMP1, TEMP4),
                    Instruction::Sub(TEMP2, TEMP4),
                    Instruction::Jump(loop_label),
                    Instruction::Label(ok),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Jump(done),
                    Instruction::Label(fail),
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
            ByteSequencePredicate::AsciiOnly => {
                self.emit_byte_sequence_operand_backing_ptr(operand, TEMP1)?;
                let loop_label = self.label();
                let next_byte = self.label();
                let fail = self.label();
                let ok = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP2, Value(length)),
                    Instruction::Imm(TEMP4, 1),
                    Instruction::Imm(TEMP5, 128),
                    Instruction::Label(loop_label),
                    Instruction::JumpZero(TEMP2, ok),
                    Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
                    Instruction::JumpLess(RIGHT_SCRATCH, TEMP5, next_byte),
                    Instruction::Jump(fail),
                    Instruction::Label(next_byte),
                    Instruction::Add(TEMP1, TEMP4),
                    Instruction::Sub(TEMP2, TEMP4),
                    Instruction::Jump(loop_label),
                    Instruction::Label(ok),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Jump(done),
                    Instruction::Label(fail),
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
            ByteSequencePredicate::ValidUtf8 => {
                self.emit_byte_sequence_operand_backing_ptr(operand, TEMP1)?;
                let loop_label = self.label();
                let step1 = self.label();
                let two_byte = self.label();
                let three_byte = self.label();
                let three_e0 = self.label();
                let three_ed = self.label();
                let three_b2 = self.label();
                let four_byte = self.label();
                let four_f0 = self.label();
                let four_f4 = self.label();
                let four_b2 = self.label();
                let valid = self.label();
                let invalid = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP2, Value(length)),
                    Instruction::Imm(TEMP5, 1),
                    Instruction::Label(loop_label),
                    Instruction::JumpZero(TEMP2, valid),
                    Instruction::LoadByte(TEMP3, TEMP1),
                    Instruction::Imm(AUXILIARY, 0x80),
                    Instruction::JumpLess(TEMP3, AUXILIARY, step1),
                    Instruction::Imm(AUXILIARY, 0xc2),
                    Instruction::JumpLess(TEMP3, AUXILIARY, invalid),
                    Instruction::Imm(AUXILIARY, 0xe0),
                    Instruction::JumpLess(TEMP3, AUXILIARY, two_byte),
                    Instruction::Imm(AUXILIARY, 0xf0),
                    Instruction::JumpLess(TEMP3, AUXILIARY, three_byte),
                    Instruction::Imm(AUXILIARY, 0xf5),
                    Instruction::JumpLess(TEMP3, AUXILIARY, four_byte),
                    Instruction::Jump(invalid),
                    // 1-byte ASCII
                    Instruction::Label(step1),
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::Sub(TEMP2, TEMP5),
                    Instruction::Jump(loop_label),
                    // 2-byte: C2..DF, 80..BF
                    Instruction::Label(two_byte),
                    Instruction::Imm(AUXILIARY, 2),
                    Instruction::JumpLess(TEMP2, AUXILIARY, invalid),
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::LoadByte(TEMP4, TEMP1),
                ]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xc0, invalid);
                self.code.extend([
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::Imm(AUXILIARY, 2),
                    Instruction::Sub(TEMP2, AUXILIARY),
                    Instruction::Jump(loop_label),
                    // 3-byte: E0..EF
                    Instruction::Label(three_byte),
                    Instruction::Imm(AUXILIARY, 3),
                    Instruction::JumpLess(TEMP2, AUXILIARY, invalid),
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::LoadByte(TEMP4, TEMP1),
                    Instruction::Imm(AUXILIARY, 0xe0),
                    Instruction::JumpEqual(TEMP3, AUXILIARY, three_e0),
                    Instruction::Imm(AUXILIARY, 0xed),
                    Instruction::JumpEqual(TEMP3, AUXILIARY, three_ed),
                ]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xc0, invalid);
                self.code
                    .extend([Instruction::Jump(three_b2), Instruction::Label(three_e0)]);
                self.emit_byte_range_check(TEMP4, 0xa0, 0xc0, invalid);
                self.code
                    .extend([Instruction::Jump(three_b2), Instruction::Label(three_ed)]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xa0, invalid);
                self.code.extend([
                    Instruction::Label(three_b2),
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::LoadByte(TEMP4, TEMP1),
                ]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xc0, invalid);
                self.code.extend([
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::Imm(AUXILIARY, 3),
                    Instruction::Sub(TEMP2, AUXILIARY),
                    Instruction::Jump(loop_label),
                    // 4-byte: F0..F4
                    Instruction::Label(four_byte),
                    Instruction::Imm(AUXILIARY, 4),
                    Instruction::JumpLess(TEMP2, AUXILIARY, invalid),
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::LoadByte(TEMP4, TEMP1),
                    Instruction::Imm(AUXILIARY, 0xf0),
                    Instruction::JumpEqual(TEMP3, AUXILIARY, four_f0),
                    Instruction::Imm(AUXILIARY, 0xf4),
                    Instruction::JumpEqual(TEMP3, AUXILIARY, four_f4),
                ]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xc0, invalid);
                self.code
                    .extend([Instruction::Jump(four_b2), Instruction::Label(four_f0)]);
                self.emit_byte_range_check(TEMP4, 0x90, 0xc0, invalid);
                self.code
                    .extend([Instruction::Jump(four_b2), Instruction::Label(four_f4)]);
                self.emit_byte_range_check(TEMP4, 0x80, 0x90, invalid);
                self.code.extend([
                    Instruction::Label(four_b2),
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::LoadByte(TEMP4, TEMP1),
                ]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xc0, invalid);
                self.code.extend([
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::LoadByte(TEMP4, TEMP1),
                ]);
                self.emit_byte_range_check(TEMP4, 0x80, 0xc0, invalid);
                self.code.extend([
                    Instruction::Add(TEMP1, TEMP5),
                    Instruction::Imm(AUXILIARY, 4),
                    Instruction::Sub(TEMP2, AUXILIARY),
                    Instruction::Jump(loop_label),
                    Instruction::Label(valid),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Jump(done),
                    Instruction::Label(invalid),
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), SCRATCH),
                ]);
                Ok(())
            }
        }
    }
}
