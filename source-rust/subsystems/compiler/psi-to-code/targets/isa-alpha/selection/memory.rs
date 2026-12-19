// Low-level Alpha memory transfers, little-endian sub-word loads/stores,
// storage location queries, single-threaded atomics, and accessor operations.

use super::*;

impl Selector<'_> {
    pub(super) fn observe_storage_location(
        &mut self,
        query: StorageLocationQuery,
        source: PlaceId,
        path: &[StructuralPathSegment],
        indices: &[LegalizedRuntimeIndexOperand],
        result_value: ValueId,
        result_type: ClosedScalarType,
    ) -> Result<(), String> {
        if !query.admits_result(result_type.as_checking()) {
            return Err(format!(
                "invalid Alpha storage location query {query:?} result {result_type:?}"
            ));
        }
        if self.scalar_ref_descriptors.binary_search(&source).is_ok() {
            if !path.is_empty() || !indices.is_empty() {
                return Err(
                    "Alpha storage location query cannot project past a borrowed scalar reference"
                        .into(),
                );
            }
            self.local_address(source)?;
            self.code.push(Instruction::Load(SCRATCH, SCRATCH));
        } else {
            self.resolve_local_path(source, path, indices)?;
        }
        match query {
            StorageLocationQuery::Address => {
                self.code
                    .push(Instruction::Mov(Value(result_value), SCRATCH));
            }
            StorageLocationQuery::Alignment => {
                let root_type = self.place_type(source)?;
                let geometry = self
                    .native_geometry
                    .as_ref()
                    .ok_or("missing native geometry for Alpha alignment query")?;
                let limit = geometry
                    .location_alignment_limit(root_type, path)
                    .ok_or("missing Alpha storage location alignment limit")?;
                // `(addr | limit) & -(addr | limit)` isolates the lowest set
                // bit, giving the observed power-of-two alignment capped at
                // the type's declared alignment limit.
                self.code.extend([
                    Instruction::Mov(TEMP7, SCRATCH),
                    Instruction::Imm(TEMP6, limit),
                ]);
                self.bitwise_regs(integer::BitwiseOp::Or, TEMP7, TEMP7, TEMP6);
                self.code
                    .extend([Instruction::Imm(TEMP6, 0), Instruction::Sub(TEMP6, TEMP7)]);
                self.bitwise_regs(integer::BitwiseOp::And, Value(result_value), TEMP7, TEMP6);
            }
        }
        Ok(())
    }

    pub(super) fn atomic_access(
        &mut self,
        location: &terminal_psi::StructuralArgument,
        scalar_type: ClosedIntegerType,
        field_byte_offset: u32,
        event: AtomicAccessEvent,
        outcome: Option<&(
            terminal_psi::StructuralOperationResult,
            ConventionalSumLayout,
        )>,
        result_value: Option<ValueId>,
    ) -> Result<(), String> {
        let bits = integer::width(scalar_type.as_checking())?;
        let byte_size = match bits {
            8 => 1u8,
            16 => 2u8,
            32 => 4u8,
            64 => 8u8,
            _ => return Err(format!("unsupported Alpha atomic width {bits}")),
        };
        let signed = scalar_type.as_checking().sign() == IntegerSign::Signed;
        if event.observes_resident() && location.access == StructuralAccess::WriteOnlyBorrow {
            return Err("Alpha atomic observation cannot read a write-only borrow".into());
        }
        if result_value.is_some()
            != (event.observes_resident() && event.single_attempt_custody().is_none())
        {
            return Err("Alpha atomic access scalar result presence mismatch".into());
        }
        if event.single_attempt_custody().is_some() != outcome.is_some() {
            return Err("Alpha atomic access outcome presence mismatch".into());
        }
        let projected = self.resolve_local_path(location.place, &location.path, &[])?;
        if let Some(static_offset) = projected.static_offset
            && static_offset != field_byte_offset
        {
            return Err("Alpha atomic access field offset mismatch".into());
        }
        // Alpha executes sequentially on a single thread, so atomic operations
        // lower to ordinary load/modify/store sequences without lock prefixes.
        // Keep the resolved cell address in TEMP7 across load/store/bitwise helpers.
        self.code.push(Instruction::Mov(TEMP7, SCRATCH));
        match event {
            AtomicAccessEvent::Load { .. } => {
                let dst = result_value.ok_or("missing Alpha atomic load result")?;
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.load_le_bytes_to(Value(dst), byte_size, signed)?;
            }
            AtomicAccessEvent::Store { value, .. } => {
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.store_le_bytes(Value(value), byte_size)?;
            }
            AtomicAccessEvent::Swap { value, .. } => {
                let dst = result_value.ok_or("missing Alpha atomic swap result")?;
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.load_le_bytes_to(TEMP6, byte_size, signed)?;
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.store_le_bytes(Value(value), byte_size)?;
                self.code.push(Instruction::Mov(Value(dst), TEMP6));
            }
            AtomicAccessEvent::ReadModifyWrite {
                operation, operand, ..
            } => {
                let dst = result_value.ok_or("missing Alpha atomic RMW result")?;
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.load_le_bytes_to(TEMP6, byte_size, signed)?;
                match operation {
                    AtomicReadModifyWrite::FetchAdd => {
                        self.code.extend([
                            Instruction::Mov(SCRATCH, TEMP6),
                            Instruction::Add(SCRATCH, Value(operand)),
                        ]);
                        if bits < 64 {
                            self.wrap(bits, signed);
                        }
                        self.code.push(Instruction::Mov(TEMP5, SCRATCH));
                    }
                    AtomicReadModifyWrite::FetchSub => {
                        self.code.extend([
                            Instruction::Mov(SCRATCH, TEMP6),
                            Instruction::Sub(SCRATCH, Value(operand)),
                        ]);
                        if bits < 64 {
                            self.wrap(bits, signed);
                        }
                        self.code.push(Instruction::Mov(TEMP5, SCRATCH));
                    }
                    AtomicReadModifyWrite::FetchAnd => {
                        self.bitwise_regs(integer::BitwiseOp::And, TEMP5, TEMP6, Value(operand));
                    }
                    AtomicReadModifyWrite::FetchOr => {
                        self.bitwise_regs(integer::BitwiseOp::Or, TEMP5, TEMP6, Value(operand));
                    }
                    AtomicReadModifyWrite::FetchXor => {
                        self.bitwise_regs(integer::BitwiseOp::Xor, TEMP5, TEMP6, Value(operand));
                    }
                }
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.store_le_bytes(TEMP5, byte_size)?;
                self.code.push(Instruction::Mov(Value(dst), TEMP6));
            }
            AtomicAccessEvent::CompareExchange {
                expected,
                replacement,
                ..
            } => {
                let dst = result_value.ok_or("missing Alpha atomic compare_exchange result")?;
                let write = self.label();
                let done = self.label();
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.load_le_bytes_to(TEMP6, byte_size, signed)?;
                self.code.extend([
                    Instruction::Mov(SCRATCH, Value(expected)),
                    Instruction::JumpEqual(TEMP6, SCRATCH, write),
                    Instruction::Jump(done),
                    Instruction::Label(write),
                    Instruction::Mov(SCRATCH, TEMP7),
                ]);
                self.store_le_bytes(Value(replacement), byte_size)?;
                self.code.extend([
                    Instruction::Label(done),
                    Instruction::Mov(Value(dst), TEMP6),
                ]);
            }
            AtomicAccessEvent::CompareExchangeOnce {
                expected,
                replacement,
                ..
            } => {
                let Some((outcome_result, layout)) = outcome else {
                    return Err("missing Alpha compare_exchange_once outcome".into());
                };
                if layout.cases.len() < 3
                    || layout.cases[0].fields.is_empty()
                    || layout.cases[2].fields != layout.cases[0].fields
                {
                    return Err("invalid Alpha compare_exchange_once outcome layout".into());
                }
                let observing = layout.cases[1].fields.is_empty();
                if !observing && layout.cases[1].fields != layout.cases[0].fields {
                    return Err(
                        "invalid Alpha non-observing compare_exchange_once outcome layout".into(),
                    );
                }
                let payload = &layout.cases[0].fields[0];
                let payload_bytes = u8::try_from(payload.shape.byte_size)
                    .map_err(|_| "Alpha atomic outcome payload exceeds byte width")?;
                let tag_bytes = u8::try_from(layout.tag_shape.byte_size)
                    .map_err(|_| "Alpha atomic outcome tag exceeds byte width")?;
                let exchanged = self.label();
                let done = self.label();
                self.code.push(Instruction::Mov(SCRATCH, TEMP7));
                self.load_le_bytes_to(TEMP6, byte_size, signed)?;
                self.code.extend([
                    Instruction::Mov(SCRATCH, Value(expected)),
                    Instruction::JumpEqual(TEMP6, SCRATCH, exchanged),
                    Instruction::Imm(TEMP5, 0),
                ]);
                if !observing {
                    self.code.push(Instruction::Mov(TEMP6, Value(replacement)));
                }
                self.code.extend([
                    Instruction::Jump(done),
                    Instruction::Label(exchanged),
                    Instruction::Mov(SCRATCH, TEMP7),
                ]);
                self.store_le_bytes(Value(replacement), byte_size)?;
                self.code
                    .extend([Instruction::Imm(TEMP5, 1), Instruction::Label(done)]);
                self.raw_local_slot_address(outcome_result.place)?;
                if payload.byte_offset != 0 {
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, u64::from(payload.byte_offset)),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                }
                self.store_le_bytes(TEMP6, payload_bytes)?;
                self.raw_local_slot_address(outcome_result.place)?;
                if layout.tag_byte_offset != 0 {
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.tag_byte_offset)),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                }
                self.store_le_bytes(TEMP5, tag_bytes)?;
            }
        }
        Ok(())
    }

    pub(super) fn emit_reference_geometry_address(
        &mut self,
        place: PlaceId,
        geometry: &legalized_operations::structural_inputs::structural_reference_input::ReferenceSourceGeometry,
        indices: &[LegalizedRuntimeIndexOperand],
    ) -> Result<(), String> {
        if !legalized_operations::structural_inputs::runtime_indices_match(
            indices,
            &geometry.elements,
        ) {
            return Err("Alpha accessor runtime indices do not match reference geometry".into());
        }
        self.local_address(place)?;
        let mut consumed = 0usize;
        for slot in &geometry.pointer_slots {
            if slot.scalar_descriptor {
                return Err("Alpha accessor cannot dereference a scalar descriptor".into());
            }
            if slot.indices.start != consumed
                || slot.indices.start > slot.indices.end
                || slot.indices.end > indices.len()
            {
                return Err("Alpha accessor pointer slot index range is invalid".into());
            }
            for index in &indices[slot.indices.clone()] {
                self.emit_scale_runtime_index_into_scratch(index);
            }
            if slot.byte_offset != 0 {
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(slot.byte_offset)),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
            self.code.push(Instruction::Load(SCRATCH, SCRATCH));
            consumed = slot.indices.end;
        }
        for index in &indices[consumed..] {
            self.emit_scale_runtime_index_into_scratch(index);
        }
        if geometry.byte_offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(geometry.byte_offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        Ok(())
    }

    pub(super) fn accessor_scalar_access(
        &mut self,
        realization: &target_vocabulary::AccessorScalarAccessRealization,
        location: &terminal_psi::StructuralArgument,
        indices: &[LegalizedRuntimeIndexOperand],
        transfer: &target_vocabulary::storage::AccessorTransfer<
            ValueId,
            LegalizedRuntimeIndexOperand,
            terminal_psi::StructuralOperationResult,
        >,
        result: Option<(ValueId, ClosedScalarType)>,
    ) -> Result<(), String> {
        let demand = realization.demand;
        self.emit_accessor_access(
            location,
            indices,
            demand.accessor,
            demand.operation,
            demand.value,
            demand.transfer_width_bits,
            demand.uses_stable_observation(),
            transfer,
            result,
        )
    }

    pub(super) fn emit_accessor_access(
        &mut self,
        location: &terminal_psi::StructuralArgument,
        indices: &[LegalizedRuntimeIndexOperand],
        expected_accessor: StructuralTypeId,
        operation: terminal_psi::TerminalAccessorKind,
        value: terminal_psi::AccessorValue,
        transfer_width_bits: u16,
        stable_observation: bool,
        transfer: &target_vocabulary::storage::AccessorTransfer<
            ValueId,
            LegalizedRuntimeIndexOperand,
            terminal_psi::StructuralOperationResult,
        >,
        result: Option<(ValueId, ClosedScalarType)>,
    ) -> Result<(), String> {
        use legalized_operations::structural_inputs::structural_reference_input::{
            leaf_copy_geometry, reference_source_geometry,
        };
        use target_vocabulary::storage::AccessorTransfer;

        let root = self.place_type(location.place)?;
        let geometry = {
            let native_geometry = self
                .native_geometry
                .as_ref()
                .ok_or("missing native geometry for Alpha AccessorScalarAccess")?;
            reference_source_geometry(root, &location.path, native_geometry)
                .ok_or("invalid Alpha AccessorScalarAccess location geometry")?
        };
        if geometry.selected != expected_accessor || !geometry.readable {
            return Err("Alpha AccessorScalarAccess location does not match demand".into());
        }
        let returns_old = operation != terminal_psi::TerminalAccessorKind::Write;
        let writes = matches!(
            operation,
            terminal_psi::TerminalAccessorKind::Write | terminal_psi::TerminalAccessorKind::Swap
        );
        if writes
            && location.path.is_empty()
            && self
                .readonly_param_places
                .binary_search(&location.place)
                .is_ok()
        {
            return Err("Alpha AccessorScalarAccess cannot write through a shared borrow".into());
        }

        // Compute the resolved accessor field byte address once and preserve it in TEMP5.
        self.emit_reference_geometry_address(location.place, &geometry, indices)?;
        self.code.push(Instruction::Mov(TEMP5, SCRATCH));

        match transfer {
            AccessorTransfer::Structural {
                replacement,
                displaced,
                shape,
            } => {
                let terminal_psi::AccessorValue::Structural(ty) = value else {
                    return Err(
                        "Alpha structural AccessorScalarAccess requires structural value".into(),
                    );
                };
                let expected_shape = self
                    .native_geometry
                    .as_ref()
                    .ok_or("missing native geometry for Alpha AccessorScalarAccess")?
                    .shape(ty)
                    .map_err(|err| format!("invalid Alpha accessor structural shape: {err:?}"))?;
                if !stable_observation
                    || expected_shape != *shape
                    || result.is_some()
                    || replacement.is_some() != writes
                    || displaced.is_some() != returns_old
                    || displaced
                        .as_ref()
                        .is_some_and(|res| res.structural_type != ty)
                {
                    return Err("Alpha structural AccessorScalarAccess contract mismatch".into());
                }
                if let Some(displaced_result) = displaced {
                    self.local_address(displaced_result.place)?;
                    self.code.push(Instruction::Mov(TEMP1, SCRATCH));
                    self.code.push(Instruction::Mov(TEMP2, TEMP5));
                    self.emit_copy_ptr_bytes(shape.byte_size);
                }
                if let Some((argument, selectors)) = replacement {
                    let arg_root = self.place_type(argument.place)?;
                    let arg_geometry = {
                        let native_geometry = self
                            .native_geometry
                            .as_ref()
                            .ok_or("missing native geometry for Alpha AccessorScalarAccess")?;
                        leaf_copy_geometry(arg_root, None, &argument.path, ty, native_geometry)
                            .ok_or("invalid Alpha accessor structural replacement geometry")?
                    };
                    self.emit_reference_geometry_address(argument.place, &arg_geometry, selectors)?;
                    self.code.push(Instruction::Mov(TEMP2, SCRATCH));
                    self.code.push(Instruction::Mov(TEMP1, TEMP5));
                    self.emit_copy_ptr_bytes(shape.byte_size);
                }
                Ok(())
            }
            AccessorTransfer::Scalar { replacement } => {
                let terminal_psi::AccessorValue::Scalar(scalar) = value else {
                    return Err("Alpha scalar AccessorScalarAccess requires scalar value".into());
                };
                let bytes = u8::try_from(transfer_width_bits / 8)
                    .map_err(|_| "Alpha accessor scalar width overflow")?;
                if !matches!(bytes, 1 | 2 | 4 | 8)
                    || transfer_width_bits != u16::from(bytes) * 8
                    || replacement.is_some() != writes
                    || result.is_some() != returns_old
                {
                    return Err("Alpha scalar AccessorScalarAccess contract mismatch".into());
                }
                if let Some(rep) = replacement {
                    let rep_type = self
                        .value_types
                        .binary_search_by_key(rep, |&(id, _)| id)
                        .ok()
                        .map(|pos| self.value_types[pos].1)
                        .ok_or("missing Alpha accessor replacement value type")?;
                    if rep_type.as_checking() != scalar {
                        return Err("Alpha accessor replacement type mismatch".into());
                    }
                }
                if let Some((_, scalar_type)) = result
                    && scalar_type.as_checking() != scalar
                {
                    return Err("Alpha accessor result type mismatch".into());
                }
                if let Some((value, scalar_type)) = result {
                    self.code.push(Instruction::Mov(SCRATCH, TEMP5));
                    self.load_le_bytes(value, bytes, scalar_type)?;
                }
                if let Some(rep) = replacement {
                    self.code.push(Instruction::Mov(SCRATCH, TEMP5));
                    self.store_le_bytes(Value(*rep), bytes)?;
                }
                Ok(())
            }
        }
    }

    pub(super) fn scalar_representation_view(
        &mut self,
        source_type: ClosedScalarType,
        target_type: ClosedScalarType,
        result: ValueId,
        operand: ValueId,
    ) -> Result<(), String> {
        match terminal_semantics::ScalarRepresentationViewPair::classify(
            source_type.as_checking(),
            target_type.as_checking(),
        ) {
            Some(
                terminal_semantics::ScalarRepresentationViewPair::BooleanByte { .. }
                | terminal_semantics::ScalarRepresentationViewPair::ByteBoolean { .. }
                | terminal_semantics::ScalarRepresentationViewPair::FloatBits {
                    format: semantic_vocabulary::IeeeFloatFormat::Binary64,
                    ..
                }
                | terminal_semantics::ScalarRepresentationViewPair::BitsFloat {
                    format: semantic_vocabulary::IeeeFloatFormat::Binary64,
                    ..
                },
            ) => {
                self.code
                    .push(Instruction::Mov(Value(result), Value(operand)));
                Ok(())
            }
            Some(terminal_semantics::ScalarRepresentationViewPair::FloatBits {
                format: semantic_vocabulary::IeeeFloatFormat::Binary32,
                integer,
            }) => {
                self.mask_low_32_to_scratch(Value(operand));
                if integer.sign() == IntegerSign::Signed {
                    self.sign_extend_scratch(32);
                }
                self.code.push(Instruction::Mov(Value(result), SCRATCH));
                Ok(())
            }
            Some(terminal_semantics::ScalarRepresentationViewPair::BitsFloat {
                format: semantic_vocabulary::IeeeFloatFormat::Binary32,
                ..
            }) => {
                self.mask_low_32_to_scratch(Value(operand));
                self.code.push(Instruction::Mov(Value(result), SCRATCH));
                Ok(())
            }
            _ => Err(format!(
                "unsupported Alpha scalar representation view {source_type:?} -> {target_type:?}"
            )),
        }
    }

    // Loads `byte_size` (0..=8) little-endian bytes from the address in `SCRATCH`
    // into `destination`, zero-extending the upper bits without reading past
    // `SCRATCH + byte_size`.
    pub(super) fn load_packed_bytes_to(
        &mut self,
        destination: Register,
        byte_size: u32,
    ) -> Result<(), String> {
        match byte_size {
            0 => {
                self.code.push(Instruction::Imm(destination, 0));
            }
            1 => {
                self.code.push(Instruction::LoadByte(destination, SCRATCH));
            }
            8 => {
                self.code.push(Instruction::Load(destination, SCRATCH));
            }
            2..=7 => {
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::LoadByte(destination, TEMP1),
                    Instruction::Imm(TEMP2, 1),
                ]);
                for byte in 1..byte_size {
                    self.code.extend([
                        Instruction::Add(TEMP1, TEMP2),
                        Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
                        Instruction::Imm(TEMP3, 1u64 << (byte * 8)),
                        Instruction::Mul(RIGHT_SCRATCH, TEMP3),
                        Instruction::Add(destination, RIGHT_SCRATCH),
                    ]);
                }
            }
            _ => {
                return Err(format!(
                    "Alpha direct word load supports 0..=8 bytes, got {byte_size}"
                ));
            }
        }
        Ok(())
    }

    pub(super) fn zero_local_words(
        &mut self,
        place: PlaceId,
        byte_size: u32,
    ) -> Result<(), String> {
        let words = usize::try_from(byte_size)
            .map_err(|_| "Alpha zeroed local exceeds frame geometry")?
            .div_ceil(WORD_BYTES as usize)
            .max(1);
        self.local_address(place)?;
        self.code.push(Instruction::Imm(RIGHT_SCRATCH, 0));
        if words <= 8 {
            for word in 0..words {
                if word > 0 {
                    self.code.push(Instruction::Add(SCRATCH, STRIDE));
                }
                self.code.push(Instruction::Store(SCRATCH, RIGHT_SCRATCH));
            }
        } else {
            let loop_label = self.label();
            let done = self.label();
            self.code.extend([
                Instruction::Imm(TEMP1, words as u64),
                Instruction::Imm(TEMP2, 1),
                Instruction::Label(loop_label),
                Instruction::JumpZero(TEMP1, done),
                Instruction::Store(SCRATCH, RIGHT_SCRATCH),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Sub(TEMP1, TEMP2),
                Instruction::Jump(loop_label),
                Instruction::Label(done),
            ]);
        }
        Ok(())
    }

    pub(super) fn copy_local_bytes(
        &mut self,
        dst_place: PlaceId,
        dst_offset: u32,
        src_place: PlaceId,
        src_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        if byte_size == 0 {
            return Ok(());
        }
        self.local_address(dst_place)?;
        if dst_offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(dst_offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        self.local_address(src_place)?;
        if src_offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(src_offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.code.push(Instruction::Mov(TEMP2, SCRATCH));
        self.emit_copy_ptr_bytes(byte_size);
        Ok(())
    }

    pub(super) fn emit_copy_ptr_bytes(&mut self, byte_size: u32) {
        let full_words = byte_size / WORD_BYTES as u32;
        let tail_bytes = byte_size % WORD_BYTES as u32;
        if full_words > 0 {
            if full_words <= 4 {
                for word in 0..full_words {
                    if word > 0 {
                        self.code.extend([
                            Instruction::Add(TEMP1, STRIDE),
                            Instruction::Add(TEMP2, STRIDE),
                        ]);
                    }
                    self.code.extend([
                        Instruction::Load(RIGHT_SCRATCH, TEMP2),
                        Instruction::Store(TEMP1, RIGHT_SCRATCH),
                    ]);
                }
                if tail_bytes > 0 {
                    self.code.extend([
                        Instruction::Add(TEMP1, STRIDE),
                        Instruction::Add(TEMP2, STRIDE),
                    ]);
                }
            } else {
                let loop_label = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(TEMP3, u64::from(full_words)),
                    Instruction::Imm(TEMP4, 1),
                    Instruction::Label(loop_label),
                    Instruction::JumpZero(TEMP3, done),
                    Instruction::Load(RIGHT_SCRATCH, TEMP2),
                    Instruction::Store(TEMP1, RIGHT_SCRATCH),
                    Instruction::Add(TEMP1, STRIDE),
                    Instruction::Add(TEMP2, STRIDE),
                    Instruction::Sub(TEMP3, TEMP4),
                    Instruction::Jump(loop_label),
                    Instruction::Label(done),
                ]);
            }
        }
        if tail_bytes > 0 {
            if tail_bytes > 1 {
                self.code.push(Instruction::Imm(AUXILIARY, 1));
            }
            for byte in 0..tail_bytes {
                if byte > 0 {
                    self.code.extend([
                        Instruction::Add(TEMP1, AUXILIARY),
                        Instruction::Add(TEMP2, AUXILIARY),
                    ]);
                }
                self.code.extend([
                    Instruction::LoadByte(RIGHT_SCRATCH, TEMP2),
                    Instruction::StoreByte(TEMP1, RIGHT_SCRATCH),
                ]);
            }
        }
    }

    pub(super) fn load_place_u64(
        &mut self,
        place: PlaceId,
        offset: u32,
        dst: Register,
    ) -> Result<(), String> {
        self.local_address(place)?;
        if offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.code.push(Instruction::Load(dst, SCRATCH));
        Ok(())
    }

    pub(super) fn store_place_u64(
        &mut self,
        place: PlaceId,
        offset: u32,
        src: Register,
    ) -> Result<(), String> {
        self.local_address(place)?;
        if offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.code.push(Instruction::Store(SCRATCH, src));
        Ok(())
    }

    pub(super) fn mask_low_32_to_scratch(&mut self, source: Register) {
        let non_negative = self.label();
        self.code.extend([
            Instruction::Mov(SCRATCH, source),
            Instruction::Imm(AUXILIARY, 0),
            Instruction::JumpLess(AUXILIARY, SCRATCH, non_negative),
            Instruction::JumpZero(SCRATCH, non_negative),
            Instruction::Imm(RIGHT_SCRATCH, 1u64 << 63),
            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            Instruction::Label(non_negative),
            Instruction::Imm(RIGHT_SCRATCH, 1u64 << 32),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
        ]);
    }

    pub(super) fn sign_extend_scratch(&mut self, bits: u16) {
        if bits >= 64 {
            return;
        }
        let done = self.label();
        let modulus = 1u64 << bits;
        self.code.extend([
            Instruction::Imm(AUXILIARY, modulus / 2),
            Instruction::JumpLess(SCRATCH, AUXILIARY, done),
            Instruction::Imm(RIGHT_SCRATCH, modulus),
            Instruction::Sub(SCRATCH, RIGHT_SCRATCH),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn load_wide_from_scratch(&mut self, destination: ValueId) -> Result<(), String> {
        let slot = self.wide_value_slot(destination)?;
        self.code.extend([
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Load(TEMP2, TEMP1),
            Instruction::Add(TEMP1, STRIDE),
            Instruction::Load(TEMP3, TEMP1),
            Instruction::LocalAddress(slot),
            Instruction::Store(SCRATCH, TEMP2),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP3),
        ]);
        Ok(())
    }

    pub(super) fn store_wide_to_scratch(&mut self, source: ValueId) -> Result<(), String> {
        let slot = self.wide_value_slot(source)?;
        self.code.extend([
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::LocalAddress(slot),
            Instruction::Load(TEMP2, SCRATCH),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(TEMP3, SCRATCH),
            Instruction::Store(TEMP1, TEMP2),
            Instruction::Add(TEMP1, STRIDE),
            Instruction::Store(TEMP1, TEMP3),
        ]);
        Ok(())
    }

    pub(super) fn store_value_le_bytes(
        &mut self,
        value: ValueId,
        byte_size: u8,
    ) -> Result<(), String> {
        if byte_size == 16 && self.is_wide_value(value) {
            return self.store_wide_to_scratch(value);
        }
        self.store_le_bytes(Value(value), byte_size)
    }

    pub(super) fn load_le_bytes(
        &mut self,
        destination: ValueId,
        byte_size: u8,
        scalar_type: ClosedScalarType,
    ) -> Result<(), String> {
        if byte_size == 16 && self.is_wide_value(destination) {
            return self.load_wide_from_scratch(destination);
        }
        let signed = matches!(
            scalar_type,
            ClosedScalarType::Integer(integer)
                if integer.as_checking().sign() == IntegerSign::Signed
        );
        self.load_le_bytes_to(Value(destination), byte_size, signed)
    }

    pub(super) fn load_le_bytes_to(
        &mut self,
        destination: Register,
        byte_size: u8,
        signed: bool,
    ) -> Result<(), String> {
        match byte_size {
            8 => {
                self.code.push(Instruction::Load(destination, SCRATCH));
                Ok(())
            }
            1 => {
                self.code.push(Instruction::LoadByte(SCRATCH, SCRATCH));
                if signed {
                    self.sign_extend_scratch(8);
                }
                self.code.push(Instruction::Mov(destination, SCRATCH));
                Ok(())
            }
            2 | 4 => {
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Imm(TEMP2, 1),
                    Instruction::LoadByte(SCRATCH, TEMP1),
                ]);
                for byte in 1..byte_size {
                    self.code.extend([
                        Instruction::Add(TEMP1, TEMP2),
                        Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
                        Instruction::Imm(AUXILIARY, 1u64 << (u32::from(byte) * 8)),
                        Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                }
                if signed {
                    self.sign_extend_scratch(u16::from(byte_size) * 8);
                }
                self.code.push(Instruction::Mov(destination, SCRATCH));
                Ok(())
            }
            _ => Err(format!("unsupported Alpha load byte width {byte_size}")),
        }
    }

    pub(super) fn store_le_bytes(&mut self, value: Register, byte_size: u8) -> Result<(), String> {
        match byte_size {
            8 => {
                self.code.push(Instruction::Store(SCRATCH, value));
                Ok(())
            }
            1 => {
                self.code.push(Instruction::StoreByte(SCRATCH, value));
                Ok(())
            }
            2 | 4 => {
                // Lift negative values into `[0, 2^(8*byte_size))` so Alpha's
                // signed `Div 256` extracts unsigned little-endian bytes.
                let modulus = 1u64 << (u32::from(byte_size) * 8);
                let nonneg = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Mov(TEMP2, value),
                    Instruction::Imm(AUXILIARY, u64::MAX),
                    Instruction::JumpLess(AUXILIARY, TEMP2, nonneg),
                    Instruction::Imm(RIGHT_SCRATCH, modulus),
                    Instruction::Add(TEMP2, RIGHT_SCRATCH),
                    Instruction::Label(nonneg),
                    Instruction::Imm(TEMP3, 1),
                    Instruction::Imm(TEMP4, 256),
                ]);
                for byte in 0..byte_size {
                    if byte > 0 {
                        self.code.extend([
                            Instruction::Div(TEMP2, TEMP4),
                            Instruction::Add(TEMP1, TEMP3),
                        ]);
                    }
                    self.code.push(Instruction::StoreByte(TEMP1, TEMP2));
                }
                Ok(())
            }
            _ => Err(format!("unsupported Alpha store byte width {byte_size}")),
        }
    }
}
