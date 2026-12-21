// Dispatches legalized scalar, structural, reference, byte-sequence, float,
// atomic, and accessor operations into Alpha selection helpers.

use super::*;

impl Selector<'_> {
    pub(super) fn operation(
        &mut self,
        instruction: &LegalizedScalarInstruction,
        next: Option<&Terminator>,
    ) -> Result<(), String> {
        let definition = || {
            instruction
                .result
                .as_ref()
                .ok_or("missing Alpha scalar result")
        };
        let result = || definition().map(|result| result.value);
        match &instruction.kind {
            Operation::Constant(value) => {
                let destination = result()?;
                if self.is_wide_value(destination) {
                    self.wide_constant(destination, *value)?;
                } else {
                    let bits = match *value {
                        IntegerValue::Signed(value) => {
                            i64::try_from(value).map(|signed| signed as u64)
                        }
                        IntegerValue::Unsigned(value) => u64::try_from(value),
                    }
                    .map_err(|_| "integer constant exceeds an Alpha register")?;
                    self.code.push(Instruction::Imm(Value(destination), bits));
                }
            }
            Operation::MachineAddress { machine } => {
                self.indirect_targets.push(*machine);
                self.code
                    .push(Instruction::Imm(Value(result()?), machine.get()));
            }
            Operation::SelectMachine { descriptor } => {
                let pos = self
                    .descriptors
                    .binary_search_by_key(descriptor, |&(id, _)| id)
                    .map_err(|_| format!("unknown Alpha machine descriptor {descriptor:?}"))?;
                let machine = self.descriptors[pos].1;
                self.indirect_targets.push(machine);
                self.code
                    .push(Instruction::Imm(Value(result()?), machine.get()));
            }
            Operation::BooleanNot { operand } => {
                self.code.extend([
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Sub(SCRATCH, Value(*operand)),
                    Instruction::Mov(Value(result()?), SCRATCH),
                ]);
            }
            Operation::BitwiseNot { operand } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha bitwise complement requires an integer result".into());
                };
                self.bitwise_not(integer.as_checking(), result()?, *operand)?;
            }
            Operation::BitwiseAnd { left, right } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha bitwise AND requires an integer result".into());
                };
                self.bitwise(
                    integer::BitwiseOp::And,
                    integer.as_checking(),
                    result()?,
                    *left,
                    *right,
                )?;
            }
            Operation::BitwiseOr { left, right } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha bitwise OR requires an integer result".into());
                };
                self.bitwise(
                    integer::BitwiseOp::Or,
                    integer.as_checking(),
                    result()?,
                    *left,
                    *right,
                )?;
            }
            Operation::BitwiseXor { left, right } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha bitwise XOR requires an integer result".into());
                };
                self.bitwise(
                    integer::BitwiseOp::Xor,
                    integer.as_checking(),
                    result()?,
                    *left,
                    *right,
                )?;
            }
            Operation::WrappingShiftLeft { value, count }
            | Operation::WrappingShiftRight { value, count }
            | Operation::ExactShiftLeft { value, count, .. }
            | Operation::ExactShiftRight { value, count, .. } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha shift requires an integer result".into());
                };
                let count_signed = match self
                    .value_types
                    .binary_search_by_key(count, |&(id, _)| id)
                    .ok()
                    .map(|idx| self.value_types[idx].1)
                {
                    Some(ClosedScalarType::Integer(count_type)) => {
                        count_type.as_checking().sign() == semantic_vocabulary::IntegerSign::Signed
                    }
                    _ => {
                        return Err(format!(
                            "Alpha shift count {count:?} has missing or non-integer type"
                        ));
                    }
                };
                let right = matches!(
                    instruction.kind,
                    Operation::WrappingShiftRight { .. } | Operation::ExactShiftRight { .. }
                );
                let wrapping = matches!(
                    instruction.kind,
                    Operation::WrappingShiftLeft { .. } | Operation::WrappingShiftRight { .. }
                );
                self.shift(
                    right,
                    wrapping,
                    integer.as_checking(),
                    count_signed,
                    result()?,
                    *value,
                    *count,
                )?;
            }
            Operation::IntegerWiden { operand, .. }
            | Operation::IntegerExactCast { operand, .. } => {
                let destination = result()?;
                if self.is_wide_value(destination) || self.is_wide_value(*operand) {
                    self.wide_cast_or_widen(destination, *operand)?;
                } else {
                    self.code
                        .push(Instruction::Mov(Value(destination), Value(*operand)));
                }
            }
            Operation::ScalarRepresentationView {
                operand,
                source_type,
            } => {
                self.scalar_representation_view(
                    *source_type,
                    definition()?.scalar_type,
                    result()?,
                    *operand,
                )?;
            }
            Operation::Compare {
                predicate,
                operand_type,
                right_operand_type,
                left,
                right,
            } => {
                self.compare(
                    *predicate,
                    [*operand_type, *right_operand_type],
                    result()?,
                    *left,
                    *right,
                )?;
            }
            Operation::SaturatingBinary {
                operator,
                left,
                right,
            } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha saturating arithmetic requires an integer result".into());
                };
                self.saturating_binary(*operator, integer.as_checking(), result()?, *left, *right)?;
            }
            Operation::TrappingBinary { form, left, right } => {
                self.trapping_binary(*form, result()?, *left, *right)?;
            }
            Operation::TrappingConvert {
                form,
                source,
                operand,
            } => {
                self.trapping_convert(*form, *source, result()?, *operand)?;
            }
            Operation::BitOp { operation, operand } => {
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha bit operation requires an integer result".into());
                };
                self.bit_op(*operation, integer.as_checking(), result()?, *operand)?;
            }
            Operation::EstablishPrimitiveLocal { result, value, .. } => {
                self.local_address(result.place)?;
                if self.is_wide_value(value.value) {
                    self.store_wide_to_scratch(value.value)?;
                } else {
                    self.code
                        .push(Instruction::Store(SCRATCH, Value(value.value)));
                }
            }
            Operation::EstablishScalarArray {
                result,
                elements,
                storage,
            } => {
                self.establish_scalar_array(result.place, elements, *storage)?;
            }
            Operation::EstablishZeroedStructural { result, shape } => {
                self.zero_local_words(result.place, shape.byte_size)?;
            }
            Operation::EstablishStructuralLocal { .. } => {}
            Operation::EstablishRecord { result, fields, .. } => {
                self.establish_fields(result.place, None, fields)?;
            }
            Operation::EstablishCase {
                result,
                result_case,
                fields,
                layout,
            } => {
                self.establish_case(result.place, *result_case, fields, layout)?;
            }
            Operation::StructuralCaseMembership {
                source,
                case_tag,
                tag_byte_offset,
                tag_byte_size,
                discriminant,
                indices,
                pointer_slots,
                ..
            } => {
                self.case_membership_projected(
                    *source,
                    pointer_slots,
                    indices,
                    *case_tag,
                    *tag_byte_offset,
                    *tag_byte_size,
                    *discriminant,
                    result()?,
                )?;
            }
            Operation::StructuralScalarFieldRead {
                source,
                case,
                field,
            } => {
                if source.path.is_empty() {
                    self.read_local_field(source.place, *case, *field, result()?)?;
                } else {
                    self.read_projected_field(
                        source.place,
                        &source.path,
                        *case,
                        *field,
                        result()?,
                    )?;
                }
            }
            Operation::StructuralScalarFieldStore {
                destination,
                path,
                field,
                value,
                byte_offset,
                byte_size,
                indices,
                ..
            } => {
                if path.is_empty() && indices.is_empty() {
                    self.store_local_field(
                        destination.place(),
                        *field,
                        value.value,
                        *byte_offset,
                        *byte_size,
                    )?;
                } else {
                    self.store_projected_field(
                        destination.place(),
                        path,
                        indices,
                        *field,
                        value.value,
                        *byte_offset,
                        *byte_size,
                    )?;
                }
            }
            Operation::StructuralLeafCopy {
                result,
                source,
                path: StructuralCopyPath::Ordinary(segs),
                byte_offset,
                shape,
                indices,
            } => {
                if segs.is_empty() && indices.is_empty() && *byte_offset == 0 {
                    self.copy_local_bytes(result.place, 0, *source, 0, shape.byte_size)?;
                } else {
                    self.copy_projected_leaf(
                        result.place,
                        *source,
                        segs,
                        indices,
                        *byte_offset,
                        shape.byte_size,
                    )?;
                }
            }
            Operation::StoreStructuralField {
                destination,
                path,
                field,
                value,
                byte_offset,
                shape,
                indices,
                ..
            } => {
                if path.is_empty() && indices.is_empty() {
                    self.store_local_structural_field(
                        destination.place(),
                        *field,
                        *value,
                        *byte_offset,
                        shape.byte_size,
                    )?;
                } else {
                    self.store_projected_structural_field(
                        destination.place(),
                        path,
                        indices,
                        *field,
                        *value,
                        *byte_offset,
                        shape.byte_size,
                    )?;
                }
            }
            Operation::EstablishByteSequenceLiteral {
                destination, bytes, ..
            } => {
                self.establish_byte_sequence_literal(destination.id, bytes)?;
            }
            Operation::ByteSequenceLength {
                source,
                indices,
                length_byte_offset,
            } => {
                if source.path.is_empty() && indices.is_empty() {
                    self.byte_sequence_length(source.place, *length_byte_offset, result()?)?;
                } else {
                    self.structural_byte_sequence_field_length(source, None, indices, result()?)?;
                }
            }
            Operation::ByteSequenceRead {
                source,
                indices,
                index,
                ..
            } => {
                let scalar_type = definition()?.scalar_type;
                if source.path.is_empty() && indices.is_empty() {
                    self.byte_sequence_read(source.place, *index, scalar_type, result()?)?;
                } else {
                    self.structural_byte_sequence_field_read(
                        source,
                        None,
                        indices,
                        *index,
                        scalar_type,
                        result()?,
                    )?;
                }
            }
            Operation::ByteSequenceWrite {
                destination,
                indices,
                index,
                value,
                ..
            } => {
                if destination.path.is_empty() && indices.is_empty() {
                    self.byte_sequence_write(destination.place, *index, *value)?;
                } else {
                    self.structural_byte_sequence_field_write(
                        destination,
                        None,
                        indices,
                        *index,
                        *value,
                    )?;
                }
            }
            Operation::ByteSequenceStore {
                destination,
                source,
                length,
                ..
            } => {
                self.byte_sequence_store(*destination, *source, *length)?;
            }
            Operation::StructuralByteSequenceFieldLength {
                indices,
                source,
                field,
            } => {
                self.structural_byte_sequence_field_length(
                    source,
                    Some(*field),
                    indices,
                    result()?,
                )?;
            }
            Operation::StructuralByteSequenceFieldRead {
                indices,
                source,
                field,
                index,
                ..
            } => {
                let scalar_type = definition()?.scalar_type;
                self.structural_byte_sequence_field_read(
                    source,
                    Some(*field),
                    indices,
                    *index,
                    scalar_type,
                    result()?,
                )?;
            }
            Operation::StructuralByteSequenceFieldByteStore {
                destination,
                field,
                index,
                value,
                ..
            } => {
                self.structural_byte_sequence_field_write(
                    destination,
                    Some(*field),
                    &[],
                    *index,
                    *value,
                )?;
            }
            Operation::StructuralByteSequenceFieldStore {
                destination,
                field,
                source,
                length,
                ..
            } => {
                self.structural_byte_sequence_field_store(destination, *field, *source, *length)?;
            }
            Operation::StructuralByteViewFieldStore {
                indices,
                destination,
                field,
                source,
            } => {
                self.structural_byte_view_field_store(destination, *field, indices, *source)?;
            }
            Operation::ByteSequenceSubslice {
                result,
                source,
                indices,
                start,
                end,
                ..
            } => {
                if source.path.is_empty() && indices.is_empty() {
                    self.byte_sequence_subslice(result.place, source.place, *start, *end)?;
                } else {
                    self.projected_byte_sequence_subslice(
                        result.place,
                        source,
                        indices,
                        *start,
                        *end,
                    )?;
                }
            }
            Operation::EstablishByteSequenceConcatenation {
                result,
                left,
                right,
                ..
            } => {
                self.byte_sequence_concat(result.place, left, right)?;
            }
            Operation::ByteSequenceEqual { left, right } => {
                self.byte_sequence_equal(left, right, result()?)?;
            }
            Operation::ByteSequencePredicate { operand, predicate } => {
                self.byte_sequence_predicate(operand, *predicate, result()?)?;
            }
            Operation::HostedWriteByteI32 {
                execution: BoundaryExecutionBinding::CompilerBuiltin(_),
                source,
                ..
            } => {
                self.hosted_write_byte_i32(instruction.result.is_some(), *source)?;
            }
            Operation::AlphaConsoleReadByte {
                execution: BoundaryExecutionBinding::CompilerBuiltin(_),
                ..
            } => {
                self.alpha_console_read_byte(result()?)?;
            }
            Operation::AlphaConsoleWriteByte {
                execution: BoundaryExecutionBinding::CompilerBuiltin(_),
                source,
                ..
            } => {
                self.alpha_console_write_byte(instruction.result.is_some(), *source)?;
            }
            Operation::EstablishStructuralArray {
                result,
                elements,
                shape,
            } => {
                self.establish_structural_array(result.place, elements, shape.byte_size)?;
            }
            Operation::ElementViewFixedArray {
                result,
                source,
                indices,
                length,
                ..
            } => {
                if source.path.is_empty() && indices.is_empty() {
                    self.element_view_fixed_array(result.place, source.place, *length)?;
                } else {
                    self.projected_element_view_fixed_array(
                        result.place,
                        source,
                        indices,
                        *length,
                    )?;
                }
            }
            Operation::EstablishElementView {
                result,
                destination,
                source,
                element,
                region,
                indices,
                ..
            } => {
                self.establish_element_view(
                    result.place,
                    result.structural_type,
                    *destination,
                    source,
                    *element,
                    *region,
                    indices,
                )?;
            }
            Operation::ElementViewSubslice {
                result,
                source,
                indices,
                start,
                end,
                ..
            } => {
                if source.path.is_empty() && indices.is_empty() {
                    self.element_view_subslice(result.place, source.place, *start, *end)?;
                } else {
                    self.projected_element_view_subslice(
                        result.place,
                        source,
                        indices,
                        *start,
                        *end,
                    )?;
                }
            }
            Operation::ElementViewLength {
                source,
                indices,
                length_byte_offset,
            } => {
                if source.path.is_empty() && indices.is_empty() {
                    self.element_view_length(source.place, *length_byte_offset, result()?)?;
                } else {
                    self.projected_element_view_length(
                        source,
                        indices,
                        *length_byte_offset,
                        result()?,
                    )?;
                }
            }
            Operation::ElementViewRead {
                source,
                index,
                path,
                indices,
                ..
            } => {
                let scalar_type = definition()?.scalar_type;
                if source.path.is_empty() {
                    if path.is_empty() && indices.is_empty() {
                        self.element_view_read(source.place, *index, scalar_type, result()?)?;
                    } else {
                        self.element_view_projected_read(
                            source.place,
                            *index,
                            path,
                            indices,
                            scalar_type,
                            result()?,
                        )?;
                    }
                } else {
                    self.projected_element_view_read(
                        source,
                        *index,
                        path,
                        indices,
                        scalar_type,
                        result()?,
                    )?;
                }
            }
            Operation::ElementViewWrite {
                path,
                destination,
                indices,
                index,
                value,
                ..
            } => {
                if destination.path.is_empty() {
                    if path.is_empty() && indices.is_empty() {
                        self.element_view_write(destination.place, *index, *value)?;
                    } else {
                        self.element_view_projected_write(
                            destination.place,
                            *index,
                            path,
                            indices,
                            *value,
                        )?;
                    }
                } else {
                    self.projected_element_view_write(destination, *index, path, indices, *value)?;
                }
            }
            Operation::EstablishReference {
                result,
                source,
                storage,
                indices,
                ..
            } => match storage {
                None => {
                    self.establish_reference(
                        result.place,
                        source.place,
                        &source.path,
                        indices,
                        false,
                    )?;
                }
                Some(storage) => {
                    self.establish_storage_reference(
                        result.place,
                        source.place,
                        &source.path,
                        *storage,
                        indices,
                    )?;
                }
            },
            Operation::EstablishAccessReference {
                result,
                source,
                correspondence,
                indices,
                ..
            } => {
                self.establish_access_reference(result.place, source, correspondence, indices)?;
            }
            Operation::UpgradeMutability {
                result,
                source,
                indices,
                ..
            } => {
                self.upgrade_mutability(result.place, source.place, &source.path, indices)?;
            }
            Operation::BorrowAt {
                result,
                address,
                element_count,
                ..
            } => {
                self.borrow_at(result.place, *address, *element_count)?;
            }
            Operation::InitializeByteRun {
                result,
                source,
                source_base_offset,
                source_length_offset,
                result_base_offset,
                result_length_offset,
                result_count_offset,
                element_layout,
                ..
            } => {
                self.initialize_byte_run(
                    result.place,
                    source.place,
                    *source_base_offset,
                    *source_length_offset,
                    *result_base_offset,
                    *result_length_offset,
                    *result_count_offset,
                    *element_layout,
                )?;
            }
            Operation::SplitRun {
                result,
                source,
                cut,
                source_base_offset,
                source_length_offset,
                source_count_offset,
                left_base_offset,
                left_length_offset,
                left_count_offset,
                right_base_offset,
                right_length_offset,
                right_count_offset,
                ..
            } => {
                self.split_run(
                    result.place,
                    source.place,
                    *cut,
                    (
                        *source_base_offset,
                        *source_length_offset,
                        *source_count_offset,
                    ),
                    (*left_base_offset, *left_length_offset, *left_count_offset),
                    (
                        *right_base_offset,
                        *right_length_offset,
                        *right_count_offset,
                    ),
                )?;
            }
            Operation::MergeRun {
                result,
                left,
                right,
                left_base_offset,
                left_length_offset,
                left_count_offset,
                right_base_offset,
                right_length_offset,
                right_count_offset,
                result_base_offset,
                result_length_offset,
                result_count_offset,
                ..
            } => {
                self.merge_run(
                    result.place,
                    left.place,
                    right.place,
                    (*left_base_offset, *left_length_offset, *left_count_offset),
                    (
                        *right_base_offset,
                        *right_length_offset,
                        *right_count_offset,
                    ),
                    (
                        *result_base_offset,
                        *result_length_offset,
                        *result_count_offset,
                    ),
                )?;
            }
            Operation::EstablishRunSlice {
                result,
                source,
                source_pointer_offsets,
                source_base_offset,
                source_count_offset,
                ..
            } => {
                self.establish_run_slice(
                    result.place,
                    source.place,
                    source_pointer_offsets,
                    *source_base_offset,
                    *source_count_offset,
                )?;
            }
            Operation::CoreResidentStore { .. }
            | Operation::CoreResidentLoad { .. }
            | Operation::CoreResidentProject { .. } => {
                return Err(
                    "Alpha bootstrap ISA does not yet select core::memory::resident operations"
                        .to_string(),
                );
            }
            Operation::EstablishActivationClaim {
                result,
                bound,
                committed,
                established_case,
                rejected_case,
                layout,
                ..
            } => {
                self.establish_activation_claim(
                    result.place,
                    result.structural_type,
                    *bound,
                    *committed,
                    *established_case,
                    *rejected_case,
                    layout,
                )?;
            }
            Operation::SplitActivationClaim {
                result,
                source,
                layout,
                ..
            } => {
                self.divide_activation_claim(result.place, source.place, layout, true)?;
            }
            Operation::MergeActivationClaim {
                result,
                lower,
                layout,
                ..
            } => {
                self.divide_activation_claim(result.place, lower.place, layout, false)?;
            }
            // Alpha reserves frame slots up front and has no runtime borrow or
            // activation-claim tracking to release on scope exit.
            Operation::ReleaseActivationClaim { .. } | Operation::ReleaseReference { .. } => {}
            Operation::IeeeFloatCompare {
                comparison,
                format,
                left,
                right,
            } => {
                self.ieee_float_compare(result()?, *comparison, *format, *left, *right)?;
            }
            Operation::IeeeFloatClassify {
                format,
                argument,
                result,
                layout,
                ..
            } => {
                self.ieee_float_classify(
                    result.place,
                    result.structural_type,
                    *format,
                    *argument,
                    layout,
                )?;
            }
            Operation::FloatResultPolicy { format, policy } => {
                self.float_result_policy(result()?, *format, *policy)?;
            }
            Operation::NearestIeeeFloatArithmetic {
                realization,
                arguments,
                ..
            } => {
                self.nearest_ieee_float_arithmetic(result()?, *realization, arguments)?;
            }
            Operation::PrimitiveLocalStore { destination, value } => {
                if self
                    .readonly_param_places
                    .binary_search(destination)
                    .is_ok()
                {
                    return Err("Alpha cannot write through a shared scalar borrow".into());
                }
                self.local_address(*destination)?;
                if self.is_scalar_ref_descriptor(*destination) {
                    self.emit_store_encoded_scalar(Value(value.value));
                } else if let Some(closed) = self.primitive_local_scalar(*destination) {
                    self.store_le_bytes(Value(value.value), scalar_storage_byte_size(closed)?)?;
                } else {
                    self.code
                        .push(Instruction::Store(SCRATCH, Value(value.value)));
                }
            }
            Operation::PrimitiveScalarRead {
                storage_scalar,
                source,
                path,
                indices,
            } => {
                let destination = result()?;
                if path.is_empty() && indices.is_empty() {
                    self.local_address(*source)?;
                    if self.is_scalar_ref_descriptor(*source) {
                        self.emit_load_encoded_scalar(destination);
                    } else if let Some(closed) = self.primitive_local_scalar(*source) {
                        self.load_le_bytes(destination, scalar_storage_byte_size(closed)?, closed)?;
                    } else {
                        self.code
                            .push(Instruction::Load(Value(destination), SCRATCH));
                    }
                } else if self.try_resolve_scalar_ref_descriptor_prefix(*source, path, indices)? {
                    self.emit_load_encoded_scalar(destination);
                } else {
                    self.read_local_projected_scalar(
                        *source,
                        path,
                        indices,
                        *storage_scalar,
                        destination,
                    )?;
                }
            }
            Operation::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                byte_offset,
                byte_size,
                indices,
            } => {
                let target_place = destination.place();
                if self
                    .readonly_param_places
                    .binary_search(&target_place)
                    .is_ok()
                {
                    return Err("Alpha cannot write through a shared borrow".into());
                }
                if path.is_empty()
                    && indices.is_empty()
                    && self.is_scalar_ref_descriptor(target_place)
                {
                    self.local_address(target_place)?;
                    self.emit_store_encoded_scalar(Value(value.value));
                } else if self.try_resolve_scalar_ref_descriptor_prefix(
                    target_place,
                    path,
                    indices,
                )? {
                    self.emit_store_encoded_scalar(Value(value.value));
                } else {
                    self.store_local_projected_scalar(
                        target_place,
                        path,
                        indices,
                        value.value,
                        *byte_offset,
                        *byte_size,
                    )?;
                }
            }
            Operation::DecomposeStructuralValue { .. }
            | Operation::EstablishTrivialAffineLocal { .. } => {}
            Operation::Call(call) => {
                self.call(call, instruction.result.as_ref().map(|r| r.value), next)?
            }
            Operation::ObserveStorageLocation {
                query,
                source,
                path,
                indices,
            } => {
                let def = definition()?;
                self.observe_storage_location(
                    *query,
                    *source,
                    path,
                    indices,
                    def.value,
                    def.scalar_type,
                )?;
            }
            Operation::AtomicFence { .. } => {
                if instruction.result.is_some() {
                    return Err("Alpha atomic fence cannot produce a scalar result".into());
                }
                // AlphaBootstrapV5 is strictly single-threaded and sequentially consistent.
            }
            Operation::AtomicAccess {
                location,
                indices,
                scalar_type,
                field_byte_offset,
                event,
                outcome,
            } => {
                if !indices.is_empty() {
                    return Err("Alpha atomic access does not support runtime indices".into());
                }
                self.atomic_access(
                    location,
                    *scalar_type,
                    *field_byte_offset,
                    *event,
                    outcome.as_ref(),
                    instruction.result.as_ref().map(|r| r.value),
                )?;
            }
            Operation::AccessorScalarAccess {
                realization,
                location,
                indices,
                transfer,
                ..
            } => {
                self.accessor_scalar_access(
                    realization,
                    location,
                    indices,
                    transfer,
                    instruction.result.map(|r| (r.value, r.scalar_type)),
                )?;
            }
            Operation::PackedIntegerUnary {
                result,
                operation,
                source,
            } => {
                self.packed_integer_unary(result.place, *operation, source)?;
            }
            Operation::PackedIntegerBinary {
                result,
                operation,
                left,
                right,
            } => {
                self.packed_integer_binary(result.place, *operation, left, right)?;
            }
            op @ Operation::InstallStaticInterrupt { .. }
            | op @ Operation::StaticInterrupt { .. }
            | op @ Operation::AccessLifecycle { .. }
            | op @ Operation::EstablishNativeCodeLayout { .. }
            | op @ Operation::ProgramImageAddress { .. }
            | op @ Operation::ActivateTaskRegister { .. }
            | op @ Operation::ReloadSegmentDescriptors { .. }
            | op @ Operation::ReadSegmentSelector { .. }
            | op @ Operation::ReadTaskRegister { .. }
            | op @ Operation::GlobalDescriptorTable { .. }
            | op @ Operation::FxState { .. }
            | op @ Operation::RegisterAccess { .. }
            | op @ Operation::PortWrite { .. }
            | op @ Operation::PackedFloatUnary { .. }
            | op @ Operation::PackedFloatBinary { .. }
            | op @ Operation::PackedIntegerTernary { .. }
            | op @ Operation::PackedFloatTernary { .. }
            | op @ Operation::StructuralLeafCopy { .. }
            | op @ Operation::HostedWriteByteI32 { .. }
            | op @ Operation::AlphaConsoleReadByte { .. }
            | op @ Operation::AlphaConsoleWriteByte { .. }
            | op @ Operation::BoundarySettlement(_)
            | op @ Operation::NormalizedForeignCall(_)
            | op @ Operation::WrappingRemainder { .. }
            | op @ Operation::WrappingDivide { .. }
            | op @ Operation::WrappingAdd { .. }
            | op @ Operation::WrappingSubtract { .. }
            | op @ Operation::WrappingMultiply { .. }
            | op @ Operation::ExactBinary { .. } => {
                let (operator, wrapping, left, right) = match op {
                    Operation::ExactBinary {
                        operator,
                        left,
                        right,
                        ..
                    } => (*operator, false, left, right),
                    Operation::WrappingAdd { left, right } => (Operator::Add, true, left, right),
                    Operation::WrappingSubtract { left, right } => {
                        (Operator::Subtract, true, left, right)
                    }
                    Operation::WrappingMultiply { left, right } => {
                        (Operator::Multiply, true, left, right)
                    }
                    Operation::WrappingDivide { left, right, .. } => {
                        (Operator::Divide, true, left, right)
                    }
                    Operation::WrappingRemainder { left, right, .. } => {
                        (Operator::Remainder, true, left, right)
                    }
                    Operation::InstallStaticInterrupt { .. }
                    | Operation::StaticInterrupt { .. }
                    | Operation::AccessLifecycle { .. }
                    | Operation::EstablishActivationClaim { .. }
                    | Operation::ReleaseActivationClaim { .. }
                    | Operation::SplitActivationClaim { .. }
                    | Operation::MergeActivationClaim { .. }
                    | Operation::SplitRun { .. }
                    | Operation::MergeRun { .. }
                    | Operation::InitializeByteRun { .. }
                    | Operation::EstablishRunSlice { .. }
                    | Operation::CoreResidentStore { .. }
                    | Operation::CoreResidentLoad { .. }
                    | Operation::CoreResidentProject { .. }
                    | Operation::EstablishNativeCodeLayout { .. }
                    | Operation::ProgramImageAddress { .. }
                    | Operation::MachineAddress { .. }
                    | Operation::ObserveStorageLocation { .. }
                    | Operation::ActivateTaskRegister { .. }
                    | Operation::ReloadSegmentDescriptors { .. }
                    | Operation::ReadSegmentSelector { .. }
                    | Operation::ReadTaskRegister { .. }
                    | Operation::GlobalDescriptorTable { .. }
                    | Operation::FxState { .. }
                    | Operation::RegisterAccess { .. }
                    | Operation::PortWrite { .. }
                    | Operation::AccessorScalarAccess { .. }
                    | Operation::AtomicFence { .. }
                    | Operation::SelectMachine { .. }
                    | Operation::FloatResultPolicy { .. }
                    | Operation::AtomicAccess { .. }
                    | Operation::IeeeFloatCompare { .. }
                    | Operation::IeeeFloatClassify { .. }
                    | Operation::NearestIeeeFloatArithmetic { .. }
                    | Operation::EstablishByteSequenceConcatenation { .. }
                    | Operation::PackedIntegerUnary { .. }
                    | Operation::PackedIntegerBinary { .. }
                    | Operation::PackedFloatUnary { .. }
                    | Operation::PackedFloatBinary { .. }
                    | Operation::PackedIntegerTernary { .. }
                    | Operation::PackedFloatTernary { .. }
                    | Operation::EstablishStructuralArray { .. }
                    | Operation::EstablishScalarArray { .. }
                    | Operation::EstablishRecord { .. }
                    | Operation::EstablishZeroedStructural { .. }
                    | Operation::EstablishStructuralLocal { .. }
                    | Operation::EstablishCase { .. }
                    | Operation::EstablishAccessReference { .. }
                    | Operation::ElementViewFixedArray { .. }
                    | Operation::BorrowAt { .. }
                    | Operation::UpgradeMutability { .. }
                    | Operation::EstablishReference { .. }
                    | Operation::ReleaseReference { .. }
                    | Operation::EstablishPrimitiveLocal { .. }
                    | Operation::PrimitiveLocalStore { .. }
                    | Operation::PrimitiveScalarRead { .. }
                    | Operation::StructuralScalarFieldRead { .. }
                    | Operation::StructuralByteSequenceFieldRead { .. }
                    | Operation::StructuralByteSequenceFieldLength { .. }
                    | Operation::ByteSequenceStore { .. }
                    | Operation::StructuralByteSequenceFieldStore { .. }
                    | Operation::StructuralByteViewFieldStore { .. }
                    | Operation::StructuralByteSequenceFieldByteStore { .. }
                    | Operation::StructuralCaseMembership { .. }
                    | Operation::StructuralLeafCopy { .. }
                    | Operation::StoreStructuralField { .. }
                    | Operation::DecomposeStructuralValue { .. }
                    | Operation::EstablishTrivialAffineLocal { .. }
                    | Operation::WriteOnlyPrimitiveStore { .. }
                    | Operation::HostedWriteByteI32 { .. }
                    | Operation::AlphaConsoleReadByte { .. }
                    | Operation::AlphaConsoleWriteByte { .. }
                    | Operation::StructuralScalarFieldStore { .. }
                    | Operation::EstablishByteSequenceLiteral { .. }
                    | Operation::ByteSequenceSubslice { .. }
                    | Operation::ByteSequenceWrite { .. }
                    | Operation::ByteSequenceRead { .. }
                    | Operation::ByteSequenceLength { .. }
                    | Operation::ByteSequencePredicate { .. }
                    | Operation::ByteSequenceEqual { .. }
                    | Operation::EstablishElementView { .. }
                    | Operation::ElementViewWrite { .. }
                    | Operation::ElementViewSubslice { .. }
                    | Operation::ElementViewRead { .. }
                    | Operation::ElementViewLength { .. }
                    | Operation::Constant(_)
                    | Operation::BooleanNot { .. }
                    | Operation::IntegerWiden { .. }
                    | Operation::ScalarRepresentationView { .. }
                    | Operation::IntegerExactCast { .. }
                    | Operation::Call(_)
                    | Operation::BoundarySettlement(_)
                    | Operation::NormalizedForeignCall(_)
                    | Operation::SaturatingBinary { .. }
                    | Operation::TrappingBinary { .. }
                    | Operation::TrappingConvert { .. }
                    | Operation::WrappingShiftLeft { .. }
                    | Operation::WrappingShiftRight { .. }
                    | Operation::ExactShiftLeft { .. }
                    | Operation::ExactShiftRight { .. }
                    | Operation::BitwiseAnd { .. }
                    | Operation::BitwiseOr { .. }
                    | Operation::BitwiseXor { .. }
                    | Operation::BitwiseNot { .. }
                    | Operation::BitOp { .. }
                    | Operation::Compare { .. } => {
                        return Err(format!(
                            "unsupported Alpha operation in {:?}: {op:?}",
                            self.machine
                        ));
                    }
                };
                let ClosedScalarType::Integer(integer) = definition()?.scalar_type else {
                    return Err("Alpha arithmetic requires an integer result".into());
                };
                self.arithmetic(
                    operator,
                    wrapping,
                    integer.as_checking(),
                    result()?,
                    *left,
                    *right,
                )?;
            }
        }
        Ok(())
    }
}
