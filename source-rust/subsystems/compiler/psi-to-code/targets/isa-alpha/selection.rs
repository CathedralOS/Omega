//! Select legalized scalar graphs into symbolic Alpha instructions. Values
//! remain sign- or zero-extended to 64 bits, including after narrow wrapping.

mod integer;
mod operands;

use calling_conventions::{
    CallingPolicy, MachineRegister, ValuePlacement,
    terminal_layout::{ScalarArrayStorage, StructuralLayoutResolver, StructuralLayouts},
};
use legalized_operations::{
    LegalizedExactIntegerOperator as Operator, LegalizedRuntimeIndexOperand,
    LegalizedScalarArgument as Argument, LegalizedScalarCall, LegalizedScalarFunction,
    LegalizedScalarInstruction, LegalizedScalarInstructionKind as Operation,
    LegalizedScalarReturnValue as Returned, LegalizedScalarSuccessor,
    LegalizedScalarTerminator as Terminator,
};
use semantic_vocabulary::{
    BlockId, ClosedScalarType, IntegerSign, IntegerType, IntegerValue, PlaceId, StructuralFieldId,
    StructuralTypeId,
};
use target_vocabulary::NativeCallTarget;
use terminal_psi::{
    ByteSequenceCarrier, CrashCause, RecordFieldInitializer, RecordFieldValue, StructuralFieldType,
    StructuralPathSegment, StructuralRecordStorage, StructuralTypeShape,
};

use super::{
    ALPHA_ARGUMENT_REGISTERS, FIRST_STAGING, Instruction, Label, MachineId, RESULT, Register,
    Register::Fixed, Register::Value, STRIDE, ValueId, WORD_BYTES,
};

pub(super) const SCRATCH: Register = Fixed(3);
const RIGHT_SCRATCH: Register = Fixed(4);
const AUXILIARY: Register = Fixed(5);
const TEMP1: Register = Fixed(9);
const TEMP2: Register = Fixed(10);
const TEMP3: Register = Fixed(11);
const TEMP4: Register = Fixed(12);
const TEMP5: Register = Fixed(13);
const TEMP6: Register = Fixed(14);
const TEMP7: Register = Fixed(15);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ScalarFieldLayout {
    offset: u32,
    byte_size: u8,
    scalar_type: ClosedScalarType,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LocalByteSequence {
    Literal { length: u64 },
    BoundedOwned { capacity: u64 },
}

struct Selector {
    machine: MachineId,
    locals: Vec<(PlaceId, usize)>,
    array_locals: Vec<(PlaceId, ScalarArrayStorage)>,
    record_fields: Vec<((PlaceId, StructuralFieldId), ScalarFieldLayout)>,
    byte_locals: Vec<(PlaceId, LocalByteSequence)>,
    value_types: Vec<(ValueId, ClosedScalarType)>,
    code: Vec<Instruction>,
    next_label: usize,
}

struct Block {
    id: BlockId,
    parameters: Vec<ValueId>,
    code: Vec<Instruction>,
}

pub(crate) struct SelectedFunction {
    pub(crate) machine: MachineId,
    pub(crate) locals: usize,
    entry: BlockId,
    prologue: Vec<Instruction>,
    blocks: Vec<Block>,
}

impl SelectedFunction {
    pub(crate) fn instruction_count(&self) -> usize {
        self.prologue.len()
            + self
                .blocks
                .iter()
                .map(|block| block.code.len())
                .sum::<usize>()
    }

    pub(crate) fn optimize(&mut self) {
        let mut jumps: Vec<(BlockId, BlockId)> = Vec::new();
        for block in &self.blocks {
            if block.id != self.entry
                && block.parameters.is_empty()
                && let [
                    Instruction::Label(_),
                    Instruction::Jump(Label::Block(_, next)),
                ] = block.code.as_slice()
                && *next != block.id
            {
                jumps.push((block.id, *next));
            }
        }
        if jumps.is_empty() {
            return;
        }
        jumps.sort_unstable_by_key(|&(id, _)| id);
        let mut visited: Vec<BlockId> = Vec::new();
        for block in &mut self.blocks {
            for instruction in &mut block.code {
                if let Instruction::Jump(Label::Block(_, target)) = instruction {
                    visited.clear();
                    *target = selected_rewrites::follow_trivial_jumps(
                        *target,
                        |id| {
                            jumps
                                .binary_search_by_key(&id, |&(src, _)| src)
                                .ok()
                                .map(|index| jumps[index].1)
                        },
                        |id| {
                            if visited.contains(&id) {
                                false
                            } else {
                                visited.push(id);
                                true
                            }
                        },
                    );
                }
            }
        }
    }

    pub(crate) fn into_allocation_input(self) -> (Vec<Instruction>, Vec<allocation::ScalarBlock>) {
        let mut code = self.prologue;
        let blocks = self
            .blocks
            .into_iter()
            .map(|block| {
                let access = operands::block(block.id, block.parameters, &block.code);
                code.extend(block.code);
                access
            })
            .collect();
        (code, blocks)
    }
}

fn placement_register(placement: &ValuePlacement) -> Result<Register, String> {
    if let [location] = placement.locations.as_slice()
        && let Some(MachineRegister::Alpha(number)) = location.direct_register()
    {
        return Ok(Fixed(number));
    }
    Err("Alpha requires a single direct register placement".into())
}

fn argument(placement: &ValuePlacement) -> Result<Register, String> {
    let register = placement_register(placement)?;
    if matches!(register, Fixed(number) if ALPHA_ARGUMENT_REGISTERS.contains(&number)) {
        return Ok(register);
    }
    Err("Alpha argument outside the ABI register bank".into())
}

fn collect_record_scalar_fields(
    resolver: &StructuralLayoutResolver<'_>,
    place: PlaceId,
    record_type: StructuralTypeId,
    out: &mut Vec<((PlaceId, StructuralFieldId), ScalarFieldLayout)>,
) -> Result<(), String> {
    let decl = resolver
        .declaration(record_type)
        .map_err(|err| format!("unknown Alpha local record type {record_type:?}: {err:?}"))?;
    let StructuralTypeShape::Record { fields, storage } = &decl.shape else {
        return Err(format!(
            "expected record shape for Alpha local {record_type:?}"
        ));
    };
    if !matches!(
        storage,
        StructuralRecordStorage::Packed | StructuralRecordStorage::Authored(_)
    ) {
        return Err(format!(
            "unsupported Alpha local record storage {storage:?}"
        ));
    }
    let mut conventional_offset = 0u32;
    for field in fields {
        if field.relevance.is_erased()
            || matches!(field.field_type, StructuralFieldType::Erased { .. })
        {
            continue;
        }
        let field_shape = resolver
            .field_shape(&field.field_type, record_type)
            .map_err(|err| format!("invalid Alpha record field shape: {err:?}"))?;
        let next_conventional = calling_conventions::terminal_layout::checked_align_up_u32(
            conventional_offset,
            u32::from(field_shape.alignment),
        )
        .and_then(|aligned| aligned.checked_add(field_shape.byte_size))
        .ok_or("Alpha record field offset overflow")?;
        let is_plain_scalar = matches!(
            field.field_type,
            StructuralFieldType::Scalar(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
        );
        if is_plain_scalar
            && field.storage.as_ref().is_none_or(|authored| {
                !matches!(
                    authored,
                    semantic_vocabulary::AuthoredFieldStorage::Fragmented(_)
                ) && authored.stored_scalar().is_none()
            })
            && let Some(scalar) = field.field_type.scalar_type()
            && let Ok(closed) = ClosedScalarType::try_from(scalar)
        {
            let supported = match closed {
                ClosedScalarType::Boolean => true,
                ClosedScalarType::Integer(int) => integer::width(int.as_checking()).is_ok(),
                _ => false,
            };
            if supported
                && let Ok(placement) =
                    resolver.field_placement(field, record_type, conventional_offset)
                && let Ok(byte_size) = u8::try_from(placement.shape.byte_size)
                && matches!(byte_size, 1 | 2 | 4 | 8)
            {
                out.push((
                    (place, field.id),
                    ScalarFieldLayout {
                        offset: placement.byte_offset,
                        byte_size,
                        scalar_type: closed,
                    },
                ));
            }
        }
        conventional_offset = next_conventional;
    }
    Ok(())
}

fn byte_sequence_access_width(scalar_type: ClosedScalarType) -> Result<u8, String> {
    match scalar_type {
        ClosedScalarType::Integer(integer) if integer.sign() == IntegerSign::Unsigned => {
            match integer.bits() {
                8 => Ok(1),
                32 => Ok(4),
                64 => Ok(8),
                bits => Err(format!("unsupported Alpha byte sequence width {bits}")),
            }
        }
        other => Err(format!("unsupported Alpha byte sequence scalar {other:?}")),
    }
}

pub(crate) fn select(function: &LegalizedScalarFunction) -> Result<SelectedFunction, String> {
    if function.block_structural_parameters().next().is_some()
        || function
            .structural
            .as_ref()
            .is_some_and(|contract| !contract.parameters.is_empty() || contract.result.is_some())
    {
        return Err("Alpha does not support structural parameters or results".into());
    }
    if function.call_plan.policy != CallingPolicy::Alpha
        || function
            .call_plan
            .result
            .as_ref()
            .map(placement_register)
            .transpose()?
            .is_some_and(|reg| reg != RESULT)
    {
        return Err("invalid Alpha function calling convention".into());
    }
    let mut valid = Ok(());
    function.visit_closed_types(|kind| {
        if valid.is_ok() {
            valid = match kind {
                ClosedScalarType::Boolean => Ok(()),
                ClosedScalarType::Integer(integer) => {
                    integer::width(integer.as_checking()).map(|_| ())
                }
                _ => Err(format!("unsupported Alpha scalar type {kind:?}")),
            };
        }
    });
    valid?;
    let mut value_types = Vec::new();
    for parameter in &function.parameters {
        value_types.push((parameter.value, parameter.scalar_type));
    }
    for block in &function.blocks {
        for parameter in &block.parameters {
            value_types.push((parameter.value, parameter.scalar_type));
        }
        for instruction in &block.instructions {
            if let Some(result) = &instruction.result {
                value_types.push((result.value, result.scalar_type));
            }
        }
    }
    value_types.sort_unstable_by_key(|&(id, _)| id);
    value_types.dedup_by_key(|(id, _)| *id);
    let structural_geometry = function
        .structural
        .as_ref()
        .map(|contract| -> Result<_, String> {
            let decls = contract.structural_types.as_slice();
            let inputs = contract.structural_types.storage_inputs();
            let resolver = StructuralLayoutResolver::with_storage_inputs(decls, inputs)
                .map_err(|err| format!("invalid Alpha structural type catalog: {err:?}"))?;
            let layouts = StructuralLayouts::with_storage_inputs(decls, inputs)
                .map_err(|err| format!("invalid Alpha structural layouts: {err:?}"))?;
            Ok((resolver, layouts))
        })
        .transpose()?;

    let mut locals: Vec<(PlaceId, usize)> = Vec::new();
    let mut array_locals: Vec<(PlaceId, ScalarArrayStorage)> = Vec::new();
    let mut record_fields: Vec<((PlaceId, StructuralFieldId), ScalarFieldLayout)> = Vec::new();
    let mut byte_locals: Vec<(PlaceId, LocalByteSequence)> = Vec::new();
    let mut next_local_word = 0usize;
    let mut reserve_words = |place: PlaceId, byte_size: usize| -> Result<(), String> {
        let words = byte_size.div_ceil(WORD_BYTES as usize).max(1);
        locals.push((place, next_local_word));
        next_local_word = next_local_word
            .checked_add(words)
            .ok_or("Alpha local frame slot count overflow")?;
        Ok(())
    };
    for instruction in function.instructions() {
        match &instruction.kind {
            Operation::EstablishPrimitiveLocal { result, .. } => {
                reserve_words(result.place, WORD_BYTES as usize)?;
            }
            Operation::EstablishScalarArray {
                result, storage, ..
            } => {
                let byte_size = usize::try_from(storage.shape().byte_size)
                    .map_err(|_| "Alpha local array exceeds frame geometry")?;
                reserve_words(result.place, byte_size)?;
                array_locals.push((result.place, *storage));
            }
            Operation::EstablishRecord { result, shape, .. } => {
                let byte_size = usize::try_from(shape.byte_size)
                    .map_err(|_| "Alpha local record exceeds frame geometry")?;
                reserve_words(result.place, byte_size)?;
                let (resolver, _) = structural_geometry
                    .as_ref()
                    .ok_or("missing structural contract for Alpha local record")?;
                collect_record_scalar_fields(
                    resolver,
                    result.place,
                    result.structural_type,
                    &mut record_fields,
                )?;
            }
            Operation::EstablishZeroedStructural { result, shape }
            | Operation::EstablishStructuralLocal { result, shape } => {
                let byte_size = usize::try_from(shape.byte_size)
                    .map_err(|_| "Alpha local structural slot exceeds frame geometry")?;
                reserve_words(result.place, byte_size)?;
                if let Some((resolver, layouts)) = &structural_geometry {
                    if let Some(storage) = layouts.scalar_array_storage(result.structural_type) {
                        array_locals.push((result.place, storage));
                    } else if let Ok(decl) = resolver.declaration(result.structural_type) {
                        match decl.shape {
                            StructuralTypeShape::Record { .. } => {
                                collect_record_scalar_fields(
                                    resolver,
                                    result.place,
                                    result.structural_type,
                                    &mut record_fields,
                                )?;
                            }
                            StructuralTypeShape::ByteSequence(
                                ByteSequenceCarrier::BoundedOwned { capacity },
                            ) => {
                                byte_locals.push((
                                    result.place,
                                    LocalByteSequence::BoundedOwned { capacity },
                                ));
                            }
                            _ => {}
                        }
                    }
                }
            }
            Operation::EstablishByteSequenceLiteral {
                destination, bytes, ..
            } => {
                reserve_words(destination.id, bytes.len())?;
                byte_locals.push((
                    destination.id,
                    LocalByteSequence::Literal {
                        length: bytes.len() as u64,
                    },
                ));
            }
            _ => {}
        }
    }
    locals.sort_unstable_by_key(|&(place, _)| place);
    if locals.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err("duplicate Alpha local place establishment".into());
    }
    array_locals.sort_unstable_by_key(|&(place, _)| place);
    record_fields.sort_unstable_by_key(|&(key, _)| key);
    byte_locals.sort_unstable_by_key(|&(place, _)| place);
    let mut selector = Selector {
        machine: function.machine,
        locals,
        array_locals,
        record_fields,
        byte_locals,
        value_types,
        code: vec![
            Instruction::Label(Label::Function(function.machine)),
            Instruction::EnterFrame,
        ],
        next_label: 0,
    };
    selector.parallel_copy(
        function
            .parameters
            .iter()
            .map(|parameter| Ok((Value(parameter.value), argument(&parameter.placement)?))),
    )?;
    if function
        .blocks
        .first()
        .is_none_or(|block| block.id != function.entry_block)
    {
        selector.code.push(Instruction::Jump(Label::Block(
            function.machine,
            function.entry_block,
        )));
    }
    let prologue = std::mem::take(&mut selector.code);
    let mut blocks = Vec::with_capacity(function.blocks.len());
    for block in &function.blocks {
        let mut parameters = Vec::new();
        if block.id == function.entry_block {
            parameters.extend(function.parameters.iter().map(|parameter| parameter.value));
        }
        parameters.extend(block.parameters.iter().map(|parameter| parameter.value));
        selector
            .code
            .push(Instruction::Label(Label::Block(function.machine, block.id)));
        for (index, instruction) in block.instructions.iter().enumerate() {
            let next = (index + 1 == block.instructions.len()).then_some(&block.terminator);
            selector.operation(instruction, next)?;
        }
        if !matches!(
            selector.code.last(),
            Some(Instruction::Jump(Label::Function(_)))
        ) {
            selector.terminator(&block.terminator)?;
        }
        blocks.push(Block {
            id: block.id,
            parameters,
            code: std::mem::take(&mut selector.code),
        });
    }
    Ok(SelectedFunction {
        machine: function.machine,
        locals: next_local_word,
        entry: function.entry_block,
        prologue,
        blocks,
    })
}

impl Selector {
    fn label(&mut self) -> Label {
        let label = Label::Local(self.machine, self.next_label);
        self.next_label += 1;
        label
    }

    fn operation(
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
                let bits = match *value {
                    IntegerValue::Signed(value) => i64::try_from(value).map(|signed| signed as u64),
                    IntegerValue::Unsigned(value) => u64::try_from(value),
                }
                .map_err(|_| "integer constant exceeds an Alpha register")?;
                self.code.push(Instruction::Imm(Value(result()?), bits));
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
                self.code
                    .push(Instruction::Mov(Value(result()?), Value(*operand)));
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
                self.code
                    .push(Instruction::Store(SCRATCH, Value(value.value)));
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
                self.establish_record(result.place, fields)?;
            }
            Operation::StructuralScalarFieldRead {
                source,
                case: None,
                field,
            } if source.path.is_empty() => {
                self.read_local_record_field(source.place, *field, result()?)?;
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
            } if path.is_empty() && indices.is_empty() => {
                self.store_local_record_field(
                    destination.place(),
                    *field,
                    value.value,
                    *byte_offset,
                    *byte_size,
                )?;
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
            } if source.path.is_empty() && indices.is_empty() => {
                self.byte_sequence_length(source.place, *length_byte_offset, result()?)?;
            }
            Operation::ByteSequenceRead {
                source,
                indices,
                index,
                ..
            } if source.path.is_empty() && indices.is_empty() => {
                let scalar_type = definition()?.scalar_type;
                self.byte_sequence_read(source.place, *index, scalar_type, result()?)?;
            }
            Operation::ByteSequenceWrite {
                destination,
                indices,
                index,
                value,
                ..
            } if destination.path.is_empty() && indices.is_empty() => {
                self.byte_sequence_write(destination.place, *index, *value)?;
            }
            Operation::ByteSequenceStore {
                destination,
                source,
                length,
                ..
            } => {
                self.byte_sequence_store(*destination, *source, *length)?;
            }
            Operation::PrimitiveLocalStore { destination, value } => {
                self.local_address(*destination)?;
                self.code
                    .push(Instruction::Store(SCRATCH, Value(value.value)));
            }
            Operation::PrimitiveScalarRead {
                source,
                path,
                indices,
                ..
            } => {
                if path.is_empty() && indices.is_empty() {
                    self.local_address(*source)?;
                    self.code.push(Instruction::Load(Value(result()?), SCRATCH));
                } else {
                    self.read_local_scalar_array(*source, path, indices, result()?)?;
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
                self.store_local_scalar_array(
                    destination.place(),
                    path,
                    indices,
                    value.value,
                    *byte_offset,
                    *byte_size,
                )?;
            }
            Operation::DecomposeStructuralValue { .. }
            | Operation::EstablishTrivialAffineLocal { .. } => {}
            Operation::Call(call) => {
                self.call(call, instruction.result.as_ref().map(|r| r.value), next)?
            }
            op => {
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
                    _ => {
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

    fn scalar_representation_view(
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
                | terminal_semantics::ScalarRepresentationViewPair::ByteBoolean { .. },
            ) => {
                self.code
                    .push(Instruction::Mov(Value(result), Value(operand)));
                Ok(())
            }
            _ => Err(format!(
                "unsupported Alpha scalar representation view {source_type:?} -> {target_type:?}"
            )),
        }
    }

    fn terminator(&mut self, terminator: &Terminator) -> Result<(), String> {
        match terminator {
            Terminator::Jump { successor, .. } => self.successor(successor)?,
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
                ..
            } => {
                let otherwise = self.label();
                self.code
                    .push(Instruction::JumpZero(Value(*condition), otherwise));
                self.successor(when_true)?;
                self.code.push(Instruction::Label(otherwise));
                self.successor(when_false)?;
            }
            Terminator::Return(returned) => {
                self.emit_return(&returned.value)?;
            }
            Terminator::ReturnCleanup { returned, calls } => {
                self.return_cleanup(&returned.value, calls)?;
            }
            Terminator::InvokeNoNormal { call, .. } => {
                self.invoke_no_normal(call)?;
            }
            Terminator::Crash {
                cause: CrashCause::Trap,
                ..
            }
            | Terminator::EliminateEmpty { .. } => self.code.push(Instruction::Trap),
            _ => {
                return Err(format!(
                    "unsupported Alpha terminator in {:?}: {terminator:?}",
                    self.machine
                ));
            }
        }
        Ok(())
    }

    fn return_cleanup(
        &mut self,
        value: &Returned,
        calls: &[(target_vocabulary::CallSiteOwner, LegalizedScalarCall)],
    ) -> Result<(), String> {
        for (_, cleanup) in calls {
            self.call(cleanup, None, None)?;
        }
        self.emit_return(value)
    }

    fn invoke_no_normal(&mut self, call: &LegalizedScalarCall) -> Result<(), String> {
        self.call(call, None, None)?;
        self.code.push(Instruction::Trap);
        Ok(())
    }

    fn emit_return(&mut self, value: &Returned) -> Result<(), String> {
        let result = match *value {
            Returned::Value { value, .. } => Instruction::Mov(RESULT, Value(value)),
            Returned::Unit => Instruction::Imm(RESULT, 0),
            _ => return Err("Alpha cannot return a structural value".into()),
        };
        self.code
            .extend([result, Instruction::LeaveFrame, Instruction::Return]);
        Ok(())
    }

    fn local_address(&mut self, place: PlaceId) -> Result<(), String> {
        let index = self
            .locals
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .map(|pos| self.locals[pos].1)
            .map_err(|_| format!("unknown Alpha primitive local {place:?}"))?;
        self.code.push(Instruction::LocalAddress(index));
        Ok(())
    }

    fn array_storage(&self, place: PlaceId) -> Result<ScalarArrayStorage, String> {
        self.array_locals
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .map(|pos| self.array_locals[pos].1)
            .map_err(|_| format!("unsupported Alpha non-local scalar array {place:?}"))
    }

    fn establish_scalar_array(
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
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(offset)),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
            self.store_le_bytes(Value(element), width)?;
        }
        Ok(())
    }

    fn array_element_address(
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
                    self.code.extend([
                        Instruction::Imm(RIGHT_SCRATCH, u64::from(offset)),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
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

    fn read_local_scalar_array(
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

    fn store_local_scalar_array(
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
        self.store_le_bytes(Value(value), byte_size)
    }

    fn zero_local_words(&mut self, place: PlaceId, byte_size: u32) -> Result<(), String> {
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

    fn record_field_layout(
        &self,
        place: PlaceId,
        field: StructuralFieldId,
    ) -> Result<ScalarFieldLayout, String> {
        self.record_fields
            .binary_search_by_key(&(place, field), |&(key, _)| key)
            .map(|pos| self.record_fields[pos].1)
            .map_err(|_| format!("unsupported Alpha local record field ({place:?}, {field:?})"))
    }

    fn establish_record(
        &mut self,
        place: PlaceId,
        fields: &[RecordFieldInitializer],
    ) -> Result<(), String> {
        for init in fields {
            let value = match &init.value {
                RecordFieldValue::Uninitialized => continue,
                RecordFieldValue::Scalar { value, .. }
                | RecordFieldValue::PendingScalar { value } => *value,
                RecordFieldValue::Structural(_) => {
                    return Err(format!(
                        "unsupported Alpha nested structural record field {:?}",
                        init.field
                    ));
                }
            };
            let layout = self.record_field_layout(place, init.field)?;
            self.local_address(place)?;
            if layout.offset != 0 {
                self.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.offset)),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
            self.store_le_bytes(Value(value), layout.byte_size)?;
        }
        Ok(())
    }

    fn read_local_record_field(
        &mut self,
        place: PlaceId,
        field: StructuralFieldId,
        destination: ValueId,
    ) -> Result<(), String> {
        let layout = self.record_field_layout(place, field)?;
        self.local_address(place)?;
        if layout.offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.load_le_bytes(destination, layout.byte_size, layout.scalar_type)
    }

    fn store_local_record_field(
        &mut self,
        place: PlaceId,
        field: StructuralFieldId,
        value: ValueId,
        byte_offset: u32,
        byte_size: u32,
    ) -> Result<(), String> {
        let layout = self.record_field_layout(place, field)?;
        if layout.offset != byte_offset || u32::from(layout.byte_size) != byte_size {
            return Err("Alpha local record field store geometry mismatch".into());
        }
        self.local_address(place)?;
        if layout.offset != 0 {
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(layout.offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        self.store_le_bytes(Value(value), layout.byte_size)
    }

    fn byte_sequence_kind(&self, place: PlaceId) -> Result<LocalByteSequence, String> {
        self.byte_locals
            .binary_search_by_key(&place, |&(slot, _)| slot)
            .map(|pos| self.byte_locals[pos].1)
            .map_err(|_| format!("unsupported Alpha non-local byte sequence {place:?}"))
    }

    fn establish_byte_sequence_literal(
        &mut self,
        place: PlaceId,
        bytes: &[u8],
    ) -> Result<(), String> {
        if bytes.is_empty() {
            return Ok(());
        }
        self.local_address(place)?;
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

    fn byte_sequence_length(
        &mut self,
        place: PlaceId,
        length_byte_offset: u32,
        destination: ValueId,
    ) -> Result<(), String> {
        match self.byte_sequence_kind(place)? {
            LocalByteSequence::Literal { length } => {
                if length_byte_offset != 8 {
                    return Err("Alpha byte literal length offset mismatch".into());
                }
                self.code.push(Instruction::Imm(Value(destination), length));
                Ok(())
            }
            LocalByteSequence::BoundedOwned { .. } => {
                if length_byte_offset != 0 {
                    return Err("Alpha bounded byte sequence length offset mismatch".into());
                }
                self.local_address(place)?;
                self.code
                    .push(Instruction::Load(Value(destination), SCRATCH));
                Ok(())
            }
        }
    }

    fn byte_sequence_read(
        &mut self,
        place: PlaceId,
        index: ValueId,
        scalar_type: ClosedScalarType,
        destination: ValueId,
    ) -> Result<(), String> {
        let width = byte_sequence_access_width(scalar_type)?;
        let kind = self.byte_sequence_kind(place)?;
        self.local_address(place)?;
        if matches!(kind, LocalByteSequence::BoundedOwned { .. }) {
            self.code.push(Instruction::Add(SCRATCH, STRIDE));
        }
        self.code.push(Instruction::Add(SCRATCH, Value(index)));
        self.load_le_bytes(destination, width, scalar_type)
    }

    fn byte_sequence_write(
        &mut self,
        place: PlaceId,
        index: ValueId,
        value: ValueId,
    ) -> Result<(), String> {
        let LocalByteSequence::BoundedOwned { .. } = self.byte_sequence_kind(place)? else {
            return Err("Alpha cannot write to an immutable byte sequence literal".into());
        };
        let value_type = self
            .value_types
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|pos| self.value_types[pos].1)
            .ok_or_else(|| format!("missing Alpha byte sequence write value type {value:?}"))?;
        let width = byte_sequence_access_width(value_type)?;
        self.local_address(place)?;
        self.code.extend([
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Add(SCRATCH, Value(index)),
        ]);
        self.store_le_bytes(Value(value), width)
    }

    fn byte_sequence_store(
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
        let src_kind = self.byte_sequence_kind(source)?;
        self.local_address(destination)?;
        self.code.extend([
            Instruction::Store(SCRATCH, Value(length)),
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::Add(TEMP1, STRIDE),
        ]);
        self.local_address(source)?;
        self.code.push(Instruction::Mov(TEMP2, SCRATCH));
        if matches!(src_kind, LocalByteSequence::BoundedOwned { .. }) {
            self.code.push(Instruction::Add(TEMP2, STRIDE));
        }
        let loop_label = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Mov(TEMP3, Value(length)),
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
        Ok(())
    }

    fn sign_extend_scratch(&mut self, bits: u16) {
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

    fn load_le_bytes(
        &mut self,
        destination: ValueId,
        byte_size: u8,
        scalar_type: ClosedScalarType,
    ) -> Result<(), String> {
        let signed = matches!(
            scalar_type,
            ClosedScalarType::Integer(integer)
                if integer.as_checking().sign() == IntegerSign::Signed
        );
        match byte_size {
            8 => {
                self.code
                    .push(Instruction::Load(Value(destination), SCRATCH));
                Ok(())
            }
            1 => {
                self.code.push(Instruction::LoadByte(SCRATCH, SCRATCH));
                if signed {
                    self.sign_extend_scratch(8);
                }
                self.code
                    .push(Instruction::Mov(Value(destination), SCRATCH));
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
                self.code
                    .push(Instruction::Mov(Value(destination), SCRATCH));
                Ok(())
            }
            _ => Err(format!("unsupported Alpha load byte width {byte_size}")),
        }
    }

    fn store_le_bytes(&mut self, value: Register, byte_size: u8) -> Result<(), String> {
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

    fn successor(&mut self, successor: &LegalizedScalarSuccessor) -> Result<(), String> {
        if !successor.structural_bindings.is_empty() {
            return Err("Alpha cannot transfer structural block arguments".into());
        }
        for (_, cleanup) in &successor.cleanup_calls {
            self.call(cleanup, None, None)?;
        }
        self.parallel_copy(
            successor
                .bindings
                .iter()
                .map(|binding| Ok((Value(binding.parameter), Value(binding.argument)))),
        )?;
        self.code.push(Instruction::Jump(Label::Block(
            self.machine,
            successor.target,
        )));
        Ok(())
    }

    // Read all sources before writing any destinations, including for cycles.
    fn parallel_copy(
        &mut self,
        copies: impl ExactSizeIterator<Item = Result<(Register, Register), String>>,
    ) -> Result<(), String> {
        if copies.len() > 256 - usize::from(FIRST_STAGING) {
            return Err("Alpha staging register bank exhausted".into());
        }
        let mut writes = Vec::with_capacity(copies.len());
        for (index, copy) in copies.enumerate() {
            let (destination, source) = copy?;
            let scratch = Fixed(FIRST_STAGING + index as u8);
            self.code.push(Instruction::Mov(scratch, source));
            writes.push(Instruction::Mov(destination, scratch));
        }
        self.code.extend(writes);
        Ok(())
    }

    fn call(
        &mut self,
        call: &LegalizedScalarCall,
        result: Option<ValueId>,
        next: Option<&Terminator>,
    ) -> Result<(), String> {
        let NativeCallTarget::Machine(callee) = call.target else {
            return Err("Alpha requires a direct machine call".into());
        };
        if call.suspension_crossing.is_some()
            || call.structural_result.is_some()
            || !call.claim_transfers.is_empty()
            || !call.access_bindings.is_empty()
            || call
                .crash_continuations
                .iter()
                .any(|route| route.cause != CrashCause::Trap)
            || call.stored_plan_placements(CallingPolicy::Alpha).is_none()
        {
            return Err("unsupported Alpha call contract".into());
        }
        self.parallel_copy(call.arguments.iter().map(|operand| match operand {
            Argument::Scalar { source, placement } => {
                Ok((argument(placement)?, Value(source.value)))
            }
            _ => Err("Alpha cannot pass structural arguments".into()),
        }))?;
        let tail = match next {
            Some(Terminator::Return(returned)) => match returned.value {
                Returned::Value { value, .. } => result == Some(value),
                Returned::Unit => result.is_none(),
                _ => false,
            },
            _ => false,
        };
        if tail {
            self.code.extend([
                Instruction::LeaveFrame,
                Instruction::Jump(Label::Function(callee)),
            ]);
        } else {
            self.code.push(Instruction::Call(Label::Function(callee)));
            if let Some(value) = result {
                self.code.push(Instruction::Mov(Value(value), RESULT));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "selection/tests.rs"]
mod tests;
