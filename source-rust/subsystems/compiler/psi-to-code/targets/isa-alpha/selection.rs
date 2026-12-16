//! Select legalized scalar graphs into symbolic Alpha instructions. Values
//! remain sign- or zero-extended to 64 bits, including after narrow wrapping.

mod integer;
mod operands;

use calling_conventions::{CallingPolicy, MachineRegister, ValuePlacement};
use legalized_operations::{
    LegalizedExactIntegerOperator as Operator, LegalizedScalarArgument as Argument,
    LegalizedScalarCall, LegalizedScalarFunction, LegalizedScalarInstruction,
    LegalizedScalarInstructionKind as Operation, LegalizedScalarReturnValue as Returned,
    LegalizedScalarSuccessor, LegalizedScalarTerminator as Terminator,
};
use semantic_vocabulary::{BlockId, ClosedScalarType, IntegerType, IntegerValue, PlaceId};
use target_vocabulary::NativeCallTarget;
use terminal_psi::CrashCause;

use super::{
    ALPHA_ARGUMENT_REGISTERS, FIRST_STAGING, Instruction, Label, MachineId, RESULT, Register,
    Register::Fixed, Register::Value, ValueId,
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

struct Selector {
    machine: MachineId,
    locals: Vec<(PlaceId, usize)>,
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
    let mut locals: Vec<(PlaceId, usize)> = function
        .instructions()
        .filter_map(|instruction| match &instruction.kind {
            Operation::EstablishPrimitiveLocal { result, .. } => Some(result.place),
            _ => None,
        })
        .enumerate()
        .map(|(index, place)| (place, index))
        .collect();
    locals.sort_unstable_by_key(|&(place, _)| place);
    let mut selector = Selector {
        machine: function.machine,
        locals,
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
        locals: selector.locals.len(),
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
            } if path.is_empty() && indices.is_empty() => {
                self.local_address(*source)?;
                self.code.push(Instruction::Load(Value(result()?), SCRATCH));
            }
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
            } => self.code.push(Instruction::Trap),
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

    fn successor(&mut self, successor: &LegalizedScalarSuccessor) -> Result<(), String> {
        if !successor.structural_bindings.is_empty() || !successor.cleanup_calls.is_empty() {
            return Err(
                "Alpha cannot transfer structural block arguments or run edge calls".into(),
            );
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
