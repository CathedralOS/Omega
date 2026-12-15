//! Select scalar, direct-call and CFG operations into symbolic Alpha instructions.
//! A scalar always denotes its full sign- or zero-extended 64-bit value, even
//! immediately after a narrow wrapping operation.

mod integer;
mod operands;

use abstract_operations::{
    AbstractCallTarget, AbstractFunction, AbstractFunctionResult, AbstractOperation as Operation,
    AbstractStructuralCallResult, AbstractSuccessor, ValueBinding,
};
use semantic_vocabulary::{IntegerType, IntegerValue, PlaceId, ScalarType};
use terminal_psi::{CrashCause, TerminalAffineCleanupAction};

use super::{
    FIRST_ARGUMENT, FIRST_STAGING, FRAME, Instruction, Label, MachineId, REGISTER_COUNT, RESULT,
    Register, Register::Fixed, Register::Value, ValueId, WORD_BYTES,
};

// Scratch registers are disjoint from both allocator homes and staging slots.
const SCRATCH: Register = Fixed(3);
const RIGHT_SCRATCH: Register = Fixed(4);
const AUXILIARY: Register = Fixed(5);

struct Selector {
    machine: MachineId,
    types: Vec<(ValueId, ScalarType)>,
    locals: Vec<PlaceId>,
    code: Vec<Instruction>,
    next_label: usize,
}

pub(crate) struct SelectedFunction {
    pub(super) code: Vec<Instruction>,
    pub(crate) blocks: Vec<allocation::ScalarBlock>,
}

pub(crate) fn select(function: &AbstractFunction) -> Result<SelectedFunction, String> {
    if !function.structural_parameters.is_empty()
        || function.block_structural_parameters().next().is_some()
        || matches!(function.result, AbstractFunctionResult::Structural(_))
    {
        return Err("Alpha does not support structural parameters or results".into());
    }

    let mut selector = Selector {
        machine: function.machine,
        types: function
            .parameters
            .iter()
            .chain(function.blocks.iter().flat_map(|block| &block.parameters))
            .map(|parameter| (parameter.value, parameter.scalar_type))
            .chain(
                function
                    .operations()
                    .filter_map(optimization_unit::operation_definition),
            )
            .collect(),
        locals: function
            .operations()
            .filter_map(|operation| match operation {
                Operation::EstablishPrimitiveLocal { result, .. } => Some(result.place),
                _ => None,
            })
            .collect(),
        code: vec![Instruction::Label(Label::Function(function.machine))],
        next_label: 0,
    };
    selector.types.sort_unstable_by_key(|(id, _)| *id);
    for &(_, kind) in &selector.types {
        match kind {
            ScalarType::Boolean => {}
            ScalarType::Integer(integer) => {
                integer::width(integer)?;
            }
            _ => return Err(format!("unsupported Alpha scalar type {kind:?}")),
        }
    }
    selector.parallel_copy(
        function
            .parameters
            .iter()
            .enumerate()
            .map(|(index, parameter)| {
                (Value(parameter.value), Fixed(FIRST_ARGUMENT + index as u8))
            }),
    )?;
    if function
        .blocks
        .first()
        .is_none_or(|block| block.block != function.entry)
    {
        selector.code.push(Instruction::Jump(Label::Block(
            function.machine,
            function.entry,
        )));
    }
    let mut blocks = Vec::with_capacity(function.blocks.len());
    for block in &function.blocks {
        let start = selector.code.len();
        selector.code.push(Instruction::Label(Label::Block(
            function.machine,
            block.block,
        )));
        let mut operations = block.operations.iter().peekable();
        while let Some(operation) = operations.next() {
            if operation.cleanup_rosters().any(|(_, actions)| actions.iter().any(|action| {
                !matches!(action, TerminalAffineCleanupAction::RetireHome(place) if selector.locals.contains(place))
            })) {
                return Err("Alpha cannot perform this edge cleanup".into());
            }
            selector.operation(operation, operations.peek().copied())?;
            // A tail jump subsumes the forwarding return and defines no local result.
            if matches!(
                selector.code.last(),
                Some(Instruction::Jump(Label::Function(_)))
            ) {
                break;
            }
        }
        blocks.push(operands::block(function, block, &selector.code[start..]));
    }
    Ok(SelectedFunction {
        code: selector.code,
        blocks,
    })
}

impl Selector {
    fn label(&mut self) -> Label {
        let label = Label::Local(self.machine, self.next_label);
        self.next_label += 1;
        label
    }

    fn operation(&mut self, operation: &Operation, next: Option<&Operation>) -> Result<(), String> {
        match operation {
            Operation::BooleanConstant { result, value, .. } => {
                self.code
                    .push(Instruction::Imm(Value(*result), u64::from(*value)));
            }
            Operation::IntegerConstant {
                result,
                value,
                observed: None,
                ..
            } => {
                let bits = match *value {
                    IntegerValue::Signed(value) => i64::try_from(value).map(|signed| signed as u64),
                    IntegerValue::Unsigned(value) => u64::try_from(value),
                }
                .map_err(|_| "integer constant exceeds an Alpha register")?;
                self.code.push(Instruction::Imm(Value(*result), bits));
            }
            Operation::BooleanNot {
                result, operand, ..
            } => {
                self.code.extend([
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Sub(SCRATCH, Value(*operand)),
                    Instruction::Mov(Value(*result), SCRATCH),
                ]);
            }
            Operation::IntegerWiden {
                result, operand, ..
            }
            | Operation::IntegerExactCast {
                result, operand, ..
            } => {
                // Psi proves the mathematical value is preserved, including on narrowing.
                self.code
                    .push(Instruction::Mov(Value(*result), Value(*operand)));
            }
            Operation::BooleanEqual {
                result,
                left,
                right,
                ..
            }
            | Operation::IntegerEqual {
                result,
                left,
                right,
                ..
            }
            | Operation::IntegerLessThan {
                result,
                left,
                right,
                ..
            }
            | Operation::IntegerLessOrEqual {
                result,
                left,
                right,
                ..
            } => {
                self.compare(operation, *result, *left, *right)?;
            }
            Operation::IntegerArithmetic {
                result,
                scalar_type,
                arithmetic,
                left,
                right,
                ..
            } => {
                self.arithmetic(*arithmetic, *scalar_type, *result, *left, *right)?;
            }
            Operation::EstablishPrimitiveLocal { result, value, .. } => {
                self.local_address(result.place)?;
                self.code
                    .push(Instruction::Store(SCRATCH, Value(value.value)));
            }
            Operation::PrimitiveLocalStore {
                destination, value, ..
            } => {
                self.local_address(*destination)?;
                self.code
                    .push(Instruction::Store(SCRATCH, Value(value.value)));
            }
            Operation::PrimitiveScalarRead {
                result,
                source,
                path,
                ..
            } if path.is_empty() => {
                self.local_address(*source)?;
                self.code
                    .push(Instruction::Load(Value(result.value), SCRATCH));
            }
            Operation::Call {
                arguments,
                callee,
                result,
                suspension_crossing: None,
                crash_continuations,
                ..
            } if crash_continuations
                .iter()
                .all(|route| route.cause == CrashCause::Trap) =>
            {
                self.call(*callee, arguments, Some(*result), next)?;
            }
            Operation::CallStructural {
                callee: AbstractCallTarget::Machine(callee),
                result,
                arguments,
                opening: None,
                suspension_crossing: None,
                crash_continuations,
                claim_transfers,
                structural_arguments,
                ..
            } if structural_arguments.is_empty()
                && claim_transfers.is_empty()
                && crash_continuations
                    .iter()
                    .all(|route| route.cause == CrashCause::Trap) =>
            {
                let result = match result {
                    AbstractStructuralCallResult::Scalar(result) => Some(result.value),
                    AbstractStructuralCallResult::Unit => None,
                    AbstractStructuralCallResult::Structural { .. } => {
                        return Err("Alpha cannot return a structural call result".into());
                    }
                };
                self.call(*callee, arguments, result, next)?;
            }
            Operation::Jump {
                target,
                bindings,
                structural_bindings,
                ..
            } if structural_bindings.is_empty() => {
                self.transfer(bindings, Label::Block(self.machine, *target))?;
            }
            Operation::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                let otherwise = self.label();
                self.code
                    .push(Instruction::JumpZero(Value(*condition), otherwise));
                self.successor(when_true)?;
                self.code.push(Instruction::Label(otherwise));
                self.successor(when_false)?;
            }
            Operation::Return { value, .. } => {
                self.code
                    .extend([Instruction::Mov(RESULT, Value(*value)), Instruction::Return]);
            }
            Operation::ReturnUnit { .. } => self
                .code
                .extend([Instruction::Imm(RESULT, 0), Instruction::Return]),
            Operation::Crash {
                cause: CrashCause::Trap,
                ..
            } => self.code.push(Instruction::Trap),
            _ => {
                return Err(format!(
                    "unsupported Alpha operation in {:?}: {operation:?}",
                    self.machine
                ));
            }
        }
        Ok(())
    }

    // Locals are individual machine words in the current activation. Only the
    // caller advances FRAME, so every return edge leaves the same frame base.
    fn local_address(&mut self, place: PlaceId) -> Result<(), String> {
        let index = self
            .locals
            .iter()
            .position(|&slot| slot == place)
            .ok_or_else(|| format!("unknown Alpha primitive local {place:?}"))?;
        self.code.extend([
            Instruction::Imm(SCRATCH, index as u64 * WORD_BYTES),
            Instruction::Add(SCRATCH, FRAME),
        ]);
        Ok(())
    }

    fn successor(&mut self, successor: &AbstractSuccessor) -> Result<(), String> {
        if !successor.structural_bindings.is_empty() {
            return Err("Alpha cannot transfer structural block arguments".into());
        }
        self.transfer(
            &successor.bindings,
            Label::Block(self.machine, successor.target),
        )
    }

    fn transfer(&mut self, bindings: &[ValueBinding], target: Label) -> Result<(), String> {
        self.parallel_copy(
            bindings
                .iter()
                .map(|binding| (Value(binding.parameter), Value(binding.argument))),
        )?;
        self.code.push(Instruction::Jump(target));
        Ok(())
    }

    // Any permutation, including cycles, must read all sources before writing
    // any destinations. The staging bank is never handed to register placement.
    fn parallel_copy(
        &mut self,
        copies: impl ExactSizeIterator<Item = (Register, Register)> + Clone,
    ) -> Result<(), String> {
        if copies.len() > REGISTER_COUNT {
            return Err("Alpha register argument bank exhausted".into());
        }
        for (index, (_, source)) in copies.clone().enumerate() {
            self.code
                .push(Instruction::Mov(Fixed(FIRST_STAGING + index as u8), source));
        }
        for (index, (destination, _)) in copies.enumerate() {
            self.code.push(Instruction::Mov(
                destination,
                Fixed(FIRST_STAGING + index as u8),
            ));
        }
        Ok(())
    }

    fn call(
        &mut self,
        callee: MachineId,
        arguments: &[ValueId],
        result: Option<ValueId>,
        next: Option<&Operation>,
    ) -> Result<(), String> {
        let tail = match next {
            Some(Operation::Return {
                value,
                cleanup_actions,
                ..
            }) => cleanup_actions.is_empty() && result == Some(*value),
            Some(Operation::ReturnUnit {
                cleanup_actions, ..
            }) => cleanup_actions.is_empty() && result.is_none(),
            _ => false,
        };
        let frame_size = self.locals.len() as u64 * WORD_BYTES;
        if !tail {
            if frame_size != 0 {
                self.code.extend([
                    Instruction::Imm(SCRATCH, frame_size),
                    Instruction::Add(FRAME, SCRATCH),
                ]);
            }
            self.code.push(Instruction::SaveCaller);
        }
        self.parallel_copy(
            arguments
                .iter()
                .enumerate()
                .map(|(index, &value)| (Fixed(FIRST_ARGUMENT + index as u8), Value(value))),
        )?;
        if tail {
            self.code.push(Instruction::Jump(Label::Function(callee)));
            return Ok(());
        }
        self.code.extend([
            Instruction::Call(Label::Function(callee)),
            Instruction::RestoreCaller,
        ]);
        if frame_size != 0 {
            self.code.extend([
                Instruction::Imm(SCRATCH, frame_size),
                Instruction::Sub(FRAME, SCRATCH),
            ]);
        }
        if let Some(value) = result {
            self.code.push(Instruction::Mov(Value(value), RESULT));
        }
        Ok(())
    }
}
