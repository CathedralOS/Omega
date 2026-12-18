//! Select the integer subset of the legalized operation graph. A scalar has
//! its mathematical sign or zero extension internally. At LP64D boundaries
//! even a u32 travels sign-extended from bit 31.
mod calls;
mod integer;

use super::{
    A0, A7, Access, Alu, Block, Condition, FP, Function, Label, MachineId, Operation, Program,
    Register,
    Register::{Fixed, Parameter, Value},
    SP, Selected, ZERO,
};
use allocation::{ScalarBlock, ScalarInstruction};
use calling_conventions::CallingPolicy;
use legalized_operations::{
    LegalizedOperationPlan, LegalizedScalarFunction, LegalizedScalarInstruction,
    LegalizedScalarInstructionKind as Kind, LegalizedScalarReturnValue as Returned,
    LegalizedScalarSuccessor, LegalizedScalarTerminator as Terminator,
};
use semantic_vocabulary::{ClosedScalarType, IntegerSign, PlaceId};
use target_vocabulary::{
    BoundaryExecutionBinding, CompilerBuiltinExecution, ExternalCompletionBinding,
};

const NONE: Register = Fixed(ZERO);
const TEMP: Register = Fixed(5);
const SECOND: Register = Fixed(6);

struct Selector {
    machine: MachineId,
    code: Vec<Selected>,
    locals: Vec<(PlaceId, u32)>,
    parallel_slots: usize,
    label_count: usize,
}

pub(crate) fn select(plan: &LegalizedOperationPlan) -> Result<(Program, u64), String> {
    let entry = plan
        .scalar_functions
        .iter()
        .find(|function| function.machine == plan.entry)
        .ok_or("missing RISC-V entry")?;
    if plan.target != target::NativeTarget::linux_riscv64()
        || !plan.installation_operations.is_empty()
        || !entry.call_plan.parameters.is_empty()
        || entry.call_plan.result.is_some()
    {
        return Err(
            "linux_riscv64 requires a parameterless unit entry without installations".into(),
        );
    }
    let functions = plan
        .scalar_functions
        .iter()
        .map(Selector::function)
        .collect::<Result<_, _>>()?;
    let program = Program {
        entry: plan.entry,
        functions,
    };
    let count = program.count();
    Ok((program, count))
}

impl Selector {
    fn function(function: &LegalizedScalarFunction) -> Result<Function, String> {
        if function.call_plan.policy != CallingPolicy::RiscvLp64d
            || function.call_plan.parameters.len() != function.parameters.len()
        {
            return Err("linux_riscv64 requires scalar LP64D parameters".into());
        }
        let mut supported = true;
        function.visit_closed_types(|ty| {
            supported &= match ty {
                ClosedScalarType::Boolean => true,
                ClosedScalarType::Integer(integer) => (1..=64).contains(&integer.bits()),
                _ => false,
            }
        });
        if !supported {
            return Err("linux_riscv64 supports only Boolean and 1..64 bit integer values".into());
        }
        let mut locals = function
            .instructions()
            .filter_map(|instruction| match &instruction.kind {
                Kind::EstablishPrimitiveLocal { result, shape, .. }
                | Kind::EstablishStructuralLocal { result, shape }
                    if (1..=8).contains(&shape.byte_size) =>
                {
                    Some((result.place, shape.byte_size))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        locals.sort_unstable();
        locals.dedup();
        let machine = function.machine;
        let mut selector = Selector {
            machine,
            code: Vec::new(),
            locals,
            parallel_slots: 0,
            label_count: 0,
        };
        selector.simple(Operation::Label(Label::Function(machine)));
        selector.simple(Operation::Enter);
        for parameter in &function.parameters {
            selector.parameter(parameter)?;
        }
        if function
            .blocks
            .first()
            .is_none_or(|block| block.id != function.entry_block)
        {
            selector.simple(Operation::Jump(Label::Block(machine, function.entry_block)));
        }
        let prologue = std::mem::take(&mut selector.code);
        let mut blocks = Vec::with_capacity(function.blocks.len());
        for block in &function.blocks {
            if !block.structural_parameters.is_empty() {
                return Err("linux_riscv64 cannot bind aggregate block parameters".into());
            }
            let mut parameters = Vec::new();
            if block.id == function.entry_block {
                parameters.extend(function.parameters.iter().map(|parameter| parameter.value));
            }
            parameters.extend(block.parameters.iter().map(|parameter| parameter.value));
            selector.simple(Operation::Label(Label::Block(machine, block.id)));
            for instruction in &block.instructions {
                selector.operation(instruction)?;
            }
            selector.terminator(&block.terminator)?;
            let code = std::mem::take(&mut selector.code);
            let mut allocation = ScalarBlock {
                source: block.id,
                parameters,
                instructions: Vec::new(),
                successors: Vec::new(),
            };
            for instruction in &code {
                if let Operation::Jump(Label::Block(_, target)) = instruction.operation {
                    allocation.successors.push(target);
                }
                let source = |register| match register {
                    Value(value) => Some(value),
                    _ => None,
                };
                let reads = [instruction.left, instruction.right]
                    .into_iter()
                    .filter_map(source)
                    .collect::<Vec<_>>();
                let write = source(instruction.destination);
                let call = matches!(instruction.operation, Operation::Call(_) | Operation::Ecall);
                if call || write.is_some() || !reads.is_empty() {
                    allocation
                        .instructions
                        .push(ScalarInstruction { reads, write, call });
                }
            }
            blocks.push(Block { allocation, code });
        }
        Ok(Function {
            machine,
            locals: selector.locals.len() + selector.parallel_slots,
            prologue,
            blocks,
        })
    }

    fn local(&self, place: PlaceId) -> Result<usize, String> {
        self.locals
            .binary_search_by_key(&place, |&(identity, _)| identity)
            .map_err(|_| format!("unsupported linux_riscv64 storage for {place:?}"))
    }

    fn label(&mut self) -> Label {
        self.label_count += 1;
        Label::Local(self.machine, self.label_count)
    }

    fn emit(
        &mut self,
        operation: Operation,
        destination: Register,
        left: Register,
        right: Register,
    ) {
        self.code.push(Selected {
            operation,
            destination,
            left,
            right,
        });
    }

    fn simple(&mut self, operation: Operation) {
        self.emit(operation, NONE, NONE, NONE)
    }
    fn unary(&mut self, operation: Operation, destination: Register, source: Register) {
        self.emit(operation, destination, source, NONE)
    }
    fn copy(&mut self, destination: Register, source: Register) {
        self.unary(Operation::AddImmediate(0), destination, source)
    }
    fn constant(&mut self, destination: Register, bits: i64) {
        self.unary(Operation::Constant(bits), destination, NONE)
    }

    fn operation(&mut self, instruction: &LegalizedScalarInstruction) -> Result<(), String> {
        let result = instruction.result;
        match &instruction.kind {
            Kind::Call(call) => self.call(call, result)?,
            Kind::NormalizedForeignCall(call) => self.syscall(call, result)?,
            // An uninitialized primitive owns one word of storage. Its first
            // write can arrive separately when the address escapes to ecall.
            Kind::EstablishStructuralLocal { shape, .. } if (1..=8).contains(&shape.byte_size) => {}
            Kind::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                byte_offset: 0,
                byte_size,
                indices,
            } if path.is_empty() && indices.is_empty() => {
                let local = self.local(destination.place())?;
                if self.locals[local].1 != u32::from(*byte_size) {
                    return Err("linux_riscv64 requires a whole scalar store".into());
                }
                self.emit(Operation::StoreLocal(local), NONE, NONE, Value(value.value));
            }
            Kind::EstablishPrimitiveLocal { result, value, .. } => self.emit(
                Operation::StoreLocal(self.local(result.place)?),
                NONE,
                NONE,
                Value(value.value),
            ),
            Kind::PrimitiveLocalStore { destination, value } => self.emit(
                Operation::StoreLocal(self.local(*destination)?),
                NONE,
                NONE,
                Value(value.value),
            ),
            Kind::PrimitiveScalarRead {
                source,
                path,
                indices,
                ..
            } if path.is_empty() && indices.is_empty() => {
                let result = result.ok_or("missing local read result")?;
                self.unary(
                    Operation::LoadLocal(self.local(*source)?),
                    Value(result.value),
                    NONE,
                );
            }
            Kind::HostedWriteByteI32 {
                source,
                execution:
                    BoundaryExecutionBinding::CompilerBuiltin(
                        CompilerBuiltinExecution::HostedWriteByteI32,
                    ),
                ..
            } if result.is_none() => {
                self.unary(Operation::AddImmediate(-16), Fixed(SP), Fixed(SP));
                self.emit(
                    Operation::Store(Access::Byte, 0),
                    NONE,
                    Fixed(SP),
                    Value(*source),
                );
                self.constant(Fixed(A0), 1);
                self.copy(Fixed(A0 + 1), Fixed(SP));
                self.constant(Fixed(A0 + 2), 1);
                self.constant(Fixed(A7), 64);
                self.simple(Operation::Ecall);
                self.unary(Operation::AddImmediate(16), Fixed(SP), Fixed(SP));
            }
            kind => self.integer(
                kind,
                result.ok_or_else(|| format!("unsupported linux_riscv64 effect {kind:?}"))?,
            )?,
        }
        Ok(())
    }

    fn successor(&mut self, edge: &LegalizedScalarSuccessor) -> Result<(), String> {
        if !edge.structural_bindings.is_empty() {
            return Err("linux_riscv64 cannot transfer aggregate block arguments".into());
        }
        for (_, call) in &edge.cleanup_calls {
            self.call(call, None)?;
        }
        // A backedge can permute the homes of loop-carried values. Stage all
        // arguments before touching any successor home, including spilled ones.
        self.parallel_slots = self.parallel_slots.max(edge.bindings.len());
        for (index, binding) in edge.bindings.iter().enumerate() {
            self.emit(
                Operation::StoreLocal(self.locals.len() + index),
                NONE,
                NONE,
                Value(binding.argument),
            );
        }
        for (index, binding) in edge.bindings.iter().enumerate() {
            self.unary(
                Operation::LoadLocal(self.locals.len() + index),
                Parameter(binding.parameter),
                NONE,
            );
        }
        self.simple(Operation::Jump(Label::Block(self.machine, edge.target)));
        Ok(())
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
                self.emit(
                    Operation::Branch(Condition::Equal, otherwise),
                    NONE,
                    Value(*condition),
                    NONE,
                );
                self.successor(when_true)?;
                self.simple(Operation::Label(otherwise));
                self.successor(when_false)?;
            }
            Terminator::Return(returned) | Terminator::ReturnCleanup { returned, .. } => {
                if let Terminator::ReturnCleanup { calls, .. } = terminator {
                    for (_, call) in calls {
                        self.call(call, None)?;
                    }
                }
                match returned.value {
                    Returned::Unit => self.constant(Fixed(A0), 0),
                    Returned::Value { value, scalar_type } => {
                        self.outgoing(Fixed(A0), Value(value), scalar_type)
                    }
                    _ => return Err("linux_riscv64 does not return aggregates".into()),
                }
                self.simple(Operation::Leave);
                self.simple(Operation::Return);
            }
            Terminator::InvokeNoNormal { call, .. } => {
                self.call(call, None)?;
                self.simple(Operation::Trap);
            }
            Terminator::ExternalCompletion {
                binding: ExternalCompletionBinding::Checked { .. },
                structural_arguments,
                ..
            } if structural_arguments.is_empty() => {
                let call = terminator
                    .checked_completion_call()
                    .ok_or("missing checked process completion")?;
                self.call(&call, None)?;
                self.simple(Operation::Trap);
            }
            Terminator::ExternalCompletion {
                binding: ExternalCompletionBinding::Boundary(binding),
                arguments,
                structural_arguments,
                ..
            } if binding.execution
                == BoundaryExecutionBinding::CompilerBuiltin(
                    CompilerBuiltinExecution::HostedExitProcessI32,
                )
                && arguments.len() == 1
                && structural_arguments.is_empty() =>
            {
                self.copy(Fixed(A0), Value(arguments[0].source_value()));
                self.constant(Fixed(A7), 94);
                self.simple(Operation::Ecall);
                self.simple(Operation::Trap);
            }
            Terminator::Crash {
                cause: terminal_psi::CrashCause::Trap,
                ..
            }
            | Terminator::EliminateEmpty { .. } => self.simple(Operation::Trap),
            _ => {
                return Err(format!(
                    "unsupported linux_riscv64 terminator {terminator:?}"
                ));
            }
        }
        Ok(())
    }
}
