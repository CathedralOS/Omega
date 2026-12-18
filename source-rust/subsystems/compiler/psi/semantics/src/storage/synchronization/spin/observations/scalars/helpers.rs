// Support module for `observations::scalars`: inlines straight-line scalar
// helper bodies and scalar tail-call chains into `Expressions` so retry
// predicates can see through helper functions that test observed words.
use super::{Expressions, Input};
use crate::synchronization::facts::Facts;
use crate::synchronization::spin::{Operand, constant};
use semantic_vocabulary::{MachineId, ValueId};
use terminal_psi::{
    ModuleInvocationInputs, TargetMachineCallable, TerminalMachine, TerminalModule, Terminator,
};

impl Expressions {
    pub(in super::super) fn helper(
        &mut self,
        module: &TerminalModule,
        call: ModuleInvocationInputs<'_, TargetMachineCallable>,
        args: Vec<Input>,
    ) -> Input {
        let start = self.steps.len();
        if let Some(machine) = direct(call)
            && let Some(result) = self.helper_result(module, machine, &args)
        {
            return result;
        }
        // Roll back any steps we appended before discovering an unsupported
        // branch, loop, or boundary call, then fall back to an opaque call.
        self.steps.truncate(start);
        self.unresolved_call(&args)
    }

    fn helper_result(
        &mut self,
        module: &TerminalModule,
        mut callee: MachineId,
        initial_arguments: &[Input],
    ) -> Option<Input> {
        let mut entered = Facts::default();
        let mut tail_arguments = Vec::new();
        let mut use_tail_arguments = false;
        'calls: loop {
            let machine = module.machine(callee)?;
            let arguments = if use_tail_arguments {
                &tail_arguments[..]
            } else {
                initial_arguments
            };
            let mut bindings = bind_parameters(machine, arguments)?;
            let mut block = machine.block(&machine.entry)?;
            let mut types = None;
            let mut visited = Facts::default();
            loop {
                for (position, operation) in block.operations.iter().enumerate() {
                    let result = operation.result.scalar()?.id;
                    if let Some(call) = operation.declared_invocation() {
                        if position + 1 != block.operations.len()
                            || !matches!(&block.terminator, Terminator::Return { value, cleanup_actions, .. }
                                if *value == result && cleanup_actions.is_empty())
                        {
                            return None;
                        }
                        tail_arguments = actuals(&bindings, call.arguments)?;
                        use_tail_arguments = true;
                        let next_callee = direct(call)?;
                        // Reject direct or mutual recursion so tail delegation
                        // always terminates in finitely many steps.
                        if next_callee == callee || entered.get(&next_callee).is_some() {
                            return None;
                        }
                        entered.insert(callee, ());
                        callee = next_callee;
                        continue 'calls;
                    }
                    let value = if let Some(word) = constant(operation) {
                        Input::Supplied(Operand::Literal(word))
                    } else {
                        let types =
                            types.get_or_insert_with(|| crate::MachineScalarIndex::new(machine));
                        Input::Previous(
                            self.apply(operation, types, |id| bindings.get(&id).copied())?,
                        )
                    };
                    if bindings.insert(result, value).is_some() {
                        return None;
                    }
                }
                match &block.terminator {
                    Terminator::Return {
                        value,
                        cleanup_actions,
                        ..
                    } if cleanup_actions.is_empty() => return bindings.get(value).copied(),
                    Terminator::Jump {
                        target,
                        arguments,
                        structural_arguments,
                        cleanup_actions,
                        ..
                    } if structural_arguments.is_empty() && cleanup_actions.is_empty() => {
                        if *target == block.id || visited.get(target).is_some() {
                            return None;
                        }
                        visited.insert(block.id, ());
                        let supplied = actuals(&bindings, arguments)?;
                        block = machine.block(target)?;
                        if !block.structural_parameters.is_empty()
                            || block.parameters.len() != supplied.len()
                        {
                            return None;
                        }
                        for (formal, value) in block.parameters.iter().zip(supplied) {
                            if bindings.insert(formal.id, value).is_some() {
                                return None;
                            }
                        }
                    }
                    _ => return None,
                }
            }
        }
    }
}

fn direct(call: ModuleInvocationInputs<'_, TargetMachineCallable>) -> Option<MachineId> {
    if !call.structural_arguments.is_empty()
        || !call.claim_transfers.is_empty()
        || !call.completion_receipts.is_empty()
    {
        return None;
    }
    match call.callee {
        TargetMachineCallable::Machine(callee) => Some(callee),
        TargetMachineCallable::Boundary(_) => None,
    }
}

fn bind_parameters(machine: &TerminalMachine, args: &[Input]) -> Option<Facts<ValueId, Input>> {
    if !machine.structural_parameters.is_empty() || machine.parameters.len() != args.len() {
        return None;
    }
    Some(
        machine
            .parameters
            .iter()
            .map(|formal| formal.id)
            .zip(args.iter().copied())
            .collect(),
    )
}

fn actuals(bindings: &Facts<ValueId, Input>, args: &[ValueId]) -> Option<Vec<Input>> {
    args.iter().map(|id| bindings.get(id).copied()).collect()
}
