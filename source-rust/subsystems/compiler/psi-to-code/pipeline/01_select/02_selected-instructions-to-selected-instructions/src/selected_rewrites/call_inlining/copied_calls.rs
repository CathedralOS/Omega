// We independently audit one call-site expansion right after `apply_inline` and
// before CFG cleanup runs. `Source::capture` snapshots the caller's call site,
// argument/result registers, block/register watermarks, and stack accesses
// before mutation; `Source::check` then walks the newly appended blocks by
// positional offset and call order—without consulting the inliner's own
// instruction, register, or slot maps—to verify call inventory, `inline_path`
// composition, tail-exit provenance, tail-call demotion constraints, parameter
// transfer prefixes (`parameters.rs`), and private stack slot geometry
// (`stack.rs`).
//
// This module is compiled only under `#[cfg(any(test, feature = "dag-bytes"))]`
// and gated at runtime by `cfg!(test)` or `OMEGA_DAG_CALLS`, so ordinary
// release builds pay zero witness overhead.

mod parameters;
mod stack;

use selected_instructions::{
    SelectedCallContract, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    SelectedSuccessorRole, SelectedTerminator, VirtualRegisterId, terminator_instruction,
};
use target_vocabulary::CallSiteOwner;

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess;

use super::CallSitePosition;

pub(super) struct Source {
    stack: stack::Stack, // Pre-expansion caller local/outgoing slots and outgoing stack accesses.
    outer: SelectedCallContract,
    instruction: SelectedInstruction,
    block: usize,    // Caller block index containing the inlined call site.
    position: usize, // Instruction index of a body call, or `instructions.len()` for a `TailCall`.
    inputs: Vec<selected_instructions::VirtualRegister>,
    source_block: semantic_vocabulary::BlockId,
    result: Option<selected_instructions::VirtualRegister>,
    first_block: usize, // Caller block count before expansion; cloned callee blocks start here.
    first_register: usize, // Caller vreg count before expansion; cloned callee vregs start here.
    contracts: usize,   // Caller `calls.len()` before expansion.
    tail_edge: Option<semantic_vocabulary::EdgeId>, // Present only when inlining a `TailCall` terminator.
}

impl Source {
    pub(super) fn capture(
        caller: &SelectedFunction,
        block: usize,
        site: CallSitePosition,
    ) -> Result<Self, &'static str> {
        let source = &caller.blocks[block];
        let (instruction, tail_edge) = match site {
            CallSitePosition::Body(position) => (&source.instructions[position], None),
            CallSitePosition::TailCall => {
                let SelectedTerminator::TailCall {
                    instruction,
                    psi_return_edge,
                } = &source.terminator
                else {
                    return Err("missing enclosing tail call");
                };
                (instruction, Some(*psi_return_edge))
            }
        };
        let outer = contract(caller, instruction)?.clone();
        let position = match site {
            CallSitePosition::Body(position) => position,
            CallSitePosition::TailCall => source.instructions.len(),
        };
        Ok(Self {
            stack: stack::Stack::capture(caller, outer.owner, block, position)?,
            outer,
            instruction: instruction.clone(),
            block,
            position,
            inputs: instruction
                .operands
                .iter()
                .filter(|operand| operand.access == RegisterOperandAccess::Use)
                .map(|operand| {
                    caller
                        .virtual_registers
                        .get(operand.virtual_register.0 as usize)
                        .filter(|register| {
                            register.id == operand.virtual_register
                                && register.class == operand.class
                        })
                        .cloned()
                        .ok_or("missing argument register")
                })
                .collect::<Result<_, _>>()?,
            source_block: source.source_block(),
            result: instruction
                .operands
                .iter()
                .find(|operand| operand.access == RegisterOperandAccess::Def)
                .map(|operand| {
                    caller
                        .virtual_registers
                        .iter()
                        .find(|register| register.id == operand.virtual_register)
                        .cloned()
                        .ok_or("missing enclosing register")
                })
                .transpose()?,
            first_block: caller.blocks.len(),
            first_register: caller.virtual_registers.len(),
            contracts: caller.calls.len(),
            tail_edge,
        })
    }

    pub(super) fn check(
        &self,
        caller: &SelectedFunction,
        callee: &SelectedFunction,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Result<(), &'static str> {
        let outer = &self.outer;
        let CallSiteOwner::Operation(enclosing) = outer.owner else {
            return Err("wrong enclosing owner");
        };
        if outer.call.target.machine() != Some(callee.machine)
            || self.instruction.kind.machine_callee() != Some(callee.machine)
        {
            return Err("wrong enclosing call");
        }
        if caller.calls.len() != self.contracts - 1 + callee.calls.len()
            || caller.call(self.instruction.id).is_some()
        {
            return Err("wrong call inventory");
        }
        let first_block = self.first_block;
        let first_register = self.first_register;
        let mut seen = Vec::with_capacity(callee.calls.len());
        for (offset, source) in callee.blocks.iter().enumerate() {
            let copy = caller
                .blocks
                .get(first_block + offset)
                .ok_or("missing copied block")?;
            if let Some(edge) = self.tail_edge
                && matches!(
                    source.terminator,
                    SelectedTerminator::Return { .. } | SelectedTerminator::TailCall { .. }
                )
            {
                let instruction = match (&source.terminator, &copy.terminator) {
                    (
                        SelectedTerminator::Return { .. },
                        SelectedTerminator::Return {
                            instruction,
                            psi_return_edge,
                        },
                    )
                    | (
                        SelectedTerminator::TailCall { .. },
                        SelectedTerminator::TailCall {
                            instruction,
                            psi_return_edge,
                        },
                    ) if *psi_return_edge == edge => instruction,
                    _ => return Err("wrong tail return edge"),
                };
                let expected = self
                    .instruction
                    .provenance
                    .work
                    .iter()
                    .filter(|settlement| {
                        settlement.site == operation_evidence::provenance::PsiProvenance::Edge(edge)
                    });
                let actual = &instruction.provenance;
                if actual.operations.as_slice() != [enclosing]
                    || actual.edges.as_slice() != [edge]
                    || !actual.obligations.is_empty()
                    || !actual.work.iter().eq(expected)
                {
                    return Err("changed tail exit provenance");
                }
            }
            let mut copied_calls = calls(copy);
            for original in calls(source) {
                let copied = copied_calls.next().ok_or("missing call occurrence")?;
                if seen
                    .iter()
                    .any(|&(source_id, copy_id)| source_id == original.id || copy_id == copied.id)
                {
                    return Err("reused call occurrence");
                }
                seen.push((original.id, copied.id));
                let before = contract(callee, original)?;
                let after = contract(caller, copied)?;
                let CallSiteOwner::Operation(operation) = before.owner else {
                    return Err("non-operation call in inline body");
                };
                let expected = outer
                    .inline_path
                    .iter()
                    .chain([(callee.machine, operation)])
                    .chain(before.inline_path.iter());
                if after.owner != outer.owner || !after.inline_path.iter().eq(expected) {
                    return Err("wrong call occurrence");
                }
                if before.call != after.call
                    || before.effect != after.effect
                    || before.ownership != after.ownership
                {
                    return Err("changed call contract");
                }
                if before.call.target.machine().is_none()
                    || original.kind.machine_callee() != before.call.target.machine()
                    || copied.kind.machine_callee() != before.call.target.machine()
                {
                    return Err("wrong call target");
                }
                if copied.provenance.operations.as_slice() != [enclosing] {
                    return Err("wrong copied operation");
                }
                let tail = matches!(original.kind, SelectedInstructionKind::TailCall { .. });
                if tail && self.tail_edge.is_none() {
                    check_demotion(&self.instruction, original, copied, environment)?;
                    if let Some(result) = &self.result {
                        let actual = caller
                            .virtual_registers
                            .get(result.id.0 as usize)
                            .ok_or("missing demoted register")?;
                        if actual.id != result.id
                            || actual.scalar_type != result.scalar_type
                            || actual.class != result.class
                        {
                            return Err("changed demoted register");
                        }
                    }
                    let SelectedTerminator::Jump { successor, .. } = &copy.terminator else {
                        return Err("missing call continuation");
                    };
                    let continuation = caller
                        .blocks
                        .get(first_block + callee.blocks.len())
                        .ok_or("missing continuation block")?;
                    if copy.instructions.last().map(|instruction| instruction.id) != Some(copied.id)
                        || successor.block != continuation.id
                        || successor.source_target != self.source_block
                        || successor.role
                            != (SelectedSuccessorRole::OperationContinuation {
                                operation: enclosing,
                            })
                        || successor.psi_edge.is_some()
                        || !successor.bindings.is_empty()
                        || !successor.structural_bindings.is_empty()
                        || successor.structural_case.is_some()
                        || !successor.work.is_empty()
                    {
                        return Err("wrong call continuation");
                    }
                } else if original.kind != copied.kind
                    || original.operands.len() != copied.operands.len()
                    || original.constraint != copied.constraint
                    || original.implicit_uses != copied.implicit_uses
                    || original.implicit_defs != copied.implicit_defs
                    || original.clobbers != copied.clobbers
                {
                    return Err("changed call instruction");
                }
                if tail
                    && let Some(edge) = self.tail_edge
                    && !matches!(&copy.terminator, SelectedTerminator::TailCall { instruction, psi_return_edge }
                    if *psi_return_edge == edge && instruction.id == copied.id && instruction.provenance.edges.as_slice() == [edge])
                {
                    return Err("wrong tail return edge");
                }
                for (input, output) in original.operands.iter().zip(&copied.operands) {
                    let position = callee
                        .virtual_registers
                        .iter()
                        .position(|register| register.id == input.virtual_register)
                        .ok_or("missing callee register")?;
                    let mut expected = *input;
                    expected.virtual_register =
                        VirtualRegisterId((first_register + position) as u32);
                    if *output != expected {
                        return Err("changed call operand");
                    }
                    let register = caller
                        .virtual_registers
                        .get(first_register + position)
                        .ok_or("missing copied register")?;
                    let source_register = &callee.virtual_registers[position];
                    if register.id != expected.virtual_register
                        || register.scalar_type != source_register.scalar_type
                        || register.class != source_register.class
                        || register.entry_fixed_view.is_some()
                    {
                        return Err("changed call register");
                    }
                }
            }
            if copied_calls.next().is_some() {
                return Err("extra call occurrence");
            }
        }
        if seen.len() != callee.calls.len() {
            return Err("unaccounted callee contract");
        }
        self.check_parameters(caller, callee, enclosing, environment)?;
        self.stack.check(self, caller, callee, enclosing)
    }
}

fn check_demotion(
    enclosing: &SelectedInstruction,
    original: &SelectedInstruction,
    copied: &SelectedInstruction,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), &'static str> {
    let keys = environment.selected_keys();
    let mut results = enclosing
        .operands
        .iter()
        .filter(|operand| operand.access == RegisterOperandAccess::Def);
    let inputs = original.operands.len();
    if matches!(enclosing.kind, SelectedInstructionKind::CallScalar { .. }) {
        let mut result = *results.next().ok_or("missing enclosing result")?;
        result.operand = inputs as u16;
        if !matches!(copied.kind, SelectedInstructionKind::CallScalar { .. })
            || !keys.call_scalar.contains(&copied.constraint)
            || copied.operands.len() != inputs + 1
            || copied.operands[inputs] != result
        {
            return Err("wrong demoted result");
        }
    } else if !matches!(enclosing.kind, SelectedInstructionKind::CallUnit { .. })
        || !matches!(copied.kind, SelectedInstructionKind::CallUnit { .. })
        || !(keys.call_unit.contains(&copied.constraint)
            || keys.call_unit_mixed.contains(&copied.constraint))
        || copied.operands.len() != inputs
    {
        return Err("wrong unit demotion");
    }
    let row = environment
        .constraint(copied.constraint)
        .ok_or("missing demoted constraint")?;
    if results.next().is_some()
        || row.operands.len() != copied.operands.len()
        || !row
            .operands
            .iter()
            .zip(&copied.operands)
            .all(|(expected, actual)| {
                expected.access == actual.access
                    && expected.class == actual.class
                    && expected.fixed_view == actual.fixed_view
            })
        || row.implicit_uses != copied.implicit_uses
        || row.implicit_defs != copied.implicit_defs
        || row.clobbers != copied.clobbers
    {
        return Err("wrong demoted constraint or effects");
    }
    Ok(())
}

fn calls(
    block: &selected_instructions::SelectedBlock,
) -> impl Iterator<Item = &SelectedInstruction> {
    block
        .instructions
        .iter()
        .chain([terminator_instruction(&block.terminator)])
        .filter(|instruction| instruction.kind.call_target().is_some())
}

fn contract<'body>(
    body: &'body SelectedFunction,
    instruction: &SelectedInstruction,
) -> Result<&'body SelectedCallContract, &'static str> {
    let mut matches = body
        .calls
        .iter()
        .filter(|call| call.instruction == instruction.id);
    let call = matches.next().ok_or("missing call contract")?;
    if matches.next().is_some() {
        return Err("duplicate call contract");
    }
    Ok(call)
}
