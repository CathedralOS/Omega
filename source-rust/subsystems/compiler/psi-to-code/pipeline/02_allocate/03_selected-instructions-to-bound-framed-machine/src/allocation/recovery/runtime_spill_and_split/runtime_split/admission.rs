// Validates and plans a post-definition live-range split for a fixed-defined
// scalar register, building the fresh register and copy instruction.

#![deny(clippy::wildcard_enum_match_arm)]

use operation_evidence::provenance::ValueDefinitionSite;
use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{
    SelectedCaseDispatchSource, SelectedCasePayloadTransport, SelectedFunction,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedOperand, SelectedStructuralTransport,
    SelectedValueTransport, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{ScalarType, ValueId};

use super::RuntimeSplitError;
use crate::allocation::ValidatedSelectedAnalysis;
use crate::allocation::rewrites::runtime_spill::{
    BlockDominance, control, next_instruction_id, next_register_id, require_dominated_uses,
};
use crate::allocation::rewrites::selected_operands::copy_shaped;

pub(crate) struct Admission {
    pub block_index: usize,        // Block holding the fixed-view definition.
    pub definition_index: usize,   // Instruction index where the copy is inserted right after.
    pub use_blocks: Vec<usize>, // Blocks with at least one rebindable use, all dominated by `block_index`.
    pub register: VirtualRegister, // Fresh unconstrained register that takes over every post-def use.
    pub copy: SelectedInstruction, // `CopyI64` or `CopyFloat64` moving the victim into `register`.
}

pub(crate) fn admit(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &BlockDominance,
) -> Result<Admission, RuntimeSplitError> {
    let (plan, function) =
        crate::allocation::rewrites::plan_function(source, function_index, environment, || {
            RuntimeSplitError::SourceMismatch
        })?;
    let victim = function
        .virtual_register(register)
        .ok_or(RuntimeSplitError::UnsupportedValue)?;
    let VirtualRegisterOrigin::InstructionResult { source_value, .. } = victim.origin else {
        return Err(RuntimeSplitError::UnsupportedValue);
    };
    let scalar_payload = match victim.scalar_type {
        ScalarType::Callable(_) | ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => true,
        ScalarType::IeeeFloat(_) => supports_float64_copy(environment, victim.class),
        ScalarType::Integer(integer) => {
            !integer.is_address() && matches!(integer.bits(), Some(1..=64))
        }
    };
    if !scalar_payload
        || victim.entry_fixed_view.is_some()
        || !matches!(
            victim.definition_site,
            None | Some(ValueDefinitionSite::FunctionParameter(_))
                | Some(ValueDefinitionSite::BlockParameter { .. })
                | Some(ValueDefinitionSite::TransportParameter { .. })
                | Some(ValueDefinitionSite::Node { .. })
        )
    {
        return Err(RuntimeSplitError::UnsupportedValue);
    }
    let (copy_kind, copy_row) = copy_row(environment, victim)?;
    if !function.blocks.has_fixed_definition(register) {
        return Err(RuntimeSplitError::UnsupportedValue);
    }
    let (block_index, definition_index) = function
        .blocks
        .iter()
        .enumerate()
        .find_map(|(block_index, block)| {
            let (start_index, end_index) = function
                .blocks
                .block_register_instruction_span(block_index, register)?;
            block.instructions[start_index..=end_index]
                .iter()
                .position(|candidate| {
                    candidate.operands.iter().any(|operand| {
                        operand.virtual_register == register
                            && operand.access != RegisterOperandAccess::Use
                    })
                })
                .map(|offset| (block_index, start_index + offset))
        })
        .ok_or(RuntimeSplitError::UnsupportedValue)?;
    let defining = &function.blocks[block_index].instructions[definition_index];
    let mut naming = defining
        .operands
        .iter()
        .filter(|operand| operand.virtual_register == register);
    let Some(written) = naming.next() else {
        return Err(RuntimeSplitError::UnsupportedValue);
    };
    // Require a single un-tied, non-early-clobber fixed-view Def on the
    // defining instruction; otherwise copying right after the definition would
    // either fail to free a fixed register or break a tie/clobber contract.
    if naming.next().is_some()
        || written.access != RegisterOperandAccess::Def
        || written.fixed_view.is_none()
        || written.tied_to.is_some()
        || written.early_clobber
        || written.class != victim.class
    {
        return Err(RuntimeSplitError::UnsupportedValue);
    }
    let mut uses = 0usize;
    let mut use_blocks = Vec::new();
    for (current_block_index, block) in function.blocks.iter().enumerate() {
        if !function
            .blocks
            .block_references_register(current_block_index, register)
        {
            continue;
        }
        let previous_uses = uses;
        if let Some((start_index, end_index)) = function
            .blocks
            .block_register_instruction_span(current_block_index, register)
        {
            for (offset, instruction) in block.instructions[start_index..=end_index]
                .iter()
                .enumerate()
            {
                let instruction_index = start_index + offset;
                if current_block_index == block_index && instruction_index == definition_index {
                    continue;
                }
                let after_definition =
                    current_block_index != block_index || instruction_index > definition_index;
                for operand in &instruction.operands {
                    if operand.virtual_register != register {
                        continue;
                    }
                    if !after_definition || !rebindable_use(operand, victim) {
                        return Err(RuntimeSplitError::UnsupportedUse);
                    }
                    uses = uses
                        .checked_add(1)
                        .ok_or(RuntimeSplitError::IdentityOverflow)?;
                }
            }
        }
        let (terminal, successors) = control(&block.terminator);
        for operand in &terminal.operands {
            if operand.virtual_register != register {
                continue;
            }
            if !rebindable_use(operand, victim) {
                return Err(RuntimeSplitError::UnsupportedUse);
            }
            uses = uses
                .checked_add(1)
                .ok_or(RuntimeSplitError::IdentityOverflow)?;
        }
        for successor in successors.into_iter().flatten() {
            for binding in &successor.bindings {
                let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                else {
                    continue;
                };
                if parameter == register {
                    return Err(RuntimeSplitError::UnsupportedUse);
                }
                if argument != register {
                    continue;
                }
                if binding.semantic.argument != source_value
                    || binding.semantic.scalar_type != victim.scalar_type
                {
                    return Err(RuntimeSplitError::UnsupportedUse);
                }
                uses = uses
                    .checked_add(1)
                    .ok_or(RuntimeSplitError::IdentityOverflow)?;
            }
            if names_structurally(successor, register) {
                return Err(RuntimeSplitError::UnsupportedUse);
            }
        }
        if uses != previous_uses {
            use_blocks.push(current_block_index);
        }
    }
    if uses == 0 {
        return Err(RuntimeSplitError::UnsupportedValue);
    }
    charge(plan, function, uses, budget)?;
    require_dominated_uses(
        dominance,
        function_index,
        function,
        block_index,
        &use_blocks,
    )
    .map_err(|error| match error {
        crate::allocation::RuntimeSpillError::SourceMismatch => RuntimeSplitError::SourceMismatch,
        crate::allocation::RuntimeSpillError::UnsupportedValue
        | crate::allocation::RuntimeSpillError::UnsupportedControlFlow
        | crate::allocation::RuntimeSpillError::UnsupportedUse
        | crate::allocation::RuntimeSpillError::ConstraintMismatch
        | crate::allocation::RuntimeSpillError::WorkBudgetExceeded
        | crate::allocation::RuntimeSpillError::IdentityOverflow
        | crate::allocation::RuntimeSpillError::ClobberedSpillReload => {
            RuntimeSplitError::UnsupportedUse
        }
    })?;
    let instruction = SelectedInstructionId(next_instruction(function)?);
    let fresh = VirtualRegisterId(next_register(function)?);
    Ok(Admission {
        block_index,
        definition_index,
        use_blocks,
        register: VirtualRegister {
            id: fresh,
            scalar_type: victim.scalar_type,
            class: victim.class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            },
            definition_site: victim.definition_site,
            entry_fixed_view: None,
        },
        copy: copy_instruction(
            copy_kind,
            copy_row,
            instruction,
            register,
            fresh,
            source_value,
        ),
    })
}

fn copy_float64_row(
    environment: &ValidatedTargetRegisterEnvironment,
    class: register_model::RegisterClassId,
) -> Option<&RegisterInstructionConstraint> {
    let key = environment.selected_keys_ref().copy_float64?;
    let row = environment.constraint(key)?;
    if crate::allocation::rewrites::declares_pair(
        row,
        RegisterOperandAccess::Use,
        RegisterOperandAccess::Def,
    ) && row.operands[0].class == class
        && row.operands[1].class == class
        && row.operands.iter().all(|operand| {
            operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
        })
        && row.implicit_uses.is_empty()
        && row.implicit_defs.is_empty()
        && row.clobbers.is_empty()
    {
        Some(row)
    } else {
        None
    }
}

pub(crate) fn supports_float64_copy(
    environment: &ValidatedTargetRegisterEnvironment,
    class: register_model::RegisterClassId,
) -> bool {
    copy_float64_row(environment, class).is_some()
}

pub(crate) fn copy_row<'environment>(
    environment: &'environment ValidatedTargetRegisterEnvironment,
    victim: &VirtualRegister,
) -> Result<
    (
        SelectedInstructionKind,
        &'environment RegisterInstructionConstraint,
    ),
    RuntimeSplitError,
> {
    if let Ok(row) = crate::allocation::rewrites::integer_copy_row(
        environment,
        victim.class,
        victim.class,
        || RuntimeSplitError::ConstraintMismatch,
    ) {
        return Ok((SelectedInstructionKind::CopyI64, row));
    }
    if matches!(victim.scalar_type, ScalarType::IeeeFloat(_))
        && let Some(row) = copy_float64_row(environment, victim.class)
    {
        return Ok((SelectedInstructionKind::CopyFloat64, row));
    }
    Err(RuntimeSplitError::ConstraintMismatch)
}

pub(crate) fn copy_instruction(
    kind: SelectedInstructionKind,
    row: &RegisterInstructionConstraint,
    id: SelectedInstructionId,
    victim: VirtualRegisterId,
    fresh: VirtualRegisterId,
    source_value: ValueId,
) -> SelectedInstruction {
    copy_shaped(
        id,
        kind,
        row,
        victim,
        fresh,
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                values: vec![source_value],
                ..Default::default()
            },
        ),
    )
}

pub(crate) fn rebindable_use(operand: &SelectedOperand, victim: &VirtualRegister) -> bool {
    operand.access == RegisterOperandAccess::Use
        && operand.tied_to.is_none()
        && !operand.early_clobber
        && operand.class == victim.class
}

pub(crate) fn names_structurally(
    successor: &selected_instructions::SelectedSuccessor,
    register: VirtualRegisterId,
) -> bool {
    for binding in &successor.structural_bindings {
        match binding.transport {
            SelectedStructuralTransport::WholeValue { argument, .. }
            | SelectedStructuralTransport::ScalarReference {
                base: selected_instructions::SelectedAddressBase::Register(argument),
                ..
            }
            | SelectedStructuralTransport::Address {
                base: selected_instructions::SelectedAddressBase::Register(argument),
                ..
            } => {
                if argument == register {
                    return true;
                }
            }
            SelectedStructuralTransport::Unused
            | SelectedStructuralTransport::ScalarReference {
                base: selected_instructions::SelectedAddressBase::Local(_),
                ..
            }
            | SelectedStructuralTransport::Address {
                base: selected_instructions::SelectedAddressBase::Local(_),
                ..
            } => {}
        }
    }
    if let Some(case) = &successor.structural_case {
        if matches!(
            case.source,
            SelectedCaseDispatchSource::Borrowed { pointer, .. } if pointer == register
        ) {
            return true;
        }
        for payload in &case.payloads {
            match payload.transport {
                SelectedCasePayloadTransport::Registers {
                    argument,
                    parameter,
                } if argument == register || parameter == register => return true,
                SelectedCasePayloadTransport::Unmaterialized { parameter }
                    if parameter == register =>
                {
                    return true;
                }
                SelectedCasePayloadTransport::Registers { .. }
                | SelectedCasePayloadTransport::Unmaterialized { .. }
                | SelectedCasePayloadTransport::Unused => {}
            }
        }
    }
    false
}

pub(crate) fn visit_structural_registers(
    successor: &selected_instructions::SelectedSuccessor,
    mut visit: impl FnMut(VirtualRegisterId),
) {
    for binding in &successor.structural_bindings {
        match binding.transport {
            SelectedStructuralTransport::WholeValue { argument, .. }
            | SelectedStructuralTransport::ScalarReference {
                base: selected_instructions::SelectedAddressBase::Register(argument),
                ..
            }
            | SelectedStructuralTransport::Address {
                base: selected_instructions::SelectedAddressBase::Register(argument),
                ..
            } => visit(argument),
            SelectedStructuralTransport::Unused
            | SelectedStructuralTransport::ScalarReference {
                base: selected_instructions::SelectedAddressBase::Local(_),
                ..
            }
            | SelectedStructuralTransport::Address {
                base: selected_instructions::SelectedAddressBase::Local(_),
                ..
            } => {}
        }
    }
    if let Some(case) = &successor.structural_case {
        if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
            visit(pointer);
        }
        for payload in &case.payloads {
            match payload.transport {
                SelectedCasePayloadTransport::Registers {
                    argument,
                    parameter,
                } => {
                    visit(argument);
                    visit(parameter);
                }
                SelectedCasePayloadTransport::Unmaterialized { parameter } => visit(parameter),
                SelectedCasePayloadTransport::Unused => {}
            }
        }
    }
}

pub(crate) fn charge(
    plan: &selected_instructions::SelectedInstructionPlan,
    function: &SelectedFunction,
    uses: usize,
    budget: OptimizationWorkBudget,
) -> Result<(), RuntimeSplitError> {
    let steps = crate::allocation::rewrites::rewrite_scan(plan, function)
        .and_then(|total| total.checked_add(uses.checked_mul(2)?))
        .and_then(|total| total.checked_add(function.blocks.len().checked_mul(2)?))
        .ok_or(RuntimeSplitError::IdentityOverflow)?;
    crate::allocation::rewrites::charge_steps(
        steps,
        crate::allocation::rewrites::required_rewrite_budget(plan, function, budget)
            .ok_or(RuntimeSplitError::IdentityOverflow)?,
        || RuntimeSplitError::IdentityOverflow,
        || RuntimeSplitError::WorkBudgetExceeded,
    )?;
    Ok(())
}

pub(crate) fn next_instruction(function: &SelectedFunction) -> Result<u32, RuntimeSplitError> {
    next_instruction_id(function).ok_or(RuntimeSplitError::IdentityOverflow)
}

pub(crate) fn next_register(function: &SelectedFunction) -> Result<u32, RuntimeSplitError> {
    next_register_id(function).ok_or(RuntimeSplitError::IdentityOverflow)
}
