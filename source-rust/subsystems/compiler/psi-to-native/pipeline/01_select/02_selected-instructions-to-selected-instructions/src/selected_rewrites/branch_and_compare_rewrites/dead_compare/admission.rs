use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterOperandAccess, RegisterUnitId};
use selected_instructions::{
    SelectedBlockId, SelectedCasePayloadTransport, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionPlan,
    SelectedValueTransport, VirtualRegisterId,
};

use super::DeadCompareError;
use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::block_edges::{
    block_instructions, edge_surface, member_position, terminator_successors,
};
use crate::selected_rewrites::rewrites::condition_state::{
    BlockAdjacency, EventSite, adjacency, backward_cone, entry_index, instruction_at,
    reaching_events, same_block_reaching_event,
};
use crate::selected_rewrites::rewrites::plan_function;

pub(crate) struct Admission<'source> {
    pub function: &'source SelectedFunction,
    pub block_index: usize,
    pub block: SelectedBlockId,
    pub compare_index: usize,
}

pub(crate) fn compare_operand_arity(kind: SelectedInstructionKind) -> Option<usize> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted scalar-compare recognizer; non-compare kinds return None.
    match kind {
        SelectedInstructionKind::CompareI64 => Some(2),
        SelectedInstructionKind::CompareI64Immediate { .. }
        | SelectedInstructionKind::CompareI64Zero => Some(1),
        _ => None,
    }
}

pub(crate) fn canonical_compare_arity(instruction: &SelectedInstruction) -> Option<usize> {
    let arity = compare_operand_arity(instruction.kind)?;
    if arity != instruction.operands.len()
        || !instruction.implicit_uses.is_empty()
        || instruction
            .implicit_defs
            .iter()
            .chain(instruction.clobbers.iter())
            .next()
            .is_none()
        || instruction
            .operands
            .iter()
            .enumerate()
            .any(|(position, operand)| {
                operand.operand != position as u16
                    || operand.access != RegisterOperandAccess::Use
                    || operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
                    || operand.early_clobber
            })
    {
        return None;
    }
    Some(arity)
}

pub(crate) fn canonical_compare_operands(
    instruction: &SelectedInstruction,
) -> Option<Vec<VirtualRegisterId>> {
    canonical_compare_arity(instruction)?;
    Some(
        instruction
            .operands
            .iter()
            .map(|operand| operand.virtual_register)
            .collect(),
    )
}

fn valid_sorted_unit_sites(function: &SelectedFunction, unit_sites: &[EventSite]) -> bool {
    if unit_sites.is_empty() {
        return false;
    }
    for (site_index, &(site_block, site_pos)) in unit_sites.iter().enumerate() {
        let Some(block) = function.blocks.get(site_block) else {
            return false;
        };
        if site_pos > block.instructions.len() {
            return false;
        }
        if site_index > 0 && unit_sites[site_index - 1] >= (site_block, site_pos) {
            return false;
        }
    }
    true
}

pub(crate) fn audit_stable_paths<E: Copy>(
    function: &SelectedFunction,
    graph: Option<&BlockAdjacency>,
    block_index: usize,
    compare_index: usize,
    unit_sites: &[EventSite],
    registers: &[VirtualRegisterId],
    violation: E,
) -> Result<(), E> {
    let Some(compare_block) = function.blocks.get(block_index) else {
        return Err(violation);
    };
    if compare_index >= compare_block.instructions.len()
        || !valid_sorted_unit_sites(function, unit_sites)
    {
        return Err(violation);
    }
    if let &[(site_block, site_pos)] = unit_sites
        && site_block == block_index
        && site_pos < compare_index
    {
        for instruction in &compare_block.instructions[(site_pos + 1)..=compare_index] {
            if instruction.operands.iter().any(|operand| {
                registers.contains(&operand.virtual_register)
                    && (operand.access != RegisterOperandAccess::Use || operand.early_clobber)
            }) {
                return Err(violation);
            }
        }
        return Ok(());
    }
    let owned_graph;
    let graph = match graph {
        Some(existing) => existing,
        None => {
            owned_graph = adjacency(function);
            &owned_graph
        }
    };
    let compare_site = (block_index, compare_index);
    let mut block_offsets = Vec::with_capacity(function.blocks.len());
    let mut total_sites = 0usize;
    for block in &function.blocks {
        block_offsets.push(total_sites);
        total_sites += block.instructions.len() + 1;
    }
    let mut visited = vec![false; total_sites];
    let mut frontier = vec![compare_site];
    while let Some(site @ (block, position)) = frontier.pop() {
        let flat_idx = block_offsets[block] + position;
        if visited[flat_idx] {
            continue;
        }
        visited[flat_idx] = true;
        if site != compare_site && unit_sites.binary_search(&site).is_ok() {
            continue;
        }
        let instruction = instruction_at(function, site);
        if instruction.operands.iter().any(|operand| {
            registers.contains(&operand.virtual_register)
                && (operand.access != RegisterOperandAccess::Use || operand.early_clobber)
        }) {
            return Err(violation);
        }
        if position > 0 {
            frontier.push((block, position - 1));
            continue;
        }
        for &predecessor in graph.preds(block) {
            for successor in terminator_successors(&function.blocks[predecessor].terminator) {
                if successor.block != function.blocks[block].id {
                    continue;
                }
                for binding in &successor.bindings {
                    if let SelectedValueTransport::Registers { parameter, .. } = binding.transport
                        && registers.contains(&parameter)
                    {
                        return Err(violation);
                    }
                }
                if let Some(case) = &successor.structural_case {
                    for payload in &case.payloads {
                        let parameter = match payload.transport {
                            SelectedCasePayloadTransport::Unused => continue,
                            SelectedCasePayloadTransport::Unmaterialized { parameter }
                            | SelectedCasePayloadTransport::Registers { parameter, .. } => {
                                parameter
                            }
                        };
                        if registers.contains(&parameter) {
                            return Err(violation);
                        }
                    }
                }
            }
            frontier.push((predecessor, function.blocks[predecessor].instructions.len()));
        }
    }
    Ok(())
}

pub(crate) struct ShadowRefusals<E> {
    pub source: E,
    pub unsupported_instruction: E,
    pub constraint: E,
    pub unsupported_use: E,
    pub overflow: E,
    pub budget: E,
}

pub(crate) struct ShadowVictim<V> {
    pub registers: Vec<VirtualRegisterId>,
    pub read: V,
}

type ShadowAgreement<V> = fn(
    &SelectedFunction,
    &SelectedInstruction,
    &ShadowVictim<V>,
    &SelectedInstruction,
    &mut Vec<VirtualRegisterId>,
) -> bool;

enum CompareUnits {
    Inline {
        units: [RegisterUnitId; 4],
        length: usize,
    },
    Overflow(Vec<RegisterUnitId>),
}

impl CompareUnits {
    fn as_slice(&self) -> &[RegisterUnitId] {
        match self {
            Self::Inline { units, length } => &units[..*length],
            Self::Overflow(units) => units.as_slice(),
        }
    }

    fn len(&self) -> usize {
        self.as_slice().len()
    }
}

fn compare_units(instruction: &SelectedInstruction) -> CompareUnits {
    let mut inline_units = [RegisterUnitId(0); 4];
    let mut inline_len = 0usize;
    let mut overflow: Option<Vec<RegisterUnitId>> = None;
    for &unit in instruction
        .implicit_defs
        .iter()
        .chain(instruction.clobbers.iter())
    {
        if let Some(units) = overflow.as_mut() {
            units.push(unit);
        } else if inline_units[..inline_len].contains(&unit) {
            continue;
        } else if inline_len < inline_units.len() {
            inline_units[inline_len] = unit;
            inline_len += 1;
        } else {
            let mut units = Vec::with_capacity(inline_len + 4);
            units.extend_from_slice(&inline_units[..inline_len]);
            units.push(unit);
            overflow = Some(units);
        }
    }
    match overflow {
        Some(mut units) => {
            units.sort_unstable();
            units.dedup();
            CompareUnits::Overflow(units)
        }
        None => {
            inline_units[..inline_len].sort_unstable();
            CompareUnits::Inline {
                units: inline_units,
                length: inline_len,
            }
        }
    }
}

pub(crate) fn admit_shadowed_compare<'source, E: Copy, V>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    compare: SelectedInstructionId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    refusals: ShadowRefusals<E>,
    victim_read: impl FnOnce(&SelectedInstruction) -> Option<ShadowVictim<V>>,
    agreement: ShadowAgreement<V>,
    per_unit: impl FnOnce(&crate::selected_rewrites::rewrites::ConePropagation) -> Result<usize, E>,
) -> Result<Admission<'source>, E> {
    let (plan, function) = plan_function(source, function_index, environment, || refusals.source)?;
    let (block_index, compare_index) = member_position(function, compare).ok_or(refusals.source)?;
    let block = &function.blocks[block_index];
    let compare_instruction = &block.instructions[compare_index];
    let victim = victim_read(compare_instruction).ok_or(refusals.unsupported_instruction)?;
    let arity = compare_instruction.operands.len();
    agree_compare_removal_row(
        function,
        compare,
        compare_instruction,
        arity,
        environment,
        || refusals.constraint,
        || refusals.unsupported_instruction,
    )?;
    let entry = entry_index(function).ok_or(refusals.source)?;
    let mut cfg_and_cone: Option<(BlockAdjacency, Vec<bool>)> = None;
    let units = compare_units(compare_instruction);
    for &unit in units.as_slice() {
        let defined = compare_instruction.implicit_defs.contains(&unit);
        let sites = if let Some(site) =
            same_block_reaching_event(function, block_index, compare_index, unit)
        {
            vec![site]
        } else {
            let (graph, cone) = cfg_and_cone.get_or_insert_with(|| {
                let graph = adjacency(function);
                let cone = backward_cone(&graph, block_index);
                (graph, cone)
            });
            reaching_events(
                function,
                entry,
                graph,
                cone,
                block_index,
                compare_index,
                unit,
            )
            .map_err(|_| refusals.unsupported_use)?
        };
        let mut unit_sites = Vec::new();
        let mut audited = Vec::new();
        for site in sites {
            let event = instruction_at(function, site);
            if defined {
                if !event.implicit_defs.contains(&unit)
                    || event.clobbers.contains(&unit)
                    || !agreement(function, compare_instruction, &victim, event, &mut audited)
                {
                    return Err(refusals.unsupported_use);
                }
                unit_sites.push(site);
            } else if !event.clobbers.contains(&unit) || event.implicit_defs.contains(&unit) {
                return Err(refusals.unsupported_use);
            }
        }
        if defined {
            if unit_sites.len() > 1 {
                unit_sites.sort_unstable();
                unit_sites.dedup();
            }
            if audited.len() > 1 {
                audited.sort_unstable();
                audited.dedup();
            }
            audit_stable_paths(
                function,
                cfg_and_cone.as_ref().map(|(graph, _)| graph),
                block_index,
                compare_index,
                &unit_sites,
                &audited,
                refusals.unsupported_use,
            )?;
        }
    }
    let steps = compare_removal_steps(plan, function, units.len(), per_unit, || refusals.overflow)?;
    crate::selected_rewrites::rewrites::charge_steps(
        steps,
        budget,
        || refusals.overflow,
        || refusals.budget,
    )?;
    Ok(Admission {
        function,
        block_index,
        block: block.id,
        compare_index,
    })
}

pub(crate) fn compare_removal_steps<E>(
    plan: &SelectedInstructionPlan,
    function: &SelectedFunction,
    units: usize,
    per_unit: impl FnOnce(&crate::selected_rewrites::rewrites::ConePropagation) -> Result<usize, E>,
    overflow: impl Fn() -> E + Copy,
) -> Result<usize, E> {
    let cone = crate::selected_rewrites::rewrites::cone_propagation(function, overflow)?;
    let function_scan = cone.function_scan;
    let edge_count = cone.edge_count;
    let per_unit = per_unit(&cone)?;
    let walk_setup = cone.walk_setup_base;
    let transport_rows = function
        .blocks
        .iter()
        .try_fold(0usize, |total, block| {
            terminator_successors(&block.terminator)
                .iter()
                .try_fold(total, |total, successor| {
                    total.checked_add(edge_surface(successor))
                })
        })
        .ok_or_else(overflow)?;
    let audit = units
        .checked_mul(
            function_scan
                .checked_add(edge_count)
                .and_then(|total| total.checked_add(transport_rows))
                .ok_or_else(overflow)?,
        )
        .ok_or_else(overflow)?;
    crate::selected_rewrites::rewrites::rewrite_scan(plan, function)
        .and_then(|total| {
            total
                .checked_add(function_scan)?
                .checked_add(function.virtual_registers.len())?
                .checked_add(function.calls.len())?
                .checked_add(function.memory_accesses.len())
        })
        .and_then(|total| {
            total
                .checked_add(walk_setup)?
                .checked_add(units.checked_mul(per_unit)?)?
                .checked_add(audit)
        })
        .ok_or_else(overflow)
}

fn audit_dead_unit(
    function: &SelectedFunction,
    block_index: usize,
    compare_index: usize,
    unit: RegisterUnitId,
) -> Result<(), DeadCompareError> {
    let Some(initial_block) = function.blocks.get(block_index) else {
        return Err(DeadCompareError::SourceMismatch);
    };
    if compare_index >= initial_block.instructions.len() {
        return Err(DeadCompareError::SourceMismatch);
    }
    for instruction in block_instructions(initial_block).skip(compare_index + 1) {
        if instruction.implicit_uses.contains(&unit) {
            return Err(DeadCompareError::UnsupportedUse);
        }
        if instruction.implicit_defs.contains(&unit) || instruction.clobbers.contains(&unit) {
            return Ok(());
        }
    }
    let initial_successors = terminator_successors(&initial_block.terminator);
    if initial_successors.is_empty() {
        return Ok(());
    }

    let mut visited_mask = 0u64;
    let mut visited_overflow = if function.blocks.len() <= 64 {
        Vec::new()
    } else {
        vec![false; function.blocks.len()]
    };
    let mut frontier = Vec::with_capacity(initial_successors.len().max(4));
    for successor in initial_successors {
        let target = function
            .block_index(successor.block)
            .ok_or(DeadCompareError::UnsupportedUse)?;
        frontier.push(target);
    }
    while let Some(current) = frontier.pop() {
        if visited_overflow.is_empty() {
            let bit = 1u64 << current;
            if (visited_mask & bit) != 0 {
                continue;
            }
            visited_mask |= bit;
        } else {
            if visited_overflow[current] {
                continue;
            }
            visited_overflow[current] = true;
        }
        let block = &function.blocks[current];
        let mut killed = false;
        for instruction in block_instructions(block) {
            if instruction.implicit_uses.contains(&unit) {
                return Err(DeadCompareError::UnsupportedUse);
            }
            if instruction.implicit_defs.contains(&unit) || instruction.clobbers.contains(&unit) {
                killed = true;
                break;
            }
        }
        if killed {
            continue;
        }
        for successor in terminator_successors(&block.terminator) {
            let target = function
                .block_index(successor.block)
                .ok_or(DeadCompareError::UnsupportedUse)?;
            frontier.push(target);
        }
    }
    Ok(())
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    compare: SelectedInstructionId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<Admission<'source>, DeadCompareError> {
    let (plan, function) = plan_function(source, function_index, environment, || {
        DeadCompareError::SourceMismatch
    })?;
    let (block_index, compare_index) =
        member_position(function, compare).ok_or(DeadCompareError::SourceMismatch)?;
    let block = &function.blocks[block_index];
    let compare_instruction = &block.instructions[compare_index];
    let arity = canonical_compare_arity(compare_instruction)
        .ok_or(DeadCompareError::UnsupportedInstruction)?;
    agree_compare_removal_row(
        function,
        compare,
        compare_instruction,
        arity,
        environment,
        || DeadCompareError::ConstraintMismatch,
        || DeadCompareError::UnsupportedInstruction,
    )?;
    let units = compare_units(compare_instruction);
    for &unit in units.as_slice() {
        audit_dead_unit(function, block_index, compare_index, unit)?;
    }
    let function_scan = crate::selected_rewrites::rewrites::function_scan(function)
        .ok_or(DeadCompareError::IdentityOverflow)?;
    let edge_count = function
        .blocks
        .iter()
        .map(|block| terminator_successors(&block.terminator).len())
        .sum::<usize>();
    let dead_audit = units
        .len()
        .checked_mul(
            function_scan
                .checked_mul(2)
                .and_then(|scan| scan.checked_add(edge_count))
                .ok_or(DeadCompareError::IdentityOverflow)?,
        )
        .ok_or(DeadCompareError::IdentityOverflow)?;
    let steps = crate::selected_rewrites::rewrites::rewrite_scan(plan, function)
        .and_then(|total| {
            total
                .checked_add(function_scan)?
                .checked_add(function.virtual_registers.len())?
                .checked_add(function.calls.len())?
                .checked_add(function.memory_accesses.len())
        })
        .and_then(|total| total.checked_add(dead_audit))
        .ok_or(DeadCompareError::IdentityOverflow)?;
    crate::selected_rewrites::rewrites::charge_steps(
        steps,
        budget,
        || DeadCompareError::IdentityOverflow,
        || DeadCompareError::WorkBudgetExceeded,
    )?;
    Ok(Admission {
        function,
        block_index,
        block: block.id,
        compare_index,
    })
}

pub(crate) fn apply<E>(
    admitted: &Admission<'_>,
    function: &mut SelectedFunction,
    map_error: impl Fn(DeadCompareError) -> E,
) -> Result<(), E> {
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    let block = function
        .blocks
        .get_mut(admitted.block_index)
        .ok_or_else(|| map_error(DeadCompareError::SourceMismatch))?;
    if block.id != admitted.block {
        return Err(map_error(DeadCompareError::SourceMismatch));
    }
    contracts.boundary_settlements = super::super::shifted_boundary_settlements(
        admitted.function,
        admitted.block,
        admitted.compare_index,
        || DeadCompareError::SourceMismatch,
        || DeadCompareError::IdentityOverflow,
    )
    .map_err(map_error)?;
    block.instructions.remove(admitted.compare_index);
    Ok(())
}

pub(crate) fn remove_compare<'source, S, E, V>(
    source: &'source S,
    function_index: usize,
    compare: SelectedInstructionId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    admit: fn(
        &'source S,
        usize,
        SelectedInstructionId,
        &'source ValidatedTargetRegisterEnvironment,
        OptimizationWorkBudget,
    ) -> Result<Admission<'source>, E>,
    map_error: impl Fn(DeadCompareError) -> E,
    seal: impl Fn(&'source S, usize, SelectedInstructionId, SelectedInstructionPlan) -> Result<V, E>,
) -> Result<V, E>
where
    S: ValidatedSelectedAnalysis + ?Sized,
{
    let admitted = admit(source, function_index, compare, environment, budget)?;
    let mut transformed = source.selected_plan().clone();
    apply(
        &admitted,
        &mut transformed.functions[function_index],
        map_error,
    )?;
    seal(source, function_index, compare, transformed)
}

pub(crate) fn agree_compare_removal_row<E>(
    function: &SelectedFunction,
    compare: SelectedInstructionId,
    compare_instruction: &SelectedInstruction,
    arity: usize,
    environment: &ValidatedTargetRegisterEnvironment,
    constraint_mismatch: impl Fn() -> E,
    unsupported: impl Fn() -> E,
) -> Result<(), E> {
    let row = environment
        .constraint(compare_instruction.constraint)
        .ok_or_else(&constraint_mismatch)?;
    if row.operands.len() != arity
        || row.implicit_uses != compare_instruction.implicit_uses
        || row.implicit_defs != compare_instruction.implicit_defs
        || row.clobbers != compare_instruction.clobbers
    {
        return Err(constraint_mismatch());
    }
    for (position, operand) in compare_instruction.operands.iter().enumerate() {
        let register = function
            .virtual_register(operand.virtual_register)
            .ok_or_else(&constraint_mismatch)?;
        if row.operands[position].operand != operand.operand
            || row.operands[position].access != RegisterOperandAccess::Use
            || row.operands[position].class != register.class
        {
            return Err(constraint_mismatch());
        }
    }
    if function.call(compare).is_some()
        || function.memory_access(compare).is_some()
        || function
            .virtual_registers
            .iter()
            .any(|register| register.origin.origin_instruction() == Some(compare))
    {
        return Err(unsupported());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterConstraintKey};
    use selected_instructions::{SelectedInstructionProvenance, SelectedOperand};

    fn sample_compare(
        implicit_defs: Vec<RegisterUnitId>,
        clobbers: Vec<RegisterUnitId>,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::CompareI64Zero,
            constraint: RegisterConstraintKey::instruction(1),
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Use,
                class: RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: Vec::new(),
            implicit_defs,
            clobbers,
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn compare_units_dedups_inline_and_overflow_in_sorted_order() {
        let inline_inst = sample_compare(
            vec![RegisterUnitId(5), RegisterUnitId(2), RegisterUnitId(5)],
            vec![RegisterUnitId(2), RegisterUnitId(3)],
        );
        let inline = compare_units(&inline_inst);
        assert!(matches!(inline, CompareUnits::Inline { .. }));
        assert_eq!(
            inline.as_slice(),
            &[RegisterUnitId(2), RegisterUnitId(3), RegisterUnitId(5)]
        );

        let overflow_inst = sample_compare(
            vec![
                RegisterUnitId(9),
                RegisterUnitId(1),
                RegisterUnitId(4),
                RegisterUnitId(2),
            ],
            vec![RegisterUnitId(7), RegisterUnitId(4), RegisterUnitId(3)],
        );
        let overflow = compare_units(&overflow_inst);
        assert!(matches!(overflow, CompareUnits::Overflow(_)));
        assert_eq!(
            overflow.as_slice(),
            &[
                RegisterUnitId(1),
                RegisterUnitId(2),
                RegisterUnitId(3),
                RegisterUnitId(4),
                RegisterUnitId(7),
                RegisterUnitId(9),
            ]
        );
    }

    #[test]
    fn canonical_compare_arity_checks_flag_effects_and_use_access() {
        let mut compare = sample_compare(vec![RegisterUnitId(1)], Vec::new());
        assert_eq!(canonical_compare_arity(&compare), Some(1));
        compare.operands[0].access = RegisterOperandAccess::Def;
        assert_eq!(canonical_compare_arity(&compare), None);
        compare.operands[0].access = RegisterOperandAccess::Use;
        compare.implicit_defs.clear();
        assert_eq!(canonical_compare_arity(&compare), None);
    }
}
