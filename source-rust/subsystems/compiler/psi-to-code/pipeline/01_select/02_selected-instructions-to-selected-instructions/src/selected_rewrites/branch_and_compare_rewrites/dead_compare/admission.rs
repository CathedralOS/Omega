// Support module for `dead_compare`: shared canonical-compare recognition,
// forward dead-flag audit, backward shadowed-compare/stable-path audit, and
// instruction deletion with `boundary_settlements` index shifting.
use crate::selected_rewrites::successors::terminator_successors;
use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterOperandAccess, RegisterUnitId};
use selected_instructions::{
    SelectedBlockId, SelectedCasePayloadTransport, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedInstructionPlan,
    SelectedValueTransport, VirtualRegisterId,
};

use super::DeadCompareError;
use super::selects::{SelectCopy, proved_selects};
use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::block_edges::{block_instructions, member_position};
use crate::selected_rewrites::rewrites::condition_state::{
    BlockAdjacency, ConditionStateError, ConditionWork, EventSite, adjacency, adjacency_and_cone,
    entry_index, instruction_at, reaching_events, same_block_reaching_event,
};
use crate::selected_rewrites::rewrites::plan_function;

pub(crate) struct Admission<'source> {
    pub function: &'source SelectedFunction, // Unmodified source function owning the removed compare.
    pub block_index: usize,                  // Block containing the compare instruction.
    pub block: SelectedBlockId, // Block ID verified against `function.blocks[block_index]` during `apply`.
    pub compare_index: usize,   // Instruction index removed from `block.instructions`.
    copies: Vec<SelectCopy<'source>>,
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
    work: &mut ConditionWork,
    violation: E,
    overflow: E,
    budget: E,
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
        let span = &compare_block.instructions[(site_pos + 1)..=compare_index];
        work.charge(span.len().max(1), || overflow, || budget)?;
        for instruction in span {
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
            work.charge(function.blocks.len().max(1), || overflow, || budget)?;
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
        let flat_index = block_offsets[block] + position;
        if visited[flat_index] {
            continue;
        }
        visited[flat_index] = true;
        work.charge(1, || overflow, || budget)?;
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
            work.charge(1, || overflow, || budget)?;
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
    pub source: E,                  // Target or function/instruction lookup mismatch.
    pub unsupported_instruction: E, // Candidate is not a canonical removable compare.
    pub constraint: E, // Target register constraint row disagrees with instruction operands/flags.
    pub unsupported_use: E, // Reaching flag producers disagree or an audited operand is overwritten on some path.
    pub overflow: E,        // Work-step arithmetic overflow.
    pub budget: E,          // `ConditionWork` budget exhausted.
}

pub(crate) struct ShadowVictim<V> {
    pub registers: Vec<VirtualRegisterId>, // Explicit `Use` registers on the candidate compare.
    pub read: V, // Pass-specific normalized compare view passed into `ShadowAgreement`.
}

type ShadowAgreement<V> = fn(
    &SelectedFunction,
    &SelectedInstruction,
    &ShadowVictim<V>,
    &SelectedInstruction,
    &mut Vec<VirtualRegisterId>,
    &mut ConditionWork,
) -> Result<bool, ConditionStateError>;

enum CompareUnits {
    Inline {
        units: [RegisterUnitId; 4], // Sorted, deduplicated flag/clobber units for the common <=4 unit case.
        length: usize,              // Number of initialized entries in `units`.
    },
    Overflow(Vec<RegisterUnitId>), // Sorted, deduplicated fallback when a compare touches >4 units.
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
    work: &mut ConditionWork,
    refusals: ShadowRefusals<E>,
    victim_read: impl FnOnce(&SelectedInstruction) -> Option<ShadowVictim<V>>,
    agreement: ShadowAgreement<V>,
) -> Result<Admission<'source>, E> {
    let map_state_error = |error: ConditionStateError| match error {
        ConditionStateError::Overflow => refusals.overflow,
        ConditionStateError::Budget => refusals.budget,
        ConditionStateError::Use | ConditionStateError::Producer | ConditionStateError::Literal => {
            refusals.unsupported_use
        }
    };
    work.charge(1, || refusals.overflow, || refusals.budget)?;
    let (_plan, function) = plan_function(source, function_index, environment, || refusals.source)?;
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
            same_block_reaching_event(function, block_index, compare_index, unit, work)
                .map_err(map_state_error)?
        {
            vec![site]
        } else {
            if cfg_and_cone.is_none() {
                cfg_and_cone =
                    Some(adjacency_and_cone(function, block_index, work).map_err(map_state_error)?);
            }
            let (graph, cone) = cfg_and_cone.as_ref().expect("cfg_and_cone initialized");
            reaching_events(function, entry, graph, cone, block_index, unit, work)
                .map_err(map_state_error)?
        };
        let mut unit_sites = Vec::new();
        let mut audited = Vec::new();
        for site in sites {
            let event = instruction_at(function, site);
            if defined {
                if !event.implicit_defs.contains(&unit)
                    || event.clobbers.contains(&unit)
                    || !agreement(
                        function,
                        compare_instruction,
                        &victim,
                        event,
                        &mut audited,
                        work,
                    )
                    .map_err(map_state_error)?
                {
                    return Err(refusals.unsupported_use);
                }
                unit_sites.push(site);
            } else if !event.clobbers.contains(&unit) || event.implicit_defs.contains(&unit) {
                return Err(refusals.unsupported_use);
            }
        }
        if defined {
            if !unit_sites
                .iter()
                .any(|&site| site != (block_index, compare_index))
            {
                return Err(refusals.unsupported_use);
            }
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
                work,
                refusals.unsupported_use,
                refusals.overflow,
                refusals.budget,
            )?;
        }
    }
    let commit_steps =
        crate::selected_rewrites::rewrites::function_scan(function).ok_or(refusals.overflow)?;
    work.charge(commit_steps, || refusals.overflow, || refusals.budget)?;
    Ok(Admission {
        function,
        block_index,
        block: block.id,
        compare_index,
        copies: Vec::new(),
    })
}

fn audit_dead_unit(
    function: &SelectedFunction,
    block_index: usize,
    compare_index: usize,
    unit: RegisterUnitId,
    copies: &[SelectCopy<'_>],
) -> Result<(), DeadCompareError> {
    let Some(initial_block) = function.blocks.get(block_index) else {
        return Err(DeadCompareError::SourceMismatch);
    };
    if compare_index >= initial_block.instructions.len() {
        return Err(DeadCompareError::SourceMismatch);
    }
    let mut pending = copies.iter().peekable();
    for (index, instruction) in block_instructions(initial_block)
        .enumerate()
        .skip(compare_index + 1)
    {
        if pending.next_if(|copy| copy.index == index).is_some() {
            continue;
        }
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
    let copies = plan
        .contracts
        .selected_value_ranges(function.machine)
        .and_then(|ranges| proved_selects(function, block, compare_index, ranges, environment))
        .unwrap_or_default();
    for &unit in units.as_slice() {
        audit_dead_unit(function, block_index, compare_index, unit, &copies)?;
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
        copies,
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
    for copy in &admitted.copies {
        copy.apply(block, &mut contracts.virtual_registers);
    }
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
        &mut ConditionWork,
    ) -> Result<Admission<'source>, E>,
    map_error: impl Fn(DeadCompareError) -> E,
    seal: impl Fn(&'source S, usize, SelectedInstructionId, SelectedInstructionPlan) -> Result<V, E>,
) -> (Result<V, E>, u64)
where
    S: ValidatedSelectedAnalysis + ?Sized,
{
    let mut work = ConditionWork::new(budget);
    let result =
        admit(source, function_index, compare, environment, &mut work).and_then(|admitted| {
            let mut transformed = source.selected_plan().clone();
            apply(
                &admitted,
                &mut transformed.functions[function_index],
                map_error,
            )?;
            seal(source, function_index, compare, transformed)
        });
    (result, work.used())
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
        || compare_instruction.provenance.has_any_obligations()
        || !compare_instruction.provenance.edges_slice().is_empty()
        || compare_instruction
            .provenance
            .work_slice()
            .iter()
            .any(|settlement| {
                matches!(
                    settlement.site,
                    operation_evidence::provenance::PsiProvenance::Edge(_)
                )
            })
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
            }]
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: implicit_defs.into(),
            clobbers: clobbers.into(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn compare_units_dedups_inline_and_overflow_in_sorted_order() {
        let inline_instruction = sample_compare(
            vec![RegisterUnitId(5), RegisterUnitId(2), RegisterUnitId(5)],
            vec![RegisterUnitId(2), RegisterUnitId(3)],
        );
        let inline = compare_units(&inline_instruction);
        assert!(matches!(inline, CompareUnits::Inline { .. }));
        assert_eq!(
            inline.as_slice(),
            &[RegisterUnitId(2), RegisterUnitId(3), RegisterUnitId(5)]
        );

        let overflow_instruction = sample_compare(
            vec![
                RegisterUnitId(9),
                RegisterUnitId(1),
                RegisterUnitId(4),
                RegisterUnitId(2),
            ],
            vec![RegisterUnitId(7), RegisterUnitId(4), RegisterUnitId(3)],
        );
        let overflow = compare_units(&overflow_instruction);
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

    #[test]
    fn shadowed_compare_refuses_self_only_shadow_in_unreachable_cycle() {
        use crate::selected_rewrites::SelectedProgramRef;
        use crate::selected_rewrites::test_support::caller_and_callee;
        use optimization_core::OptimizationWorkBudget;
        use register_environment::baseline_target_register_environment;
        use selected_instruction_analyses::rewriting::instruction;
        use selected_instructions::{
            SelectedBlock, SelectedBlockOrigin, SelectedProgram, SelectedSuccessor,
            SelectedSuccessorRole, SelectedTerminator,
        };
        use semantic_vocabulary::{BlockId, EdgeId};
        use std::sync::Arc;

        let environment =
            baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let mut function = caller_and_callee(&environment).caller;
        let cmp_id = SelectedInstructionId(10);
        let comparison_instruction = instruction(
            cmp_id,
            SelectedInstructionKind::CompareI64Zero,
            environment.constraint(keys.compare_i64_zero).unwrap(),
            &[VirtualRegisterId(0)],
        );
        let jump_id = SelectedInstructionId(11);
        let dead_block_id = SelectedBlockId(function.blocks.len() as u32);
        function.blocks.push(SelectedBlock {
            id: dead_block_id,
            origin: SelectedBlockOrigin::Source(BlockId::new(99).unwrap()),
            instructions: vec![comparison_instruction],
            terminator: SelectedTerminator::Jump {
                instruction: instruction(
                    jump_id,
                    SelectedInstructionKind::Jump,
                    environment.constraint(keys.jump).unwrap(),
                    &[],
                ),
                successor: SelectedSuccessor {
                    block: dead_block_id,
                    psi_edge: Some(EdgeId::new(99).unwrap()),
                    source_target: BlockId::new(99).unwrap(),
                    role: SelectedSuccessorRole::Semantic,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        });

        let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
        plan.target = environment.target();
        plan.entry = function.machine;
        plan.functions = vec![function].into();
        let program = SelectedProgram {
            work_schedule: plan.work_schedule,
            plan: Arc::new(plan),
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([1; 32]),
        };
        let mut work = ConditionWork::new(OptimizationWorkBudget::new(1, 1, 10_000, 1, 1).unwrap());
        let program_ref = SelectedProgramRef::new(&program);
        let result = super::super::redundant::admission::admit(
            &program_ref,
            0,
            cmp_id,
            &environment,
            &mut work,
        );
        assert!(matches!(
            result,
            Err(super::super::RedundantCompareError::UnsupportedUse)
        ));
    }

    #[test]
    fn compare_removal_refuses_work_obligations_and_edge_provenance() {
        use crate::selected_rewrites::SelectedProgramRef;
        use crate::selected_rewrites::test_support::caller_and_callee;
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use optimization_core::OptimizationWorkBudget;
        use register_environment::baseline_target_register_environment;
        use selected_instruction_analyses::rewriting::instruction;
        use selected_instructions::{
            SelectedInstructionProvenanceData, SelectedProgram, SelectedTerminator,
        };
        use semantic_vocabulary::{EdgeId, MachineId, ObligationId, OperationId};
        use std::sync::Arc;

        let environment =
            baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
        let budget = OptimizationWorkBudget::new(1, 1, 10_000, 1, 1).unwrap();

        let run_dead = |provenance: SelectedInstructionProvenance| {
            let mut function = caller_and_callee(&environment).caller;
            function.calls.clear();
            function.memory_accesses.clear();
            function.blocks.truncate(1);
            let mut cmp1 = instruction(
                SelectedInstructionId(10),
                SelectedInstructionKind::CompareI64Zero,
                cmp_row,
                &[VirtualRegisterId(0)],
            );
            cmp1.provenance = provenance;
            let cmp2 = instruction(
                SelectedInstructionId(11),
                SelectedInstructionKind::CompareI64Zero,
                cmp_row,
                &[VirtualRegisterId(0)],
            );
            function.blocks[0].instructions = vec![cmp1, cmp2];
            function.blocks[0].terminator = SelectedTerminator::Return {
                instruction: instruction(
                    SelectedInstructionId(12),
                    SelectedInstructionKind::ReturnUnit,
                    environment.constraint(keys.return_unit).unwrap(),
                    &[],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            };
            let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
            plan.target = environment.target();
            plan.entry = function.machine;
            plan.functions = vec![function].into();
            let program = SelectedProgram {
                work_schedule: plan.work_schedule,
                plan: Arc::new(plan),
                optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([4; 32]),
            };
            let program_ref = SelectedProgramRef::new(&program);
            super::super::remove_dead_compare(
                &program_ref,
                0,
                SelectedInstructionId(10),
                &environment,
                budget,
            )
        };

        // Positive twin: clean dead compare (including operation-only work) removes cleanly.
        let operation_id = OperationId::new(1).unwrap();
        let with_op_work =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![operation_id],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Operation(operation_id),
                    units: 1,
                }],
                ..Default::default()
            });
        assert!(run_dead(with_op_work).is_ok());

        // Negative 1: edge work settlement on compare must not be dropped.
        let with_edge_work =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                work: vec![WorkSettlement {
                    site: PsiProvenance::Edge(EdgeId::new(4).unwrap()),
                    units: 1,
                }],
                ..Default::default()
            });
        assert!(matches!(
            run_dead(with_edge_work),
            Err(DeadCompareError::UnsupportedInstruction)
        ));

        // Negative 2: direct obligation on compare must not be dropped.
        let with_obl =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                obligations: vec![ObligationId::new(1).unwrap()],
                ..Default::default()
            });
        assert!(matches!(
            run_dead(with_obl),
            Err(DeadCompareError::UnsupportedInstruction)
        ));

        // Negative 3: inlined obligation on compare must not be dropped.
        let mut with_inlined_obl = SelectedInstructionProvenance::default();
        with_inlined_obl
            .push_inlined_obligation(MachineId::new(7).unwrap(), ObligationId::new(2).unwrap());
        assert!(matches!(
            run_dead(with_inlined_obl),
            Err(DeadCompareError::UnsupportedInstruction)
        ));

        // Negative 4: edge provenance on compare must not be dropped.
        let with_edge =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                edges: vec![EdgeId::new(4).unwrap()],
                ..Default::default()
            });
        assert!(matches!(
            run_dead(with_edge),
            Err(DeadCompareError::UnsupportedInstruction)
        ));
    }
}
