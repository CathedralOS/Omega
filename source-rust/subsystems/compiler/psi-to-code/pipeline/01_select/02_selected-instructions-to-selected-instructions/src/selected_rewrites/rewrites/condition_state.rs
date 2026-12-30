// Resolves constant compare operands and tracks reaching flag/condition-unit writes across
// the selected CFG under a bounded `ConditionWork` step budget.

use crate::selected_rewrites::successors::terminator_successors;
use std::collections::VecDeque;

use crate::selected_rewrites::rewrites::block_edges::block_instructions;
use register_model::{RegisterOperandAccess, RegisterUnitId};
use selected_instructions::{
    SelectedCasePayloadTransport, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    SelectedValueTransport, VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::IntegerValue;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConditionStateError {
    Use,
    Producer,
    Literal,
    Overflow,
    Budget,
}

/// Counts actual selected-instruction and CFG steps inspected by a condition-state
/// rewrite candidate, including declined candidates, and enforces its step budget.
pub(crate) struct ConditionWork {
    used: u64,  // Total CFG and instruction inspection steps charged so far.
    limit: u64, // Hard step ceiling from `OptimizationWorkBudget::validation_steps`.
}

impl ConditionWork {
    pub(crate) fn new(budget: optimization_core::OptimizationWorkBudget) -> Self {
        Self {
            used: 0,
            limit: budget.validation_steps(),
        }
    }

    pub(crate) fn used(&self) -> u64 {
        self.used
    }

    pub(crate) fn charge<E>(
        &mut self,
        steps: usize,
        overflow: impl Fn() -> E,
        exceeded: impl FnOnce() -> E,
    ) -> Result<(), E> {
        let steps = u64::try_from(steps).map_err(|_| overflow())?;
        self.used = self.used.checked_add(steps).ok_or_else(overflow)?;
        if self.used > self.limit {
            return Err(exceeded());
        }
        Ok(())
    }

    fn charge_state(&mut self, steps: usize) -> Result<(), ConditionStateError> {
        self.charge(
            steps,
            || ConditionStateError::Overflow,
            || ConditionStateError::Budget,
        )
    }
}

fn literal_bits(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Signed(value) => i64::try_from(value).ok().map(|value| value as u64),
        IntegerValue::Unsigned(value) => u64::try_from(value).ok(),
    }
}

pub(crate) fn immediate_bits(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Signed(value) => u64::try_from(value).ok(),
        IntegerValue::Unsigned(value) => u64::try_from(value).ok(),
    }
}

pub(crate) fn materialized_bits(
    function: &SelectedFunction,
    register: VirtualRegisterId,
    work: &mut ConditionWork,
) -> Result<u64, ConditionStateError> {
    let Some(vreg) = function.virtual_register(register) else {
        work.charge_state(1)?;
        return Err(ConditionStateError::Producer);
    };
    if vreg.origin.is_entry_defined()
        || vreg.entry_fixed_view.is_some()
        || matches!(vreg.origin, VirtualRegisterOrigin::BlockParameter { .. })
    {
        work.charge_state(1)?;
        return Err(ConditionStateError::Producer);
    }
    let mut found: Option<&SelectedInstruction> = None;
    let mut scanned = 0usize;
    for block in &function.blocks {
        for instruction in block_instructions(block) {
            scanned += 1;
            if instruction.operands.iter().any(|operand| {
                operand.access != RegisterOperandAccess::Use && operand.virtual_register == register
            }) {
                if found.is_some() {
                    work.charge_state(scanned.max(1))?;
                    return Err(ConditionStateError::Producer);
                }
                found = Some(instruction);
            }
        }
        for successor in terminator_successors(&block.terminator) {
            if successor.bindings.iter().any(|binding| {
                matches!(
                    binding.transport,
                    SelectedValueTransport::Registers { parameter, .. } if parameter == register
                )
            }) || successor.structural_case.as_ref().is_some_and(|case| {
                case.payloads.iter().any(|payload| {
                    matches!(
                        payload.transport,
                        SelectedCasePayloadTransport::Unmaterialized { parameter }
                            | SelectedCasePayloadTransport::Registers { parameter, .. }
                            if parameter == register
                    )
                })
            }) {
                work.charge_state(scanned.max(1))?;
                return Err(ConditionStateError::Producer);
            }
        }
    }
    work.charge_state(scanned.max(1))?;
    let producer = found.ok_or(ConditionStateError::Producer)?;
    materialized_literal(producer, register)
}

pub(crate) fn materialized_literal(
    producer: &SelectedInstruction,
    register: VirtualRegisterId,
) -> Result<u64, ConditionStateError> {
    let SelectedInstructionKind::MaterializeI64 { value } = producer.kind else {
        return Err(ConditionStateError::Producer);
    };
    if producer.operands.len() != 1
        || producer.operands[0].operand != 0
        || producer.operands[0].access != RegisterOperandAccess::Def
        || producer.operands[0].virtual_register != register
        || producer.operands[0].fixed_view.is_some()
        || producer.operands[0].tied_to.is_some()
        || producer.operands[0].early_clobber
        || !producer.implicit_uses.is_empty()
        || !producer.implicit_defs.is_empty()
        || !producer.clobbers.is_empty()
    {
        return Err(ConditionStateError::Producer);
    }
    literal_bits(value.into_integer_value()).ok_or(ConditionStateError::Literal)
}

fn plain_use(
    instruction: &SelectedInstruction,
    position: usize,
) -> Result<VirtualRegisterId, ConditionStateError> {
    let operand = instruction
        .operands
        .get(position)
        .ok_or(ConditionStateError::Use)?;
    if operand.operand != position as u16
        || operand.access != RegisterOperandAccess::Use
        || operand.fixed_view.is_some()
        || operand.tied_to.is_some()
        || operand.early_clobber
    {
        return Err(ConditionStateError::Use);
    }
    Ok(operand.virtual_register)
}

pub(crate) fn constant_operands(
    function: &SelectedFunction,
    compare: &SelectedInstruction,
    work: &mut ConditionWork,
) -> Result<(u64, u64), ConditionStateError> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted scalar-compare recognizer; non-compare instructions fail closed with ConditionStateError::Use.
    match compare.kind {
        SelectedInstructionKind::CompareI64 => {
            if compare.operands.len() != 2 {
                return Err(ConditionStateError::Use);
            }
            let left = plain_use(compare, 0)?;
            let right = plain_use(compare, 1)?;
            if left == right {
                // Comparing a virtual register against itself always evaluates as equal
                // regardless of its runtime value, so `(0, 0)` produces identical flags.
                work.charge_state(1)?;
                return Ok((0, 0));
            }
            Ok((
                materialized_bits(function, left, work)?,
                materialized_bits(function, right, work)?,
            ))
        }
        SelectedInstructionKind::CompareI64Immediate { immediate } => {
            if compare.operands.len() != 1 {
                return Err(ConditionStateError::Use);
            }
            let left = plain_use(compare, 0)?;
            let immediate = immediate_bits(immediate.into_integer_value())
                .ok_or(ConditionStateError::Literal)?;
            Ok((materialized_bits(function, left, work)?, immediate))
        }
        SelectedInstructionKind::CompareI64Zero => {
            if compare.operands.len() != 1 {
                return Err(ConditionStateError::Use);
            }
            let left = plain_use(compare, 0)?;
            Ok((materialized_bits(function, left, work)?, 0))
        }
        _ => Err(ConditionStateError::Use),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConditionOperandResolution {
    TwoRegisterOperands,
    RegisterAndKindImmediate,
    RegisterAndZeroBound,
}

pub(crate) fn resolved_operands(
    function: &SelectedFunction,
    producer: &SelectedInstruction,
    resolution: ConditionOperandResolution,
    work: &mut ConditionWork,
) -> Result<(u64, u64), ConditionStateError> {
    let grammar_kind = matches!(
        (resolution, producer.kind),
        (
            ConditionOperandResolution::TwoRegisterOperands,
            SelectedInstructionKind::CompareI64
        ) | (
            ConditionOperandResolution::RegisterAndKindImmediate,
            SelectedInstructionKind::CompareI64Immediate { .. },
        ) | (
            ConditionOperandResolution::RegisterAndZeroBound,
            SelectedInstructionKind::CompareI64Zero,
        )
    );
    if !grammar_kind {
        return Err(ConditionStateError::Use);
    }
    constant_operands(function, producer, work)
}

pub(crate) fn resolved_unit_surface(
    flag_uses: &[RegisterUnitId],
    plain_uses: &[RegisterUnitId],
    consumer: &SelectedInstruction,
    rewritten: &register_model::RegisterInstructionConstraint,
) -> bool {
    !flag_uses.is_empty()
        && plain_uses
            .iter()
            .all(|unit| rewritten.implicit_uses.contains(unit))
        && rewritten.implicit_defs == consumer.implicit_defs
        && rewritten.clobbers == consumer.clobbers
        && rewritten
            .implicit_uses
            .iter()
            .all(|unit| consumer.implicit_uses.contains(unit))
}
pub(crate) type EventSite = (usize, usize);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum ReachingEvent {
    Unknown,
    At(EventSite),
}

pub(crate) fn instruction_at(function: &SelectedFunction, site: EventSite) -> &SelectedInstruction {
    let block = &function.blocks[site.0];
    if site.1 == block.instructions.len() {
        terminator_instruction(&block.terminator)
    } else {
        &block.instructions[site.1]
    }
}

/// Flat CSR successor and predecessor graph for a `SelectedFunction`,
/// mirroring the CSR layout in `address-fold-and-state/condition_state.omg`.
pub(crate) struct BlockAdjacency {
    succ_offsets: Vec<usize>, // Length `block_count + 1`; slices into `succ_targets`.
    succ_targets: Vec<usize>,
    pred_offsets: Vec<usize>, // Length `block_count + 1`; slices into `pred_targets`.
    pred_targets: Vec<usize>,
}

impl BlockAdjacency {
    pub(crate) fn block_count(&self) -> usize {
        self.succ_offsets.len().saturating_sub(1)
    }

    #[inline]
    pub(crate) fn succs(&self, block_index: usize) -> &[usize] {
        &self.succ_targets[self.succ_offsets[block_index]..self.succ_offsets[block_index + 1]]
    }

    #[inline]
    pub(crate) fn preds(&self, block_index: usize) -> &[usize] {
        &self.pred_targets[self.pred_offsets[block_index]..self.pred_offsets[block_index + 1]]
    }
}

pub(crate) fn adjacency(function: &SelectedFunction) -> BlockAdjacency {
    let block_count = function.blocks.len();
    let mut succ_offsets = Vec::with_capacity(block_count + 1);
    let mut succ_targets = Vec::with_capacity(block_count.saturating_mul(2));
    let mut pred_counts = vec![0usize; block_count];

    for block in &function.blocks {
        succ_offsets.push(succ_targets.len());
        for successor in terminator_successors(&block.terminator) {
            if let Some(target_idx) = function.block_index(successor.block) {
                succ_targets.push(target_idx);
                pred_counts[target_idx] += 1;
            }
        }
    }
    succ_offsets.push(succ_targets.len());

    let mut pred_offsets = Vec::with_capacity(block_count + 1);
    let mut pred_cursor = 0usize;
    for &count in &pred_counts {
        pred_offsets.push(pred_cursor);
        pred_cursor += count;
    }
    pred_offsets.push(pred_cursor);

    let mut pred_targets = vec![0usize; pred_cursor];
    let mut write_cursors = pred_offsets[..block_count].to_vec();
    for source_index in 0..block_count {
        for &target_idx in &succ_targets[succ_offsets[source_index]..succ_offsets[source_index + 1]]
        {
            let slot = write_cursors[target_idx];
            pred_targets[slot] = source_index;
            write_cursors[target_idx] = slot + 1;
        }
    }

    BlockAdjacency {
        succ_offsets,
        succ_targets,
        pred_offsets,
        pred_targets,
    }
}

pub(crate) fn entry_index(function: &SelectedFunction) -> Option<usize> {
    function.block_index(function.entry_block)
}

pub(crate) fn backward_cone(graph: &BlockAdjacency, target: usize) -> Vec<bool> {
    let mut cone = vec![false; graph.block_count()];
    cone[target] = true;
    let mut frontier = vec![target];
    while let Some(current) = frontier.pop() {
        for &predecessor in graph.preds(current) {
            if !cone[predecessor] {
                cone[predecessor] = true;
                frontier.push(predecessor);
            }
        }
    }
    cone
}

fn instruction_writes_unit(instruction: &SelectedInstruction, unit: RegisterUnitId) -> bool {
    instruction.implicit_defs.contains(&unit) || instruction.clobbers.contains(&unit)
}

pub(crate) fn same_block_reaching_event(
    function: &SelectedFunction,
    block_index: usize,
    read_position: usize,
    unit: RegisterUnitId,
    work: &mut ConditionWork,
) -> Result<Option<EventSite>, ConditionStateError> {
    let prefix = &function.blocks[block_index].instructions[..read_position];
    let mut scanned = 0usize;
    for (position, instruction) in prefix.iter().enumerate().rev() {
        scanned += 1;
        if instruction_writes_unit(instruction, unit) {
            work.charge_state(scanned)?;
            return Ok(Some((block_index, position)));
        }
    }
    work.charge_state(scanned.max(1))?;
    Ok(None)
}

pub(crate) fn adjacency_and_cone(
    function: &SelectedFunction,
    target: usize,
    work: &mut ConditionWork,
) -> Result<(BlockAdjacency, Vec<bool>), ConditionStateError> {
    let graph = adjacency(function);
    let setup_steps = graph
        .block_count()
        .checked_add(graph.succ_targets.len())
        .ok_or(ConditionStateError::Overflow)?;
    work.charge_state(setup_steps.max(1))?;
    let cone = backward_cone(&graph, target);
    Ok((graph, cone))
}

fn block_last_unit_write(
    block: &selected_instructions::SelectedBlock,
    index: usize,
    unit: RegisterUnitId,
) -> (Option<EventSite>, usize) {
    if instruction_writes_unit(terminator_instruction(&block.terminator), unit) {
        return (Some((index, block.instructions.len())), 1);
    }
    let mut scanned = 1usize;
    for (position, instruction) in block.instructions.iter().enumerate().rev() {
        scanned += 1;
        if instruction_writes_unit(instruction, unit) {
            return (Some((index, position)), scanned);
        }
    }
    (None, scanned)
}

// Finds the single reaching write to `unit` at the entry of `block_index` inside the
// backward `cone`, failing closed if multiple writers or an uninitialized entry path arrive.
pub(crate) fn reaching_event(
    function: &SelectedFunction,
    entry: usize,
    graph: &BlockAdjacency,
    cone: &[bool],
    block_index: usize,
    unit: RegisterUnitId,
    work: &mut ConditionWork,
) -> Result<EventSite, ConditionStateError> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum LatticeEvent {
        Unset,
        One(ReachingEvent),
        Multiple,
    }

    impl LatticeEvent {
        fn join(&mut self, incoming: Self) -> bool {
            let next = match (*self, incoming) {
                (Self::Multiple, _) | (_, Self::Unset) => *self,
                (Self::Unset, other) => other,
                (_, Self::Multiple) => Self::Multiple,
                (Self::One(left_value), Self::One(right_value)) if left_value == right_value => {
                    Self::One(left_value)
                }
                (Self::One(_), Self::One(_)) => Self::Multiple,
            };
            let changed = next != *self;
            *self = next;
            changed
        }
    }

    let block_count = function.blocks.len();
    let mut last_event: Vec<Option<EventSite>> = Vec::with_capacity(block_count);
    let mut in_queue = vec![false; block_count];
    let mut pending = VecDeque::new();
    let mut scan_steps = 0usize;
    for (index, block) in function.blocks.iter().enumerate() {
        let site = if cone[index] {
            let (site, scanned) = block_last_unit_write(block, index, unit);
            scan_steps = scan_steps
                .checked_add(scanned)
                .ok_or(ConditionStateError::Overflow)?;
            site
        } else {
            None
        };
        last_event.push(site);
        if cone[index] && (index == entry || site.is_some()) {
            in_queue[index] = true;
            pending.push_back(index);
        }
    }
    work.charge_state(scan_steps.max(1))?;
    let mut entry_events = vec![LatticeEvent::Unset; block_count];
    entry_events[entry] = LatticeEvent::One(ReachingEvent::Unknown);
    while let Some(current) = pending.pop_front() {
        in_queue[current] = false;
        let succs = graph.succs(current);
        work.charge_state(1 + succs.len())?;
        let contribution = match last_event[current] {
            Some(site) => LatticeEvent::One(ReachingEvent::At(site)),
            None => entry_events[current],
        };
        if contribution == LatticeEvent::Unset {
            continue;
        }
        for &successor in succs {
            if cone[successor] && entry_events[successor].join(contribution) && !in_queue[successor]
            {
                in_queue[successor] = true;
                pending.push_back(successor);
            }
        }
    }
    match entry_events[block_index] {
        LatticeEvent::One(ReachingEvent::At(site)) => Ok(site),
        LatticeEvent::Unset
        | LatticeEvent::One(ReachingEvent::Unknown)
        | LatticeEvent::Multiple => Err(ConditionStateError::Use),
    }
}

// Collects all reaching writes to `unit` at the entry of `block_index` via a dense bitset
// (bit 0 = uninitialized entry state, bits `1 + slot` = writer sites). Fails closed if bit 0
// can reach `block_index`.
pub(crate) fn reaching_events(
    function: &SelectedFunction,
    entry: usize,
    graph: &BlockAdjacency,
    cone: &[bool],
    block_index: usize,
    unit: RegisterUnitId,
    work: &mut ConditionWork,
) -> Result<Vec<EventSite>, ConditionStateError> {
    let block_count = function.blocks.len();
    // Bit 0 represents `Unknown`; bit `1 + writer_slot` represents `writer_sites[writer_slot]`.
    let mut writer_sites: Vec<EventSite> = Vec::new();
    let mut block_writer_bit = vec![0u32; block_count];
    let mut in_queue = vec![false; block_count];
    let mut pending = VecDeque::new();
    let mut scan_steps = 0usize;
    for (index, block) in function.blocks.iter().enumerate() {
        let site = if cone[index] {
            let (site, scanned) = block_last_unit_write(block, index, unit);
            scan_steps = scan_steps
                .checked_add(scanned)
                .ok_or(ConditionStateError::Overflow)?;
            site
        } else {
            None
        };
        if let Some(site) = site {
            writer_sites.push(site);
            block_writer_bit[index] = writer_sites.len() as u32;
        }
        if cone[index] && (index == entry || site.is_some()) {
            in_queue[index] = true;
            pending.push_back(index);
        }
    }
    work.charge_state(scan_steps.max(1))?;
    if writer_sites.is_empty() {
        return Err(ConditionStateError::Use);
    }

    let word_count = (writer_sites.len() + 1).div_ceil(64);
    let mut entry_bits = vec![0u64; block_count * word_count];
    entry_bits[entry * word_count] |= 1u64;

    while let Some(current) = pending.pop_front() {
        in_queue[current] = false;
        let successors = graph.succs(current);
        let writer_bit = block_writer_bit[current];
        if writer_bit != 0 {
            work.charge_state(1 + successors.len())?;
            let word = (writer_bit as usize) >> 6;
            let mask = 1u64 << ((writer_bit as usize) & 63);
            for &successor in successors {
                if !cone[successor] {
                    continue;
                }
                let destination_word = &mut entry_bits[successor * word_count + word];
                if (*destination_word & mask) == 0 {
                    *destination_word |= mask;
                    if !in_queue[successor] {
                        in_queue[successor] = true;
                        pending.push_back(successor);
                    }
                }
            }
            continue;
        }
        let step_cost = successors
            .len()
            .checked_mul(word_count)
            .and_then(|edge_work| edge_work.checked_add(1))
            .ok_or(ConditionStateError::Overflow)?;
        work.charge_state(step_cost)?;
        let source_row = current * word_count;
        if entry_bits[source_row..source_row + word_count]
            .iter()
            .all(|&word| word == 0)
        {
            continue;
        }
        for &successor in successors {
            if !cone[successor] || successor == current {
                continue;
            }
            let destination_row = successor * word_count;
            let mut changed = false;
            for word in 0..word_count {
                let src_bits = entry_bits[source_row + word];
                if src_bits != 0 {
                    let destination_word = &mut entry_bits[destination_row + word];
                    let merged = *destination_word | src_bits;
                    if merged != *destination_word {
                        *destination_word = merged;
                        changed = true;
                    }
                }
            }
            if changed && !in_queue[successor] {
                in_queue[successor] = true;
                pending.push_back(successor);
            }
        }
    }

    let target_row = block_index * word_count;
    if (entry_bits[target_row] & 1u64) != 0 {
        return Err(ConditionStateError::Use);
    }
    let mut arriving = Vec::new();
    for word in 0..word_count {
        let mut bits = entry_bits[target_row + word];
        while bits != 0 {
            let bit_in_word = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let bit_index = (word << 6) + bit_in_word;
            if bit_index > 0 {
                arriving.push(writer_sites[bit_index - 1]);
            }
        }
    }
    if arriving.is_empty() {
        return Err(ConditionStateError::Use);
    }
    Ok(arriving)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::selected_rewrites::test_support::caller_and_callee;
    use optimization_core::OptimizationWorkBudget;
    use register_environment::baseline_target_register_environment;
    use selected_instruction_analyses::rewriting::instruction;
    use selected_instructions::{
        SelectedBlockId, SelectedCaseDispatchSource, SelectedCasePayloadBinding,
        SelectedInstructionId, SelectedStructuralCaseEdge, SelectedSuccessor,
        SelectedSuccessorRole, SelectedTerminator, SelectedValueBinding,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, PlaceId, StructuralCaseId, StructuralFieldId, ValueId,
    };

    #[test]
    fn materialized_bits_rejects_entry_block_param_and_edge_defined_registers() {
        let environment =
            baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        let mut base_fn = caller_and_callee(&environment).caller;
        let argument = VirtualRegisterId(0);
        let value = VirtualRegisterId(1);
        let mat_id = SelectedInstructionId(0);
        base_fn.virtual_registers[1].origin = VirtualRegisterOrigin::InstructionResult {
            instruction: mat_id,
            source_value: ValueId::new(8).unwrap(),
        };
        base_fn.virtual_registers[1].entry_fixed_view = None;
        base_fn.blocks[0].instructions = vec![instruction(
            mat_id,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(42),
            },
            environment.constraint(keys.materialize_i64).unwrap(),
            &[value],
        )];

        let run = |function: &SelectedFunction| {
            let mut work =
                ConditionWork::new(OptimizationWorkBudget::new(1, 1, 10_000, 1, 1).unwrap());
            materialized_bits(function, value, &mut work)
        };

        // Positive twin: pure single-def MaterializeI64 resolves to 42.
        assert_eq!(run(&base_fn), Ok(42));

        // Negative twin 1: EntryParameter origin alongside MaterializeI64.
        let mut entry_fn = base_fn.clone();
        entry_fn.virtual_registers[1].origin = VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(8).unwrap(),
            parameter_index: 1,
        };
        assert_eq!(run(&entry_fn), Err(ConditionStateError::Producer));

        // Negative twin 2: entry_fixed_view set alongside MaterializeI64.
        let mut fixed_entry_fn = base_fn.clone();
        fixed_entry_fn.virtual_registers[1].entry_fixed_view =
            base_fn.virtual_registers[0].entry_fixed_view;
        assert!(
            fixed_entry_fn.virtual_registers[1]
                .entry_fixed_view
                .is_some()
        );
        assert_eq!(run(&fixed_entry_fn), Err(ConditionStateError::Producer));

        // Negative twin 3: BlockParameter origin alongside MaterializeI64.
        let mut block_param_fn = base_fn.clone();
        block_param_fn.virtual_registers[1].origin = VirtualRegisterOrigin::BlockParameter {
            block: SelectedBlockId(0),
            source_value: ValueId::new(8).unwrap(),
            parameter_index: 0,
        };
        assert_eq!(run(&block_param_fn), Err(ConditionStateError::Producer));

        // Negative twin 4: CFG edge value binding defines `value` as parameter.
        let mut edge_binding_fn = base_fn.clone();
        let jump_instruction = instruction(
            SelectedInstructionId(1),
            SelectedInstructionKind::Jump,
            environment.constraint(keys.jump).unwrap(),
            &[],
        );
        edge_binding_fn.blocks[0].terminator = SelectedTerminator::Jump {
            instruction: jump_instruction.clone(),
            successor: SelectedSuccessor {
                block: SelectedBlockId(0),
                psi_edge: Some(EdgeId::new(1).unwrap()),
                source_target: BlockId::new(1).unwrap(),
                role: SelectedSuccessorRole::Semantic,
                bindings: vec![SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        argument: ValueId::new(1).unwrap(),
                        parameter: ValueId::new(8).unwrap(),
                        scalar_type: base_fn.virtual_registers[1].scalar_type,
                    },
                    transport: SelectedValueTransport::Registers {
                        argument,
                        parameter: value,
                    },
                }],
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        };
        assert_eq!(run(&edge_binding_fn), Err(ConditionStateError::Producer));

        // Negative twin 5: CFG structural-case payload defines `value` as parameter.
        let mut case_payload_fn = base_fn.clone();
        case_payload_fn.blocks[0].terminator = SelectedTerminator::Jump {
            instruction: jump_instruction,
            successor: SelectedSuccessor {
                block: SelectedBlockId(0),
                psi_edge: Some(EdgeId::new(1).unwrap()),
                source_target: BlockId::new(1).unwrap(),
                role: SelectedSuccessorRole::Semantic,
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: Some(SelectedStructuralCaseEdge {
                    source: SelectedCaseDispatchSource::Borrowed {
                        place: PlaceId::new(1).unwrap(),
                        pointer: argument,
                        byte_size: 8,
                    },
                    case: StructuralCaseId::new(1).unwrap(),
                    case_tag: 0,
                    payloads: vec![SelectedCasePayloadBinding {
                        semantic: target_vocabulary::LegalizedStructuralCasePayload {
                            field: StructuralFieldId::new(1).unwrap(),
                            field_byte_offset: 0,
                            parameter: target_vocabulary::LegalizedValueDefinition {
                                value: ValueId::new(8).unwrap(),
                                scalar_type: semantic_vocabulary::ClosedScalarType::try_from(
                                    base_fn.virtual_registers[1].scalar_type,
                                )
                                .unwrap(),
                                definition_site:
                                    operation_evidence::provenance::ValueDefinitionSite::Node {
                                        block: BlockId::new(1).unwrap(),
                                        node: 0,
                                    },
                            },
                        },
                        transport: SelectedCasePayloadTransport::Unmaterialized {
                            parameter: value,
                        },
                    }],
                    cleanup_actions: Vec::new(),
                }),
                work: Vec::new(),
            },
        };
        assert_eq!(run(&case_payload_fn), Err(ConditionStateError::Producer));
    }
}
