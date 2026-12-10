use std::collections::VecDeque;

use crate::selected_rewrites::rewrites::block_edges::{block_instructions, terminator_successors};
use register_model::{RegisterOperandAccess, RegisterUnitId};
use selected_instructions::{
    SelectedBlockId, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    VirtualRegisterId, terminator_instruction,
};
use semantic_vocabulary::IntegerValue;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConditionStateError {
    Use,
    Producer,
    Literal,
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
) -> Result<u64, ConditionStateError> {
    let mut producers = function.blocks.iter().flat_map(|block| {
        block_instructions(block).filter(|instruction| {
            instruction.operands.iter().any(|operand| {
                operand.access != RegisterOperandAccess::Use && operand.virtual_register == register
            })
        })
    });
    let producer = producers.next().ok_or(ConditionStateError::Producer)?;
    if producers.next().is_some() {
        return Err(ConditionStateError::Producer);
    }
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
    literal_bits(value).ok_or(ConditionStateError::Literal)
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
                return Ok((0, 0));
            }
            Ok((
                materialized_bits(function, left)?,
                materialized_bits(function, right)?,
            ))
        }
        SelectedInstructionKind::CompareI64Immediate { immediate } => {
            if compare.operands.len() != 1 {
                return Err(ConditionStateError::Use);
            }
            let left = plain_use(compare, 0)?;
            let immediate = immediate_bits(immediate).ok_or(ConditionStateError::Literal)?;
            Ok((materialized_bits(function, left)?, immediate))
        }
        SelectedInstructionKind::CompareI64Zero => {
            if compare.operands.len() != 1 {
                return Err(ConditionStateError::Use);
            }
            let left = plain_use(compare, 0)?;
            Ok((materialized_bits(function, left)?, 0))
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
    constant_operands(function, producer)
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

pub(crate) fn adjacency(function: &SelectedFunction) -> (Vec<Vec<usize>>, Vec<Vec<usize>>) {
    let block_index = |id: SelectedBlockId| function.block_index(id);
    let successors: Vec<Vec<usize>> = function
        .blocks
        .iter()
        .map(|block| {
            terminator_successors(&block.terminator)
                .iter()
                .filter_map(|successor| block_index(successor.block))
                .collect()
        })
        .collect();
    let mut predecessors = vec![Vec::new(); function.blocks.len()];
    for (source, targets) in successors.iter().enumerate() {
        for &target in targets {
            predecessors[target].push(source);
        }
    }
    (successors, predecessors)
}

pub(crate) fn entry_index(function: &SelectedFunction) -> Option<usize> {
    function.block_index(function.entry_block)
}

pub(crate) fn backward_cone(predecessors: &[Vec<usize>], target: usize) -> Vec<bool> {
    let mut cone = vec![false; predecessors.len()];
    cone[target] = true;
    let mut frontier = vec![target];
    while let Some(current) = frontier.pop() {
        for &predecessor in &predecessors[current] {
            if !cone[predecessor] {
                cone[predecessor] = true;
                frontier.push(predecessor);
            }
        }
    }
    cone
}

fn insert_sorted_event(events: &mut Vec<ReachingEvent>, event: ReachingEvent) -> bool {
    match events.binary_search(&event) {
        Ok(_) => false,
        Err(position) => {
            events.insert(position, event);
            true
        }
    }
}

fn instruction_writes_unit(instruction: &SelectedInstruction, unit: RegisterUnitId) -> bool {
    instruction.implicit_defs.contains(&unit) || instruction.clobbers.contains(&unit)
}

fn block_last_unit_write(
    block: &selected_instructions::SelectedBlock,
    index: usize,
    unit: RegisterUnitId,
) -> Option<EventSite> {
    if instruction_writes_unit(terminator_instruction(&block.terminator), unit) {
        return Some((index, block.instructions.len()));
    }
    block
        .instructions
        .iter()
        .rposition(|instruction| instruction_writes_unit(instruction, unit))
        .map(|position| (index, position))
}

pub(crate) fn reaching_event(
    function: &SelectedFunction,
    entry: usize,
    successors: &[Vec<usize>],
    cone: &[bool],
    block_index: usize,
    read_position: usize,
    unit: RegisterUnitId,
) -> Result<EventSite, ConditionStateError> {
    if let Some(position) = function.blocks[block_index].instructions[..read_position]
        .iter()
        .rposition(|instruction| instruction_writes_unit(instruction, unit))
    {
        return Ok((block_index, position));
    }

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
                (Self::One(a), Self::One(b)) if a == b => Self::One(a),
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
    for (index, block) in function.blocks.iter().enumerate() {
        let site = if cone[index] {
            block_last_unit_write(block, index, unit)
        } else {
            None
        };
        last_event.push(site);
        if cone[index] && (index == entry || site.is_some()) {
            in_queue[index] = true;
            pending.push_back(index);
        }
    }
    let mut entry_events = vec![LatticeEvent::Unset; block_count];
    entry_events[entry] = LatticeEvent::One(ReachingEvent::Unknown);
    while let Some(current) = pending.pop_front() {
        in_queue[current] = false;
        let contribution = match last_event[current] {
            Some(site) => LatticeEvent::One(ReachingEvent::At(site)),
            None => entry_events[current],
        };
        if contribution == LatticeEvent::Unset {
            continue;
        }
        for &successor in &successors[current] {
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

pub(crate) fn reaching_events(
    function: &SelectedFunction,
    entry: usize,
    successors: &[Vec<usize>],
    cone: &[bool],
    block_index: usize,
    read_position: usize,
    unit: RegisterUnitId,
) -> Result<Vec<EventSite>, ConditionStateError> {
    let block = &function.blocks[block_index];
    if let Some(position) = block.instructions[..read_position]
        .iter()
        .rposition(|instruction| instruction_writes_unit(instruction, unit))
    {
        return Ok(vec![(block_index, position)]);
    }
    let block_count = function.blocks.len();
    let mut last_event: Vec<Option<EventSite>> = Vec::with_capacity(block_count);
    let mut in_queue = vec![false; block_count];
    let mut pending = VecDeque::new();
    for (index, block) in function.blocks.iter().enumerate() {
        let site = if cone[index] {
            block_last_unit_write(block, index, unit)
        } else {
            None
        };
        last_event.push(site);
        if cone[index] && (index == entry || site.is_some()) {
            in_queue[index] = true;
            pending.push_back(index);
        }
    }
    let mut entry_events: Vec<Vec<ReachingEvent>> = vec![Vec::new(); block_count];
    entry_events[entry].push(ReachingEvent::Unknown);
    while let Some(current) = pending.pop_front() {
        in_queue[current] = false;
        if let Some(site) = last_event[current] {
            let event = ReachingEvent::At(site);
            for &successor in &successors[current] {
                if !cone[successor] {
                    continue;
                }
                if insert_sorted_event(&mut entry_events[successor], event) && !in_queue[successor]
                {
                    in_queue[successor] = true;
                    pending.push_back(successor);
                }
            }
            continue;
        }
        if entry_events[current].is_empty() {
            continue;
        }
        for &successor in &successors[current] {
            if !cone[successor] || successor == current {
                continue;
            }
            let (src, dst) = if current < successor {
                let (left, right) = entry_events.split_at_mut(successor);
                (&left[current], &mut right[0])
            } else {
                let (left, right) = entry_events.split_at_mut(current);
                (&right[0], &mut left[successor])
            };
            let mut changed = false;
            for &event in src {
                if insert_sorted_event(dst, event) {
                    changed = true;
                }
            }
            if changed && !in_queue[successor] {
                in_queue[successor] = true;
                pending.push_back(successor);
            }
        }
    }
    let arriving = &entry_events[block_index];
    if arriving.is_empty() || arriving.binary_search(&ReachingEvent::Unknown).is_ok() {
        return Err(ConditionStateError::Use);
    }
    Ok(arriving
        .iter()
        .map(|event| match event {
            ReachingEvent::At(site) => *site,
            ReachingEvent::Unknown => unreachable!(),
        })
        .collect())
}
