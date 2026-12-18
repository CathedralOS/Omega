// We project a read-only retry loop (either a whole machine via `derive` or its
// entry cycle via `leading_retry`) onto a DAG `Predicate` describing exactly
// which atomic-load comparisons take the backedge to `header`. We first attempt
// a direct comparison pass (`scalar_types: None`) and fall back to the general
// scalar-expression pass (`scalars::Expressions` with `MachineScalarIndex`)
// when arithmetic or helper calls sit between the load and the branch.
//
// For multi-block retry regions, we cut backedges to `header` and run Kahn's
// topological sort over internal blocks using `BlockInDegreeTable` (a dense
// array up to 4096 entries with an open-addressed overflow table), visiting
// each straight-line block and short-circuit join once. If any non-header cycle
// remains (`done != incoming.len()`), we fail closed with `None`.
//
// We summarize only read-only retry regions whose backedges carry the exact
// original borrowed resources and scalar parameters back to `header`; any
// write, cleanup action, non-header cycle, or mutating resource falls outside
// this summary.
//
// `BlockInDegreeTable` is backported from the Omega compiler's
// `retry_observation_region.omg` O(1) `indeg` array for Kahn's sort; its dense
// and sparse overflow paths are tested in `block_indegree_tests` below.

mod predicate;
mod scalars;
use super::{Comparison, Facts, Operand, Scalar, SpinCondition, Subject, Subjects, bind, constant};
use predicate::{ALWAYS, Guard, NEVER};
pub(in super::super) use predicate::{Observation, Predicate};
use semantic_vocabulary::{BlockId, OperationId, ValueId};
use std::collections::VecDeque;
use terminal_psi::{
    AtomicAccessEvent, Block, Operation, OperationKind, StructuralAccess, StructuralArgument,
    TerminalMachine, Terminator,
};

#[derive(Clone, PartialEq, Eq)]
enum Word {
    Literal(Scalar),
    Argument(Operand),
    Cell(Subject, Option<Operand>),
    Boolean(Guard),
    Computed(usize),
}

impl Word {
    fn input(&self) -> Option<scalars::Input> {
        Some(match self {
            Self::Computed(index) => scalars::Input::Previous(*index),
            Self::Argument(value) => scalars::Input::Supplied(*value),
            Self::Literal(value) => scalars::Input::Supplied(Operand::Literal(*value)),
            _ => return None,
        })
    }
}

impl From<scalars::Input> for Word {
    fn from(input: scalars::Input) -> Self {
        match input {
            scalars::Input::Previous(index) => Self::Computed(index),
            scalars::Input::Supplied(Operand::Literal(value)) => Self::Literal(value),
            scalars::Input::Supplied(value) => Self::Argument(value),
        }
    }
}

struct Analysis<'a> {
    module: &'a terminal_psi::TerminalModule,
    machine: &'a TerminalMachine,
    header: BlockId,
    retry_region: Option<&'a [BlockId]>, // None for whole-machine `derive`; cycle members for `leading_retry`.
    predicate: Predicate,
    resources: Subjects,
    words: Facts<ValueId, Word>,
    scalar_types: Option<crate::MachineScalarIndex<'a>>, // Present only on the general expression fallback pass.
    reached: Facts<BlockId, Guard>, // Accumulated entry guard for each visited block.
    returned: bool,                 // True once at least one exit leaves the retry region.
    first_read: Option<OperationId>, // First atomic load encountered; used for diagnostics.
}

impl Analysis<'_> {
    fn subject(
        &self,
        place: semantic_vocabulary::PlaceId,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Option<Subject> {
        self.resources
            .subject(self.module, self.machine, place, path, |id| {
                match self.words.get(&id)? {
                    Word::Literal(v) => Some(Operand::Literal(*v)),
                    Word::Argument(operand) => Some(*operand),
                    _ => None,
                }
            })
    }

    fn boolean(&mut self, word: &Word) -> Option<Guard> {
        match word {
            Word::Boolean(value) => Some(*value),
            Word::Computed(index) if self.predicate.expressions.reads_cell(*index) => {
                Some(self.predicate.computed(*index))
            }
            Word::Literal(Scalar::Boolean(value)) => Some(if *value { ALWAYS } else { NEVER }),
            Word::Cell(subject, None) => Some(self.predicate.observe(
                subject.clone(),
                SpinCondition {
                    comparison: Comparison::equal(Scalar::Boolean(true)),
                    positive: true,
                },
            )),
            _ => None,
        }
    }

    fn operation(&mut self, operation: &Operation) -> Option<()> {
        if super::inert_unit_operation(self.module, operation) {
            return Some(());
        }
        if let Some(call) = operation.declared_invocation() {
            self.scalar_types.as_ref()?;
            let result = operation.result.scalar()?;
            let args = call
                .arguments
                .iter()
                .map(|id| self.words.get(id)?.input())
                .collect::<Option<_>>()?;
            let value = self.predicate.expressions.helper(self.module, call, args);
            return bind(&mut self.words, result.id, Word::from(value));
        }
        let target = operation.result.scalar()?.id;
        let word = if let Some(value) = constant(operation) {
            Word::Literal(value)
        } else if let Some(types) = &self.scalar_types {
            if let OperationKind::AtomicAccess {
                place,
                path,
                event: AtomicAccessEvent::Load { .. },
                resident_obligation: _,
            } = &operation.kind
            {
                self.first_read.get_or_insert(operation.id);
                let subject = self.subject(*place, path)?;
                Word::Computed(
                    self.predicate
                        .expressions
                        .load(subject, operation.result.scalar()?.scalar_type),
                )
            } else {
                let words = &self.words;
                Word::Computed(
                    self.predicate
                        .expressions
                        .apply(operation, types, |id| words.get(&id)?.input())?,
                )
            }
        } else {
            match &operation.kind {
                OperationKind::AtomicAccess {
                    place,
                    path,
                    event: AtomicAccessEvent::Load { .. },
                    resident_obligation: _,
                } => {
                    self.first_read.get_or_insert(operation.id);
                    Word::Cell(self.subject(*place, path)?, None)
                }
                OperationKind::IntegerBitwiseAnd { left, right } => {
                    let left = self.words.get(left)?;
                    let right = self.words.get(right)?;
                    let operand = |word: &Word| match word {
                        Word::Literal(value) => Some(Operand::Literal(*value)),
                        Word::Argument(formal) => Some(*formal),
                        _ => None,
                    };
                    let (word, mask) = if let Some(mask) = operand(right) {
                        (left, mask)
                    } else {
                        (right, operand(left)?)
                    };
                    match word {
                        Word::Cell(subject, prior) => {
                            Word::Cell(subject.clone(), Some(mask.intersect(*prior)?))
                        }
                        Word::Literal(left) => {
                            Word::Literal(super::condition::masked(*left, Some(mask.literal()?))?)
                        }
                        _ => return None,
                    }
                }
                OperationKind::BooleanNot { operand } => {
                    let word = self.words.get(operand)?.clone();
                    Word::Boolean(!self.boolean(&word)?)
                }
                kind => {
                    let (a, b, order, positive) = Comparison::operands(kind)?;
                    let left = self.words.get(&a)?.clone();
                    let right = self.words.get(&b)?.clone();
                    let (word, pivot, order) = match (left, right) {
                        (word, Word::Literal(pivot)) => (word, Operand::Literal(pivot), order),
                        (Word::Literal(pivot), word) => {
                            (word, Operand::Literal(pivot), order.reverse())
                        }
                        (word, Word::Argument(pivot)) => (word, pivot, order),
                        (Word::Argument(pivot), word) => (word, pivot, order.reverse()),
                        _ => return None,
                    };
                    let condition = SpinCondition {
                        comparison: Comparison {
                            pivot,
                            order,
                            mask: None,
                        },
                        positive,
                    };
                    let result = match word {
                        Word::Cell(subject, mask) => self.predicate.observe(
                            subject,
                            SpinCondition {
                                comparison: Comparison {
                                    mask,
                                    ..condition.comparison
                                },
                                ..condition
                            },
                        ),
                        Word::Literal(value) => {
                            if condition.matches(value)? {
                                ALWAYS
                            } else {
                                NEVER
                            }
                        }
                        Word::Boolean(value) if order.is_eq() => {
                            let Scalar::Boolean(bit) = pivot.literal()? else {
                                return None;
                            };
                            if positive == bit { value } else { !value }
                        }
                        _ => return None,
                    };
                    Word::Boolean(result)
                }
            }
        };
        bind(&mut self.words, target, word)
    }

    fn edge(
        &mut self,
        guard: Guard,
        target: BlockId,
        scalars: &[ValueId],
        places: &[StructuralArgument],
        repeat: bool,
    ) -> Option<()> {
        if self
            .retry_region
            .is_some_and(|blocks| !contains_block_id(blocks, target))
        {
            // The caller continues through this exit, including its calls and writes.
            self.returned = true;
            return Some(());
        }
        let block = self.machine.block(&target)?;
        if scalars.len() != block.parameters.len()
            || places.len() != block.structural_parameters.len()
        {
            return None;
        }
        for (formal, arg) in block.structural_parameters.iter().zip(places) {
            if formal.access != StructuralAccess::SharedBorrow || arg.access != formal.access {
                return None;
            }
            let subject = self.subject(arg.place, &arg.path)?;
            bind(&mut self.resources.places, formal.place, subject)?;
        }
        if repeat && target == self.header {
            for (formal, actual) in block.parameters.iter().zip(scalars) {
                if self.words.get(&formal.id)? != self.words.get(actual)? {
                    return None;
                }
            }
            self.predicate.retry = self.predicate.either(self.predicate.retry, guard);
            return Some(());
        }
        let prior = self.reached.get(&target).copied().unwrap_or(NEVER);
        for (formal, arg) in block.parameters.iter().zip(scalars) {
            let incoming = self.words.get(arg)?.clone();
            let merged = match self.words.get(&formal.id) {
                Some(previous) if *previous == incoming => continue,
                Some(previous) => {
                    let previous = previous.clone();
                    let before = self.boolean(&previous)?;
                    let after = self.boolean(&incoming)?;
                    Word::Boolean(self.predicate.select(guard, after, before))
                }
                None => incoming,
            };
            self.words.insert(formal.id, merged);
        }
        self.reached
            .insert(target, self.predicate.either(prior, guard));
        Some(())
    }

    fn block(&mut self, block: &Block) -> Option<()> {
        let entered = *self.reached.get(&block.id)?;
        for op in &block.operations {
            self.operation(op)?;
        }
        match &block.terminator {
            Terminator::ReturnUnit {
                cleanup_actions, ..
            } if cleanup_actions.is_empty() => self.returned = true,
            Terminator::Jump {
                target,
                arguments,
                structural_arguments,
                cleanup_actions,
                ..
            } if cleanup_actions.is_empty() => {
                self.edge(entered, *target, arguments, structural_arguments, true)?;
            }
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                let word = self.words.get(condition)?.clone();
                let test = self.boolean(&word)?;
                for (branch, edge) in [(test, when_true), (!test, when_false)] {
                    if !edge.cleanup_actions.is_empty() {
                        return None;
                    }
                    let guard = self.predicate.both(entered, branch);
                    self.edge(
                        guard,
                        edge.target,
                        &edge.arguments,
                        &edge.structural_arguments,
                        true,
                    )?;
                }
            }
            _ => return None,
        }
        Some(())
    }
}

pub(super) fn derive(
    module: &terminal_psi::TerminalModule,
    machine: &TerminalMachine,
) -> Option<(OperationId, Predicate)> {
    derive_region(module, machine, None)
}

pub(super) fn leading_retry(
    module: &terminal_psi::TerminalModule,
    machine: &TerminalMachine,
) -> Option<(OperationId, Predicate)> {
    let header = header(machine)?;
    let region = crate::control_graph::control_cycle_members(machine)
        .ok()?
        .into_iter()
        .find(|blocks| contains_block_id(blocks, header))?;
    derive_region(module, machine, Some(&region))
}

fn header(machine: &TerminalMachine) -> Option<BlockId> {
    let entry = machine.block(&machine.entry)?;
    Some(match &entry.terminator {
        Terminator::Jump {
            target,
            cleanup_actions,
            ..
        } if entry.operations.is_empty() && cleanup_actions.is_empty() => *target,
        _ => machine.entry,
    })
}

fn derive_region(
    module: &terminal_psi::TerminalModule,
    machine: &TerminalMachine,
    retry_region: Option<&[BlockId]>,
) -> Option<(OperationId, Predicate)> {
    let header = header(machine)?;
    if !machine.operations().any(|op| {
        matches!(
            &op.kind,
            OperationKind::AtomicAccess {
                event: AtomicAccessEvent::Load { .. },
                ..
            }
        )
    }) {
        return None;
    }
    let analyze = |types| derive_with(module, machine, header, retry_region, types);
    analyze(None).or_else(|| analyze(Some(crate::MachineScalarIndex::new(machine))))
}

fn derive_with<'a>(
    module: &'a terminal_psi::TerminalModule,
    machine: &'a TerminalMachine,
    header: BlockId,
    retry_region: Option<&'a [BlockId]>,
    scalar_types: Option<crate::MachineScalarIndex<'a>>,
) -> Option<(OperationId, Predicate)> {
    let entry = machine.block(&machine.entry)?;
    let mut analysis = Analysis {
        module,
        machine,
        header,
        retry_region,
        predicate: Predicate::new(),
        scalar_types,
        resources: Subjects::at_entry(machine),
        words: Operand::formals(machine, Word::Argument),
        reached: Facts::default(),
        first_read: None,
        returned: false,
    };
    if header != machine.entry {
        let Terminator::Jump {
            arguments,
            structural_arguments,
            ..
        } = &entry.terminator
        else {
            return None;
        };
        analysis.edge(ALWAYS, header, arguments, structural_arguments, false)?;
    } else {
        analysis.reached.insert(header, ALWAYS);
    }
    // Count reachable arrivals after cutting only backedges to the original
    // header. Any other cycle or changing resource falls outside this summary.
    let internal_edge = |target| {
        target != header && retry_region.is_none_or(|blocks| contains_block_id(blocks, target))
    };
    let header_block = machine.block(&header)?;
    let single_block = match &header_block.terminator {
        Terminator::ReturnUnit { .. } => true,
        Terminator::Jump { target, .. } => !internal_edge(*target),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => !internal_edge(when_true.target) && !internal_edge(when_false.target),
        _ => return None,
    };
    if single_block {
        analysis.block(header_block)?;
    } else {
        let mut incoming = BlockInDegreeTable::with_header(header);
        let mut pending = vec![header];
        while let Some(id) = pending.pop() {
            for (_, target) in machine.block(&id)?.terminator.successor_edge_iter() {
                if !internal_edge(target) {
                    continue;
                }
                if incoming.increment(target) {
                    pending.push(target);
                }
            }
        }
        let mut ready = VecDeque::from([header]);
        let mut done = 0;
        while let Some(id) = ready.pop_front() {
            let block = machine.block(&id)?;
            analysis.block(block)?;
            done += 1;
            for (_, target) in block.terminator.successor_edge_iter() {
                if !internal_edge(target) {
                    continue;
                }
                let remaining = incoming.decrement(target)?;
                if remaining == 0 {
                    ready.push_back(target);
                }
            }
        }
        if done != incoming.len() {
            return None;
        }
    }
    (analysis.returned && analysis.predicate.retry != NEVER && analysis.predicate.retry != ALWAYS)
        .then_some((analysis.first_read?, analysis.predicate))
}

fn contains_block_id(blocks: &[BlockId], target: BlockId) -> bool {
    let Some(&first) = blocks.first() else {
        return false;
    };
    if target <= first {
        return target == first;
    }
    let last_index = blocks.len() - 1;
    let last = blocks[last_index];
    if target >= last {
        return target == last;
    }
    if last_index <= 1 {
        return false;
    }
    if let Some(slot) = target
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && blocks.get(slot) == Some(&target)
    {
        return true;
    }
    if let Some(offset) = target
        .get()
        .checked_sub(first.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && blocks.get(offset) == Some(&target)
    {
        return true;
    }
    blocks[1..last_index].binary_search(&target).is_ok()
}

/// Direct-indexed dense + open-addressed overflow in-degree table keyed by
/// `BlockId` (backported from Omega `retry_observation_region.omg`'s O(1)
/// `indeg` array for Kahn's topological sort over internal retry blocks).
struct BlockInDegreeTable {
    dense: Vec<u32>, // Direct-indexed by `BlockId::get()` for IDs < `MAX_DENSE_LEN`; `ABSENT` means unset.
    overflow_keys: Vec<u64>, // Open-addressed table for IDs >= `MAX_DENSE_LEN`; 0 marks an empty slot (`BlockId` is non-zero).
    overflow_counts: Vec<u32>,
    overflow_occupied: usize,
    entry_count: usize, // Total distinct blocks tracked across dense and overflow tables.
}

impl BlockInDegreeTable {
    const MAX_DENSE_LEN: usize = 4096;
    const INITIAL_OVERFLOW_SLOTS: usize = 16;
    const ABSENT: u32 = u32::MAX;

    fn with_header(header: BlockId) -> Self {
        let mut table = Self {
            dense: Vec::new(),
            overflow_keys: Vec::new(),
            overflow_counts: Vec::new(),
            overflow_occupied: 0,
            entry_count: 0,
        };
        table.insert_zero(header);
        table
    }

    #[inline]
    fn len(&self) -> usize {
        self.entry_count
    }

    #[inline]
    fn mix_block_id(raw_id: u64) -> usize {
        let mut mixed = raw_id.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 27)) as usize
    }

    #[cold]
    fn grow_overflow(&mut self) {
        let next_slots = if self.overflow_keys.is_empty() {
            Self::INITIAL_OVERFLOW_SLOTS
        } else {
            self.overflow_keys.len() * 2
        };
        let mask = next_slots - 1;
        let mut next_keys = vec![0u64; next_slots];
        let mut next_counts = vec![0u32; next_slots];
        for (&existing_key, &existing_count) in
            self.overflow_keys.iter().zip(self.overflow_counts.iter())
        {
            if existing_key == 0 {
                continue;
            }
            let mut slot_index = Self::mix_block_id(existing_key) & mask;
            while next_keys[slot_index] != 0 {
                slot_index = (slot_index + 1) & mask;
            }
            next_keys[slot_index] = existing_key;
            next_counts[slot_index] = existing_count;
        }
        self.overflow_keys = next_keys;
        self.overflow_counts = next_counts;
    }

    fn insert_zero(&mut self, block: BlockId) {
        let raw_id = block.get();
        let dense_index = raw_id as usize;
        if dense_index < Self::MAX_DENSE_LEN {
            if dense_index >= self.dense.len() {
                self.dense.resize(dense_index + 1, Self::ABSENT);
            }
            if self.dense[dense_index] == Self::ABSENT {
                self.dense[dense_index] = 0;
                self.entry_count += 1;
            }
            return;
        }
        if (self.overflow_occupied + 1) * 4 > self.overflow_keys.len() * 3 {
            self.grow_overflow();
        }
        let mask = self.overflow_keys.len() - 1;
        let mut slot_index = Self::mix_block_id(raw_id) & mask;
        loop {
            let existing = self.overflow_keys[slot_index];
            if existing == raw_id {
                return;
            }
            if existing == 0 {
                self.overflow_keys[slot_index] = raw_id;
                self.overflow_counts[slot_index] = 0;
                self.overflow_occupied += 1;
                self.entry_count += 1;
                return;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    /// Increments the in-degree for `block`, returning `true` iff `block` had
    /// not yet received any incoming edge (i.e. absent or count was `0`).
    fn increment(&mut self, block: BlockId) -> bool {
        let raw_id = block.get();
        let dense_index = raw_id as usize;
        if dense_index < Self::MAX_DENSE_LEN {
            if dense_index >= self.dense.len() {
                self.dense.resize(dense_index + 1, Self::ABSENT);
            }
            let slot = &mut self.dense[dense_index];
            if *slot == Self::ABSENT {
                *slot = 1;
                self.entry_count += 1;
                return true;
            }
            let was_zero = *slot == 0;
            debug_assert!(*slot < Self::ABSENT - 1);
            *slot += 1;
            return was_zero;
        }
        if (self.overflow_occupied + 1) * 4 > self.overflow_keys.len() * 3 {
            self.grow_overflow();
        }
        let mask = self.overflow_keys.len() - 1;
        let mut slot_index = Self::mix_block_id(raw_id) & mask;
        loop {
            let existing = self.overflow_keys[slot_index];
            if existing == raw_id {
                let was_zero = self.overflow_counts[slot_index] == 0;
                self.overflow_counts[slot_index] += 1;
                return was_zero;
            }
            if existing == 0 {
                self.overflow_keys[slot_index] = raw_id;
                self.overflow_counts[slot_index] = 1;
                self.overflow_occupied += 1;
                self.entry_count += 1;
                return true;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn decrement(&mut self, block: BlockId) -> Option<u32> {
        let raw_id = block.get();
        let dense_index = raw_id as usize;
        if dense_index < self.dense.len() {
            let slot = &mut self.dense[dense_index];
            if *slot == Self::ABSENT {
                return None;
            }
            *slot -= 1;
            return Some(*slot);
        }
        if dense_index < Self::MAX_DENSE_LEN || self.overflow_occupied == 0 {
            return None;
        }
        let mask = self.overflow_keys.len() - 1;
        let mut slot_index = Self::mix_block_id(raw_id) & mask;
        loop {
            let existing = self.overflow_keys[slot_index];
            if existing == raw_id {
                self.overflow_counts[slot_index] -= 1;
                return Some(self.overflow_counts[slot_index]);
            }
            if existing == 0 {
                return None;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }
}

#[cfg(test)]
mod block_indegree_tests {
    use super::BlockInDegreeTable;
    use semantic_vocabulary::BlockId;

    #[test]
    fn block_indegree_table_handles_dense_and_sparse_blocks() {
        let header = BlockId::new(1).unwrap();
        let mut table = BlockInDegreeTable::with_header(header);
        assert_eq!(table.len(), 1);
        assert!(table.increment(header));
        assert!(!table.increment(header));
        assert_eq!(table.decrement(header), Some(1));
        assert_eq!(table.decrement(header), Some(0));

        for offset in (0..24u64).rev() {
            let block = BlockId::new(10_000 + offset * 7).unwrap();
            assert!(table.increment(block));
            assert!(!table.increment(block));
        }
        assert_eq!(table.len(), 25);
        for offset in 0..24u64 {
            let block = BlockId::new(10_000 + offset * 7).unwrap();
            assert_eq!(table.decrement(block), Some(1));
            assert_eq!(table.decrement(block), Some(0));
        }
    }
}
