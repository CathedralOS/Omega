// Path-local order facts between immutable SSA values and effect-chained sealed index bounds for `scoped_ranges`.

use super::{ConditionDef, GuardComparisons, OutgoingEdge, ScopedValueRanges};
use legalized_operations::{LegalizedScalarComparison, LegalizedScalarInstructionKind};
use operation_evidence::value_ranges::{
    ProvedValueRanges, SealedIndexOrder, ValueOrder, ValueRange,
};
use optimization_core::AcceptedObligationFactIdentity;
use semantic_vocabulary::{MachineId, ValueId};

/// An order is tied to one checked operation. Its original length is
/// usable directly. Only a later shared observation of its descriptor
/// can supply another name for the length.
#[derive(Clone, Copy)]
struct CheckedBound<'a> {
    index: ValueId,
    length: ValueId,
    identity: AcceptedObligationFactIdentity,
    position: usize,
    descriptor: Option<&'a LegalizedScalarInstructionKind>,
    shared_read: bool,
}

/// Keep one access inline. Overlapping shared reads share an effect chain,
/// but never each other's index, descriptor or proof. Store each observation
/// once, even when several reads used the same descriptor.
#[derive(Default)]
pub(super) struct CheckedAccess<'a> {
    active: Option<CheckedBound<'a>>,
    earlier: Vec<CheckedBound<'a>>,
    lengths: Vec<(ValueId, usize, &'a LegalizedScalarInstructionKind)>,
    maximum: Option<(usize, ValueId)>,
    effect: u64,
}

fn shared_length(
    instruction: legalized_operations::native_geometry::NativeRow<'_>,
) -> Option<ValueId> {
    use semantic_vocabulary::{ClosedScalarType, IntegerSign};
    let LegalizedScalarInstructionKind::ByteSequenceLength { source, .. } = &*instruction.kind()
    else {
        return None;
    };
    let result = instruction.result?;
    let ClosedScalarType::Integer(word) = result.scalar_type else {
        return None;
    };
    (word.sign() == IntegerSign::Unsigned
        && word.bits() == 64
        && source.access == terminal_psi::StructuralAccess::SharedBorrow
        && instruction.ownership.is_empty())
    .then_some(result.value)
}

/// Bind the descriptor to the sealed SSA length at the checked access. Later
/// observations must match its complete path, index operands and offset.
fn checked_descriptor<'a>(
    preceding: legalized_operations::native_geometry::NativeRows<'a>,
    access: legalized_operations::native_geometry::NativeRow<'_>,
    length: ValueId,
) -> Option<&'a LegalizedScalarInstructionKind> {
    use LegalizedScalarInstructionKind as Kind;
    use terminal_psi::StructuralAccess::{MutableBorrow, SharedBorrow};
    let first = preceding.iter().next_back()?;
    let Kind::ByteSequenceLength {
        source, indices, ..
    } = first.structural()?
    else {
        return None;
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (view, mode, operands) = match access.structural()? {
        Kind::ByteSequenceRead {
            source, indices, ..
        } => (source, SharedBorrow, indices),
        // A byte write changes the selected byte, never the extent.
        Kind::ByteSequenceWrite {
            destination,
            indices,
            ..
        } => (destination, MutableBorrow, indices),
        _ => return None,
    };
    (shared_length(first)? == length
        && view.access == mode
        && source.place == view.place
        && source.path == view.path
        && indices == operands
        && first.effect.output == access.effect.input
        && access.ownership.is_empty())
    .then_some(first.structural()?)
}

impl<'a> CheckedAccess<'a> {
    fn close(&mut self) {
        if self.active.take().is_some() {
            self.earlier.clear();
            self.lengths.clear();
            self.maximum = None;
        }
    }

    fn witness(&self, index: ValueId, upper: ValueId) -> Option<AcceptedObligationFactIdentity> {
        let end = self.earlier.partition_point(|row| row.index <= index);
        let mut reads = self
            .active
            .iter()
            .filter(|bound| bound.index == index)
            .chain(
                self.earlier[..end]
                    .iter()
                    .rev()
                    .take_while(|row| row.index == index),
            );
        // Prefer the exact SSA pair when the same length is also a fresh
        // observation for another read. Otherwise use the newest match.
        if let Some(exact) = reads.clone().find(|bound| bound.length == upper) {
            return Some(exact.identity);
        }
        if let Some((position, maximum)) = self.maximum
            && maximum == upper
        {
            return reads
                .find(|bound| bound.position < position)
                .map(|bound| bound.identity);
        }
        let at = self
            .lengths
            .binary_search_by_key(&upper, |row| row.0)
            .ok()?;
        let (_, position, descriptor) = self.lengths[at];
        reads
            .find(|bound| bound.position < position && bound.descriptor == Some(descriptor))
            .map(|bound| bound.identity)
    }

    pub(super) fn observe(
        &mut self,
        machine: MachineId,
        orders: &[SealedIndexOrder],
        preceding: legalized_operations::native_geometry::NativeRows<'a>,
        instruction: legalized_operations::native_geometry::NativeRow<'a>,
    ) -> Option<(ValueId, bool, AcceptedObligationFactIdentity)> {
        use LegalizedScalarInstructionKind as Kind;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        let (index, length, obligation, accepted_fact) = match *instruction.kind() {
            Kind::ByteSequenceRead {
                index,
                length,
                obligation,
                accepted_fact,
                ..
            }
            | Kind::ByteSequenceWrite {
                index,
                length,
                obligation,
                accepted_fact,
                ..
            }
            | Kind::StructuralByteSequenceFieldRead {
                index,
                length,
                obligation,
                accepted_fact,
                ..
            }
            | Kind::ElementViewRead {
                index,
                length,
                obligation,
                accepted_fact,
                ..
            } => (index, length, obligation, accepted_fact),
            Kind::ByteSequenceLength { .. }
            | Kind::Compare { .. }
            | Kind::Constant(_)
            | Kind::BooleanNot { .. }
            | Kind::IntegerWiden { .. } => {
                self.active?;
                if instruction.effect.input != self.effect || !instruction.ownership.is_empty() {
                    self.close();
                    return None;
                }
                self.effect = instruction.effect.output;
                if matches!(*instruction.kind(), Kind::ByteSequenceLength { .. }) {
                    let Some(fresh) = shared_length(instruction) else {
                        self.close();
                        return None;
                    };
                    if let Err(at) = self.lengths.binary_search_by_key(&fresh, |row| row.0) {
                        self.lengths
                            .push((fresh, preceding.len(), instruction.structural()?));
                        self.lengths[at..].rotate_right(1);
                    }
                    return None;
                }
                if let Kind::Constant(semantic_vocabulary::IntegerValue::Unsigned(literal)) =
                    *instruction.kind()
                    && literal == u128::from(u64::MAX)
                {
                    self.maximum = Some((preceding.len(), instruction.result?.value));
                    return None;
                }
                let Kind::Compare {
                    left,
                    right,
                    predicate,
                    operand_type,
                    right_operand_type,
                } = *instruction.kind()
                else {
                    return None;
                };
                let word = super::fixed_integer_word(operand_type)?;
                if operand_type != right_operand_type
                    || word.sign() != semantic_vocabulary::IntegerSign::Unsigned
                    || word.bits() != 64
                    || instruction.result?.scalar_type
                        != semantic_vocabulary::ClosedScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        )
                {
                    return None;
                }
                let (possible, identity) = if let Some(proof) = self.witness(left, right) {
                    (ValueOrder::LESS, proof)
                } else {
                    (ValueOrder::LESS.reversed(), self.witness(right, left)?)
                };
                return Some((
                    instruction.result?.value,
                    possible.decides(ordering(predicate))?,
                    identity,
                ));
            }
            _ => {
                self.close();
                return None;
            }
        };
        let order = SealedIndexOrder {
            machine,
            operation: instruction.operation,
            obligation,
            accepted_fact: accepted_fact.bytes(),
            index,
            length,
        };
        if orders.binary_search(&order).is_err() {
            self.close();
            return None;
        }
        let descriptor = checked_descriptor(preceding, instruction, length);
        let shared_read =
            descriptor.is_some() && matches!(*instruction.kind(), Kind::ByteSequenceRead { .. });
        if let Some(previous) = self.active
            && previous.shared_read
            && shared_read
            && self.effect == instruction.effect.input
        {
            let at = self
                .earlier
                .partition_point(|row| row.index <= previous.index);
            self.earlier.insert(at, previous);
        } else {
            self.close();
        }
        self.active = Some(CheckedBound {
            index,
            length,
            identity: accepted_fact,
            position: preceding.len(),
            descriptor,
            shared_read,
        });
        self.effect = instruction.effect.output;
        None
    }
}

/// Preserve the mathematical predicate alongside the immutable SSA result.
/// Selection may remove that result and its defining comparison entirely.
#[derive(Clone, Copy, Debug)]
pub(super) struct OrderComparison {
    pub(super) result: ValueId,
    pub(super) block_index: usize,
    pub(super) order: ValueOrder,
    pub(super) left: ValueId,
    pub(super) right: ValueId,
}

impl OrderComparison {
    fn outcome(self, range: ValueRange) -> Option<ValueOrder> {
        match (range.min, range.max) {
            (1, 1) => Some(self.order),
            (0, 0) => Some(self.order.negated()),
            _ => None,
        }
    }
}

impl ScopedValueRanges {
    /// The comparison decision belongs only to its definition block. On
    /// other paths use the Boolean guard outcomes already joined by the
    /// interval analysis. A path that disagrees or lacks a guard leaves
    /// no singleton to transport. A sealed witness stays site-local.
    pub(crate) fn block_orders(
        &self,
        machine: MachineId,
        contracts: &ProvedValueRanges,
    ) -> Vec<(usize, ValueId, ValueId, ValueOrder)> {
        let comparisons = &self.boolean_guards.comparisons;
        if comparisons.is_empty() {
            return Vec::new();
        }
        let mut orders = Vec::new();
        let mut record = |block, comparison: OrderComparison, outcome: Option<ValueOrder>| {
            if self.sealed_index_decision(comparison.result).is_some() {
                return;
            }
            let order = contracts
                .comparison_order(machine, comparison.left, comparison.right)
                .unwrap_or(ValueOrder::ANY)
                .intersect(outcome.unwrap_or(ValueOrder::ANY));
            if order != ValueOrder::ANY && order.raw_bits() != 0 {
                orders.push((block, comparison.left, comparison.right, order));
            }
        };
        for &comparison in comparisons {
            let outcome = self
                .def_range(comparison.result)
                .and_then(|range| comparison.outcome(range));
            record(comparison.block_index, comparison, outcome);
        }
        for block in 0..self.block_refinement_offsets.len().saturating_sub(1) {
            for &(result, range) in self.block_refinements(block) {
                if let Ok(index) = comparisons.binary_search_by_key(&result, |row| row.result) {
                    let comparison = comparisons[index];
                    if let Some(order) = comparison.outcome(range) {
                        record(block, comparison, Some(order));
                    }
                }
            }
        }
        orders.sort_unstable_by_key(|row| row.0);
        orders
    }

    /// This decision records the exact evidence used, independently of any
    /// implication the interval or branch analyses could also discover.
    pub(crate) fn sealed_index_decision(
        &self,
        result: ValueId,
    ) -> Option<(bool, AcceptedObligationFactIdentity)> {
        if self.sealed_comparisons.is_empty() {
            return None;
        }
        let position = self
            .sealed_comparisons
            .binary_search_by_key(&result, |entry| entry.0)
            .ok()?;
        let (_, answer, identity) = self.sealed_comparisons[position];
        Some((answer, identity))
    }
}

pub(super) struct ComparisonFacts<'a> {
    pub machine: MachineId,
    pub contracts: Option<&'a ProvedValueRanges>,
    pub guards: &'a GuardComparisons,
    pub incoming_offsets: &'a [u32],
    pub incoming_edges: &'a [(u32, u32)],
    pub outgoing_edges: &'a [OutgoingEdge],
    pub edge_bindings: &'a [(ValueId, ValueId)],
    pub loop_headers: &'a [bool],
    pub entry: u32,
}

pub(super) fn ordering(predicate: LegalizedScalarComparison) -> ValueOrder {
    match predicate {
        LegalizedScalarComparison::Equal => ValueOrder::EQUAL,
        LegalizedScalarComparison::LessThan => ValueOrder::LESS,
        LegalizedScalarComparison::LessOrEqual => ValueOrder::LESS_OR_EQUAL,
    }
}

impl ComparisonFacts<'_> {
    /// Resolve order facts once, independently of the interval fixed point.
    /// Each comparison pays for at most 32 incoming edges and bindings total,
    /// including every arm of a diamond. No quadratic table of pairs is built.
    pub(super) fn decisions(
        &self,
        ranges: &ScopedValueRanges,
        conditions: Vec<(ValueId, ConditionDef)>,
    ) -> Vec<(ValueId, bool)> {
        // Consume the sorted definitions here. Path queries and interval
        // propagation both use the immutable edge comparisons.
        conditions
            .into_iter()
            .filter_map(|(result, definition)| {
                let ConditionDef::Compare {
                    block,
                    predicate,
                    left,
                    right,
                } = definition
                else {
                    return None;
                };
                if let Some((answer, _)) = ranges.sealed_index_decision(result) {
                    return Some((result, answer));
                }
                let mut remaining = 32;
                self.possible_order(block, left, right, &mut remaining)
                    .decides(ordering(predicate))
                    .map(|answer| (result, answer))
            })
            .collect()
    }

    fn possible_order(
        &self,
        block: u32,
        left: ValueId,
        right: ValueId,
        remaining: &mut usize,
    ) -> ValueOrder {
        if left == right {
            return ValueOrder::EQUAL;
        }
        let entry_order = self
            .contracts
            .and_then(|contracts| contracts.comparison_order(self.machine, left, right))
            .unwrap_or(ValueOrder::ANY);
        let block_index = block as usize;
        if block == self.entry || self.loop_headers[block_index] {
            return entry_order;
        }
        if block_index + 1 >= self.incoming_offsets.len() {
            return entry_order;
        }
        let start = self.incoming_offsets[block_index] as usize;
        let end = self.incoming_offsets[block_index + 1] as usize;
        let predecessors = &self.incoming_edges[start..end];
        if predecessors.is_empty() {
            return entry_order;
        }
        let mut arrivals: Option<ValueOrder> = None;
        for &(predecessor, flat_edge) in predecessors {
            let edge = &self.outgoing_edges[flat_edge as usize];
            let bindings =
                &self.edge_bindings[edge.binding_start as usize..edge.binding_end as usize];
            let guard = &edge.guard;
            let Some(budget) = remaining.checked_sub(1 + bindings.len()) else {
                return entry_order;
            };
            *remaining = budget;
            // Bindings are simultaneous. Never follow a second binding from
            // the argument of the first one on the same edge.
            let (source_left, source_right) = if bindings.is_empty() {
                (left, right)
            } else {
                let argument = |parameter| {
                    bindings
                        .iter()
                        .find(|(bound, _)| *bound == parameter)
                        .map_or(parameter, |(_, argument)| *argument)
                };
                (argument(left), argument(right))
            };
            let mut path = self.possible_order(predecessor, source_left, source_right, remaining);
            for comparison in self.guards.get(guard) {
                let order = ordering(comparison.predicate);
                let order = if comparison.expected {
                    order
                } else {
                    order.negated()
                };
                let subjects = (comparison.left, comparison.right);
                if subjects == (source_left, source_right) {
                    path = path.intersect(order);
                } else if subjects == (source_right, source_left) {
                    path = path.intersect(order.reversed());
                }
            }
            let combined = arrivals.map_or(path, |other| other.union(path));
            if combined == ValueOrder::ANY {
                return entry_order;
            }
            arrivals = Some(combined);
        }
        let arrived = arrivals.unwrap_or(ValueOrder::ANY);
        if entry_order == ValueOrder::ANY {
            arrived
        } else {
            entry_order.intersect(arrived)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_back_edge_or_incomplete_search_cannot_prove_a_join_from_one_arm() {
        let left = ValueId::new(1).unwrap();
        let right = ValueId::new(2).unwrap();
        let condition = ValueId::new(3).unwrap();
        let conditions = [(
            condition,
            ConditionDef::Compare {
                block: 0,
                predicate: LegalizedScalarComparison::LessThan,
                left,
                right,
            },
        )];
        let incoming_offsets = [0u32, 0, 2];
        let incoming_edges = [(0u32, 0u32), (0, 1)];
        let mut guards = GuardComparisons::default();
        let outgoing_edges = [
            OutgoingEdge {
                target: 1,
                binding_start: 0,
                binding_end: 0,
                guard: guards.record(condition, true, &conditions),
            },
            OutgoingEdge {
                target: 1,
                binding_start: 0,
                binding_end: 0,
                guard: guards.record(condition, false, &conditions),
            },
        ];
        let mut facts = ComparisonFacts {
            machine: MachineId::new(1).unwrap(),
            contracts: None,
            guards: &guards,
            incoming_offsets: &incoming_offsets,
            incoming_edges: &incoming_edges,
            outgoing_edges: &outgoing_edges,
            edge_bindings: &[],
            loop_headers: &[false, false],
            entry: 0,
        };
        let mut remaining = 1;
        assert_eq!(
            facts.possible_order(1, left, right, &mut remaining),
            ValueOrder::ANY
        );

        // A header's initial entry condition need not hold after a back edge.
        let initial_offsets = [0u32, 0, 1];
        let initial_edges = [(0u32, 0u32)];
        facts.incoming_offsets = &initial_offsets;
        facts.incoming_edges = &initial_edges;
        let mut remaining = 32;
        assert_eq!(
            facts.possible_order(1, left, right, &mut remaining),
            ValueOrder::LESS
        );
        facts.loop_headers = &[false, true];
        assert_eq!(
            facts.possible_order(1, left, right, &mut remaining),
            ValueOrder::ANY
        );
    }
}
