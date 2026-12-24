// Compares initial scalar literal assignments feeding an inlined loop header against the
// reference leaf machine's ABI prologue and parallel entry moves in `expansions`.
use super::{Graph, Mapping};
use std::sync::Arc;

pub(in crate::aegraph::byte_site_replay) struct Initial {
    pub(in crate::aegraph::byte_site_replay) formal: Arc<str>, // Reference leaf's ABI formal register descriptor.
    pub(in crate::aegraph::byte_site_replay) parameter: Arc<str>, // Reference leaf's loop-header parameter descriptor.
    pub(in crate::aegraph::byte_site_replay) literal: Arc<str>, // Caller's local materialization register descriptor.
    pub(in crate::aegraph::byte_site_replay) value: u128, // Unsigned constant value materialized for the loop entry.
}

impl Graph {
    // Follow ordered copies from actual ABI inputs until the single
    // parallel assignment that feeds the first conditional block.
    fn inputs(&self, header: usize) -> Option<Vec<(usize, usize)>> {
        let mut origins = self
            .formals
            .iter()
            .enumerate()
            .map(|(index, formal)| formal.then_some(index))
            .collect::<Vec<_>>();
        let mut current = self.entry;
        for _ in &self.blocks {
            let block = &self.blocks[current];
            let [Some(next), None] = block.next else {
                return None;
            };
            let moves = block.moves.as_ref()?;
            for row in &block.rows {
                for &destination in &row.writes {
                    origins[destination] = None;
                }
            }
            for &(source, destination) in &moves.sequential {
                let origin = origins[source];
                if origin.is_some()
                    && (self.registers[source] != self.registers[destination]
                        || !self.private[destination])
                {
                    return None;
                }
                origins[destination] = origin;
            }
            if next == header {
                return moves
                    .parallel
                    .iter()
                    .map(|&(source, destination)| Some((origins[source]?, destination)))
                    .collect();
            }
            if !moves.parallel.is_empty() {
                return None;
            }
            current = next;
        }
        None
    }

    pub(super) fn initial_values(
        &self,
        candidate: &Graph,
        registers: &Mapping,
        header: usize,
        setup: usize,
        expected: &[Initial],
    ) -> Option<()> {
        let inputs = self.inputs(header)?;
        if inputs.len() != expected.len() {
            return None;
        }
        let block = &candidate.blocks[setup];
        let moves = block.moves.as_ref()?;
        if !moves.parallel.is_empty() {
            return None;
        }
        for ((source, destination), argument) in inputs.into_iter().zip(expected) {
            if self.registers[source] != argument.formal
                || self.registers[destination] != argument.parameter
            {
                return None;
            }
            let target = registers.forward[destination]?;
            if block.rows.iter().any(|row| row.writes.contains(&target)) {
                return None;
            }
            let mut writers = moves
                .sequential
                .iter()
                .filter(|(_, output)| *output == target);
            let &(literal, _) = writers.next()?;
            if writers.next().is_some()
                || moves
                    .sequential
                    .iter()
                    .any(|(_, output)| *output == literal)
            {
                return None;
            }
            // Require a local materialization tied to one of the sealed
            // actuals. Sharing is valid only for identical unsigned bits.
            let mut definitions = block
                .rows
                .iter()
                .filter(|row| row.writes.contains(&literal));
            let row = definitions.next()?;
            if definitions.next().is_some()
                || row.writes != [literal]
                || !row.reads.is_empty()
                || row.kind.as_ref()
                    != format!("MaterializeI64{{value:Unsigned({})}}", argument.value)
                || !expected.iter().any(|other| {
                    other.value == argument.value && other.literal == candidate.registers[literal]
                })
            {
                return None;
            }
        }
        Some(())
    }
}
