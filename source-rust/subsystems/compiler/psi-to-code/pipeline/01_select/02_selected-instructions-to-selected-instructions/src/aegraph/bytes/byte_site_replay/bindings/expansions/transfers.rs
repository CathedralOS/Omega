// Support for `bindings::expansions`: compares parallel edge assignments on a
// retained leaf edge against ordered register copies in the inlined predecessor.
use super::{Graph, Input, Mapping, Site, scalar_copy};

#[derive(Default)]
pub(super) struct Moves {
    pub(super) sequential: Vec<(usize, usize)>, // Ordered `(source, destination)` `CopyI64` tail
    pub(super) parallel: Vec<(usize, usize)>,   // Simultaneous `(source, destination)` edge copies
}

impl Moves {
    pub(super) fn read(input: &Input, index: usize, body: &[Site], branch: &Site) -> Option<Self> {
        let parallel = input.edge_copies.get(index)?.as_ref()?;
        if !branch.reads.is_empty() || !branch.writes.is_empty() {
            return None;
        }
        let first = body
            .iter()
            .position(|row| row.kind.as_ref() == "CopyI64")
            .unwrap_or(body.len());
        let sequential = body[first..]
            .iter()
            .map(scalar_copy)
            .collect::<Option<Vec<_>>>()?;
        Some(Self {
            sequential,
            parallel: parallel.clone(),
        })
    }
    fn empty(&self) -> bool {
        self.sequential.is_empty() && self.parallel.is_empty()
    }
}

// Resolve each read at the point of the copy so a later overwrite cannot
// change a value already saved into a transfer-local temporary (`scratch`).
#[derive(Default)]
struct State {
    scratch: Vec<(usize, usize)>, // Unmapped private temporaries `(temp_reg, original_source)`
    writes: Vec<(usize, usize)>,  // Final mapped destinations `(dest_reg, original_source)`
}
impl State {
    fn read(&mut self, register: usize, mapped: &[Option<usize>]) -> Option<usize> {
        if let Some(index) = self
            .scratch
            .iter()
            .position(|&(destination, _)| destination == register)
        {
            return Some(self.scratch.swap_remove(index).1);
        }
        mapped[register]?;
        Some(
            self.writes
                .iter()
                .find(|&&(destination, _)| destination == register)
                .map_or(register, |&(_, source)| source),
        )
    }
    fn write(&mut self, destination: usize, source: usize) -> Option<()> {
        if self.writes.iter().any(|&(prior, _)| prior == destination) {
            return None;
        }
        self.writes.push((destination, source));
        Some(())
    }
}

impl Graph {
    fn resolve(
        &self,
        moves: &Moves,
        mapped: &[Option<usize>],
        reference: bool,
    ) -> Option<Vec<(usize, usize)>> {
        let mut state = State::default();
        for &(source, destination) in &moves.sequential {
            let value = state.read(source, mapped)?;
            if mapped[destination].is_some() {
                if reference {
                    return None;
                }
                state.write(destination, value)?;
            } else {
                if !self.private[destination]
                    || self.registers[source] != self.registers[destination]
                {
                    return None;
                }
                state.scratch.push((destination, value));
            }
        }
        // Read every argument in the predecessor state, even for swaps.
        if !reference && !moves.parallel.is_empty() {
            return None;
        }
        let assignments = moves
            .parallel
            .iter()
            .map(|&(source, destination)| {
                mapped[destination]?;
                Some((destination, state.read(source, mapped)?))
            })
            .collect::<Option<Vec<_>>>()?;
        for (destination, value) in assignments {
            state.write(destination, value)?;
        }
        state.scratch.is_empty().then_some(state.writes)
    }

    pub(super) fn compare_moves(
        &self,
        candidate: &Graph,
        blocks: &Mapping,
        registers: &Mapping,
    ) -> Option<usize> {
        let mut count = 0;
        for (index, &matched) in blocks.forward.iter().enumerate() {
            let Some(copy) = matched else {
                continue;
            };
            let original = &self.blocks[index];
            if original.next == [None, None] {
                continue;
            }
            let mut left = original.moves.as_ref()?;
            let right = candidate.blocks[copy].moves.as_ref()?;
            // Accept one contracted jump containing the leaf's moves.
            // Every other successor must be a paired computation block.
            for (source, target) in original.next.iter().zip(candidate.blocks[copy].next) {
                let Some(mut source) = *source else {
                    continue;
                };
                if blocks.forward[source].is_none() {
                    if original.next[1].is_some() || !left.empty() {
                        return None;
                    }
                    let jump = &self.blocks[source];
                    let [Some(next), None] = jump.next else {
                        return None;
                    };
                    if !jump.rows.is_empty() {
                        return None;
                    }
                    left = jump.moves.as_ref()?;
                    source = next;
                }
                if blocks.forward[source]? != target? {
                    return None;
                }
            }
            if original.next[1].is_some() && (!left.empty() || !right.empty()) {
                return None;
            }
            let expected = self.resolve(left, &registers.forward, true)?;
            let observed = candidate.resolve(right, &registers.reverse, false)?;
            if expected.len() != observed.len() {
                return None;
            }
            for (destination, source) in expected {
                if !observed
                    .contains(&(registers.forward[destination]?, registers.forward[source]?))
                {
                    return None;
                }
                count += 1;
            }
        }
        Some(count)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn simultaneous_swap_requires_the_old_value_and_private_storage() {
        let mut graph = Graph {
            pointers: vec![],
            formals: vec![],
            entry: 0,
            registers: vec!["word".into(); 3],
            private: vec![false, false, true],
            blocks: vec![],
        };
        let mapped = [Some(0), Some(1), None];
        let edge = Moves {
            parallel: vec![(1, 0), (0, 1)],
            ..Moves::default()
        };
        let swap = Moves {
            sequential: vec![(0, 2), (1, 0), (2, 1)],
            ..Moves::default()
        };
        let expected = graph.resolve(&edge, &mapped, true).unwrap();
        assert_eq!(expected, [(0, 1), (1, 0)]);
        assert_eq!(graph.resolve(&swap, &mapped, false).unwrap(), expected);
        let clobbered = Moves {
            sequential: vec![(1, 0), (0, 1)],
            ..Moves::default()
        };
        assert_ne!(graph.resolve(&clobbered, &mapped, false).unwrap(), expected);
        for sequential in [vec![(0, 2)], vec![(2, 1)], vec![(1, 0), (1, 0)]] {
            assert!(
                graph
                    .resolve(
                        &Moves {
                            sequential,
                            ..Moves::default()
                        },
                        &mapped,
                        false
                    )
                    .is_none()
            );
        }
        graph.private[2] = false;
        assert!(graph.resolve(&swap, &mapped, false).is_none());
    }
}
