// Support module adding module-wide block/operation iterators and process-exit reachability queries on `Psi`.

use crate::*;
use semantic_vocabulary::MachineId;

const DENSE_MACHINE_LIMIT: usize = 65_536;

#[derive(Default)]
struct DenseMachineSet {
    dense: Vec<bool>, // Direct-indexed bitmap for 1-based `MachineId`s below `DENSE_MACHINE_LIMIT`.
    sparse: Vec<MachineId>, // Strictly increasing sorted fallback for high/sparse `MachineId`s.
}

impl DenseMachineSet {
    fn insert(&mut self, id: MachineId) -> bool {
        let raw = id.get() - 1;
        if raw < DENSE_MACHINE_LIMIT as u64 {
            let index = raw as usize;
            if index >= self.dense.len() {
                self.dense.resize(index + 1, false);
            }
            if self.dense[index] {
                return false;
            }
            self.dense[index] = true;
            true
        } else if let Some(&last) = self.sparse.last() {
            if id > last {
                self.sparse.push(id);
                true
            } else if id == last {
                false
            } else {
                let first = self.sparse[0];
                match id.cmp(&first) {
                    std::cmp::Ordering::Less => {
                        self.sparse.push(id);
                        self.sparse.rotate_right(1);
                        true
                    }
                    std::cmp::Ordering::Equal => false,
                    std::cmp::Ordering::Greater => {
                        let last_index = self.sparse.len() - 1;
                        if last_index <= 1 {
                            self.sparse.push(id);
                            self.sparse[1..].rotate_right(1);
                            true
                        } else {
                            match self.sparse[1..last_index].binary_search(&id) {
                                Ok(_) => false,
                                Err(offset) => {
                                    self.sparse.push(id);
                                    self.sparse[1 + offset..].rotate_right(1);
                                    true
                                }
                            }
                        }
                    }
                }
            }
        } else {
            self.sparse.push(id);
            true
        }
    }

    fn contains(&self, id: MachineId) -> bool {
        let raw = id.get() - 1;
        if raw < DENSE_MACHINE_LIMIT as u64 {
            self.dense.get(raw as usize).copied().unwrap_or(false)
        } else {
            let Some(&first) = self.sparse.first() else {
                return false;
            };
            if id < first {
                return false;
            }
            if id == first {
                return true;
            }
            let last_index = self.sparse.len() - 1;
            let last = self.sparse[last_index];
            if id > last {
                return false;
            }
            if id == last {
                return true;
            }
            if last_index <= 1 {
                return false;
            }
            self.sparse[1..last_index].binary_search(&id).is_ok()
        }
    }
}

impl Psi {
    pub fn blocks(&self) -> impl Iterator<Item = &Block> + '_ {
        self.machines.iter().flat_map(|machine| &machine.blocks)
    }

    pub fn operations(&self) -> impl Iterator<Item = &Operation> + '_ {
        self.machines
            .iter()
            .flat_map(|machine| machine.operations())
    }

    pub fn machine(&self, id: MachineId) -> Option<&TerminalMachine> {
        self.machine_position(id).map(|slot| &self.machines[slot])
    }

    /// Use the catalog slot for machine-indexed scratch, even for sparse IDs.
    pub fn machine_position(&self, id: MachineId) -> Option<usize> {
        crate::position_by_identity(&self.machines, id, |machine| machine.id)
    }

    /// Whether any block can end the whole process (`ProcessExit`) instead of
    /// returning to its caller. A native host sees such an end only as an exit
    /// status, which a normal return can also produce.
    pub fn can_end_the_process(&self) -> bool {
        self.blocks().any(|block| {
            matches!(
                block.terminator,
                crate::Terminator::ExternalCompletion { .. }
            )
        })
    }

    /// Conservative reachability check for `can_end_the_process()` rooted at
    /// one entry machine so sibling entries in a shared cohort do not widen it.
    pub fn can_end_the_process_from(&self, entry: MachineId) -> bool {
        let mut visited = DenseMachineSet::default();
        let mut pending = vec![entry];
        let provider_candidates = &self.interfaces.provider_candidates;
        let has_providers = !provider_candidates.is_empty();
        let sorted_providers = if provider_candidates.len() > 16 {
            let mut pairs: Vec<_> = provider_candidates
                .iter()
                .map(|row| (row.boundary, row.candidate))
                .collect();
            if !pairs.is_sorted_by_key(|&(boundary, _)| boundary) {
                pairs.sort_unstable_by_key(|&(boundary, _)| boundary);
            }
            Some(pairs)
        } else {
            None
        };
        let has_structural_types = !self.types.structural_types.is_empty();
        while let Some(id) = pending.pop() {
            if !visited.insert(id) {
                continue;
            }
            let Some(machine) = self.machine(id) else {
                continue;
            };
            if machine.blocks.iter().any(|block| {
                matches!(
                    block.terminator,
                    crate::Terminator::ExternalCompletion { .. }
                )
            }) {
                return true;
            }
            if machine
                .operations()
                .any(|operation| matches!(operation.kind, crate::OperationKind::CallMachine { .. }))
            {
                // Computed machine calls have no static callee set here, so we
                // fall back conservatively to the whole-module scan.
                return self.can_end_the_process();
            }
            for call in machine.module_invocations() {
                if !visited.contains(call.inputs.callee) {
                    pending.push(call.inputs.callee);
                }
            }
            if has_providers {
                for call in machine.boundary_invocations() {
                    if let Some(pairs) = &sorted_providers {
                        let first_boundary = pairs[0].0;
                        let last_boundary = pairs[pairs.len() - 1].0;
                        if call.boundary < first_boundary || call.boundary > last_boundary {
                            continue;
                        }
                        let start = if call.boundary == first_boundary {
                            0
                        } else if pairs.len() == 2 {
                            1
                        } else {
                            1 + pairs[1..]
                                .partition_point(|&(boundary, _)| boundary < call.boundary)
                        };
                        for &(boundary, candidate) in &pairs[start..] {
                            if boundary != call.boundary {
                                break;
                            }
                            if !visited.contains(candidate) {
                                pending.push(candidate);
                            }
                        }
                    } else {
                        for candidate in provider_candidates {
                            if candidate.boundary == call.boundary
                                && !visited.contains(candidate.candidate)
                            {
                                pending.push(candidate.candidate);
                            }
                        }
                    }
                }
            }
            if has_structural_types {
                for place in &machine.structural_places {
                    if let Some(ty) = place.kind.produced_structural_type()
                        && let Some(structural) =
                            crate::find_by_identity(&self.types.structural_types, ty, |decl| {
                                decl.id
                            })
                        && let Some(cleanup_machine) = structural
                            .nominal_cleanup
                            .as_ref()
                            .and_then(|cleanup| cleanup.cleanup_machine)
                        && !visited.contains(cleanup_machine)
                    {
                        pending.push(cleanup_machine);
                    }
                }
            }
        }
        false
    }

    pub fn unoptimized_machine_behavior(
        &self,
        id: MachineId,
    ) -> Option<&crate::UnoptimizedMachineBehavior> {
        crate::find_by_identity(&self.execution.unoptimized_behavior, id, |body| {
            body.machine
        })
    }
}
