// Fast-path `empty_interface_summary` check that skips full CFG fixed-point solving
// for unit-returning machines whose transitive call graph writes no tracked storage.

use super::engine::{
    DescriptorDataflow, EffectObservations, ResultObservations, StorageFrame, Summary,
};
use super::*;

// Mark callees on discovery so cycles and converging calls share one pending
// entry. A single pending identity covers a straight call chain.
struct CalleeWorklist {
    root: MachineId, // Entry machine being checked; ignored on discovery so self-recursion does not re-queue.
    next: Option<MachineId>, // Inline head slot so straight call chains avoid touching `remaining`.
    remaining: Vec<MachineId>, // Overflow stack for fan-out calls beyond a single pending callee.
    inline: [u64; 4], // Dense visited bitset covering `MachineId` values 0..256 without heap allocation.
    // Store only occupied words beyond the inline range, even for sparse IDs.
    sparse: Vec<(u64, u64)>, // Sorted `(word_index, bitmask)` pairs for `MachineId >= 256`.
}

impl CalleeWorklist {
    fn new(root: MachineId) -> Self {
        Self {
            root,
            next: None,
            remaining: Vec::new(),
            inline: [0; 4],
            sparse: Vec::new(),
        }
    }

    fn schedule(&mut self, callee: MachineId) {
        if callee == self.root {
            return;
        }
        let word = callee.get() / 64;
        let mask = 1u64 << (callee.get() % 64);
        let visited = if word < self.inline.len() as u64 {
            &mut self.inline[word as usize]
        } else {
            let index = match self.sparse.binary_search_by_key(&word, |&(key, _)| key) {
                Ok(index) => index,
                Err(index) => {
                    self.sparse.insert(index, (word, 0));
                    index
                }
            };
            &mut self.sparse[index].1
        };
        if *visited & mask == 0 {
            *visited |= mask;
            if let Some(previous) = self.next.replace(callee) {
                self.remaining.push(previous);
            }
        }
    }

    fn pop(&mut self) -> Option<MachineId> {
        let next = self.next.take()?;
        self.next = self.remaining.pop();
        Some(next)
    }
}

impl DescriptorDataflow<'_> {
    fn check_empty_interface_body(
        &self,
        body: &DescriptorMachine,
        callees: &mut CalleeWorklist,
    ) -> Option<()> {
        if !body.unresolved_contents_writes.is_empty() {
            return None;
        }
        self.validate_graph_cached(body)?;
        for (_, call) in body.known_invocations() {
            if call.argument_contents.iter().any(Option::is_none) {
                return None;
            }
            match &call.target {
                DescriptorInvocationTarget::Machine(callee) => callees.schedule(*callee),
                DescriptorInvocationTarget::PrepareWorker { .. } => {}
                DescriptorInvocationTarget::Provider {
                    invalidates_contents: true,
                    ..
                }
                | DescriptorInvocationTarget::Public {
                    invalidates_contents: true,
                    ..
                } => return None,
                DescriptorInvocationTarget::Provider { .. } => {}
                DescriptorInvocationTarget::Public {
                    effects_machine,
                    realizations,
                    ..
                } => {
                    for &callee in effects_machine.iter().chain(realizations) {
                        callees.schedule(callee);
                    }
                }
            }
        }
        Some(())
    }

    pub(crate) fn empty_interface_summary(&self, machine: &DescriptorMachine) -> Option<Summary> {
        if machine.returns.is_some() {
            return None;
        }
        for row in &machine.places {
            let DescriptorDefinition::Parameter {
                structural_type,
                access,
                ..
            } = row.definition
            else {
                continue;
            };
            // A single writable path, known or unknown, rules out this shortcut.
            self.slot_kind.visit_writable_paths_indexed(
                &self.type_index,
                structural_type,
                access,
                |_, _| None,
            )?;
            if self.slot_kind.may_write_indirect_contents_indexed(
                &self.type_index,
                structural_type,
                &StructuralArgument {
                    place: row.place,
                    path: terminal_psi::ThinList::new(),
                    access,
                },
            ) {
                return None;
            }
        }

        let shared = self.shared.filter(|_| {
            self.slot_kind == DescriptorSlotKind::BorrowedStorage
                && !self.follows_current_returns
                && self.precomputed.is_none()
        });
        let precomputed_status = self.precomputed_empty_interface.filter(|_| {
            self.slot_kind == DescriptorSlotKind::BorrowedStorage && !self.follows_current_returns
        });
        let load_status = |id: MachineId| -> Option<bool> {
            if let Some(shared) = shared {
                return shared.empty_interface_body_status(id);
            }
            let table = precomputed_status?;
            let slot = table.get(usize::try_from(id.get()).ok()?)?;
            match slot.load(std::sync::atomic::Ordering::Relaxed) {
                1 => Some(true),
                2 => Some(false),
                _ => None,
            }
        };
        let store_status = |id: MachineId, clean: bool| {
            if let Some(shared) = shared {
                shared.record_empty_interface_body_status(id, clean);
            } else if let Some(table) = precomputed_status
                && let Ok(index) = usize::try_from(id.get())
                && let Some(slot) = table.get(index)
            {
                slot.store(
                    if clean { 1 } else { 2 },
                    std::sync::atomic::Ordering::Relaxed,
                );
            }
        };
        let track_status = shared.is_some() || precomputed_status.is_some();

        if let Some(clean) = load_status(machine.id) {
            if !clean {
                return None;
            }
            return Some(Summary {
                result: ResultObservations::Observed {
                    slots: None,
                    contents: Vec::new(),
                    unknown: Vec::new(),
                },
                result_cases: Default::default(),
                effects: EffectObservations::Observed(Vec::new()),
                invalidates_contents: false,
                storage_frame: StorageFrame::default(),
            });
        }

        let mut callees = CalleeWorklist::new(machine.id);
        let mut visited_bodies = Vec::new();
        if self
            .check_empty_interface_body(machine, &mut callees)
            .is_none()
        {
            store_status(machine.id, false);
            return None;
        }
        if track_status {
            visited_bodies.push(machine.id);
        }
        while let Some(identity) = callees.pop() {
            let known = self
                .precomputed
                .and_then(|table| table.get(identity.get() as usize))
                .and_then(|slot| slot.get())
                .and_then(|entry| entry.as_deref())
                .or_else(|| {
                    self.summaries
                        .get(&identity)
                        .and_then(|entry| entry.as_deref())
                })
                .or_else(|| {
                    shared
                        .and_then(|table| table.get(identity))
                        .map(|published| published.summary.as_ref())
                });
            if let Some(summary) = known {
                if summary.invalidates_contents {
                    store_status(machine.id, false);
                    return None;
                }
            } else if let Some(clean) = load_status(identity) {
                if !clean {
                    store_status(machine.id, false);
                    return None;
                }
            } else {
                let Some(body) = self.machine(identity) else {
                    store_status(machine.id, false);
                    return None;
                };
                if self
                    .check_empty_interface_body(body, &mut callees)
                    .is_none()
                {
                    store_status(machine.id, false);
                    return None;
                }
                if track_status {
                    visited_bodies.push(identity);
                }
            }
        }
        if track_status {
            for visited in visited_bodies {
                store_status(visited, true);
            }
        }
        Some(Summary {
            result: ResultObservations::Observed {
                slots: None,
                contents: Vec::new(),
                unknown: Vec::new(),
            },
            result_cases: Default::default(),
            effects: EffectObservations::Observed(Vec::new()),
            invalidates_contents: false,
            storage_frame: StorageFrame::default(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::CalleeWorklist;
    use semantic_vocabulary::MachineId;

    #[test]
    fn callee_worklist_schedules_each_identity_once_across_word_boundaries() {
        let root = MachineId::new(1_000_000).unwrap();
        let mut callees = CalleeWorklist::new(root);
        let identities = [1, 63, 64, 255, 256, 257, 4096, 4095, 511, 512, u64::MAX]
            .map(|raw| MachineId::new(raw).unwrap());
        callees.schedule(root);
        for identity in identities {
            callees.schedule(identity);
            callees.schedule(identity);
        }
        for identity in identities.into_iter().rev() {
            assert_eq!(callees.pop(), Some(identity));
            callees.schedule(identity);
            callees.schedule(root);
        }
        assert_eq!(callees.pop(), None);
    }
}
