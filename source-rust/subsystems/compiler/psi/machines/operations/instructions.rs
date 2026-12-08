use crate::*;
use semantic_vocabulary::MachineId;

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
        crate::find_by_identity(&self.machines, id, |machine| machine.id)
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
        let mut visited = std::collections::BTreeSet::new();
        let mut pending = vec![entry];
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
            for call in machine.module_invocations() {
                pending.push(call.inputs.callee);
            }
            for call in machine.boundary_invocations() {
                for candidate in &self.interfaces.provider_candidates {
                    if candidate.boundary == call.boundary {
                        pending.push(candidate.candidate);
                    }
                }
            }
            for place in &machine.structural_places {
                if let Some(ty) = place.kind.produced_structural_type()
                    && let Some(structural) =
                        crate::find_by_identity(&self.types.structural_types, ty, |decl| decl.id)
                    && let Some(cleanup) = &structural.nominal_cleanup
                {
                    pending.push(cleanup.cleanup_machine);
                }
            }
            if machine
                .operations()
                .any(|operation| matches!(operation.kind, crate::OperationKind::CallMachine { .. }))
            {
                return self.can_end_the_process();
            }
        }
        false
    }

    pub fn unoptimized_machine_behavior(
        &self,
        id: MachineId,
    ) -> Option<&crate::UnoptimizedMachineBehavior> {
        self.execution
            .unoptimized_behavior
            .iter()
            .find(|body| body.machine == id)
    }
}
