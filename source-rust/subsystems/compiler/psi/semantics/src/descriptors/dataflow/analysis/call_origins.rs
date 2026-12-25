// Resolves transitive call-result backing origins for a producing invocation, filtering to returned view slots when `follows_current_returns` is set.

use super::*;

impl DescriptorAnalysis<'_> {
    pub fn try_call_origins(
        &mut self,
        identity: MachineId,
        result: PlaceId,
    ) -> Result<Vec<DescriptorCallOrigin>, &'static str> {
        self.dataflow
            .prepare_states_checked(identity)
            .map_err(|error| match error {
                DescriptorGraphError::IncompleteMachine {
                    detail: Some(detail),
                    ..
                } => detail,
                _ => "caller descriptor snapshots could not be reconstructed",
            })?;
        let (position, call) = {
            let machine = self
                .dataflow
                .machine(identity)
                .ok_or("caller descriptor graph is absent")?;
            if machine.calls.len() > 8 {
                let entries = self.result_calls.get_or_build(identity, machine);
                let found = entries
                    .binary_search_by_key(&result, |&(place, _)| place)
                    .ok()
                    .map(|entry_index| entries[entry_index].1)
                    .ok_or("descriptor result has no producing call")?
                    .ok_or("descriptor result has multiple producing calls")?;
                let calls = machine
                    .calls
                    .get(&found.0)
                    .and_then(Option::as_ref)
                    .ok_or("descriptor result has no producing call")?;
                (found.0, &calls[found.1])
            } else {
                let mut calls = machine.known_invocations().filter(|(_, call)| {
                    call.result
                        .as_ref()
                        .is_some_and(|location| location.root == result && location.path.is_empty())
                });
                let (position, call) = calls
                    .next()
                    .ok_or("descriptor result has no producing call")?;
                if calls.next().is_some() {
                    return Err("descriptor result has multiple producing calls");
                }
                (*position, call)
            }
        };
        let machine = self
            .dataflow
            .machine(identity)
            .ok_or("caller descriptor graph is absent")?;
        if call.argument_contents.iter().any(Option::is_none) {
            return Err("descriptor call has an unresolved argument contents coordinate");
        }
        let before = self
            .dataflow
            .invocation_state(identity, position, call.owner)
            .ok_or("descriptor call has no reachable pre-call snapshot")?;
        let summary = self
            .dataflow
            .cached_invocation_summary(call)
            .ok_or("callee descriptor summary could not be reconstructed")?;
        let summary = self
            .dataflow
            .result_for_arguments(identity, call, summary, 0);
        if self.dataflow.follows_current_returns
            && matches!(call.target, DescriptorInvocationTarget::Machine(_))
            && summary.result.is_unobserved()
        {
            // The call has no result value on a normal continuation.
            return Ok(Vec::new());
        }
        // Native consumers need just the views in the returned value.
        // Other reference slots participate in deriving their backing,
        // but are not additional backing alternatives for those views.
        let views = if self.dataflow.follows_current_returns {
            let result_type = *machine
                .place_types
                .get(&result)
                .ok_or("descriptor result has no declared type")?;
            Some(
                DescriptorSlotKind::Views
                    .owned_inventory_template_indexed(&self.dataflow.type_index, result_type)
                    .ok_or("descriptor result view inventory is unresolved")?,
            )
        } else {
            None
        };
        let requested = |path: &[DescriptorPathSegment]| {
            !views.is_some_and(|inventory| {
                !(path.is_empty()
                    && inventory
                        .sorted_slot_indices
                        .first()
                        .is_some_and(|&index| inventory.slots[index as usize].is_empty()))
                    && inventory
                        .sorted_slot_indices
                        .binary_search_by(|&index| {
                            inventory.slots[index as usize].as_slice().cmp(path)
                        })
                        .is_err()
            })
        };
        if summary.result.unknown().iter().any(|path| requested(path)) {
            return Err("callee descriptor result has no established origin");
        }
        let mut origins = super::super::engine::OriginSet::new();
        for slot in summary
            .result
            .slots()
            .ok_or("callee has no normal descriptor result summary")?
        {
            if !requested(&slot.path) {
                continue;
            }
            for origin in &slot.origins {
                origins.extend(
                    self.dataflow
                        .substitute_result(machine, before, call, origin)
                        .ok_or("descriptor result origin could not be substituted at the call")?,
                );
            }
        }
        self.dataflow
            .resolved(machine, origins)
            .ok_or("descriptor result backing union could not be resolved")
    }
}
