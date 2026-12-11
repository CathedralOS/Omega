use super::*;

impl DescriptorAnalysis<'_> {
    pub fn call_origins(
        &mut self,
        identity: MachineId,
        result: PlaceId,
    ) -> Option<Vec<DescriptorCallOrigin>> {
        self.try_call_origins(identity, result).ok()
    }

    pub fn try_call_origins(
        &mut self,
        identity: MachineId,
        result: PlaceId,
    ) -> Result<Vec<DescriptorCallOrigin>, &'static str> {
        self.replay
            .prepare_states_checked(identity)
            .map_err(|error| match error {
                DescriptorGraphError::IncompleteMachine {
                    detail: Some(detail),
                    ..
                } => detail,
                _ => "caller descriptor snapshots could not be reconstructed",
            })?;
        let machine = self
            .replay
            .machine(identity)
            .ok_or("caller descriptor graph is absent")?;
        let mut calls = machine.known_invocations().filter(|(_, call)| {
            call.result
                .as_ref()
                .is_some_and(|location| *location == DescriptorLocation::whole(result))
        });
        let (position, call) = calls
            .next()
            .ok_or("descriptor result has no producing call")?;
        if calls.next().is_some() {
            return Err("descriptor result has multiple producing calls");
        }
        if call.argument_contents.iter().any(Option::is_none) {
            return Err("descriptor call has an unresolved argument contents coordinate");
        }
        let before = self
            .replay
            .invocation_state(identity, *position, call.owner)
            .ok_or("descriptor call has no reachable pre-call snapshot")?;
        let summary = self
            .replay
            .cached_invocation_summary(call)
            .ok_or("callee descriptor summary could not be reconstructed")?;
        let summary = self.replay.result_for_arguments(identity, call, summary, 0);
        if self.replay.follows_current_returns
            && matches!(call.target, DescriptorInvocationTarget::Machine(_))
            && summary.result.is_unobserved()
        {
            // The call has no result value on a normal continuation.
            return Ok(Vec::new());
        }
        if !summary.result.unknown().is_empty() {
            return Err("callee descriptor result has no established origin");
        }
        let mut origins = super::super::engine::OriginSet::new();
        for slot in summary
            .result
            .slots()
            .ok_or("callee has no normal descriptor result summary")?
        {
            for origin in &slot.origins {
                origins.extend(
                    self.replay
                        .substitute_result(machine, before, call, origin)
                        .ok_or("descriptor result origin could not be substituted at the call")?,
                );
            }
        }
        self.replay
            .resolved(machine, origins)
            .ok_or("descriptor result backing union could not be resolved")
    }
}
