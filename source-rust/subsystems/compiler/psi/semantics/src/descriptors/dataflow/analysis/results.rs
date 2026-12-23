// Queries callee result slots, local return backing, forwarded origins, stored-effect destinations, and descriptor-storage preservation.

use super::*;

impl<'a> DescriptorAnalysis<'a> {
    pub fn result_slots(&mut self, identity: MachineId) -> Option<Vec<DescriptorResultSlot>> {
        self.dataflow
            .summary(identity, 0)?
            .result
            .slots_without_contents()
            .cloned()
    }

    /// Keep a failed storage analysis available to callers that report
    /// why a result's origins could not be reconstructed.
    pub fn preparation_error(&self, identity: MachineId) -> Option<DescriptorGraphError> {
        match self.dataflow.snapshots.get(&identity)? {
            super::super::engine::PreparedStateCache::Failed(error) => Some(*error),
            _ => None,
        }
    }

    /// Describe a failed result using only the completed normal exits of
    /// this machine. Unknown descriptors cannot establish a lifetime violation.
    pub fn local_return_backing(&self, identity: MachineId) -> LocalReturnBacking {
        let Some(machine) = self.dataflow.machine(identity) else {
            return LocalReturnBacking::Unobserved;
        };
        let Some(returns) = &machine.returns else {
            return LocalReturnBacking::Unobserved;
        };
        let Some(states) = self
            .dataflow
            .snapshots
            .get(&identity)
            .and_then(|entry| entry.ready())
        else {
            return LocalReturnBacking::Unobserved;
        };
        let local = |origin: &Origin| {
            let root = match origin {
                Origin::Storage(location) => location.root,
                Origin::Backing(DescriptorCallOrigin::Argument { source, projection })
                    if projection.is_native_enclosing_storage() =>
                {
                    *source
                }
                _ => return false,
            };
            matches!(
                machine.place_definition(root),
                Some(DescriptorDefinition::Local)
            )
        };
        let mut any_local = false;
        let mut every_return = !returns.is_empty();
        for (position, result) in returns {
            let mut definite_slot = false;
            if let Some(state) = states.normal_exits.get(position)
                && let Some(ty) = machine.place_types.get(&result.root)
                && let Some(slots) = self.dataflow.slot_kind.slots_indexed(
                    &self.dataflow.type_index,
                    result.root,
                    *ty,
                )
            {
                for slot in slots.iter() {
                    if let Some(origins) = self.dataflow.read(machine, state, slot) {
                        any_local |= origins.iter().any(&local);
                        definite_slot |= !origins.is_empty() && origins.iter().all(&local);
                    }
                }
            }
            every_return &= definite_slot;
        }
        if every_return {
            LocalReturnBacking::EveryReturn
        } else if any_local {
            LocalReturnBacking::Alternative
        } else {
            LocalReturnBacking::Unobserved
        }
    }

    /// The exact backing of this descriptor after this return's cleanup.
    pub(crate) fn returned_origins(
        &mut self,
        identity: MachineId,
        at: DescriptorPosition,
        location: &DescriptorLocation,
    ) -> Option<Vec<DescriptorStoredOrigin>> {
        self.dataflow.prepare_states(identity)?;
        let machine = self.dataflow.machine(identity)?;
        let state = self
            .dataflow
            .snapshots
            .get(&identity)?
            .ready()?
            .normal_exits
            .get(&at)?;
        self.dataflow
            .read(machine, state, location)?
            .iter()
            .map(|origin| self.dataflow.exported(machine, origin))
            .collect()
    }

    /// Pair each lender of a callee result with the caller origins obtained by
    /// substituting that lender alone at this call.
    pub(crate) fn forwarded_origins(
        &mut self,
        caller: MachineId,
        at: DescriptorPosition,
        field: &[DescriptorPathSegment],
    ) -> Option<Vec<(DescriptorStoredOrigin, Vec<DescriptorStoredOrigin>)>> {
        self.dataflow.prepare_states(caller)?;
        let row = self.dataflow.machine(caller)?;
        let call = row.direct_call(at)?;
        let summary = self.dataflow.summary(call.callee()?, 0)?;
        let summary = self.dataflow.result_for_arguments(caller, call, summary, 0);
        let slots = summary.result.slots()?;
        let origins = DescriptorResultSlot::matching(slots, field)?.origins_at(field)?;
        let state = self.dataflow.invocation_state(caller, at, call.owner)?;
        origins
            .into_iter()
            .map(|formal| {
                let actuals = self.dataflow.substitute(row, state, call, formal)?;
                Some((
                    formal.clone(),
                    actuals
                        .iter()
                        .map(|origin| self.dataflow.exported(row, origin))
                        .collect::<Option<_>>()?,
                ))
            })
            .collect()
    }

    /// True when complete analysis of `identity` succeeded and observed no normal exit.
    pub fn has_no_normal_body_observation(&mut self, identity: MachineId) -> bool {
        self.dataflow
            .summary(identity, 0)
            .is_some_and(|summary| summary.result.is_unobserved())
    }

    pub fn result_contents(
        &mut self,
        module: &terminal_psi::TerminalModule,
        identity: MachineId,
    ) -> Option<DescriptorResultContents> {
        let summary = self.dataflow.summary(identity, 0)?;
        let super::super::engine::ResultObservations::Observed {
            slots,
            contents,
            unknown,
        } = &summary.result
        else {
            return None;
        };
        let slots = slots.clone()?;
        let package_referents = crate::packages::returned_referents(
            module,
            identity,
            self.dataflow.machines,
            self,
            &slots,
        );
        Some(DescriptorResultContents {
            slots,
            package_referents,
            unknown_contents: contents.clone(),
            unresolved_slots: unknown.clone(),
            case_facts: summary.result_cases.clone(),
        })
    }

    /// Read possible lenders at this invocation after substituting its known
    /// Boolean arguments. The machine header still describes every caller.
    pub(crate) fn result_slots_at_call(
        &mut self,
        caller: MachineId,
        at: DescriptorPosition,
        operation: semantic_vocabulary::OperationId,
    ) -> Option<Vec<DescriptorResultSlot>> {
        let machine = self.dataflow.machine(caller)?;
        let call = crate::exactly_one::exactly_one(machine.calls_at(at).iter(), |call| {
            call.owner == DescriptorInvocationOwner::Operation(operation)
        })?;
        let general = self.dataflow.invocation_summary(call, 0)?;
        let applied = self.dataflow.result_for_arguments(caller, call, general, 0);
        applied.result.slots().cloned()
    }

    pub(crate) fn call_summary(
        &mut self,
        identity: MachineId,
        at: DescriptorPosition,
        operation: semantic_vocabulary::OperationId,
    ) -> Option<std::sync::Arc<super::super::engine::Summary>> {
        let machine = self.dataflow.machine(identity)?;
        let call = crate::exactly_one::exactly_one(machine.calls_at(at).iter(), |call| {
            call.owner == DescriptorInvocationOwner::Operation(operation)
        })?;
        self.dataflow.invocation_summary(call, 0)
    }

    /// A helper can update referenced storage while leaving its descriptor
    /// unchanged. Every normal return must retain the invocation's original
    /// descriptor; facts about the stored data still need invalidation.
    pub fn call_preserves_descriptor_storage(
        &mut self,
        caller: MachineId,
        position: DescriptorPosition,
        parameter: usize,
        path: &[DescriptorPathSegment],
    ) -> Result<bool, &'static str> {
        let callee = {
            let machine = self
                .dataflow
                .machine(caller)
                .ok_or("descriptor preservation has no caller")?;
            let Some(call) = machine.direct_call(position) else {
                return Ok(false);
            };
            let Some(callee) = call.stored_effects_callee() else {
                return Ok(false);
            };
            callee
        };
        self.preserves_descriptor_storage(callee, parameter, path)
    }

    pub(crate) fn preserves_descriptor_storage(
        &mut self,
        callee: MachineId,
        parameter: usize,
        path: &[DescriptorPathSegment],
    ) -> Result<bool, &'static str> {
        let body = self
            .dataflow
            .machine(callee)
            .ok_or("descriptor preservation has no callee")?;
        let descriptor = {
            let root = exactly_one(body.places.iter(), |place| {
                matches!(place.definition,
                DescriptorDefinition::Parameter { position, .. } if position == parameter)
            })
            .ok_or("descriptor preservation has no unique parameter")?;
            let root_type = *body
                .place_types
                .get(&root.place)
                .ok_or("descriptor parameter has no type")?;
            let Some(selected) = self
                .dataflow
                .type_index
                .descriptor_location_type(root_type, path)
            else {
                return Ok(false);
            };
            if !self
                .dataflow
                .slot_kind
                .is_slot_indexed(&self.dataflow.type_index, selected)
            {
                return Ok(false);
            }
            DescriptorLocation {
                root: root.place,
                path: path.to_vec(),
            }
        };
        if self.dataflow.prepare_states(callee).is_none() {
            return Ok(false);
        }
        let states = self
            .dataflow
            .snapshots
            .get(&callee)
            .and_then(|entry| entry.ready())
            .map(|prepared| &prepared.normal_exits)
            .ok_or("descriptor preservation snapshots disappeared")?;
        // A loop can replace the descriptor before revisiting the entry block.
        // Compare returns with invocation inputs, not the widened loop state.
        let Some(entry) = self.dataflow.initial(body) else {
            return Ok(false);
        };
        let Some(incoming) = self
            .dataflow
            .read(body, &entry, &descriptor)
            .filter(|value| !value.is_empty())
        else {
            return Ok(false);
        };
        let mut returns = false;
        for exit in &body.normal_exits {
            let Some(state) = states.get(exit) else {
                continue;
            };
            returns = true;
            if self.dataflow.read(body, state, &descriptor).as_ref() != Some(&incoming) {
                return Ok(false);
            }
        }
        Ok(returns)
    }

    pub fn stored_effects(&mut self, identity: MachineId) -> Option<Vec<DescriptorStoredEffect>> {
        let summary = self.dataflow.summary(identity, 0)?;
        if summary.invalidates_contents {
            return None;
        }
        summary.effects.observed().cloned()
    }

    pub(crate) fn has_no_active_stored_effects(&mut self, identity: MachineId) -> bool {
        let Some(summary) = self.dataflow.summary(identity, 0) else {
            return true;
        };
        if summary.invalidates_contents {
            return true;
        }
        let Some(observed) = summary.effects.observed() else {
            return true;
        };
        observed.iter().all(|effect| {
            !effect.origins.is_empty()
                && effect
                    .origins
                    .iter()
                    .all(|origin| effect.keeps_incoming(origin))
        })
    }

    /// Resolve the caller-side descriptor destinations written by one callee
    /// stored effect at this call site, mirroring `append_invocation_flow`.
    pub(crate) fn call_stored_effect_destinations(
        &mut self,
        caller: MachineId,
        at: DescriptorPosition,
        operation: semantic_vocabulary::OperationId,
        effect: &DescriptorStoredEffect,
    ) -> Option<Vec<DescriptorLocation>> {
        self.dataflow.prepare_states(caller)?;
        let machine = self.dataflow.machine(caller)?;
        let call = machine
            .direct_call(at)
            .filter(|call| call.owner == DescriptorInvocationOwner::Operation(operation))?;
        let prepared = self.dataflow.snapshots.get(&caller)?.ready()?;
        let before = prepared
            .before
            .get(&at)
            .or_else(|| prepared.pruned_before.get(&at))?;
        let query =
            self.dataflow
                .actual_contents(machine, call, effect.parameter, &effect.steps)?;
        let targets = self.dataflow.contents_targets(machine, before, &query)?;
        let mut destinations = Vec::with_capacity(targets.len());
        for target in targets {
            match target {
                DescriptorPayloadTarget::Storage {
                    location,
                    completed: None,
                } => {
                    let resolution = self
                        .dataflow
                        .resolve_storage(machine, before, &location, None);
                    let canonical = self
                        .dataflow
                        .flow_location(machine, before, &location, resolution)
                        .ok()?;
                    destinations.push(canonical);
                }
                DescriptorPayloadTarget::Incoming(query) => {
                    destinations.push(query.observation());
                }
                DescriptorPayloadTarget::Storage {
                    completed: Some(_), ..
                } => return None,
            }
        }
        if destinations.len() > 1 && destinations.windows(2).any(|pair| pair[0] >= pair[1]) {
            destinations.sort();
            destinations.dedup();
        }
        Some(destinations)
    }
}
