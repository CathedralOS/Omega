//! Call-site Boolean specialization, invocation summary lookup, and actual-argument substitution.

use super::*;

impl<'a> Replay<'a> {
    pub(super) fn call_boolean(
        &self,
        machine: MachineId,
        term: &semantic_vocabulary::ScalarTerm,
    ) -> Option<bool> {
        if term.scalar_type() != semantic_vocabulary::ScalarType::Boolean {
            return None;
        }
        let Some(inputs) = &self.call_inputs else {
            return term.boolean_value();
        };
        if inputs.machine != machine {
            return term.boolean_value();
        }
        crate::substitution::substitute_scalar_term_values_with(term, &|formal| {
            inputs
                .values
                .binary_search_by_key(&formal, |entry| entry.0)
                .ok()
                .map(|i| &inputs.values[i].1)
        })
        .boolean_value()
    }

    /// The ordinary result records every possible returned loan. If the
    /// caller fixes a Boolean that selects between them, replay the callee
    /// with that input and retain the resulting origin set for this call.
    /// Its general summary remains available to callers with unknown inputs.
    pub(in crate::descriptors::replay) fn result_for_arguments(
        &self,
        caller: MachineId,
        call: &DescriptorInvocation,
        general: Arc<Summary>,
        depth: usize,
    ) -> Arc<Summary> {
        let DescriptorInvocationTarget::Machine(callee) = call.target else {
            return general;
        };
        if call.scalar_arguments.is_empty()
            || !general
                .result
                .slots()
                .is_some_and(|slots| slots.iter().any(|slot| slot.origins.len() > 1))
        {
            return general;
        }
        let inputs: Vec<_> = call
            .scalar_arguments
            .iter()
            .filter_map(|(formal, actual)| {
                Some((
                    *formal,
                    semantic_vocabulary::ScalarTerm::Boolean(self.call_boolean(caller, actual)?),
                ))
            })
            .collect();
        if inputs.is_empty() {
            return general;
        }
        let Some(body) = self.machine(callee) else {
            return general;
        };
        if body
            .flow
            .values()
            .any(|step| step.successors.iter().any(|edge| edge.target == body.entry))
        {
            return general;
        }
        use std::sync::atomic::{AtomicUsize, Ordering};
        let allowance = AtomicUsize::new(STATE_REPLAY_DEPTH_BOUND);
        let remaining = self
            .call_inputs
            .as_ref()
            .map_or(&allowance, |inputs| inputs.remaining);
        if remaining
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |count| {
                count.checked_sub(1)
            })
            .is_err()
        {
            return general;
        }
        let mut specialized =
            Replay::with_type_index(self.types, &self.type_index, self.machines, self.slot_kind);
        specialized.call_inputs = Some(CallInputs {
            machine: callee,
            values: inputs,
            remaining,
        });
        let Some(checked) = specialized.summary(callee, depth) else {
            return general;
        };
        // A known argument may remove potential lenders. It cannot add
        // another result slot, establish an unknown loan, or release any
        // independent contents, effects or case obligations of the call.
        let (Some(all), Some(certain)) = (general.result.slots(), checked.result.slots()) else {
            return general;
        };
        if !checked.result.unknown().is_empty()
            || all.len() != certain.len()
            || !all.iter().zip(certain).all(|(declared, selected)| {
                declared.path == selected.path
                    && !selected.origins.is_empty()
                    && selected
                        .origins
                        .iter()
                        .all(|origin| declared.origins.contains(origin))
            })
        {
            return general;
        }
        if all
            .iter()
            .zip(certain)
            .all(|(left, right)| left.origins.len() == right.origins.len())
        {
            return general;
        }
        let mut applied = (*general).clone();
        if let ResultObservations::Observed { slots, .. } = &mut applied.result {
            *slots = Some(certain.clone());
        }
        Arc::new(applied)
    }

    pub(crate) fn invocation_summary(
        &mut self,
        call: &DescriptorInvocation,
        depth: usize,
    ) -> Option<Arc<Summary>> {
        match &call.target {
            DescriptorInvocationTarget::Machine(machine) => self.summary(*machine, depth),
            target @ DescriptorInvocationTarget::PrepareWorker { worker, .. } => {
                let body = self.summary(*worker, depth)?;
                Some(Arc::new(prepared_worker_summary(target, &body)?))
            }
            target @ DescriptorInvocationTarget::Public {
                effects_machine: Some(machine),
                ..
            } => {
                let effects = self.summary(*machine, depth)?;
                Some(Arc::new(selected_target_summary(target, &effects)?))
            }
            DescriptorInvocationTarget::Public { realizations, .. } if !realizations.is_empty() => {
                let summaries = realizations
                    .iter()
                    .map(|machine| self.summary(*machine, depth))
                    .collect::<Option<Vec<_>>>()?;
                Some(Arc::new(join(
                    direct_target_summary(&call.target)?,
                    &summaries,
                )))
            }
            target => direct_target_summary(target).map(Arc::new),
        }
    }

    pub(crate) fn cached_invocation_summary(
        &self,
        call: &DescriptorInvocation,
    ) -> Option<Arc<Summary>> {
        match &call.target {
            DescriptorInvocationTarget::Machine(machine) => self.summaries.get(machine)?.clone(),
            target @ DescriptorInvocationTarget::PrepareWorker { worker, .. } => {
                let body = self.summaries.get(worker)?.as_ref()?;
                Some(Arc::new(prepared_worker_summary(target, body)?))
            }
            target @ DescriptorInvocationTarget::Public {
                effects_machine: Some(machine),
                ..
            } => {
                let effects = self.summaries.get(machine)?.as_ref()?;
                Some(Arc::new(selected_target_summary(target, effects)?))
            }
            DescriptorInvocationTarget::Public { realizations, .. } if !realizations.is_empty() => {
                let summaries = realizations
                    .iter()
                    .map(|machine| self.summaries.get(machine)?.clone())
                    .collect::<Option<Vec<_>>>()?;
                Some(Arc::new(join(
                    direct_target_summary(&call.target)?,
                    &summaries,
                )))
            }
            target => direct_target_summary(target).map(Arc::new),
        }
    }

    pub(crate) fn substitute_result(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        call: &DescriptorInvocation,
        origin: &DescriptorStoredOrigin,
    ) -> Value {
        self.substitute_result_with_depth(
            machine,
            state,
            call,
            origin,
            &DescriptorReadDepth::at(machine, state, None),
        )
    }

    pub(crate) fn substitute_result_with_depth(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        call: &DescriptorInvocation,
        origin: &DescriptorStoredOrigin,
        reads: &DescriptorReadDepth<'_>,
    ) -> Value {
        let value = self.substitute_with_depth(machine, state, call, origin, reads);
        if !matches!(origin, DescriptorStoredOrigin::NativeAddress { .. })
            && matches!(
                call.target,
                DescriptorInvocationTarget::Public {
                    extent: semantic_vocabulary::ReferenceOriginExtent::WithinRegion,
                    ..
                }
            )
        {
            let mut region = Projection::new(&[]);
            region.forget_address();
            self.project(machine, value, Some(&region))
        } else {
            value
        }
    }

    pub(crate) fn actual_slot(
        &self,
        call: &DescriptorInvocation,
        parameter: usize,
        path: &[DescriptorPathSegment],
    ) -> Option<DescriptorLocation> {
        let mut actual = call.arguments.get(parameter)?.as_ref()?.clone();
        actual.path.extend_from_slice(path);
        Some(actual)
    }
    pub(crate) fn substitute(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        call: &DescriptorInvocation,
        origin: &DescriptorStoredOrigin,
    ) -> Value {
        self.substitute_with_depth(
            machine,
            state,
            call,
            origin,
            &DescriptorReadDepth::at(machine, state, None),
        )
    }

    pub(crate) fn substitute_with_depth(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        call: &DescriptorInvocation,
        origin: &DescriptorStoredOrigin,
        reads: &DescriptorReadDepth<'_>,
    ) -> Value {
        if let DescriptorStoredOrigin::Provider(provider) = origin {
            return self.substitute_provider_with_depth(machine, state, call, provider, reads);
        }
        self.substitute_actuals_with_depth(machine, state, call.actual_inputs(), origin, reads)
    }

    pub(crate) fn substitute_actuals(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        actuals: DescriptorActualInputs<'_>,
        origin: &DescriptorStoredOrigin,
    ) -> Value {
        self.substitute_actuals_with_depth(
            machine,
            state,
            actuals,
            origin,
            &DescriptorReadDepth::at(machine, state, None),
        )
    }

    pub(crate) fn substitute_actuals_with_depth(
        &self,
        machine: &DescriptorMachine,
        state: &State,
        actuals: DescriptorActualInputs<'_>,
        origin: &DescriptorStoredOrigin,
        reads: &DescriptorReadDepth<'_>,
    ) -> Value {
        match origin {
            DescriptorStoredOrigin::OwnerBacking(query) => {
                let _read = reads.enter()?;
                let owners = self.substitute_actuals_with_depth(
                    machine,
                    state,
                    actuals,
                    &query.owner,
                    reads,
                )?;
                let mut backing = BTreeSet::new();
                for owner in owners {
                    match owner {
                        Origin::ProducedContents(packet) => {
                            let retained = packet.activation_backing?;
                            if retained.preparation != query.preparation {
                                return None;
                            }
                            let sources = match &query.worker_result {
                                None => retained.sources,
                                Some(path) => retained.worker_result.get(path)?.clone(),
                            };
                            if sources.is_empty() {
                                return None;
                            }
                            backing.extend(self.project(
                                machine,
                                Some(sources.into_iter().collect()),
                                Some(&query.projection),
                            )?);
                        }
                        Origin::Incoming(_) | Origin::IncomingContents(_, _) => {
                            backing.insert(Origin::OwnerBacking(OwnerBacking {
                                preparation: query.preparation,
                                owner: Box::new(owner),
                                worker_result: query.worker_result.clone(),
                                projection: query.projection.clone(),
                            }));
                        }
                        _ => return None,
                    }
                }
                Some(backing)
            }
            DescriptorStoredOrigin::Invocation {
                carrier_type,
                projection,
            } => Some(BTreeSet::from([Origin::Backing(
                DescriptorCallOrigin::Invocation {
                    carrier_type: *carrier_type,
                    projection: projection.clone(),
                },
            )])),
            DescriptorStoredOrigin::Provider(_) | DescriptorStoredOrigin::ProducedContents(_) => {
                None
            }
            DescriptorStoredOrigin::AccessFormation {
                machine,
                operation,
                place,
                carrier,
                projection,
            } => Some(BTreeSet::from([Origin::Backing(
                DescriptorCallOrigin::AccessFormation {
                    machine: *machine,
                    operation: *operation,
                    place: *place,
                    carrier: *carrier,
                    projection: projection.clone(),
                },
            )])),
            DescriptorStoredOrigin::NativeAddress {
                machine: formed_in,
                operation,
                place,
                carrier,
                projection,
                parameters,
                exact_parameters,
                opaque,
            } => {
                let StructuralTypeShape::Reference { referent, .. } =
                    self.type_index.find(*carrier)?.shape
                else {
                    return None;
                };
                let mut origins = BTreeSet::new();
                let mut forwarded = BTreeSet::new();
                let mut forwarded_exact = *exact_parameters;
                let mut opaque = *opaque;
                let mut needs_formation = false;
                for parameter in parameters {
                    let actual = actuals
                        .native_address_arguments
                        .iter()
                        .find(|row| row.parameter == *parameter)?;
                    opaque |= actual.opaque;
                    if !actual.parameters.is_empty() {
                        forwarded_exact &= actual.exact;
                    }
                    for source in &actual.sources {
                        let enclosing =
                            !*exact_parameters || !actual.exact || source.pointee != Some(referent);
                        needs_formation |= enclosing;
                        let value = self.observed_native_source(machine, source, reads);
                        if enclosing {
                            let bound = Projection::new(&[]).into_native_enclosing_storage();
                            origins.extend(self.project(machine, value, Some(&bound))?);
                        } else {
                            origins.extend(self.project(machine, value, Some(projection))?);
                        }
                    }
                    forwarded.extend(actual.parameters.iter().copied());
                }
                if origins.is_empty() || opaque || needs_formation || !forwarded.is_empty() {
                    origins.insert(Origin::Backing(DescriptorCallOrigin::NativeAddress {
                        machine: *formed_in,
                        operation: *operation,
                        place: *place,
                        carrier: *carrier,
                        exact_parameters: forwarded_exact,
                        opaque,
                        parameters: forwarded.into_iter().collect(),
                        projection: projection.clone(),
                    }));
                }
                Some(origins)
            }
            DescriptorStoredOrigin::Empty => Some(BTreeSet::from([Origin::Backing(
                DescriptorCallOrigin::Empty,
            )])),
            // Only the caller's result slot can name the moved roster;
            // the returned-slot replay installs it before substitution.
            DescriptorStoredOrigin::Carried { .. } => None,
            DescriptorStoredOrigin::Literal { machine, place } => {
                Some(BTreeSet::from([Origin::Backing(
                    DescriptorCallOrigin::Literal {
                        machine: *machine,
                        place: *place,
                    },
                )]))
            }
            DescriptorStoredOrigin::Parameter {
                position,
                projection,
            } => {
                if let Some(argument) = actuals.arguments.get(*position)?.as_ref()
                    && !self.location_carries_backing(machine, state, argument, reads)?
                {
                    // A view returned from inline storage borrows the
                    // evaluated argument's address, not the local value
                    // whose bytes were last copied into that argument.
                    return self.project(
                        machine,
                        self.capture_storage(machine, state, argument, reads),
                        Some(projection),
                    );
                }
                let address = actuals
                    .arguments
                    .get(*position)
                    .and_then(Option::as_ref)
                    .and_then(|argument| self.read_with_depth(machine, state, argument, reads));
                let value = match address {
                    Some(origins) if !origins.is_empty() => Some(origins),
                    _ => self.read_contents_with_depth(
                        machine,
                        state,
                        actuals.argument_contents.get(*position)?.as_ref()?,
                        reads,
                    ),
                };
                self.project(machine, value, Some(projection))
            }
            DescriptorStoredOrigin::IncomingSlot { position, path } => {
                let mut query = actuals.argument_contents.get(*position)?.as_ref()?.clone();
                query
                    .steps
                    .extend(path.iter().cloned().map(DescriptorContentsStep::Address));
                self.read_contents_with_depth(machine, state, &query, reads)
            }
            DescriptorStoredOrigin::IncomingContents {
                position,
                steps,
                projection,
            } => {
                let query = self.extend_actual_contents(
                    machine,
                    actuals,
                    actuals.argument_contents.get(*position)?.as_ref()?.clone(),
                    steps,
                )?;
                self.project(
                    machine,
                    self.read_contents_with_depth(machine, state, &query, reads),
                    Some(projection),
                )
            }
        }
    }
}
