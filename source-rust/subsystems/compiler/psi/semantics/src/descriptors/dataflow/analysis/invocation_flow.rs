// Propagates callee summary effects, result slots, unknown contents, and authority derivations into a caller's `DescriptorFlowStep`.

use super::*;

impl<'a> DescriptorAnalysis<'a> {
    /// Returns `true` when this invocation can mutate a `DescriptorFlowStep`,
    /// or `false` when it is provably a no-op so callers can keep `Cow::Borrowed`
    /// without cloning the step or re-sorting inputs.
    pub(super) fn invocation_flow_may_mutate(
        &self,
        machine: &DescriptorMachine,
        position: DescriptorPosition,
        call: &DescriptorInvocation,
    ) -> Result<bool, DescriptorGraphError> {
        let incomplete_step = || DescriptorGraphError::IncompleteMachine {
            machine: machine.id,
            position: Some(position),
            successor: None,
            detail: None,
        };
        let general = self
            .dataflow
            .cached_invocation_summary(call)
            .ok_or_else(incomplete_step)?;
        let summary = self
            .dataflow
            .result_for_arguments(machine.id, call, general, 0);
        if summary.invalidates_contents {
            return Ok(true);
        }
        if !summary.effects.observed().is_some_and(Vec::is_empty) {
            return Ok(true);
        }
        if let Some(result) = &call.result {
            if !machine.place_types.contains_key(&result.root) {
                return Err(incomplete_step());
            }
            if summary.result.is_unobserved() {
                return Ok(true);
            }
            let Some(slots) = summary.result.slots() else {
                return Err(incomplete_step());
            };
            if !slots.is_empty()
                || !summary.result.contents().is_empty()
                || !summary.result.unknown().is_empty()
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(super) fn append_invocation_flow(
        &self,
        machine: &DescriptorMachine,
        position: DescriptorPosition,
        call: &DescriptorInvocation,
        before: &super::super::engine::State,
        step: &mut DescriptorFlowStep,
        package_homes: &[(DescriptorLocation, DescriptorLocation)],
        mut residence_rules: Option<
            &mut crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules,
        >,
    ) -> Result<(), DescriptorGraphError> {
        let incomplete_step = || DescriptorGraphError::IncompleteMachine {
            machine: machine.id,
            position: Some(position),
            successor: None,
            detail: None,
        };
        let canonical = |location: &DescriptorLocation| {
            let resolution = self
                .dataflow
                .resolve_storage(machine, before, location, None);
            self.dataflow
                .flow_location(
                    machine,
                    before,
                    location,
                    resolution.or_else(|| Self::local_input_home(location, package_homes)),
                )
                .map_err(|error| error.at(machine.id, position))
        };
        let general = self
            .dataflow
            .cached_invocation_summary(call)
            .ok_or_else(incomplete_step)?;
        // Transport result descriptors from the same possible lenders that
        // this call retained. A known Boolean can select one input record.
        let summary = self
            .dataflow
            .result_for_arguments(machine.id, call, general, 0);
        step.may_escape |= summary.invalidates_contents;
        let mut outputs = Vec::new();
        if let EffectObservations::Incomplete {
            unobserved: writes, ..
        } = &summary.effects
        {
            let unknown = self
                .dataflow
                .unobserved_effect_replacements(
                    machine,
                    before,
                    call,
                    writes,
                    &DescriptorReadDepth::at(machine, before, None),
                    |_| {},
                )
                .ok_or_else(incomplete_step)?;
            if !unknown.is_empty() {
                step.may_escape = true;
                for (argument, contents) in call.arguments.iter().zip(&call.argument_contents) {
                    let input = match argument {
                        Some(source) => canonical(source)?,
                        None => contents.as_ref().ok_or_else(incomplete_step)?.observation(),
                    };
                    step.inputs.push((Some(input), None));
                }
            }
            for (target, _) in &unknown {
                match target {
                    // Losing an opaque packet retires an observation. The
                    // input above keeps its backing live across this call.
                    DescriptorPayloadTarget::Storage {
                        location,
                        completed: None,
                    } if location.path.last() == Some(&DescriptorPathSegment::UnknownContents) => {}
                    DescriptorPayloadTarget::Storage {
                        location,
                        completed: None,
                    } => step.definitions.push(canonical(location)?),
                    DescriptorPayloadTarget::Incoming(query) => {
                        step.inputs.push((Some(query.observation()), None));
                        step.may_escape = true;
                    }
                    DescriptorPayloadTarget::Storage {
                        completed: Some(_), ..
                    } => return Err(incomplete_step()),
                }
            }
        }
        for effect in summary.effects.known_writes() {
            // The callee returns with this storage holding what it
            // held on entry: nothing was written, so no descriptor
            // is defined, copied or handed anywhere here. Reading it
            // as a write from unknown contents would keep every loan
            // the call uses live to the end of the machine.
            if !effect.origins.is_empty()
                && effect
                    .origins
                    .iter()
                    .all(|origin| effect.keeps_incoming(origin))
            {
                continue;
            }
            let query = self
                .dataflow
                .actual_contents(machine, call, effect.parameter, &effect.steps)
                .ok_or_else(incomplete_step)?;
            let targets = self
                .dataflow
                .contents_targets(machine, before, &query)
                .ok_or_else(incomplete_step)?;
            let preserves_incoming = effect
                .origins
                .iter()
                .any(|origin| effect.keeps_incoming(origin));
            let strong = !preserves_incoming
                && targets.len() == 1
                && matches!(
                    targets.first(),
                    Some(DescriptorPayloadTarget::Storage {
                        completed: None,
                        ..
                    })
                );
            for target in targets {
                match target {
                    DescriptorPayloadTarget::Storage {
                        location: destination,
                        completed: None,
                    } => {
                        outputs.push((
                            destination,
                            effect.origins.as_slice(),
                            strong,
                            Some(effect),
                        ));
                    }
                    DescriptorPayloadTarget::Storage {
                        completed: Some(_), ..
                    } => return Err(incomplete_step()),
                    DescriptorPayloadTarget::Incoming(query) => {
                        step.inputs.push((Some(query.observation()), None));
                        step.may_escape = true;
                        for origin in &effect.origins {
                            match origin {
                                DescriptorStoredOrigin::IncomingSlot { position, path } => {
                                    step.inputs.push((
                                        Some(
                                            self.dataflow
                                                .actual_slot(call, *position, path)
                                                .ok_or_else(incomplete_step)?,
                                        ),
                                        None,
                                    ))
                                }
                                DescriptorStoredOrigin::IncomingContents {
                                    position,
                                    steps,
                                    ..
                                } => step.inputs.push((
                                    Some(
                                        self.dataflow
                                            .actual_contents(machine, call, *position, steps)
                                            .ok_or_else(incomplete_step)?
                                            .observation(),
                                    ),
                                    None,
                                )),
                                DescriptorStoredOrigin::Parameter { position, .. } => {
                                    step.inputs.push((
                                        Some(
                                            call.arguments
                                                .get(*position)
                                                .and_then(Option::as_ref)
                                                .ok_or_else(incomplete_step)?
                                                .clone(),
                                        ),
                                        None,
                                    ))
                                }
                                DescriptorStoredOrigin::Invocation { .. }
                                | DescriptorStoredOrigin::Provider(_)
                                | DescriptorStoredOrigin::AccessFormation { .. }
                                | DescriptorStoredOrigin::NativeAddress { .. }
                                | DescriptorStoredOrigin::Empty
                                | DescriptorStoredOrigin::ProducedContents(_)
                                | DescriptorStoredOrigin::OwnerBacking(_)
                                | DescriptorStoredOrigin::Literal { .. }
                                | DescriptorStoredOrigin::Carried { .. } => {}
                            }
                        }
                    }
                }
            }
        }
        if let Some(result) = &call.result {
            let result_type = *machine
                .place_types
                .get(&result.root)
                .ok_or_else(incomplete_step)?;
            let slots: &[DescriptorResultSlot] = if summary.result.is_unobserved() {
                &[]
            } else {
                summary
                    .result
                    .slots()
                    .ok_or_else(incomplete_step)?
                    .as_slice()
            };
            for slot in slots {
                slot.visit(result_type, &mut Vec::new(), &mut |path, _, slot| {
                    let mut destination = result.clone();
                    destination.path.extend_from_slice(path);
                    outputs.push((destination, slot.origins.as_slice(), true, None));
                    Ok::<(), DescriptorGraphError>(())
                })?;
            }
            for packet in summary.result.contents() {
                let mut destination = result.clone();
                destination.path.extend_from_slice(&packet.path);
                let expected = self
                    .dataflow
                    .unknown_contents_type(machine, &destination)
                    .ok_or_else(incomplete_step)?;
                step.definitions.push(destination.clone());
                if packet.origins.is_empty() {
                    if !summary.result_cases.excludes_payload(
                        &*self.dataflow.type_index,
                        result_type,
                        &packet.path,
                    ) {
                        return Err(incomplete_step());
                    }
                    continue;
                }
                for origin in &packet.origins {
                    if let DescriptorStoredOrigin::ProducedContents(produced) = origin {
                        if produced.structural_type != expected {
                            return Err(incomplete_step());
                        }
                        outputs.push((
                            destination.clone(),
                            std::slice::from_ref(origin),
                            true,
                            None,
                        ));
                        continue;
                    }
                    let source = self
                        .dataflow
                        .returned_packet_input(machine, before, call, origin, expected)
                        .ok_or(DescriptorGraphError::IncompleteMachine {
                            machine: machine.id,
                            position: Some(position),
                            successor: None,
                            detail: Some(
                                "the returned generic value has no matching input contents",
                            ),
                        })?;
                    step.inputs.push((Some(source.clone()), None));
                    step.derivations.push((source, destination.clone()));
                }
            }
            // A result slot of unknown origin may be any descriptor
            // the call was given, or reach through one: everything
            // passed in stays live for as long as that slot is used.
            // lifetimes.md, "Carried-loan transport": an unresolved
            // selection "conservatively retains all possible sources".
            let unknown: std::borrow::Cow<'_, [Vec<DescriptorPathSegment>]> = if summary
                .result
                .is_unobserved()
            {
                std::borrow::Cow::Owned(
                    self.dataflow
                        .slot_kind
                        .owned_slots_indexed(&self.dataflow.type_index, result.root, result_type)
                        .ok_or_else(incomplete_step)?
                        .into_iter()
                        .map(|slot| slot.path)
                        .collect(),
                )
            } else {
                std::borrow::Cow::Borrowed(summary.result.unknown())
            };
            for path in unknown.iter() {
                let mut destination = result.clone();
                destination.path.extend_from_slice(path);
                let destination = canonical(&destination)?;
                if !step.definitions.contains(&destination) {
                    step.definitions.push(destination.clone());
                }
                for (argument, contents) in call.arguments.iter().zip(&call.argument_contents) {
                    match argument {
                        Some(source) => step
                            .derivations
                            .push((canonical(source)?, destination.clone())),
                        None => {
                            step.inputs.push((
                                Some(contents.as_ref().ok_or_else(incomplete_step)?.observation()),
                                None,
                            ));
                            step.may_escape = true;
                        }
                    }
                }
            }
        }
        let mut strong_outputs = Vec::new();
        for (destination, origins, strong, source_effect) in outputs {
            let destination = canonical(&destination)?;
            if strong {
                strong_outputs.push(destination.clone());
            }
            // A provider's inputs constrain the result's lifetime,
            // not its address. Keep those loans alive without making
            // any input the provider view's spatial source.
            let mut pending = origins
                .iter()
                .map(|origin| (origin, true))
                .collect::<Vec<_>>();
            while let Some((origin, spatial)) = pending.pop() {
                if !strong && source_effect.is_some_and(|effect| effect.keeps_incoming(origin)) {
                    // A weak stored effect does not kill `destination`, so the
                    // slot's existing contents already remain live there.
                    continue;
                }
                let dependencies = match origin {
                    DescriptorStoredOrigin::Provider(provider) => {
                        Some(&provider.lifetime_dependencies)
                    }
                    DescriptorStoredOrigin::ProducedContents(contents) => {
                        Some(&contents.lifetime_dependencies)
                    }
                    _ => None,
                };
                if let Some(dependencies) = dependencies {
                    pending.extend(
                        dependencies
                            .iter()
                            .map(|dependency| (&dependency.origin, false)),
                    );
                    continue;
                }
                let source = match origin {
                    DescriptorStoredOrigin::OwnerBacking(query) => {
                        // The hidden owner keeps the loan alive. The actual
                        // spatial origin comes from its checked preparation.
                        pending.push((&query.owner, false));
                        continue;
                    }
                    DescriptorStoredOrigin::Invocation { .. }
                    | DescriptorStoredOrigin::Literal { .. }
                    | DescriptorStoredOrigin::Empty
                    | DescriptorStoredOrigin::Carried { .. }
                    | DescriptorStoredOrigin::Provider(_)
                    | DescriptorStoredOrigin::ProducedContents(_)
                    | DescriptorStoredOrigin::AccessFormation { .. }
                    | DescriptorStoredOrigin::NativeAddress { .. } => {
                        continue;
                    }
                    DescriptorStoredOrigin::IncomingSlot { position, path } => {
                        let Some(source) = call
                            .arguments
                            .get(*position)
                            .ok_or_else(incomplete_step)?
                            .as_ref()
                        else {
                            let mut query = call
                                .argument_contents
                                .get(*position)
                                .and_then(Option::as_ref)
                                .ok_or_else(incomplete_step)?
                                .clone();
                            query
                                .steps
                                .extend(path.iter().cloned().map(DescriptorContentsStep::Address));
                            step.inputs.push((Some(query.observation()), None));
                            step.may_escape = true;
                            continue;
                        };
                        let mut source = source.clone();
                        source.path.extend_from_slice(path);
                        source
                    }
                    DescriptorStoredOrigin::IncomingContents {
                        position, steps, ..
                    } => {
                        let mut query = call
                            .argument_contents
                            .get(*position)
                            .and_then(Option::as_ref)
                            .ok_or_else(incomplete_step)?
                            .clone();
                        query.steps.extend_from_slice(steps);
                        if let Some(exact) = query.exact_location() {
                            exact
                        } else if !spatial
                            && let Some(origins) =
                                self.dataflow.read_contents(machine, before, &query)
                            && let [Origin::IncomingContents(original, projection)] =
                                origins.as_slice()
                            && original == &query
                            && *projection == crate::borrowed_storage::Projection::new(&[])
                        {
                            // This debt still names exactly the caller's original
                            // contents. Retain its carrier through the result.
                            // Marking the entire step as escaping would also keep
                            // unrelated, temporary arguments alive after the call.
                            query.observation()
                        } else if let Some(targets) =
                            self.dataflow.contents_targets(machine, before, &query)
                            && !targets.is_empty()
                            && targets.iter().all(|target| {
                                matches!(
                                    target,
                                    DescriptorPayloadTarget::Storage {
                                        completed: None,
                                        ..
                                    }
                                )
                            })
                        {
                            for target in targets {
                                if let DescriptorPayloadTarget::Storage { location, .. } = target {
                                    let pair = (canonical(&location)?, destination.clone());
                                    if !step.derivations.contains(&pair) {
                                        step.derivations.push(pair);
                                    }
                                }
                            }
                            continue;
                        } else {
                            step.inputs.push((Some(query.observation()), None));
                            step.may_escape = true;
                            continue;
                        }
                    }
                    DescriptorStoredOrigin::Parameter {
                        position,
                        projection,
                    } => {
                        let Some(source) = call
                            .arguments
                            .get(*position)
                            .ok_or_else(incomplete_step)?
                            .as_ref()
                        else {
                            let query = call
                                .argument_contents
                                .get(*position)
                                .and_then(Option::as_ref)
                                .ok_or_else(incomplete_step)?;
                            step.inputs.push((Some(query.observation()), None));
                            step.may_escape = true;
                            continue;
                        };
                        let mut source = source.clone();
                        if !projection.path.is_empty() {
                            let root_type = *machine
                                .place_types
                                .get(&source.root)
                                .ok_or_else(incomplete_step)?;
                            let mut spelling = self
                                .dataflow
                                .type_index
                                .descriptor_path(root_type, &source.path)
                                .ok_or_else(incomplete_step)?;
                            spelling.extend_from_slice(&projection.path);
                            let type_index = &*self.dataflow.type_index;
                            if let Some(home) = type_index.descriptor_location(
                                source.root,
                                root_type,
                                &spelling,
                                None,
                            ) {
                                source = home;
                            } else {
                                // An element of a view lives in its backing storage.
                                // Keep the lending descriptor live without treating
                                // its header as the returned element's address.
                                let segments = crate::resolved_structural_path(
                                    type_index, root_type, &spelling,
                                )
                                .map_err(|_| incomplete_step())?;
                                let element = type_index
                                    .view_element_descriptor_prefix(root_type, &segments)
                                    .map_err(|_| incomplete_step())?
                                    .ok_or_else(incomplete_step)?;
                                let descriptor =
                                    DescriptorLocation::captured(source.root, &segments[..element])
                                        .ok_or_else(incomplete_step)?;
                                step.derivations
                                    .push((canonical(&descriptor)?, destination.clone()));
                                continue;
                            }
                        }
                        source
                    }
                };
                let pair = (canonical(&source)?, destination.clone());
                if spatial
                    && matches!(origin, DescriptorStoredOrigin::Parameter { .. })
                    && residence_rules.is_some()
                    && let Some(referent_at) = pair
                        .0
                        .path
                        .iter()
                        .position(|segment| matches!(segment, DescriptorPathSegment::Referent))
                {
                    // When canonicalization cannot resolve past a `Referent`
                    // (for example, a reference to a runtime-indexed element),
                    // the call derives from the lending descriptor's address
                    // rather than capturing new inline storage from the
                    // reference place itself.
                    let descriptor = DescriptorLocation {
                        root: pair.0.root,
                        path: pair.0.path[..referent_at].to_vec(),
                    };
                    step.derivations.push((descriptor, destination.clone()));
                    continue;
                }
                if spatial
                    && matches!(origin, DescriptorStoredOrigin::Parameter { .. })
                    && let Some(rules) = residence_rules.as_deref_mut()
                {
                    let root = *machine
                        .place_types
                        .get(&pair.0.root)
                        .ok_or_else(incomplete_step)?;
                    let source_type = self
                        .dataflow
                        .type_index
                        .resolved_tip(root, &pair.0.path, |_, _, _| None)
                        .ok_or_else(incomplete_step)?;
                    // A fixed range is inline storage of its backing array. It
                    // has no separate value type or descriptor to keep alive.
                    let is_view = match source_type {
                        Some(ty) => {
                            DescriptorSlotKind::Views.is_slot_indexed(&self.dataflow.type_index, ty)
                        }
                        None if matches!(
                            pair.0.path.last(),
                            Some(DescriptorPathSegment::FixedRange { .. })
                        ) =>
                        {
                            false
                        }
                        None => return Err(incomplete_step()),
                    };
                    if !is_view {
                        rules.insert_capture(position, pair.0.clone(), pair.1.clone());
                    }
                }
                step.derivations.push(pair.clone());
                if spatial
                    && strong
                    && match origin {
                        DescriptorStoredOrigin::Parameter { projection, .. } => {
                            // Descriptor permission follows its exact
                            // original input even when a representation
                            // view forgets element addresses. That does
                            // not recover geometry or authorize a
                            // different field. A reference to parameter
                            // storage still needs its retained call loan.
                            let transfers_authority = match self.dataflow.slot_kind {
                                DescriptorSlotKind::References => false,
                                DescriptorSlotKind::BorrowedStorage => {
                                    let root = *machine
                                        .place_types
                                        .get(&destination.root)
                                        .ok_or_else(incomplete_step)?;
                                    let leaf = self
                                        .dataflow
                                        .type_index
                                        .descriptor_location_type(root, &destination.path);
                                    !leaf.is_some_and(|ty| {
                                        DescriptorSlotKind::References
                                            .is_slot_indexed(&self.dataflow.type_index, ty)
                                    })
                                }
                                DescriptorSlotKind::Views | DescriptorSlotKind::AccessOrigins => {
                                    true
                                }
                            };
                            transfers_authority
                                && !projection.upgraded_mutability
                                && projection.original_descriptor_path().is_some()
                                && !projection.indirect
                                && projection.window.is_none()
                                && projection.captured_at.is_none()
                        }
                        DescriptorStoredOrigin::IncomingSlot { .. } => true,
                        DescriptorStoredOrigin::IncomingContents { projection, .. } => {
                            *projection == crate::borrowed_storage::Projection::new(&[])
                                || (projection.is_within_region_enclosing_storage()
                                    && !projection.upgraded_mutability
                                    && !projection.is_native_enclosing_storage()
                                    && !projection.indirect
                                    && projection.path.is_empty())
                        }
                        _ => false,
                    }
                {
                    step.authority_derivations.push(pair);
                }
            }
        }
        if !strong_outputs.is_empty() {
            let aliases = before.slots.aliases(&strong_outputs, |location| {
                self.dataflow
                    .canonical_storage(machine, before, location, None)
            });
            step.definitions.extend(strong_outputs);
            step.definitions.extend(aliases);
            if step.definitions.len() > 1
                && step.definitions.windows(2).any(|pair| pair[0] >= pair[1])
            {
                step.definitions.sort_unstable();
                step.definitions.dedup();
            }
        }
        Ok(())
    }
}
