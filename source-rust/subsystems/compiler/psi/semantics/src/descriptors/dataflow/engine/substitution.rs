//! Call-site Boolean specialization, invocation summary lookup, and actual-argument substitution.

use super::*;
use semantic_vocabulary::{ScalarTerm, ScalarType, ValueId};
use std::sync::atomic::{AtomicUsize, Ordering};

/// A clear known bit means unknown. A known bit with a clear value means false.
#[derive(Clone, Copy, Default)]
struct BooleanWord {
    known: u64,
    true_values: u64,
}

/// Nested calls share the work allowance but each invocation has its own
/// bindings. The argument table already stores sorted, unique formal IDs.
pub(super) struct CallInputs<'a> {
    pub(super) machine: MachineId,
    arguments: &'a [(ValueId, ScalarTerm)], // Sorted unique formal ValueIds; bit position matches slice index.
    first: BooleanWord, // Inline bitset for the first 64 arguments (zero heap allocation in the common case).
    additional: std::sync::Arc<[BooleanWord]>, // Overflow bitset words for arguments 64+; empty unless a known Boolean sits at index >= 64.
    remaining: &'a AtomicUsize, // Shared specialization budget decremented across nested calls to cap exponential blowup.
}

impl<'a> CallInputs<'a> {
    fn capture(
        machine: MachineId,
        arguments: &'a [(ValueId, ScalarTerm)],
        remaining: &'a AtomicUsize,
        evaluate: impl Fn(&ScalarTerm) -> Option<bool>,
    ) -> Option<Self> {
        let mut first = BooleanWord::default();
        let mut additional: Vec<BooleanWord> = Vec::new();
        for (position, (_, actual)) in arguments.iter().enumerate() {
            let Some(value) = evaluate(actual) else {
                continue;
            };
            let word = if position < 64 {
                &mut first
            } else {
                if additional.is_empty() {
                    let count = arguments.len().div_ceil(64) - 1;
                    additional.resize(count, BooleanWord::default());
                }
                &mut additional[position / 64 - 1]
            };
            let mask = 1u64 << (position % 64);
            word.known |= mask;
            if value {
                word.true_values |= mask;
            }
        }
        if first.known == 0 && additional.is_empty() {
            return None;
        }
        Some(Self {
            machine,
            arguments,
            first,
            additional: std::sync::Arc::from(additional),
            remaining,
        })
    }

    fn boolean(&self, formal: ValueId) -> Option<bool> {
        let position = self
            .arguments
            .binary_search_by_key(&formal, |(key, _)| *key)
            .ok()?;
        let word = if position < 64 {
            &self.first
        } else {
            self.additional.get(position / 64 - 1)?
        };
        let mask = 1u64 << (position % 64);
        (word.known & mask != 0).then_some(word.true_values & mask != 0)
    }
}

/// A known Boolean may remove possible lenders. All other observations and
/// obligations still come from the general summary.
fn specialized_result(general: Arc<Summary>, mut checked: Arc<Summary>) -> Arc<Summary> {
    let ResultObservations::Observed {
        slots: Some(declared_slots),
        contents: declared_contents,
        unknown: declared_unknown,
    } = &general.result
    else {
        return general;
    };
    let Some(selected_slots) = checked.result.slots() else {
        return general;
    };
    if !checked.result.unknown().is_empty() || declared_slots.len() != selected_slots.len() {
        return general;
    }
    let mut narrowed = false;
    for (declared, selected) in declared_slots.iter().zip(selected_slots) {
        if declared.path != selected.path
            || selected.origins.is_empty()
            || !selected
                .origins
                .iter()
                .all(|origin| declared.origins.contains(origin))
        {
            return general;
        }
        narrowed |= declared.origins.len() != selected.origins.len();
    }
    if !narrowed {
        return general;
    }

    // Keep the checked slots and reuse the temporary summary's allocation.
    let Summary {
        result:
            ResultObservations::Observed {
                slots: _,
                contents,
                unknown,
            },
        result_cases,
        effects,
        invalidates_contents,
        storage_frame,
    } = Arc::make_mut(&mut checked)
    else {
        return general;
    };
    contents.clone_from(declared_contents);
    unknown.clone_from(declared_unknown);
    result_cases.clone_from(&general.result_cases);
    effects.clone_from(&general.effects);
    *invalidates_contents = general.invalidates_contents;
    storage_frame.clone_from(&general.storage_frame);
    checked
}

impl<'a> DescriptorDataflow<'a> {
    pub(super) fn call_boolean(&self, machine: MachineId, term: &ScalarTerm) -> Option<bool> {
        if term.scalar_type() != ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) {
            return None;
        }
        let Some(inputs) = self.call_inputs.filter(|inputs| inputs.machine == machine) else {
            return term.boolean_value();
        };
        if let ScalarTerm::Value { id, .. } = term {
            return inputs.boolean(*id);
        }
        static TRUE: ScalarTerm = ScalarTerm::Boolean(true);
        static FALSE: ScalarTerm = ScalarTerm::Boolean(false);
        crate::substitution::substitute_scalar_term_values_with(term, &|formal| {
            inputs
                .boolean(formal)
                .map(|value| if value { &TRUE } else { &FALSE })
        })
        .boolean_value()
    }

    /// The ordinary result records every possible returned loan. If the
    /// caller fixes a Boolean that selects between them, analyze the callee
    /// with that input and retain the resulting origin set for this call.
    /// Its general summary remains available to callers with unknown inputs.
    pub(in crate::descriptors::dataflow) fn result_for_arguments(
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
        let allowance = AtomicUsize::new(DATAFLOW_CALL_DEPTH_LIMIT);
        let remaining = self
            .call_inputs
            .map_or(&allowance, |inputs| inputs.remaining);
        let Some(inputs) =
            CallInputs::capture(callee, &call.scalar_arguments, remaining, |actual| {
                self.call_boolean(caller, actual)
            })
        else {
            return general;
        };
        let Some(body) = self.machine(callee) else {
            return general;
        };
        // Skip specializing machines whose entry block is a loop header; backedges
        // into entry can re-enter with different state than the call-site Boolean.
        if body.flow.values().any(|step| match step.flow_successors() {
            crate::descriptor_lifetimes::FlowSuccessors::Fallthrough(target) => {
                target == body.entry
            }
            crate::descriptor_lifetimes::FlowSuccessors::Edges(edges) => {
                edges.iter().any(|edge| edge.target == body.entry)
            }
        }) {
            return general;
        }

        if remaining
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |count| {
                count.checked_sub(1)
            })
            .is_err()
        {
            return general;
        }
        let mut specialized = DescriptorDataflow::with_type_index(
            self.types,
            &self.type_index,
            self.machines,
            self.slot_kind,
        );
        specialized.follows_current_returns = self.follows_current_returns;
        specialized.shared = self.shared;
        specialized.replaced_rows = self.replaced_rows;
        specialized.call_inputs = Some(&inputs);
        let Some(checked) = specialized.summary(callee, depth) else {
            return general;
        };
        // Release the cache's reference before specializing the returned summary.
        drop(specialized);
        specialized_result(general, checked)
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
                join(&call.target, |machine| self.summary(machine, depth))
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
                join(&call.target, |machine| {
                    self.summaries.get(&machine)?.as_ref()
                })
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
            let region = region.into_within_region_enclosing_storage();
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
        let argument = call.arguments.get(parameter)?.as_ref()?;
        if path.is_empty() {
            return Some(argument.clone());
        }
        let mut combined = Vec::with_capacity(argument.path.len() + path.len());
        combined.extend_from_slice(&argument.path);
        combined.extend_from_slice(path);
        Some(DescriptorLocation {
            root: argument.root,
            path: combined,
        })
    }

    /// Map a callee formal's path into the caller's actual storage coordinates.
    /// Generic checking machines own distinct structural type rows (and field
    /// IDs) for the same nominal declaration, so cross-call paths must be
    /// translated by declaration identity before joining the caller's frame.
    pub(crate) fn actual_slot_for_formal(
        &self,
        machine: &DescriptorMachine,
        call: &DescriptorInvocation,
        parameter: usize,
        formal_type: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> Option<DescriptorLocation> {
        let mut actual = call.arguments.get(parameter)?.as_ref()?.clone();
        if path.is_empty() {
            return Some(actual);
        }
        let root_type = *machine.place_types.get(&actual.root)?;
        let actual_type = self
            .type_index
            .descriptor_location_type(root_type, &actual.path)?;
        if formal_type == actual_type {
            actual.path.extend_from_slice(path);
            return Some(actual);
        }
        let translated = self.translate_descriptor_path(formal_type, actual_type, path)?;
        actual.path.extend(translated);
        Some(actual)
    }

    fn translate_descriptor_path(
        &self,
        mut source: StructuralTypeId,
        mut destination: StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> Option<Vec<DescriptorPathSegment>> {
        use DescriptorPathSegment::{
            AnyElement, Case, Extent, Field, FixedIndex, Referent, RepresentationView,
            RuntimeIndex, UnknownContents,
        };
        use terminal_psi::StructuralTypeShape::{ByteSequence, ElementView, FixedArray, Reference};

        let mut translated = Vec::with_capacity(path.len());
        let mut payload: Option<(
            &[terminal_psi::StructuralFieldDeclaration],
            &[terminal_psi::StructuralFieldDeclaration],
        )> = None;
        for (position, segment) in path.iter().enumerate() {
            if source == destination && payload.is_none() {
                translated.extend_from_slice(&path[position..]);
                return Some(translated);
            }
            let left = self.type_index.unique(source)?;
            let right = self.type_index.unique(destination)?;
            let same_declaration = !left.declaration_identity.is_absent()
                && left.declaration_identity == right.declaration_identity;
            match segment {
                Field(field) if same_declaration => {
                    let (left_fields, right_fields) = match payload.take() {
                        Some(fields) => fields,
                        None => (left.shape.direct_fields()?, right.shape.direct_fields()?),
                    };
                    let field = left_fields
                        .iter()
                        .find(|candidate| candidate.id == *field)?;
                    if field.declaration_identity.is_absent() || field.relevance.is_erased() {
                        return None;
                    }
                    let mut matching = right_fields.iter().filter(|candidate| {
                        candidate.declaration_identity == field.declaration_identity
                            && candidate.relevance == field.relevance
                    });
                    let corresponding = matching.next()?;
                    if matching.next().is_some() {
                        return None;
                    }
                    translated.push(Field(corresponding.id));
                    if position + 1 < path.len() {
                        source = field.field_type.as_structural().or(field.inline_carrier)?;
                        destination = corresponding
                            .field_type
                            .as_structural()
                            .or(corresponding.inline_carrier)?;
                    }
                }
                Case(case) if same_declaration && payload.is_none() => {
                    let case = left
                        .shape
                        .sum_cases()?
                        .iter()
                        .find(|candidate| candidate.id == *case)?;
                    if case.declaration_identity.is_absent() {
                        return None;
                    }
                    let mut matching = right.shape.sum_cases()?.iter().filter(|candidate| {
                        candidate.declaration_identity == case.declaration_identity
                    });
                    let corresponding = matching.next()?;
                    if matching.next().is_some() {
                        return None;
                    }
                    translated.push(Case(corresponding.id));
                    payload = Some((case.fields.as_slice(), corresponding.fields.as_slice()));
                }
                FixedIndex(index) if payload.is_none() => {
                    let (
                        FixedArray {
                            element: left_element,
                            length: left_length,
                        },
                        FixedArray {
                            element: right_element,
                            length: right_length,
                        },
                    ) = (&left.shape, &right.shape)
                    else {
                        return None;
                    };
                    if let (Some(left_len), Some(right_len)) =
                        (left_length.literal(), right_length.literal())
                        && (*index >= left_len || *index >= right_len)
                    {
                        return None;
                    }
                    translated.push(FixedIndex(*index));
                    source = *left_element;
                    destination = *right_element;
                }
                UnknownContents
                    if payload.is_none() && position + 1 == path.len() && same_declaration =>
                {
                    translated.push(UnknownContents);
                    return Some(translated);
                }
                AnyElement if payload.is_none() && position + 1 == path.len() => {
                    match (&left.shape, &right.shape) {
                        (FixedArray { .. }, FixedArray { .. })
                        | (ElementView { .. }, ElementView { .. })
                        | (ByteSequence(_), ByteSequence(_)) => {
                            translated.push(AnyElement);
                            return Some(translated);
                        }
                        _ => return None,
                    }
                }
                RuntimeIndex { .. } | UnknownContents if payload.is_none() => {
                    let (left_element, right_element) = match (&left.shape, &right.shape) {
                        (FixedArray { element: left, .. }, FixedArray { element: right, .. })
                        | (ElementView { element: left, .. }, ElementView { element: right, .. }) => {
                            (*left, *right)
                        }
                        _ => return None,
                    };
                    translated.push(*segment);
                    source = left_element;
                    destination = right_element;
                }
                Referent if payload.is_none() => {
                    let (
                        Reference {
                            referent: left_referent,
                            access: left_access,
                        },
                        Reference {
                            referent: right_referent,
                            access: right_access,
                        },
                    ) = (&left.shape, &right.shape)
                    else {
                        return None;
                    };
                    if !terminal_psi::structural_access_covers(*right_access, *left_access) {
                        return None;
                    }
                    translated.push(Referent);
                    source = *left_referent;
                    destination = *right_referent;
                }
                Extent | RepresentationView { .. } => return None,
                _ => return None,
            }
        }
        Some(translated)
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
        if let DescriptorStoredOrigin::Parameter {
            position,
            projection,
        } = origin
            && let Some((source, address)) =
                machine.indexed_call_storage.get(&(call.owner, *position))
            // Only a window over inline storage can use the caller's
            // captured address directly. A returned element reference
            // still needs the callee's own selection through contents.
            && projection.enclosing_window_input_path(|_| true).is_some()
        {
            let storage = self.captured_source_value(machine, state, source, Some(address), reads);
            return self.project(machine, storage, Some(projection));
        }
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
                let mut backing = OriginSet::new();
                for owner in owners {
                    match owner {
                        Origin::ProducedContents(packet) => {
                            let retained = packet.activation_backing?;
                            if retained.preparation != query.preparation {
                                return None;
                            }
                            let sources = match &query.worker_result {
                                None => retained.sources,
                                Some(path) => retained.worker_result_get(path)?.to_vec(),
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
                                owner: std::sync::Arc::new(owner),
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
            } => Some(OriginSet::singleton(Origin::Backing(
                DescriptorCallOrigin::Invocation {
                    carrier_type: *carrier_type,
                    projection: projection.clone(),
                },
            ))),
            DescriptorStoredOrigin::Provider(_) | DescriptorStoredOrigin::ProducedContents(_) => {
                None
            }
            DescriptorStoredOrigin::AccessFormation {
                machine,
                operation,
                place,
                carrier,
                projection,
            } => Some(OriginSet::singleton(Origin::Backing(
                DescriptorCallOrigin::AccessFormation {
                    machine: *machine,
                    operation: *operation,
                    place: *place,
                    carrier: *carrier,
                    projection: projection.clone(),
                },
            ))),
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
                let mut origins = OriginSet::new();
                let mut forwarded = Vec::new();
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
                if forwarded.len() > 1 && forwarded.windows(2).any(|pair| pair[0] >= pair[1]) {
                    forwarded.sort_unstable();
                    forwarded.dedup();
                }
                if origins.is_empty() || opaque || needs_formation || !forwarded.is_empty() {
                    origins.insert(Origin::Backing(DescriptorCallOrigin::NativeAddress {
                        machine: *formed_in,
                        operation: *operation,
                        place: *place,
                        carrier: *carrier,
                        exact_parameters: forwarded_exact,
                        opaque,
                        parameters: forwarded,
                        projection: projection.clone(),
                    }));
                }
                Some(origins)
            }
            DescriptorStoredOrigin::Empty => Some(OriginSet::singleton(Origin::Backing(
                DescriptorCallOrigin::Empty,
            ))),
            // Only the caller's result slot can name the moved roster;
            // the returned-slot analysis installs it before substitution.
            DescriptorStoredOrigin::Carried { .. } => None,
            DescriptorStoredOrigin::Literal { machine, place } => Some(OriginSet::singleton(
                Origin::Backing(DescriptorCallOrigin::Literal {
                    machine: *machine,
                    place: *place,
                }),
            )),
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

#[cfg(test)]
mod specialization_tests {
    use super::*;

    fn boolean_formal(formal: ValueId) -> ScalarTerm {
        ScalarTerm::Value {
            id: formal,
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        }
    }

    #[test]
    fn boolean_masks_follow_sorted_positions_across_word_boundaries() {
        let machine = MachineId::new(1).unwrap();
        let allowance = AtomicUsize::new(1);
        let mut arguments: Vec<_> = (0..130)
            .map(|position| {
                let formal = ValueId::new(10 + 3 * position).unwrap();
                (formal, boolean_formal(formal))
            })
            .collect();
        assert!(
            CallInputs::capture(machine, &arguments, &allowance, ScalarTerm::boolean_value)
                .is_none()
        );
        arguments[129].1 = ScalarTerm::Boolean(false);
        let late_only =
            CallInputs::capture(machine, &arguments, &allowance, ScalarTerm::boolean_value)
                .unwrap();
        assert_eq!(late_only.boolean(arguments[0].0), None);
        assert_eq!(late_only.boolean(arguments[129].0), Some(false));
        arguments[129].1 = boolean_formal(arguments[129].0);

        arguments[0].1 = ScalarTerm::Boolean(false);
        arguments[63].1 = ScalarTerm::Boolean(true);
        let inputs =
            CallInputs::capture(machine, &arguments, &allowance, ScalarTerm::boolean_value)
                .unwrap();
        assert!(inputs.additional.is_empty());
        assert_eq!(inputs.boolean(arguments[0].0), Some(false));
        assert_eq!(inputs.boolean(arguments[63].0), Some(true));
        assert_eq!(inputs.boolean(arguments[64].0), None);
        assert_eq!(inputs.boolean(ValueId::new(11).unwrap()), None);

        arguments[64].1 = ScalarTerm::Boolean(false);
        arguments[129].1 = ScalarTerm::Boolean(true);
        let inputs =
            CallInputs::capture(machine, &arguments, &allowance, ScalarTerm::boolean_value)
                .unwrap();
        assert_eq!(inputs.additional.len(), 2);
        for (formal, actual) in &arguments {
            assert_eq!(inputs.boolean(*formal), actual.boolean_value());
        }
    }

    #[test]
    fn nested_boolean_inputs_are_scoped_to_their_machine() {
        let caller = MachineId::new(1).unwrap();
        let callee = MachineId::new(2).unwrap();
        let formal = ValueId::new(9).unwrap();
        let arguments = [(formal, ScalarTerm::Boolean(false))];
        let allowance = AtomicUsize::new(2);
        let inputs =
            CallInputs::capture(caller, &arguments, &allowance, ScalarTerm::boolean_value).unwrap();
        let mut analysis = DescriptorDataflow::new(&[], &[] as &[DescriptorMachine]);
        analysis.call_inputs = Some(&inputs);
        assert_eq!(
            analysis.call_boolean(caller, &boolean_formal(formal)),
            Some(false)
        );
        assert_eq!(analysis.call_boolean(callee, &boolean_formal(formal)), None);

        let nested = [(
            formal,
            ScalarTerm::BooleanNot {
                operand: Box::new(boolean_formal(formal)),
            },
        )];
        let forwarded = CallInputs::capture(callee, &nested, inputs.remaining, |actual| {
            analysis.call_boolean(caller, actual)
        })
        .unwrap();
        assert_eq!(forwarded.boolean(formal), Some(true));
        assert_eq!(inputs.boolean(formal), Some(false));
        assert!(std::ptr::eq(inputs.remaining, forwarded.remaining));
    }

    fn slot(positions: &[usize]) -> DescriptorResultSlot {
        DescriptorResultSlot {
            path: Vec::new(),
            origins: positions
                .iter()
                .map(|&position| DescriptorStoredOrigin::IncomingSlot {
                    position,
                    path: Vec::new(),
                })
                .collect(),
        }
    }

    fn summary(positions: &[usize]) -> Summary {
        Summary {
            result: ResultObservations::Observed {
                slots: Some(vec![slot(positions)]),
                contents: Vec::new(),
                unknown: Vec::new(),
            },
            result_cases: Default::default(),
            effects: EffectObservations::Observed(Vec::new()),
            invalidates_contents: false,
            storage_frame: StorageFrame::default(),
        }
    }

    #[test]
    fn narrowing_reuses_checked_slots_and_keeps_general_obligations() {
        let mut general = summary(&[0, 1]);
        let ResultObservations::Observed {
            contents, unknown, ..
        } = &mut general.result
        else {
            unreachable!()
        };
        contents.push(slot(&[2]));
        unknown.push(vec![DescriptorPathSegment::FixedIndex(3)]);
        general.invalidates_contents = true;
        general.effects = EffectObservations::Incomplete {
            observed: Vec::new(),
            unobserved: None,
        };
        general.storage_frame = StorageFrame::unknown();
        let general = Arc::new(general);
        let checked = Arc::new(summary(&[1]));
        let allocation = Arc::as_ptr(&checked);
        let slots = checked.result.slots().unwrap().as_ptr();
        let applied = specialized_result(Arc::clone(&general), checked);
        assert_eq!(Arc::as_ptr(&applied), allocation);
        assert_eq!(applied.result.slots().unwrap().as_ptr(), slots);
        assert!(applied.result.slots().unwrap() == &[slot(&[1])]);
        assert!(general.result.slots().unwrap() == &[slot(&[0, 1])]);
        assert!(applied.result.contents() == general.result.contents());
        assert!(applied.result.unknown() == general.result.unknown());
        assert!(applied.invalidates_contents);
        assert!(applied.effects.observed().is_none());
        assert!(applied.storage_frame.writes.is_some());
        assert!(applied.storage_frame.accesses.is_some());
    }

    #[test]
    fn specialization_leaves_shared_inputs_unchanged() {
        let mut general = summary(&[0, 1]);
        general.invalidates_contents = true;
        let general = Arc::new(general);
        let checked = Arc::new(summary(&[0]));
        let applied = specialized_result(Arc::clone(&general), Arc::clone(&checked));
        assert!(applied.invalidates_contents);
        assert!(!checked.invalidates_contents);
        assert!(applied.result.slots() == checked.result.slots());

        let mut unknown_result = summary(&[0]);
        let ResultObservations::Observed { unknown, .. } = &mut unknown_result.result else {
            unreachable!()
        };
        unknown.push(Vec::new());
        for rejected in [
            summary(&[]),
            summary(&[0, 1]),
            summary(&[2]),
            unknown_result,
        ] {
            let unchanged = specialized_result(Arc::clone(&general), Arc::new(rejected));
            assert!(Arc::ptr_eq(&unchanged, &general));
        }
    }
}
