//! Machine result/effect summaries, roster exports, caching, and symbolic flattening.

use super::*;

#[derive(Clone)]
pub(crate) struct Summary {
    pub(crate) result: ResultObservations, // Returned descriptor slots, opaque value packets, and unresolved paths (or no normal exit).
    pub(crate) result_cases: super::super::case_flow::ResultCases, // Sum/mixed case facts guaranteed on the returned value across all normal exits.
    pub(crate) effects: EffectObservations, // Parameter-slot side effects (or incomplete/unobserved write ceiling).
    pub(crate) invalidates_contents: bool, // True if any normal exit saw an unresolved write that invalidates indirect contents.
    pub(crate) storage_frame: StorageFrame, // Lazily populated write-frame and semantic-access coordinates (`Arc`-shared across clones).
}

/// One unknown observation on any return is enough to withhold a slot's
/// backing. Positions stay in inventory order until all returns are checked.
#[derive(Default)]
struct UnknownResultSlots {
    first: u64,                        // Inline bitset for result slot positions 0..64.
    additional: std::sync::Arc<[u64]>, // Overflow words allocated only when a marked slot index is >= 64.
    count: usize, // Exact number of marked bits so `separate` can pre-size its output Vec.
}

impl UnknownResultSlots {
    fn mark(&mut self, position: usize, slot_count: usize) {
        debug_assert!(position < slot_count);
        let word = if position < 64 {
            &mut self.first
        } else {
            if self.additional.is_empty() {
                self.additional = std::sync::Arc::from(vec![0u64; slot_count.div_ceil(64) - 1]);
            }
            &mut std::sync::Arc::get_mut(&mut self.additional)
                .expect("unknown result slots are uniquely owned")[position / 64 - 1]
        };
        let mask = 1u64 << (position % 64);
        if *word & mask == 0 {
            *word |= mask;
            self.count += 1;
        }
    }

    fn separate(self, slots: &mut Vec<DescriptorResultSlot>) -> Vec<Vec<DescriptorPathSegment>> {
        if self.count == 0 {
            return Vec::new();
        }
        let mut paths = Vec::with_capacity(self.count);
        let mut position = 0;
        slots.retain_mut(|slot| {
            let word = if position < 64 {
                self.first
            } else {
                self.additional.get(position / 64 - 1).copied().unwrap_or(0)
            };
            let unknown = word & (1u64 << (position % 64)) != 0;
            position += 1;
            if unknown {
                paths.push(std::mem::take(&mut slot.path));
            }
            !unknown
        });
        paths
    }
}

/// The header declares which references a caller may receive. For a selected
/// implementation, preserve any native formation's actual scalar backing so
/// forwarding it cannot erase a known address in this call.
pub(super) fn selected_target_summary(
    target: &DescriptorInvocationTarget,
    body: &Summary,
) -> Option<Summary> {
    let body_slots = body.result.slots().map_or(&[][..], Vec::as_slice);
    let mut public = declared_target_summary(target, body_slots)?;
    public.effects = body.effects.clone();
    public.invalidates_contents |= body.invalidates_contents;
    Some(public)
}

pub(super) fn direct_target_summary(target: &DescriptorInvocationTarget) -> Option<Summary> {
    declared_target_summary(target, &[])
}

fn declared_target_summary(
    target: &DescriptorInvocationTarget,
    body_slots: &[DescriptorResultSlot],
) -> Option<Summary> {
    let (results, contents, effects, invalidates_contents) = match target {
        DescriptorInvocationTarget::Machine(_)
        | DescriptorInvocationTarget::PrepareWorker { .. } => return None,
        DescriptorInvocationTarget::Provider {
            results,
            effects,
            invalidates_contents,
            ..
        } => (results, Vec::new(), effects.clone(), *invalidates_contents),
        DescriptorInvocationTarget::Public {
            results,
            contents,
            invalidates_contents,
            ..
        } => (results, contents.clone(), Vec::new(), *invalidates_contents),
    };
    let slots = if body_slots.is_empty() {
        results.clone()
    } else {
        results
            .iter()
            .map(|declared| selected_result_slot(declared, body_slots))
            .cloned()
            .collect()
    };
    Some(Summary {
        result: ResultObservations::Observed {
            slots: Some(slots),
            contents,
            unknown: Vec::new(),
        },
        result_cases: Default::default(),
        effects: EffectObservations::Observed(effects),
        invalidates_contents,
        storage_frame: StorageFrame::unknown(),
    })
}

fn selected_result_slot<'slot>(
    declared: &'slot DescriptorResultSlot,
    body_slots: &'slot [DescriptorResultSlot],
) -> &'slot DescriptorResultSlot {
    // compute_summary canonicalizes body paths. A prefix match would assign
    // the enclosing slot's backing to a different reference.
    if declared
        .origins
        .iter()
        .any(|origin| matches!(origin, DescriptorStoredOrigin::Invocation { .. }))
        && let Ok(index) = body_slots.binary_search_by(|slot| slot.path.cmp(&declared.path))
        && body_slots[index]
            .origins
            .iter()
            .any(|origin| matches!(origin, DescriptorStoredOrigin::NativeAddress { .. }))
    {
        return &body_slots[index];
    }
    declared
}

impl<'a> DescriptorDataflow<'a> {
    // A slot owns its path once. Each return contributes origins directly to
    // that slot, and a failed export discards the enclosing summary.
    fn append_slot_origins(
        &self,
        machine: &DescriptorMachine,
        states: HistoryStates<'_>,
        location: &DescriptorLocation,
        origins: &OriginSet,
        depth: usize,
        destination: &mut Vec<DescriptorStoredOrigin>,
    ) -> Option<()> {
        if destination.is_empty() {
            destination.reserve_exact(origins.len());
        } else {
            destination.reserve(origins.len());
        }
        let mut slot_type = None;
        for origin in origins.iter() {
            let expected = if matches!(origin, Origin::Storage(_) | Origin::CapturedStorage(_)) {
                *slot_type.get_or_insert_with(|| {
                    machine.location_type_indexed(&self.type_index, location, None)
                })
            } else {
                None
            };
            self.append_exported_result(machine, states, origin, expected, depth, destination)?;
        }
        Some(())
    }

    // Moving a sequence preserves its roster. Each referent still has to
    // pass the ordinary export checks before the roster can be carried.
    pub(super) fn append_exported_result(
        &self,
        machine: &DescriptorMachine,
        states: HistoryStates<'_>,
        origin: &Origin,
        expected: Option<StructuralTypeId>,
        depth: usize,
        destination: &mut Vec<DescriptorStoredOrigin>,
    ) -> Option<()> {
        if depth > 64 {
            return None;
        }
        if let Origin::CapturedStorage(account) = origin {
            return self.append_exported_result(
                machine,
                states,
                &account.singular_coordinate()?.origin(),
                expected,
                depth,
                destination,
            );
        }
        if let Origin::Storage(backing) = origin
            && self.owns_roster_type(expected)
        {
            let roster_type = machine.location_type_indexed(&self.type_index, backing, None)?;
            if expected != Some(roster_type) {
                return None;
            }
            return self.append_exported_roster(
                machine,
                states,
                backing,
                roster_type,
                depth,
                destination,
            );
        }
        destination.push(self.exported(machine, origin)?);
        Some(())
    }

    pub(super) fn owns_roster_type(&self, ty: Option<StructuralTypeId>) -> bool {
        ty.and_then(|ty| self.type_index.find(ty))
            .is_some_and(|declaration| {
                let StructuralTypeShape::ElementView {
                    element,
                    access: None,
                } = declaration.shape
                else {
                    return false;
                };
                // Copyable elements can still form an owned sequence. Only
                // export a copy as self-contained when its complete element
                // inventory proves there is no borrowed storage to duplicate.
                !declaration.is_copyable()
                    || crate::descriptor_results::DescriptorSlotKind::BorrowedStorage
                        .owned_inventory_template_indexed(&self.type_index, element)
                        .is_some_and(|inventory| {
                            inventory.slots.is_empty() && inventory.unknown_contents.is_empty()
                        })
            })
    }

    fn append_exported_roster(
        &self,
        machine: &DescriptorMachine,
        states: HistoryStates<'_>,
        backing: &DescriptorLocation,
        roster_type: StructuralTypeId,
        depth: usize,
        destination: &mut Vec<DescriptorStoredOrigin>,
    ) -> Option<()> {
        if self.parameter(machine, backing.root).is_some() {
            return None;
        }
        let StructuralTypeShape::ElementView {
            element: expected_element,
            access: None,
        } = self.type_index.find(roster_type)?.shape
        else {
            return None;
        };
        // A returned roster may have arrived through another ordinary
        // call. Rebase its existing result account at that call's own
        // input cut; callee coordinates never become caller history.
        if let Some((position, origins)) = self.returned_roster_origins(machine, backing, None) {
            let call = machine.direct_call(position)?;
            let before = states.get(&position)?;
            let reads = DescriptorReadDepth::at_history(machine, before, Some(states));
            destination.reserve(origins.len());
            for origin in origins {
                self.append_reexported_origin(
                    call,
                    origin,
                    Some(roster_type),
                    &reads,
                    depth + 1,
                    destination,
                )?;
            }
            return Some(());
        }
        if !backing.path.is_empty() {
            return None;
        }
        let (producer, element_type, step) =
            machine.sequence_construction_indexed(&self.type_index, backing.root, None)?;
        if element_type != expected_element {
            return None;
        }
        let state = states.get(&producer)?;
        let reads = DescriptorReadDepth::at_history(machine, state, Some(states));
        let paths = if step.inputs.is_empty() {
            &[][..]
        } else {
            let inventory = self
                .slot_kind
                .owned_inventory_template_indexed(&self.type_index, element_type)?;
            if !inventory.unknown_contents.is_empty() {
                return None;
            }
            inventory.slots.as_slice()
        };
        let mut elements = Vec::with_capacity(step.inputs.len());
        let mut source = DescriptorLocation::whole(backing.root);
        for (element, _) in &step.inputs {
            let element = element.as_ref()?;
            if machine.location_type_indexed(&self.type_index, element, None)? != element_type {
                return None;
            }
            if paths.is_empty() {
                elements.push(Vec::new());
                continue;
            }
            let mut slots = Vec::with_capacity(paths.len());
            source.root = element.root;
            source.path.clone_from(&element.path);
            for path in paths {
                source.path.truncate(element.path.len());
                source.path.extend_from_slice(path);
                let origins = self.read_with_depth(machine, state, &source, &reads)?;
                if origins.is_empty() {
                    return None;
                }
                let mut exported = DescriptorResultSlot {
                    path: path.clone(),
                    origins: Vec::new(),
                };
                self.append_slot_origins(
                    machine,
                    states,
                    &source,
                    &origins,
                    depth + 1,
                    &mut exported.origins,
                )?;
                slots.push(exported);
            }
            elements.push(slots);
        }
        destination.push(DescriptorStoredOrigin::Carried {
            element: element_type,
            elements,
        });
        Some(())
    }

    fn append_reexported_origin(
        &self,
        call: &DescriptorInvocation,
        origin: &DescriptorStoredOrigin,
        expected: Option<StructuralTypeId>,
        reads: &DescriptorReadDepth<'_>,
        depth: usize,
        destination: &mut Vec<DescriptorStoredOrigin>,
    ) -> Option<()> {
        if depth > 64 {
            return None;
        }
        let (machine, before) = reads.live?;
        let (history_owner, states) = reads.history?;
        if !std::ptr::eq(history_owner, machine) {
            return None;
        }
        if let DescriptorStoredOrigin::Carried { element, elements } = origin {
            if !self.owns_roster_type(expected)
                || !matches!(self.type_index.find(expected?)?.shape,
                    StructuralTypeShape::ElementView { element: actual, access: None } if actual == *element)
            {
                return None;
            }
            let elements = elements
                .iter()
                .map(|slots| {
                    slots
                        .iter()
                        .map(|slot| {
                            self.type_index.descriptor_path(*element, &slot.path)?;
                            let expected = self
                                .type_index
                                .descriptor_location_type(*element, &slot.path);
                            let mut origins = Vec::with_capacity(slot.origins.len());
                            for origin in &slot.origins {
                                self.append_reexported_origin(
                                    call,
                                    origin,
                                    expected,
                                    reads,
                                    depth + 1,
                                    &mut origins,
                                )?;
                            }
                            (!origins.is_empty()).then(|| DescriptorResultSlot {
                                path: slot.path.clone(),
                                origins,
                            })
                        })
                        .collect::<Option<Vec<_>>>()
                })
                .collect::<Option<Vec<_>>>()?;
            destination.push(DescriptorStoredOrigin::Carried {
                element: *element,
                elements,
            });
            return Some(());
        }
        let start = destination.len();
        for actual in self.substitute_result_with_depth(machine, before, call, origin, reads)? {
            // Keep the original returned leaf's declared custody. An owned
            // local backing cannot turn its borrowed view into an owner.
            self.append_exported_result(
                machine,
                states,
                &actual,
                expected,
                depth + 1,
                destination,
            )?;
        }
        (destination.len() > start).then_some(())
    }

    fn is_local_stack_storage(&self, machine: &DescriptorMachine, origin: &Origin) -> bool {
        let Origin::Storage(location) = origin else {
            return false;
        };
        let Some(definition) = machine.place_definition(location.root) else {
            return false;
        };
        if !matches!(
            definition,
            DescriptorDefinition::Local
                | DescriptorDefinition::Parameter {
                    access: StructuralAccess::Owned,
                    ..
                }
        ) {
            return false;
        }
        let Some(&root_type) = machine.place_types.get(&location.root) else {
            return false;
        };
        let Some(path) = machine.location_path_indexed(&self.type_index, location, None) else {
            return false;
        };
        !path.contains(&StructuralPathSegment::Referent)
            && !external_backing(&*self.type_index, root_type, &path)
    }

    pub(crate) fn exported(
        &self,
        machine: &DescriptorMachine,
        origin: &Origin,
    ) -> Option<DescriptorStoredOrigin> {
        match origin {
            Origin::OwnerBacking(query) => Some(DescriptorStoredOrigin::OwnerBacking(
                query.map_owner(|owner| self.exported(machine, owner))?,
            )),
            Origin::ProducedContents(produced) => {
                // A rigid TypeParameter of `machine` is instantiated before this
                // activation starts, so its concrete lifetimes outlive `machine`'s
                // own stack slots. Over-approximated borrows of `machine`'s local
                // stack storage (propagated from opaque callees through helpers)
                // cannot inhabit that TypeParameter, whereas incoming references
                // and borrowed parameters remain live.
                let is_type_parameter = self
                    .type_index
                    .position(produced.structural_type)
                    .is_some_and(|position| {
                        matches!(
                            self.type_index.get(position).shape,
                            StructuralTypeShape::TypeParameter
                        )
                    });
                let mut dependencies = Vec::with_capacity(produced.lifetime_dependencies.len());
                for debt in &produced.lifetime_dependencies {
                    if let Some(origin) = self.exported(machine, &debt.origin) {
                        dependencies.push(DescriptorLifetimeDebt {
                            origin,
                            access: debt.access,
                        });
                    } else if !(is_type_parameter
                        && self.is_local_stack_storage(machine, &debt.origin))
                    {
                        return None;
                    }
                }
                let backing = match &produced.activation_backing {
                    Some(backing) => Some(ActivationBacking {
                        preparation: backing.preparation,
                        worker_result: backing
                            .worker_result
                            .try_map_sources(|origin| self.exported(machine, origin))?,
                        sources: backing
                            .sources
                            .iter()
                            .map(|origin| self.exported(machine, origin))
                            .collect::<Option<_>>()?,
                    }),
                    None => None,
                };
                Some(DescriptorStoredOrigin::ProducedContents(
                    produced.with_mapped_sources(dependencies, backing),
                ))
            }
            Origin::CapturedStorage(account) => {
                self.exported(machine, &account.singular_coordinate()?.origin())
            }
            Origin::Backing(DescriptorCallOrigin::Invocation {
                carrier_type,
                projection,
            }) => Some(DescriptorStoredOrigin::Invocation {
                carrier_type: *carrier_type,
                projection: projection.clone().without_runtime_coordinates(),
            }),

            Origin::Provider(provider) => Some(DescriptorStoredOrigin::Provider(
                provider.map_dependencies(|dependency| self.exported(machine, dependency))?,
            )),
            Origin::Backing(DescriptorCallOrigin::AccessFormation {
                machine,
                operation,
                place,
                carrier,
                projection,
            }) => Some(DescriptorStoredOrigin::AccessFormation {
                machine: *machine,
                operation: *operation,
                place: *place,
                carrier: *carrier,
                projection: projection.clone().without_runtime_coordinates(),
            }),
            Origin::Backing(DescriptorCallOrigin::NativeAddress {
                opaque,
                exact_parameters,
                parameters,
                machine,
                operation,
                place,
                carrier,
                projection,
            }) => Some(DescriptorStoredOrigin::NativeAddress {
                opaque: *opaque,
                exact_parameters: *exact_parameters,
                parameters: parameters.clone(),
                machine: *machine,
                operation: *operation,
                place: *place,
                carrier: *carrier,
                projection: projection.clone().without_runtime_coordinates(),
            }),
            Origin::Backing(DescriptorCallOrigin::Empty) => Some(DescriptorStoredOrigin::Empty),
            Origin::Storage(location) => self.exported(
                machine,
                &Origin::Backing(self.storage_projection(machine, location)?),
            ),
            Origin::Incoming(location) => {
                let (position, _, _) = self.parameter(machine, location.root)?;
                Some(DescriptorStoredOrigin::IncomingSlot {
                    position,
                    path: location.path.clone(),
                })
            }
            Origin::IncomingContents(query, projection) => {
                let (position, _, root_type) = self.parameter(machine, query.root)?;
                let tip = query.selected_type_indexed(&self.type_index, root_type)?;
                Some(DescriptorStoredOrigin::IncomingContents {
                    position,
                    steps: query.steps.clone(),
                    projection: machine
                        .export_input_projection(projection, tip.map(|ty| (self.types, ty))),
                })
            }
            Origin::Backing(DescriptorCallOrigin::Literal { machine, place }) => {
                Some(DescriptorStoredOrigin::Literal {
                    machine: *machine,
                    place: *place,
                })
            }
            Origin::Backing(DescriptorCallOrigin::Argument { source, projection }) => {
                let (position, access, structural_type) = self.parameter(machine, *source)?;
                if !matches!(
                    access,
                    terminal_psi::reading_borrow_pair_pattern!()
                        | StructuralAccess::WriteOnlyBorrow
                ) && !(access == StructuralAccess::Owned
                    && external_backing(&*self.type_index, structural_type, &projection.path))
                {
                    return None;
                }
                Some(DescriptorStoredOrigin::Parameter {
                    position,
                    projection: machine
                        .export_input_projection(projection, Some((self.types, structural_type))),
                })
            }
        }
    }
    pub(crate) fn summary(&mut self, identity: MachineId, depth: usize) -> Option<Arc<Summary>> {
        if !self.requested_frame_starts.is_empty() {
            self.requested_machines.push(identity);
        }
        if let Some(cached) = self.summaries.get(&identity) {
            return cached.clone();
        }
        if let Some(cached) = self
            .precomputed
            .and_then(|table| table.get(identity.get() as usize))
            .and_then(std::sync::OnceLock::get)
        {
            self.summaries.insert(identity, cached.clone());
            return cached.clone();
        }
        if let Some(summary) = self.adopted_summary(identity, depth) {
            return Some(summary);
        }
        let (summary, computed_states) = self.compute_summary(identity, depth)?;
        self.publish_summary(identity, &summary, computed_states, depth);
        Some(summary)
    }

    /// Follow the same requests as a fresh analysis. A ready snapshot needs
    /// no further callees. An unfinished or failed snapshot blocks adoption.
    fn adoption_callees<'published>(
        &self,
        machine: MachineId,
        callees: &'published [MachineId],
    ) -> Option<&'published [MachineId]> {
        match self.snapshots.get(&machine) {
            None => Some(callees),
            Some(PreparedStateCache::Ready(_)) => Some(&[]),
            Some(PreparedStateCache::Preparing | PreparedStateCache::Failed(_)) => None,
        }
    }

    /// The table whose entries describe `machine` as this analysis sees it. A
    /// replaced row changes the summaries of that machine and of everything
    /// that reaches it, so those live in their own table.
    fn summaries_for(
        &self,
        machine: MachineId,
    ) -> Option<&'a super::super::module_summaries::ModuleSummaries<'a>> {
        let Some(replaced) = self.replaced_rows else {
            return self.shared;
        };
        let unaffected = replaced
            .slots
            .slot(machine)
            .is_some_and(|slot| replaced.affected.get(slot).copied() == Some(false));
        if unaffected {
            Some(replaced.original)
        } else {
            self.shared
        }
    }

    /// After a local cache miss, adopt a published summary only if the entire
    /// call chain is available and fits within the remaining depth budget.
    fn adopted_summary(&mut self, identity: MachineId, depth: usize) -> Option<Arc<Summary>> {
        if self
            .call_inputs
            .is_some_and(|inputs| inputs.machine == identity)
        {
            return None;
        }
        let entry = self.summaries_for(identity)?.get(identity)?;
        if entry
            .height
            .is_some_and(|height| height >= DATAFLOW_CALL_DEPTH_LIMIT.saturating_sub(depth))
        {
            return None;
        }
        let pending = self.adoption_callees(identity, &entry.callees)?;
        if pending.is_empty() {
            self.summaries
                .insert(identity, Some(Arc::clone(&entry.summary)));
            return Some(Arc::clone(&entry.summary));
        }

        let mut staged = Vec::with_capacity(pending.len() + 1);
        staged.push((identity, &entry.summary));
        self.adopt_dependencies(pending, staged)?;
        Some(Arc::clone(&entry.summary))
    }

    /// A fresh top-level state preparation asks for summaries at depth
    /// one. Require every request to be available under that same budget.
    /// A blocked branch must leave the receiver's local summaries intact.
    pub(super) fn adopt_state_dependencies(&mut self, callees: &[MachineId]) -> Option<()> {
        for &callee in callees {
            if self
                .summaries_for(callee)?
                .get(callee)?
                .height
                .is_some_and(|height| height >= DATAFLOW_CALL_DEPTH_LIMIT - 1)
            {
                return None;
            }
        }
        self.adopt_dependencies(callees, Vec::new())
    }

    fn adopt_dependencies(
        &mut self,
        callees: &[MachineId],
        mut staged: Vec<(MachineId, &'a Arc<Summary>)>,
    ) -> Option<()> {
        let mut pending = callees;
        // Walk published slices directly. Only branches with unvisited siblings
        // need to save a slice. Straight chains leave the deferred stack empty.
        let mut deferred: Vec<&[MachineId]> = Vec::new();
        while let Some((&machine, siblings)) = pending
            .split_last()
            .or_else(|| deferred.pop()?.split_last())
        {
            pending = siblings;
            if self
                .call_inputs
                .is_some_and(|inputs| inputs.machine == machine)
            {
                return None;
            }
            let Err(slot) = staged.binary_search_by_key(&machine, |(key, _)| *key) else {
                continue;
            };
            match self.summaries.get(&machine) {
                Some(Some(_)) => continue,
                Some(None) => return None,
                None => {}
            }
            let published = self.summaries_for(machine)?.get(machine)?;
            let callees = self.adoption_callees(machine, &published.callees)?;
            if !callees.is_empty() {
                if !pending.is_empty() {
                    deferred.push(pending);
                }
                pending = callees;
            }
            staged.insert(slot, (machine, &published.summary));
        }
        // A later refusal must leave the local cache untouched.
        for (machine, summary) in staged {
            self.summaries.insert(machine, Some(Arc::clone(summary)));
        }
        Some(())
    }

    pub(super) fn publish_summary(
        &self,
        identity: MachineId,
        summary: &Arc<Summary>,
        computed_states: bool,
        depth: usize,
    ) {
        if self.call_inputs.is_some() {
            return;
        }
        let Some(shared) = self.summaries_for(identity) else {
            return;
        };
        let mut ready_to_retain = None;
        let (callees, height) = if computed_states {
            let Some(prepared) = self
                .snapshots
                .get(&identity)
                .and_then(PreparedStateCache::ready_arc)
            else {
                return;
            };
            let mut height = 0;
            for callee in prepared.callees.iter() {
                // Each callee completed in this analysis, which published or
                // adopted it. Without its entry this one cannot be bounded.
                let Some(entry) = self
                    .summaries_for(*callee)
                    .and_then(|table| table.get(*callee))
                else {
                    return;
                };
                if let Some(below) = entry.height {
                    height = height.max(below + 1);
                }
            }
            ready_to_retain = Some(prepared);
            (Arc::clone(&prepared.callees), Some(height))
        } else {
            (Arc::default(), None)
        };
        shared.publish(
            identity,
            super::super::module_summaries::PublishedSummary {
                summary: summary.clone(),
                callees,
                height,
            },
        );
        if let Some(prepared) = ready_to_retain
            && depth == 0
            && self.requested_frame_starts.is_empty()
            && self.slot_kind == DescriptorSlotKind::BorrowedStorage
            && self.call_inputs.is_none()
            && self.precomputed.is_none()
            && self.follows_current_returns == shared.follows_current_returns()
            && prepared
                .callees
                .iter()
                .all(|callee| matches!(self.summaries.get(callee), Some(Some(_))))
        {
            shared.publish_retained_states(identity, Arc::clone(prepared));
        }
    }

    /// The summary and whether finding it computed this machine's states.
    pub(super) fn compute_summary(
        &mut self,
        identity: MachineId,
        depth: usize,
    ) -> Option<(Arc<Summary>, bool)> {
        let machine = self.machine(identity)?;
        if let Some(summary) = self.empty_interface_summary(machine) {
            let summary = Arc::new(summary);
            self.summaries.insert(identity, Some(summary.clone()));
            return Some((summary, false));
        }
        if depth == 0
            && self.requested_frame_starts.is_empty()
            && self.slot_kind == DescriptorSlotKind::BorrowedStorage
            && self.call_inputs.is_none()
            && self.precomputed.is_none()
            && !self.snapshots.contains_key(&identity)
            && let Some(owner) = self
                .shared
                .filter(|owner| self.follows_current_returns == owner.follows_current_returns())
            && let Some(known) = owner.retained_states(identity)
            && self.adopt_state_dependencies(&known.callees).is_some()
        {
            self.snapshots
                .insert(identity, PreparedStateCache::Ready(Arc::clone(known)));
        }
        self.summaries.insert(identity, None);
        let states = self.states(identity, depth)?;
        let completed = &self.snapshots.get(&identity)?.ready()?.normal_exits;
        if completed.is_empty() {
            let mut writable = Some(Vec::new());
            for row in &machine.places {
                let DescriptorDefinition::Parameter {
                    position,
                    structural_type,
                    access,
                } = row.definition
                else {
                    continue;
                };
                let Some(slots) = self.slot_kind.writable_slots_indexed(
                    &self.type_index,
                    row.place,
                    structural_type,
                    access,
                ) else {
                    writable = None;
                    break;
                };
                if slots.is_empty()
                    && self.slot_kind.may_write_indirect_contents_indexed(
                        &self.type_index,
                        structural_type,
                        &StructuralArgument {
                            place: row.place,
                            path: Vec::new(),
                            access,
                        },
                    )
                {
                    writable = None;
                    break;
                }
                for slot in slots {
                    writable.as_mut()?.push(UnobservedWrite {
                        parameter: position,
                        steps: slot
                            .path
                            .into_iter()
                            .map(DescriptorContentsStep::Address)
                            .collect(),
                    });
                }
            }
            let summary = Summary {
                result: ResultObservations::NoNormalBodyObservation,
                result_cases: Default::default(),
                effects: EffectObservations::Incomplete {
                    observed: Vec::new(),
                    unobserved: writable,
                },
                invalidates_contents: states.values().any(|state| state.contents_invalidated),
                storage_frame: StorageFrame::default(),
            };
            let summary = Arc::new(summary);
            self.summaries.insert(identity, Some(summary.clone()));
            return Some((summary, true));
        }
        let mut result_cases: Option<super::super::case_flow::ResultCases> = None;
        let mut result_contents: Option<Vec<DescriptorResultSlot>> = None;
        let mut has_borrow_source: Option<bool> = None;
        let (result, unknown_results) = if let Some(returns) = &machine.returns {
            let mut slots: Option<Vec<DescriptorResultSlot>> = None;
            let mut unknown_slots = UnknownResultSlots::default();
            let mut result_type = None;
            for (position, location) in returns {
                if !location.path.is_empty() {
                    return None;
                }
                let Some(state) = completed.get(position) else {
                    continue;
                };
                let structural_type = *machine.place_types.get(&location.root)?;
                if result_type.is_some_and(|previous| previous != structural_type) {
                    return None;
                }
                result_type = Some(structural_type);
                let cases = super::super::case_flow::ResultCases::capture(
                    self,
                    machine,
                    state,
                    location,
                    structural_type,
                );
                let inventory = self.slot_kind.owned_inventory_indexed(
                    &self.type_index,
                    location.root,
                    structural_type,
                )?;
                let contents = result_contents.get_or_insert_with(|| {
                    inventory
                        .unknown_contents
                        .iter()
                        .map(|packet| DescriptorResultSlot {
                            path: packet.location.path.clone(),
                            origins: Vec::new(),
                        })
                        .collect()
                });
                if contents.len() != inventory.unknown_contents.len() {
                    return None;
                }
                for (packet, returned) in contents.iter_mut().zip(inventory.unknown_contents) {
                    if returned.kind != UnknownContentsKind::Value
                        || packet.path != returned.location.path
                    {
                        return None;
                    }
                    self.unknown_contents_type(machine, &returned.location)?;
                    if cases.excludes_payload(&*self.type_index, structural_type, &packet.path) {
                        continue;
                    }
                    let origins = match self.read(machine, state, &returned.location) {
                        Some(origins) if !origins.is_empty() => origins,
                        _ => {
                            let has_borrow_source = *has_borrow_source.get_or_insert_with(|| {
                                machine.places.iter().any(|row| {
                                    matches!(
                                        row.definition,
                                        DescriptorDefinition::Parameter {
                                            access: StructuralAccess::SharedBorrow
                                                | StructuralAccess::MutableBorrow
                                                | StructuralAccess::WriteOnlyBorrow,
                                            structural_type,
                                            ..
                                        } if self.type_index.contains_reference(structural_type)
                                    )
                                })
                            });
                            if !state.contents_invalidated || !has_borrow_source {
                                packet.origins.push(DescriptorStoredOrigin::Empty);
                                continue;
                            }
                            return None;
                        }
                    };
                    for origin in origins {
                        packet.origins.push(self.exported(machine, &origin)?);
                    }
                }
                let returned = inventory.slots;
                let accumulated = slots.get_or_insert_with(|| {
                    returned
                        .iter()
                        .map(|slot| DescriptorResultSlot {
                            path: slot.path.clone(),
                            origins: Vec::new(),
                        })
                        .collect()
                });
                let slot_count = returned.len();
                if accumulated.len() != slot_count {
                    return None;
                }
                for (slot_index, (slot, location)) in
                    accumulated.iter_mut().zip(returned).enumerate()
                {
                    if slot.path != location.path {
                        return None;
                    }
                    // `read` has no answer where this body does not
                    // establish what the slot holds, as for a view a
                    // boundary returned. That is not a failed analysis
                    // of the body: its effects are known, and only what
                    // backs this one slot is not.
                    let Some(origins) = self.read(machine, state, &location) else {
                        unknown_slots.mark(slot_index, slot_count);
                        continue;
                    };
                    if origins.is_empty() {
                        return None;
                    }
                    if is_empty_case_slot(&origins)
                        && cases.excludes_payload(&*self.type_index, structural_type, &slot.path)
                    {
                        continue;
                    }
                    self.append_slot_origins(
                        machine,
                        HistoryStates::Map(&states),
                        &location,
                        &origins,
                        0,
                        &mut slot.origins,
                    )?;
                }
                if let Some(accumulated) = &mut result_cases {
                    accumulated.join(&*self.type_index, &cases);
                } else {
                    result_cases = Some(cases);
                }
            }
            if result_contents.as_ref().is_some_and(|packets| {
                packets.iter().any(|packet| {
                    packet.origins.is_empty()
                        && !result_type
                            .zip(result_cases.as_ref())
                            .is_some_and(|(ty, cases)| {
                                cases.excludes_payload(&*self.type_index, ty, &packet.path)
                            })
                })
            }) {
                return None;
            }
            let mut slots = slots?;
            let unknown_results = unknown_slots.separate(&mut slots);
            for slot in &mut slots {
                if slot.origins.is_empty() {
                    if !result_type
                        .zip(result_cases.as_ref())
                        .is_some_and(|(ty, cases)| {
                            cases.excludes_payload(&*self.type_index, ty, &slot.path)
                        })
                    {
                        return None;
                    }
                    slot.origins.push(DescriptorStoredOrigin::Empty);
                }
            }
            DescriptorResultSlot::canonicalize(&mut slots)?;
            (Some(slots), unknown_results)
        } else {
            (None, Vec::new())
        };
        let mut written: Vec<(usize, Vec<DescriptorContentsStep>, OriginSet)> = Vec::new();
        let mut unobserved = Vec::new();
        for row in &machine.places {
            let DescriptorDefinition::Parameter {
                position: parameter,
                structural_type,
                access,
                ..
            } = row.definition
            else {
                continue;
            };
            let slots = if self.slot_kind.tracks_references() {
                let inventory = self.slot_kind.writable_inventory_indexed(
                    &self.type_index,
                    row.place,
                    structural_type,
                    access,
                )?;
                for opaque in inventory.unknown_contents {
                    // Element writes on caller-supplied arrays are published
                    // from exit.contents below, including wildcard unions.
                    if opaque.kind == UnknownContentsKind::SymbolicArray {
                        if completed.values().any(|exit| exit.contents_invalidated) {
                            return None;
                        }
                        continue;
                    }
                    // The packet describes the entire opaque value. A normal
                    // path can preserve its entry identity, or lose it through
                    // a write. In the latter case analysis must retire that packet
                    // at the corresponding actual without inventing an origin.
                    if opaque.kind != UnknownContentsKind::Value {
                        return None;
                    }
                    let incoming = OriginSet::singleton(Origin::Incoming(opaque.location.clone()));
                    let expected = self.unknown_contents_type(machine, &opaque.location)?;
                    let mut lost = false;
                    let mut origins = OriginSet::new();
                    for exit in completed.values() {
                        // The selected writes are published separately below.
                        let packet = self.read_slot(
                            machine,
                            exit,
                            &opaque.location,
                            &DescriptorReadDepth::at(machine, exit, None),
                            false,
                        );
                        match packet {
                            Some(packet) if packet == incoming => {
                                lost |= exit.contents_invalidated;
                                origins.extend(packet);
                            }
                            Some(packet)
                                if !packet.is_empty()
                                    && packet.iter().all(|origin| match origin {
                                        Origin::Incoming(source) => {
                                            self.unknown_contents_type(machine, source)
                                                == Some(expected)
                                        }
                                        Origin::IncomingContents(source, projection) => {
                                            *projection == Projection::new(&[])
                                                && self.unknown_contents_query_type(machine, source)
                                                    == Some(expected)
                                        }
                                        _ => false,
                                    }) =>
                            {
                                origins.extend(packet);
                            }
                            None if exit.contents_invalidated => lost = true,
                            _ => return None,
                        }
                    }
                    if origins != incoming && !origins.is_empty() {
                        if lost {
                            return None;
                        }
                        written.push((
                            parameter,
                            opaque
                                .location
                                .path
                                .iter()
                                .copied()
                                .map(DescriptorContentsStep::Address)
                                .collect(),
                            origins,
                        ));
                    }
                    if lost {
                        unobserved.push(UnobservedWrite {
                            parameter,
                            steps: opaque
                                .location
                                .path
                                .into_iter()
                                .map(DescriptorContentsStep::Address)
                                .collect(),
                        });
                    }
                }
                inventory.slots
            } else {
                if !matches!(access, terminal_psi::exclusive_borrow_pair_pattern!())
                    && !matches!(
                        self.type_index.find(structural_type)?.shape,
                        StructuralTypeShape::Reference {
                            access: terminal_psi::exclusive_borrow_pair_pattern!(),
                            ..
                        }
                    )
                {
                    continue;
                }
                self.slot_kind
                    .slots_indexed(&self.type_index, row.place, structural_type)?
                    .into_iter()
                    .filter(|slot| !slot.path.is_empty())
                    .collect()
            };
            for slot in slots {
                let mut origins = OriginSet::new();
                let mut lost = false;
                for exit in &machine.normal_exits {
                    if let Some(state) = completed.get(exit) {
                        match self.read_slot(
                            machine,
                            state,
                            &slot,
                            &DescriptorReadDepth::at(machine, state, None),
                            false,
                        ) {
                            Some(found) => origins.extend(found),
                            None => lost = true,
                        }
                    }
                }
                if lost {
                    unobserved.push(UnobservedWrite {
                        parameter,
                        steps: slot
                            .path
                            .into_iter()
                            .map(DescriptorContentsStep::Address)
                            .collect(),
                    });
                    continue;
                }
                if origins.is_empty() {
                    continue;
                }
                if origins.len() == 1
                    && matches!(origins.iter().next(), Some(Origin::Incoming(loc)) if loc == &slot)
                {
                    continue;
                }
                written.push((
                    parameter,
                    slot.path
                        .into_iter()
                        .map(DescriptorContentsStep::Address)
                        .collect::<Vec<_>>(),
                    origins,
                ));
            }
        }
        let has_exit_contents = machine
            .normal_exits
            .iter()
            .filter_map(|position| completed.get(position))
            .any(|state| !state.contents.is_empty());
        if has_exit_contents {
            let mut contents: Vec<DescriptorContentsQuery> = Vec::new();
            let mut contributing_exits = 0usize;
            for position in &machine.normal_exits {
                if let Some(state) = completed.get(position)
                    && !state.contents.is_empty()
                {
                    contributing_exits += 1;
                    contents.extend(state.contents.keys().cloned());
                }
            }
            if contributing_exits > 1
                && contents.len() > 1
                && contents.windows(2).any(|pair| pair[0] >= pair[1])
            {
                contents.sort();
                contents.dedup();
            }
            let mut written_slots: Option<WrittenEffectSlots> = (!contents.is_empty()
                && written.len() > 16)
                .then(|| WrittenEffectSlots::from_entries(&written));
            for query in contents {
                let (parameter, _, root_type) = self.parameter(machine, query.root)?;
                query.validate_indexed(&self.type_index, root_type)?;
                let mut origins = OriginSet::new();
                for exit in &machine.normal_exits {
                    if let Some(state) = completed.get(exit) {
                        origins.extend(state.effect_contents(&query)?);
                    }
                }
                // A slot reached through a reference the formal holds is read
                // above from the same replaced contents this loop publishes
                // (`read` crosses the reference into `state.contents`). That
                // is one destination, so it is one effect holding both
                // readings: a caller refuses two effects of one call that
                // write the same storage, since nothing orders them.
                if let Some(slots) = &mut written_slots {
                    if let Some(existing_index) = slots.lookup(&written, parameter, &query.steps) {
                        written[existing_index].2.extend(origins);
                    } else {
                        let entry_index = written.len();
                        let hash = hash_written_effect_key(parameter, &query.steps);
                        written.push((parameter, query.steps, origins));
                        slots.insert(entry_index, hash);
                    }
                } else {
                    match written.iter_mut().find(|(position, steps, _)| {
                        *position == parameter && *steps == query.steps
                    }) {
                        Some((_, _, published)) => published.extend(origins),
                        None => written.push((parameter, query.steps, origins)),
                    }
                }
            }
        }
        let mut effects = Vec::with_capacity(written.len());
        for (parameter, steps, origins) in written {
            effects.push(DescriptorStoredEffect {
                parameter,
                steps,
                origins: origins
                    .iter()
                    .map(|origin| self.exported(machine, origin))
                    .collect::<Option<_>>()?,
            });
        }
        let invalidates_contents = completed.values().any(|state| state.contents_invalidated);
        let result_cases = result_cases.unwrap_or_default();
        let contents = result_contents.unwrap_or_default();
        let summary = Summary {
            result: ResultObservations::Observed {
                slots: result,
                contents,
                unknown: unknown_results,
            },
            result_cases,
            effects: if unobserved.is_empty() {
                EffectObservations::Observed(effects)
            } else {
                EffectObservations::Incomplete {
                    observed: effects,
                    unobserved: Some(unobserved),
                }
            },
            invalidates_contents,
            storage_frame: StorageFrame::default(),
        };
        let summary = Arc::new(summary);
        self.summaries.insert(identity, Some(summary.clone()));
        Some((summary, true))
    }
    pub(crate) fn symbolic_origin_pub(
        &self,
        machine: &DescriptorMachine,
        origin: Origin,
    ) -> Option<DescriptorSourceOrigin> {
        self.symbolic_origin(machine, origin)
    }

    fn symbolic_origin(
        &self,
        machine: &DescriptorMachine,
        origin: Origin,
    ) -> Option<DescriptorSourceOrigin> {
        match origin {
            Origin::CapturedStorage(account) => Some(DescriptorSourceOrigin::Backing(
                account.singular_coordinate()?.projection(self, machine)?,
            )),
            Origin::Provider(provider) => Some(DescriptorSourceOrigin::Provider(
                provider.map_dependencies(|dependency| {
                    self.symbolic_origin(machine, dependency.clone())
                })?,
            )),
            Origin::Backing(origin) => Some(DescriptorSourceOrigin::Backing(origin)),
            Origin::Storage(location) => Some(DescriptorSourceOrigin::Backing(
                self.storage_projection(machine, &location)?,
            )),
            Origin::Incoming(location) => Some(DescriptorSourceOrigin::IncomingSlot(location)),
            Origin::IncomingContents(query, projection) => {
                Some(DescriptorSourceOrigin::IncomingContents { query, projection })
            }
            Origin::OwnerBacking(held) => {
                let symbolic =
                    held.map_owner(|owner| self.symbolic_origin(machine, owner.clone()))?;
                Some(DescriptorSourceOrigin::OwnerBacking(symbolic))
            }
            Origin::ProducedContents(_) => None,
        }
    }

    pub(crate) fn symbolic(
        &self,
        machine: &DescriptorMachine,
        origins: OriginSet,
    ) -> Option<Vec<DescriptorSourceOrigin>> {
        origins
            .into_iter()
            .map(|origin| self.symbolic_origin(machine, origin))
            .collect()
    }
    pub(crate) fn flatten(
        &self,
        machine: &DescriptorMachine,
        origin: DescriptorSourceOrigin,
    ) -> Option<DescriptorCallOrigin> {
        match origin {
            DescriptorSourceOrigin::Provider(_) => None,
            DescriptorSourceOrigin::OwnerBacking(held) => {
                let query = held.owner_query()?;
                let root_type = *machine.place_types.get(&query.root)?;
                Some(DescriptorCallOrigin::Argument {
                    source: query.root,
                    projection: query
                        .conservative_projection_indexed(&self.type_index, root_type)?
                        .then(&held.projection),
                })
            }
            DescriptorSourceOrigin::Backing(origin) => Some(origin),
            DescriptorSourceOrigin::IncomingSlot(location) => {
                let DescriptorCallOrigin::Argument {
                    source,
                    mut projection,
                } = self.storage_projection(machine, &location)?
                else {
                    return None;
                };
                projection.indirect = true;
                Some(DescriptorCallOrigin::Argument { source, projection })
            }
            DescriptorSourceOrigin::IncomingContents { query, projection } => {
                let root_type = *machine.place_types.get(&query.root)?;
                Some(DescriptorCallOrigin::Argument {
                    source: query.root,
                    projection: query
                        .conservative_projection_indexed(&self.type_index, root_type)?
                        .then(&projection),
                })
            }
        }
    }
    pub(crate) fn resolved(
        &self,
        machine: &DescriptorMachine,
        origins: OriginSet,
    ) -> Option<Vec<DescriptorCallOrigin>> {
        self.symbolic(machine, origins)?
            .into_iter()
            .map(|origin| self.flatten(machine, origin))
            .collect()
    }
}

#[test]
fn selected_target_retains_native_backing_only_at_exact_invocation_paths() {
    use semantic_vocabulary::{OperationId, PlaceId, ReferenceOriginExtent};

    let machine = MachineId::new(1).unwrap();
    let carrier = StructuralTypeId::new(1).unwrap();
    let invocation = DescriptorStoredOrigin::Invocation {
        carrier_type: carrier,
        projection: Projection::new(&[]),
    };
    let native = DescriptorStoredOrigin::NativeAddress {
        opaque: false,
        exact_parameters: true,
        machine,
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
        carrier,
        projection: Projection::new(&[]),
        parameters: Vec::new(),
    };
    let slot = |indices: &[u64], origins| DescriptorResultSlot {
        path: indices
            .iter()
            .copied()
            .map(DescriptorPathSegment::FixedIndex)
            .collect(),
        origins,
    };
    let declared = vec![
        slot(&[7], vec![invocation.clone()]),
        slot(&[1, 2], vec![invocation.clone()]),
        slot(&[3], vec![DescriptorStoredOrigin::Empty]),
        slot(&[5], vec![invocation.clone()]),
        slot(&[1], vec![invocation]),
    ];
    let body_slots = vec![
        slot(&[1], vec![native.clone()]),
        slot(&[3], vec![native.clone()]),
        slot(&[5], vec![DescriptorStoredOrigin::Empty]),
        slot(&[7], vec![DescriptorStoredOrigin::Empty, native]),
    ];
    let target = |results| DescriptorInvocationTarget::Public {
        effects_machine: Some(machine),
        realizations: Vec::new(),
        extent: ReferenceOriginExtent::Projected,
        results,
        contents: Vec::new(),
        invalidates_contents: false,
    };
    let mut body = direct_target_summary(&target(body_slots.clone())).unwrap();
    body.invalidates_contents = true;
    body.effects = EffectObservations::Incomplete {
        observed: Vec::new(),
        unobserved: None,
    };
    let public = target(declared.clone());
    let selected = selected_target_summary(&public, &body).unwrap();
    let slots = selected.result.slots().unwrap();
    assert!(slots[0] == body_slots[3]);
    assert!(slots[1..4] == declared[1..4]);
    assert!(slots[4] == body_slots[0]);
    assert!(selected.invalidates_contents && selected.effects.observed().is_none());
    assert!(direct_target_summary(&public).unwrap().result.slots() == Some(&declared));
}

fn hash_written_effect_key(parameter: usize, steps: &[DescriptorContentsStep]) -> u64 {
    use std::hash::{BuildHasher as _, Hash as _, Hasher as _};
    let mut hasher = arena::BuildIndexHasher.build_hasher();
    parameter.hash(&mut hasher);
    steps.len().hash(&mut hasher);
    for step in steps {
        match step {
            DescriptorContentsStep::Address(segment) => {
                0u8.hash(&mut hasher);
                segment.hash(&mut hasher);
            }
            DescriptorContentsStep::Element { element, selector } => {
                1u8.hash(&mut hasher);
                element.hash(&mut hasher);
                selector.is_some().hash(&mut hasher);
            }
        }
    }
    hasher.finish()
}

const EMPTY_SLOT: u32 = u32::MAX;

// Open-addressed linear-probing index over `written` effect rows when a machine
// accumulates more than 16 parameter writes, avoiding O(N^2) scans during exit merges.
struct WrittenEffectSlots {
    hashes: Vec<u64>, // Cached hash per `written` row so `grow()` rehashes without recomputing step hashes.
    slots: std::sync::Arc<[u32]>, // Power-of-two table mapping hashed buckets to `written` indices (`EMPTY_SLOT` = vacant; grows at 75% load).
}

impl WrittenEffectSlots {
    fn place_slot(slots: &mut [u32], hash: u64, entry_index: usize) {
        let entry_slot =
            u32::try_from(entry_index).expect("written effect slots table exceeded u32 limit");
        assert!(
            entry_slot != EMPTY_SLOT,
            "written effect slots table exceeded u32 limit"
        );
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & mask;
        }
        slots[slot_position] = entry_slot;
    }

    fn from_entries<V>(entries: &[(usize, Vec<DescriptorContentsStep>, V)]) -> Self {
        let capacity = entries.len().saturating_mul(2).max(32).next_power_of_two();
        let mut hashes = Vec::with_capacity(entries.len());
        let mut slots = vec![EMPTY_SLOT; capacity];
        for (entry_index, (parameter, steps, _)) in entries.iter().enumerate() {
            let hash = hash_written_effect_key(*parameter, steps);
            hashes.push(hash);
            Self::place_slot(&mut slots, hash, entry_index);
        }
        Self {
            hashes,
            slots: std::sync::Arc::from(slots),
        }
    }

    fn grow(&mut self) {
        let new_capacity = self.slots.len().saturating_mul(2);
        let mut slots = vec![EMPTY_SLOT; new_capacity];
        for (entry_index, &hash) in self.hashes.iter().enumerate() {
            Self::place_slot(&mut slots, hash, entry_index);
        }
        self.slots = std::sync::Arc::from(slots);
    }

    fn lookup<V>(
        &self,
        entries: &[(usize, Vec<DescriptorContentsStep>, V)],
        parameter: usize,
        steps: &[DescriptorContentsStep],
    ) -> Option<usize> {
        let hash = hash_written_effect_key(parameter, steps);
        let mask = self.slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let entry_slot = self.slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let entry_index = entry_slot as usize;
            if self.hashes[entry_index] == hash
                && entries[entry_index].0 == parameter
                && entries[entry_index].1.as_slice() == steps
            {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn insert(&mut self, entry_index: usize, hash: u64) {
        self.hashes.push(hash);
        if self.hashes.len().saturating_mul(4) >= self.slots.len().saturating_mul(3) {
            self.grow();
        } else {
            let slots = std::sync::Arc::get_mut(&mut self.slots)
                .expect("written effect slots are uniquely owned");
            Self::place_slot(slots, hash, entry_index);
        }
    }
}

#[test]
fn written_effect_slots_handles_growth_and_merges() {
    let mut entries: Vec<(usize, Vec<DescriptorContentsStep>, usize)> = (0..20usize)
        .map(|ordinal| {
            (
                ordinal % 3,
                vec![DescriptorContentsStep::Address(
                    DescriptorPathSegment::FixedIndex(ordinal as u64),
                )],
                ordinal,
            )
        })
        .collect();
    let mut slots = WrittenEffectSlots::from_entries(&entries);
    for ordinal in 0..20usize {
        let steps = [DescriptorContentsStep::Address(
            DescriptorPathSegment::FixedIndex(ordinal as u64),
        )];
        assert_eq!(slots.lookup(&entries, ordinal % 3, &steps), Some(ordinal));
    }
    for ordinal in 20..50usize {
        let steps = vec![DescriptorContentsStep::Address(
            DescriptorPathSegment::FixedIndex(ordinal as u64),
        )];
        assert_eq!(slots.lookup(&entries, ordinal % 3, &steps), None);
        let hash = hash_written_effect_key(ordinal % 3, &steps);
        let idx = entries.len();
        entries.push((ordinal % 3, steps, ordinal));
        slots.insert(idx, hash);
    }
    for ordinal in 0..50usize {
        let steps = [DescriptorContentsStep::Address(
            DescriptorPathSegment::FixedIndex(ordinal as u64),
        )];
        assert_eq!(slots.lookup(&entries, ordinal % 3, &steps), Some(ordinal));
    }
}

#[test]
fn unknown_results_preserve_inventory_order_across_returns() {
    let path = |position: usize| vec![DescriptorPathSegment::FixedIndex((130 - position) as u64)];
    let inventory = || {
        (0..130)
            .map(|position| DescriptorResultSlot {
                path: path(position),
                origins: vec![DescriptorStoredOrigin::Empty],
            })
            .collect::<Vec<_>>()
    };

    for positions in [&[][..], &[63], &[129, 64, 0, 63, 64, 129]] {
        let mut slots = inventory();
        let mut unknown = UnknownResultSlots::default();
        for &position in positions {
            unknown.mark(position, slots.len());
        }
        let paths = unknown.separate(&mut slots);
        let expected = (0..130)
            .filter(|position| positions.contains(position))
            .map(path);
        assert!(paths.into_iter().eq(expected));
        let known = inventory()
            .into_iter()
            .enumerate()
            .filter(|(position, _)| !positions.contains(position))
            .map(|(_, slot)| slot);
        assert!(slots.into_iter().eq(known));
    }
}
