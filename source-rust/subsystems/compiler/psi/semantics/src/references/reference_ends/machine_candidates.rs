// Per-machine reference-end candidate computation.

use super::*;

// The position map stores one-based indices so a zero slot means no retained input.
pub(super) fn retained_input_index(encoded: u32) -> Option<usize> {
    encoded.checked_sub(1).map(|index| index as usize)
}

fn body_has_borrowed_block_work(
    type_index: &StructuralTypeIndex<'_>,
    body: MachineBodyView<'_>,
) -> bool {
    match body {
        MachineBodyView::Blocks(blocks) => blocks.iter().any(|block| {
            block.structural_parameters.iter().any(|parameter| {
                parameter.access == StructuralAccess::Owned
                    && type_index.has_borrowed_storage(parameter.structural_type)
            }) || block.operations.iter().any(|operation| {
                operation.declared_invocation().is_some()
                    || operation.kind.callable_invocation().is_some()
                    || operation
                        .result
                        .as_structural()
                        .is_some_and(|out| type_index.has_borrowed_storage(out.structural_type))
            })
        }),
        MachineBodyView::Slab { slab, span } => {
            slab.blocks(span)
                .iter()
                .enumerate()
                .any(|(block_slot, block_row)| {
                    slab.block_fields(span, block_slot)
                        .structural_parameters
                        .iter()
                        .any(|parameter| {
                            parameter.access == StructuralAccess::Owned
                                && type_index.has_borrowed_storage(parameter.structural_type)
                        })
                        || slab.block_ops(block_row).iter().any(|operation_row| {
                            operation_row.op_tag().is_some_and(is_invocation_op_tag)
                                || operation_row.structural_result(slab).is_some_and(|out| {
                                    type_index.has_borrowed_storage(out.structural_type)
                                })
                        })
                })
        }
    }
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(super) fn machine_candidates_slab(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &terminal_psi::TerminalMachine,
    slab: &WaveBodySlab,
    span: MachineBodySpan,
    prepared: &crate::descriptor_results::DescriptorMachine,
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
    analysis: &mut DescriptorAnalysis<'_>,
    scratch: &mut MachineCandidatesScratch,
) -> Result<Candidates, Error> {
    machine_candidates_with(
        analyses,
        machine,
        MachineBodyView::Slab { slab, span },
        prepared,
        flow,
        analysis,
        scratch,
    )
}

pub(super) fn machine_candidates_with(
    analyses: &crate::ModuleAnalyses<'_>,
    machine: &terminal_psi::TerminalMachine,
    body: MachineBodyView<'_>,
    prepared: &crate::descriptor_results::DescriptorMachine,
    flow: &impl crate::descriptor_lifetimes::DescriptorSteps,
    analysis: &mut DescriptorAnalysis<'_>,
    scratch: &mut MachineCandidatesScratch,
) -> Result<Candidates, Error> {
    let module = analyses.module();
    let type_index = analyses.types();
    validate_call_owners_with(type_index, body, prepared)
        .map_err(|detail| Error::local(machine.id, None, detail))?;
    // Pure scalar or non-borrowed-storage machines without calls cannot produce
    // any reference-end candidates or dependencies; return early before building
    // predecessor CSRs, dead-tail cutoffs, and symmetry tables.
    if prepared.calls.is_empty()
        && let Some(summary) = analyses
            .machine_slots()
            .slot(machine.id)
            .and_then(|slot| analyses.tile_summary(slot))
    {
        if !summary.has_end_work() {
            return Ok(Candidates::default());
        }
    } else if prepared.calls.is_empty() {
        let has_borrowed_param = machine.structural_parameters.iter().any(|parameter| {
            parameter.access == StructuralAccess::Owned
                && type_index.has_borrowed_storage(parameter.structural_type)
        });
        let has_borrowed_block_work =
            has_borrowed_param || body_has_borrowed_block_work(type_index, body);
        if !has_borrowed_block_work {
            return Ok(Candidates::default());
        }
    }
    // Compiler-inserted cleanup must leave the original descriptors available
    // at each indexed replacement or call that can observe their contents.
    let contents = required_contents_with(module, type_index, machine, body, prepared, analysis)?;
    let needs_contents = |at: DescriptorPosition, name: &DescriptorLocation| {
        let Some((first_pos, _)) = contents.first() else {
            return false;
        };
        if at < *first_pos {
            return false;
        }
        let last_index = contents.len() - 1;
        let last_pos = contents[last_index].0;
        if at > last_pos {
            return false;
        }
        let start = if at == *first_pos {
            0
        } else if last_index <= 1 {
            if at == last_pos { 1 } else { return false }
        } else {
            1 + contents[1..last_index].partition_point(|(position, _)| *position < at)
        };
        contents[start..]
            .iter()
            .take_while(|(position, _)| *position == at)
            .any(|(_, required)| required.contains(name))
    };
    let predecessors = FlowPredecessors::new(flow);
    let cutoff = build_dead_tail_cutoff_with(
        module,
        Some(type_index),
        machine,
        body,
        flow,
        &predecessors,
        &contents,
    );
    let index_symmetry = FixedIndexSymmetry::collect(flow, &contents);
    let mut grouped_by_type: StructuralTypeTable<Vec<SlotSymmetryGroup<'_>>> =
        StructuralTypeTable::new();
    let positions = predecessors.positions();
    scratch.reset(positions.len());
    let mut any_dead_or_dep = false;
    struct SymmetryLifetime<'t> {
        rep: CompactLifetime,
        expansion: SlotSymmetryExpansion<'t>,
    }
    let mut symmetry_lifetimes: Vec<SymmetryLifetime<'_>> = Vec::new();
    let dead_locations = &mut scratch.dead_locations;
    let live = &mut scratch.live;
    let lifetimes = &mut scratch.lifetimes;
    let mut shared_windows: Vec<(DescriptorPosition, DescriptorLocation, usize)> = Vec::new();
    let compact_lifetimes = &mut scratch.compact_lifetimes;
    let retained_inputs = &mut scratch.retained_inputs;
    let dependencies = &mut scratch.dependencies;
    for parameter in machine
        .structural_parameters
        .iter()
        .filter(|parameter| parameter.access == StructuralAccess::Owned)
    {
        let groups = grouped_slots_for_type(
            &mut grouped_by_type,
            parameter.structural_type,
            &index_symmetry,
            || {
                DescriptorSlotKind::BorrowedStorage
                    .owned_inventory_template_indexed(type_index, parameter.structural_type)
                    .map(|template| template.slots.as_slice())
                    .ok_or_else(|| Error::non_finite_inventory(machine.id, None))
            },
        )?;
        // Only known descriptor leaves can receive an individual release.
        // Unknown contents stay with the whole carrier; its ownership walk
        // still owes every possible claim and contained loan.
        for group in groups {
            let slot = DescriptorLocation {
                root: parameter.place,
                path: group.rep_path.to_vec(),
            };
            let lifetime = descriptor_entry_lifetime_compact_indexed(
                flow,
                &predecessors,
                Some(&cutoff),
                (machine.entry, 0),
                &slot,
                true,
                needs_contents,
            );
            if group.expansion.is_empty() {
                compact_lifetimes.push(lifetime);
            } else {
                symmetry_lifetimes.push(SymmetryLifetime {
                    rep: lifetime,
                    expansion: group.expansion.clone(),
                });
            }
        }
    }
    for block_slot in 0..body.block_count() {
        let block_id = body.block_id_at(block_slot);
        if flow.contains_key(&(block_id, 0)) {
            for parameter in body
                .block_structural_parameters(block_slot)
                .iter()
                .filter(|parameter| parameter.access == StructuralAccess::Owned)
            {
                let groups = grouped_slots_for_type(
                    &mut grouped_by_type,
                    parameter.structural_type,
                    &index_symmetry,
                    || {
                        DescriptorSlotKind::BorrowedStorage
                            .owned_inventory_template_indexed(type_index, parameter.structural_type)
                            .map(|template| template.slots.as_slice())
                            .ok_or_else(|| Error::non_finite_inventory(machine.id, None))
                    },
                )?;
                // A branch-joined reference arrives via a block parameter even
                // though no individual arm is must-authorized after the join.
                for group in groups {
                    let slot = DescriptorLocation {
                        root: parameter.place,
                        path: group.rep_path.to_vec(),
                    };
                    let lifetime = descriptor_entry_lifetime_compact_indexed(
                        flow,
                        &predecessors,
                        Some(&cutoff),
                        (block_id, 0),
                        &slot,
                        true,
                        needs_contents,
                    );
                    if group.expansion.is_empty() {
                        compact_lifetimes.push(lifetime);
                    } else {
                        symmetry_lifetimes.push(SymmetryLifetime {
                            rep: lifetime,
                            expansion: group.expansion.clone(),
                        });
                    }
                }
            }
        }
        let operation_count = body.block_operation_count(block_slot);
        for position in 0..operation_count {
            let birth = (
                block_id,
                u32::try_from(position).map_err(|_| {
                    Error::local(
                        machine.id,
                        body.operation_id_at_slot(block_slot, position),
                        "reference formation position overflows",
                    )
                })?,
            );
            let mut decoded_operation: Option<terminal_psi::Operation> = None;
            let mut decoded_kind: Option<OperationKind> = None;
            let (is_invocation, output_result, is_borrow_at, is_retained_source, is_subslice) =
                match body {
                    MachineBodyView::Blocks(blocks) => {
                        let operation = &blocks[block_slot].operations[position];
                        (
                            operation.declared_invocation().is_some()
                                || operation.kind.callable_invocation().is_some(),
                            operation.result.as_structural(),
                            matches!(operation.kind, OperationKind::BorrowAt { .. }),
                            retained_loan_source(&operation.kind).is_some(),
                            matches!(
                                operation.kind,
                                OperationKind::ByteSequenceSubslice { .. }
                                    | OperationKind::ElementViewSubslice { .. }
                            ),
                        )
                    }
                    MachineBodyView::Slab { slab, span } => {
                        let operation_row =
                            &slab.block_ops(&slab.blocks(span)[block_slot])[position];
                        let tag = operation_row.op_tag().ok_or_else(|| {
                            Error::local(
                                machine.id,
                                None,
                                "reference disposition encountered an invalid operation tag",
                            )
                        })?;
                        (
                            is_invocation_op_tag(tag),
                            operation_row.structural_result(slab),
                            tag == OpTag::BorrowAt,
                            is_retained_loan_source_op_tag(tag),
                            matches!(
                                tag,
                                OpTag::ByteSequenceSubslice | OpTag::ElementViewSubslice
                            ),
                        )
                    }
                };
            if is_invocation {
                let operation: &terminal_psi::Operation = match body {
                    MachineBodyView::Blocks(blocks) => &blocks[block_slot].operations[position],
                    MachineBodyView::Slab { slab, span } => {
                        let operation_row =
                            &slab.block_ops(&slab.blocks(span)[block_slot])[position];
                        decoded_operation.insert(operation_row.decode_operation(slab))
                    }
                };
                let call_index = crate::references::reference_completion::CallLifetimeIndex {
                    predecessors: &predecessors,
                    cutoff: Some(&cutoff),
                    at: birth,
                    include_surviving: true,
                };
                let retained =
                    crate::references::reference_completion::reference_call_lifetimes_indexed_with_flags(
                        analyses,
                        machine,
                        operation,
                        analysis,
                        call_index,
                    )
                    .map_err(|error| Error::from_graph(module, error))?;
                if !retained.is_empty() {
                    let structural_arguments = operation
                        .declared_invocation()
                        .map(|call| call.structural_arguments)
                        .or_else(|| {
                            operation
                                .kind
                                .callable_invocation()
                                .map(|call| call.structural_arguments)
                        })
                        .ok_or_else(|| {
                            Error::local(
                                machine.id,
                                Some(operation.id),
                                "retained reference disposition lost its invocation",
                            )
                        })?;
                    for retained in retained {
                        let input =
                            structural_arguments.get(retained.position).ok_or_else(|| {
                                Error::local(
                                    machine.id,
                                    Some(operation.id),
                                    "retained reference disposition lost its exact input",
                                )
                            })?;
                        // The retained region, which can be narrower than the input.
                        let source = StructuralArgument {
                            place: input.place,
                            path: retained.path.into(),
                            access: input.access,
                        };
                        let parents = add_dependencies(
                            type_index,
                            prepared,
                            flow,
                            &predecessors,
                            cutoff.is_acyclic(),
                            birth,
                            &retained.lifetime,
                            &source,
                            &mut *dependencies,
                            &mut *live,
                        )
                        .map_err(|detail| Error::local(machine.id, Some(operation.id), detail))?;
                        for parent in parents {
                            retained_inputs.push(birth, (parent, lifetimes.len()));
                        }
                        lifetimes.push(retained.lifetime);
                    }
                }
            }
            let Some(output) = output_result else {
                continue;
            };
            let operation_id = || match body {
                MachineBodyView::Blocks(blocks) => blocks[block_slot].operations[position].id,
                MachineBodyView::Slab { slab, span } => {
                    if let Some(operation) = decoded_operation.as_ref() {
                        operation.id
                    } else {
                        slab.block_ops(&slab.blocks(span)[block_slot])[position]
                            .header(slab)
                            .id
                    }
                }
            };
            let template = DescriptorSlotKind::BorrowedStorage
                .owned_inventory_template_indexed(type_index, output.structural_type)
                .ok_or_else(|| Error::non_finite_inventory(machine.id, Some(operation_id())))?;
            // Forming a reference from the address of a local descriptor cell
            // retains that cell until the new reference ends, just as an
            // explicit structural borrow does. External addresses have no local owner.
            let mut native_lenders = Vec::new();
            if is_borrow_at {
                let after = (
                    birth.0,
                    birth.1.checked_add(1).ok_or_else(|| {
                        Error::local(
                            machine.id,
                            Some(operation_id()),
                            "native reference formation position overflows",
                        )
                    })?,
                );
                for origin in analysis
                    .symbolic_source_origins(
                        machine.id,
                        after,
                        &DescriptorLocation::whole(output.place),
                    )
                    .into_iter()
                    .flatten()
                {
                    if let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source,
                        projection,
                    }) = origin
                        && let Some(path) = projection.captured_storage_path()
                    {
                        native_lenders.push(StructuralArgument {
                            place: source,
                            path: path.into(),
                            access: StructuralAccess::SharedBorrow,
                        });
                    }
                }
            }
            let retained_source: Option<&StructuralArgument> = if is_retained_source {
                match body {
                    MachineBodyView::Blocks(blocks) => {
                        retained_loan_source(&blocks[block_slot].operations[position].kind)
                    }
                    MachineBodyView::Slab { slab, span } => {
                        let kind = if let Some(operation) = decoded_operation.as_ref() {
                            &operation.kind
                        } else {
                            let operation_row =
                                &slab.block_ops(&slab.blocks(span)[block_slot])[position];
                            decoded_kind.insert(operation_row.decode_kind(slab))
                        };
                        retained_loan_source(kind)
                    }
                }
            } else {
                None
            };
            let include_demanded = retained_source.is_some() || !native_lenders.is_empty();
            if include_demanded {
                for slot_path in &template.slots {
                    let slot = DescriptorLocation {
                        root: output.place,
                        path: slot_path.clone(),
                    };
                    let lifetime = descriptor_location_lifetime_with_contents_indexed(
                        flow,
                        &predecessors,
                        Some(&cutoff),
                        birth,
                        &slot,
                        true,
                        needs_contents,
                    );
                    for source in retained_source.into_iter().chain(&native_lenders) {
                        let parents = add_dependencies(
                            type_index,
                            prepared,
                            flow,
                            &predecessors,
                            cutoff.is_acyclic(),
                            birth,
                            &lifetime,
                            source,
                            &mut *dependencies,
                            &mut *live,
                        )
                        .map_err(|detail| Error::local(machine.id, Some(operation_id()), detail))?;
                        // A loop in the machine need not carry this window. Only
                        // consider a fresh formation when no previous occurrence
                        // can still own a home here, even on a single arrival.
                        if source.access == StructuralAccess::SharedBorrow
                            && is_subslice
                            && let [input] = parents.as_slice()
                            && !lifetime.live.contains(&birth)
                            && !lifetime
                                .surviving
                                .get(&birth)
                                .is_some_and(|set| !set.is_empty())
                        {
                            shared_windows.push((birth, input.clone(), lifetimes.len()));
                        }
                        for parent in parents {
                            retained_inputs.push(birth, (parent, lifetimes.len()));
                        }
                    }
                    lifetimes.push(lifetime);
                }
            } else {
                let groups = grouped_slots_for_type(
                    &mut grouped_by_type,
                    output.structural_type,
                    &index_symmetry,
                    || Ok(template.slots.as_slice()),
                )?;
                for group in groups {
                    let slot = DescriptorLocation {
                        root: output.place,
                        path: group.rep_path.to_vec(),
                    };
                    let lifetime = descriptor_location_lifetime_compact_indexed(
                        flow,
                        &predecessors,
                        Some(&cutoff),
                        birth,
                        &slot,
                        false,
                        needs_contents,
                    );
                    if group.expansion.is_empty() {
                        compact_lifetimes.push(lifetime);
                    } else {
                        symmetry_lifetimes.push(SymmetryLifetime {
                            rep: lifetime,
                            expansion: group.expansion.clone(),
                        });
                    }
                }
            }
        }
    }
    // Collect candidate dead locations first: `dependencies` and `live` are
    // strictly per-position filters/orderers over `dead_locations`, so if no
    // position has any dead location we can skip all parent-home ancestry and
    // liveness work completely.
    let mut has_overflow_dead = false;
    for lifetime in lifetimes.iter() {
        for (&at, locations) in &lifetime.authorized {
            if locations.is_empty() || lifetime.live.contains(&at) {
                continue;
            }
            if let Some(pos_idx) = predecessors.position_index(at) {
                scratch.dead_or_dep.mark(pos_idx);
                any_dead_or_dep = true;
            } else {
                has_overflow_dead = true;
            }
            for loc in locations {
                dead_locations.push((at, loc.clone()));
            }
        }
    }
    for lifetime in compact_lifetimes.iter() {
        let mut live_cursor = 0usize;
        let live_pos = &lifetime.live_pos;
        for &(pos_idx, ref set) in &lifetime.authorized.by_pos {
            while live_cursor < live_pos.len() && live_pos[live_cursor] < pos_idx {
                live_cursor += 1;
            }
            if live_cursor < live_pos.len() && live_pos[live_cursor] == pos_idx {
                continue;
            }
            let at = positions[pos_idx as usize];
            let before_len = dead_locations.len();
            set.for_each_bit(|id| {
                dead_locations.push((at, lifetime.authorized.locs[id as usize].clone()));
            });
            if dead_locations.len() > before_len {
                scratch.dead_or_dep.mark(pos_idx);
                any_dead_or_dep = true;
            }
        }
        for &(at, ref set) in &lifetime.authorized.overflow {
            let before_len = dead_locations.len();
            set.for_each_bit(|id| {
                dead_locations.push((at, lifetime.authorized.locs[id as usize].clone()));
            });
            if dead_locations.len() > before_len {
                has_overflow_dead = true;
            }
        }
    }
    for sym in &symmetry_lifetimes {
        let mut live_cursor = 0usize;
        let live_pos = &sym.rep.live_pos;
        for &(pos_idx, ref set) in &sym.rep.authorized.by_pos {
            while live_cursor < live_pos.len() && live_pos[live_cursor] < pos_idx {
                live_cursor += 1;
            }
            if live_cursor < live_pos.len() && live_pos[live_cursor] == pos_idx {
                continue;
            }
            let at = positions[pos_idx as usize];
            let before_len = dead_locations.len();
            set.for_each_bit(|id| {
                let loc = &sym.rep.authorized.locs[id as usize];
                sym.expansion
                    .for_each_expanded(loc, |expanded| dead_locations.push((at, expanded)));
                dead_locations.push((at, loc.clone()));
            });
            if dead_locations.len() > before_len {
                scratch.dead_or_dep.mark(pos_idx);
                any_dead_or_dep = true;
            }
        }
        for &(at, ref set) in &sym.rep.authorized.overflow {
            let before_len = dead_locations.len();
            set.for_each_bit(|id| {
                let loc = &sym.rep.authorized.locs[id as usize];
                sym.expansion.for_each_expanded(loc, |expanded| {
                    dead_locations.push((at, expanded));
                });
                dead_locations.push((at, loc.clone()));
            });
            if dead_locations.len() > before_len {
                has_overflow_dead = true;
            }
        }
    }
    if dead_locations.is_empty() {
        return Ok(Candidates::new());
    }
    let dead_or_dep = &scratch.dead_or_dep;
    let dead_pos_active = |at: DescriptorPosition| -> bool {
        predecessors
            .position_index(at)
            .map_or(has_overflow_dead, |idx| dead_or_dep.is_marked(idx))
    };
    // A derived reference or call result can outlive its parent's direct uses,
    // including across a branch join where the child only survives via a block
    // parameter. Order the child before every surviving home of the parent loan
    // at positions that actually have dead-location release candidates.
    if !retained_inputs.is_empty() {
        let mut windows_at = Vec::new();
        if shared_windows.len() > 1 {
            for (birth, input, index) in shared_windows.iter() {
                let loan = &lifetimes[*index];
                for (&at, names) in &loan.authorized {
                    if !dead_pos_active(at) {
                        continue;
                    }
                    for name in names {
                        let direct = dependencies.get(at, &predecessors).map_or(0, Vec::len);
                        windows_at.push((
                            at,
                            name,
                            direct,
                            SharedWindow {
                                birth: *birth,
                                input,
                                loan,
                            },
                        ));
                    }
                }
            }
            windows_at.sort_unstable_by_key(|(at, name, ..)| (*at, *name));
        }
        let materialize_compact =
            |compact: &CompactLifetime| -> (FlatLocationMap, Option<FlatLocationMap>) {
                let auth = {
                    let mut out: FlatLocationMap = Vec::with_capacity(
                        compact.authorized.by_pos.len() + compact.authorized.overflow.len(),
                    );
                    for &(pos_idx, ref set) in &compact.authorized.by_pos {
                        let mut locs = Vec::new();
                        set.for_each_bit(|id| {
                            locs.push(compact.authorized.locs[id as usize].clone());
                        });
                        if !locs.is_empty() {
                            sort_dedup_if_needed(&mut locs);
                            out.push((positions[pos_idx as usize], locs));
                        }
                    }
                    for &(position, ref set) in &compact.authorized.overflow {
                        let mut locs = Vec::new();
                        set.for_each_bit(|id| {
                            locs.push(compact.authorized.locs[id as usize].clone());
                        });
                        if !locs.is_empty() {
                            sort_dedup_if_needed(&mut locs);
                            out.push((position, locs));
                        }
                    }
                    if !compact.authorized.overflow.is_empty()
                        && !out.is_sorted_by_key(|(position, _)| *position)
                    {
                        out.sort_unstable_by_key(|(position, _)| *position);
                    }
                    out
                };
                let surv = compact.surviving.as_ref().map(|surviving| {
                    let mut out: FlatLocationMap =
                        Vec::with_capacity(surviving.by_pos.len() + surviving.overflow.len());
                    for &(pos_idx, ref set) in &surviving.by_pos {
                        let mut locs = Vec::new();
                        set.for_each_bit(|id| locs.push(surviving.locs[id as usize].clone()));
                        if !locs.is_empty() {
                            sort_dedup_if_needed(&mut locs);
                            out.push((positions[pos_idx as usize], locs));
                        }
                    }
                    for &(position, ref set) in &surviving.overflow {
                        let mut locs = Vec::new();
                        set.for_each_bit(|id| locs.push(surviving.locs[id as usize].clone()));
                        if !locs.is_empty() {
                            sort_dedup_if_needed(&mut locs);
                            out.push((position, locs));
                        }
                    }
                    if !surviving.overflow.is_empty()
                        && !out.is_sorted_by_key(|(position, _)| *position)
                    {
                        out.sort_unstable_by_key(|(position, _)| *position);
                    }
                    out
                });
                (auth, surv)
            };
        // Build O(1) position lookup for `retained_inputs` so parent-home
        // matching skips untouched positions without binary searches or
        // quadratic `lifetimes × retained_inputs` scans.
        scratch.retained_by_pos.reset(positions.len());
        let retained_by_pos = &mut scratch.retained_by_pos;
        let indexed_retained: Vec<(
            DescriptorPosition,
            Option<u32>,
            &[(DescriptorLocation, usize)],
        )> = retained_inputs
            .iter()
            .enumerate()
            .map(|(ret_idx, (&at, inputs))| {
                let pos_idx = predecessors.position_index(at);
                let encoded = u32::try_from(ret_idx + 1).expect("retained input index fits in u32");
                *retained_by_pos.entry_mut(at, &predecessors) = encoded;
                (at, pos_idx, inputs)
            })
            .collect();
        let lookup_retained_idx = |at: DescriptorPosition| -> Option<usize> {
            let raw = retained_by_pos.get(at, &predecessors).copied().unwrap_or(0);
            retained_input_index(raw)
        };
        // Find the loans that supplied each input at birth, before edge
        // cleanup can retire their descriptor homes.
        let mut lenders = vec![Vec::new(); lifetimes.len()];
        let mut any_lender = false;
        for (index, parent) in lifetimes.iter().enumerate() {
            if parent.authorized.len() <= indexed_retained.len() {
                for (at, authorities) in &parent.authorized {
                    let Some(retained_index) = lookup_retained_idx(*at) else {
                        continue;
                    };
                    for (input, child) in indexed_retained[retained_index].2 {
                        if authorities.contains(input) && lenders[*child].last() != Some(&index) {
                            lenders[*child].push(index);
                            any_lender = true;
                        }
                    }
                }
            } else {
                for &(at, _, inputs) in &indexed_retained {
                    let Some(authorities) = parent.authorized.get(&at) else {
                        continue;
                    };
                    for (input, child) in inputs {
                        if authorities.contains(input) && lenders[*child].last() != Some(&index) {
                            lenders[*child].push(index);
                            any_lender = true;
                        }
                    }
                }
            }
        }
        let mut any_descendant = false;
        let mut descendants = if any_lender {
            vec![Vec::new(); lifetimes.len()]
        } else {
            Vec::new()
        };
        if any_lender {
            let mut visited = vec![usize::MAX; lifetimes.len()];
            let mut pending = Vec::new();
            for (child, loan) in lifetimes.iter().enumerate() {
                if lenders[child].is_empty() {
                    continue;
                }
                visited[child] = child;
                pending.extend_from_slice(&lenders[child]);
                while let Some(index) = pending.pop() {
                    if std::mem::replace(&mut visited[index], child) == child {
                        continue;
                    }
                    let parent = &lifetimes[index];
                    let missing_home = record_parent_homes(
                        &predecessors,
                        loan,
                        ParentHomes::FlatMap(&parent.authorized),
                        Some(ParentHomes::FlatMap(&parent.surviving)),
                        &mut *dependencies,
                        &mut *live,
                        dead_pos_active,
                    );
                    // A child may survive the intermediate descriptor. Where
                    // that descriptor no longer has a home, there is no slot to
                    // carry the ordering edge. Follow its original lenders.
                    if missing_home {
                        descendants[index].push(child);
                        any_descendant = true;
                        pending.extend_from_slice(&lenders[index]);
                    }
                }
            }
        }
        // Owned inputs represented by compact or symmetric lifetimes are
        // leaves of this ancestry walk. Match descendants at the same birth
        // and exact path as the intermediate loan.
        if any_descendant {
            let mut expanded: Vec<(DescriptorPosition, (DescriptorLocation, usize))> = Vec::new();
            for (&at, inputs) in retained_inputs.iter() {
                for (input, child) in inputs {
                    for &descendant in &descendants[*child] {
                        expanded.push((at, (input.clone(), descendant)));
                    }
                }
            }
            for (at, entry) in expanded {
                retained_inputs.push(at, entry);
            }
        }
        // Re-bind slices after `retained_inputs` buckets may have grown above.
        let indexed_retained: Vec<(
            DescriptorPosition,
            Option<u32>,
            &[(DescriptorLocation, usize)],
        )> = retained_inputs
            .iter()
            .map(|(&at, inputs)| (at, predecessors.position_index(at), inputs))
            .collect();
        let retained_root_mask = indexed_retained.iter().fold(0u64, |mask, (_, _, inputs)| {
            inputs.iter().fold(mask, |inner, (input, _)| {
                inner | (1u64 << (input.root.get() & 63))
            })
        });
        scratch.matched_child.clear_and_resize(lifetimes.len());
        for parent in compact_lifetimes.iter() {
            if parent.authorized.is_empty() {
                continue;
            }
            let parent_root_mask = parent
                .authorized
                .locs
                .iter()
                .fold(0u64, |mask, loc| mask | (1u64 << (loc.root.get() & 63)));
            if (parent_root_mask & retained_root_mask) == 0 {
                continue;
            }
            let single_loc = if let [only] = parent.authorized.locs.as_slice() {
                Some(only)
            } else {
                None
            };
            scratch.matched_child.clear();
            let parent_homes = ParentHomes::Compact {
                compact: &parent.authorized,
                predecessors: &predecessors,
            };
            let parent_surv = parent.surviving.as_ref().map(|surv| ParentHomes::Compact {
                compact: surv,
                predecessors: &predecessors,
            });
            let mut check_match =
                |auth_set: &crate::descriptors::descriptor_lifetimes::LocSet,
                 inputs: &[(DescriptorLocation, usize)]| {
                    for (input, child) in inputs {
                        if scratch.matched_child.is_marked(*child as u32) {
                            continue;
                        }
                        let matched = match single_loc {
                            Some(only) => only == input && auth_set.contains(0),
                            None => parent
                                .authorized
                                .loc_id(input)
                                .is_some_and(|id| auth_set.contains(id)),
                        };
                        if matched {
                            scratch.matched_child.mark(*child as u32);
                            record_parent_homes(
                                &predecessors,
                                &lifetimes[*child],
                                parent_homes,
                                parent_surv,
                                dependencies,
                                live,
                                dead_pos_active,
                            );
                        }
                    }
                };
            if parent.authorized.by_pos.len() + parent.authorized.overflow.len()
                <= indexed_retained.len()
            {
                for &(pos_idx, ref auth_set) in &parent.authorized.by_pos {
                    let raw = retained_by_pos.by_pos[pos_idx as usize];
                    if let Some(index) = retained_input_index(raw) {
                        check_match(auth_set, indexed_retained[index].2);
                    }
                }
                if !retained_by_pos.overflow.is_empty() {
                    for &(at, ref auth_set) in &parent.authorized.overflow {
                        if let Some(&raw) = retained_by_pos.overflow.get(&at) {
                            check_match(auth_set, indexed_retained[(raw - 1) as usize].2);
                        }
                    }
                }
            } else {
                for &(at, pos_idx, inputs) in &indexed_retained {
                    let auth_set = match pos_idx {
                        Some(position_index) => parent.authorized.set_at_pos(position_index),
                        None => parent.authorized.set_at_overflow(at),
                    };
                    if let Some(auth_set) = auth_set {
                        check_match(auth_set, inputs);
                    }
                }
            }
        }
        for parent in &symmetry_lifetimes {
            if parent.rep.authorized.is_empty() {
                continue;
            }
            let parent_root_mask = parent
                .rep
                .authorized
                .locs
                .iter()
                .fold(0u64, |mask, loc| mask | (1u64 << (loc.root.get() & 63)));
            if (parent_root_mask & retained_root_mask) == 0 {
                continue;
            }
            let mut materialized: Option<(FlatLocationMap, Option<FlatLocationMap>)> = None;
            let mut parent_roots: Option<Vec<PlaceId>> = None;
            let mut check_sym_match =
                |auth_set: &crate::descriptors::descriptor_lifetimes::LocSet,
                 inputs: &[(DescriptorLocation, usize)]| {
                    let mut auth_at_pos: Option<Vec<DescriptorLocation>> = None;
                    for (input, child) in inputs {
                        let roots = parent_roots.get_or_insert_with(|| {
                            let mut roots: Vec<PlaceId> = parent
                                .rep
                                .authorized
                                .locs
                                .iter()
                                .map(|loc| loc.root)
                                .collect();
                            sort_dedup_if_needed(&mut roots);
                            roots
                        });
                        if roots.binary_search(&input.root).is_err() {
                            continue;
                        }
                        let direct_hit = parent
                            .rep
                            .authorized
                            .loc_id(input)
                            .is_some_and(|id| auth_set.contains(id));
                        if direct_hit {
                            let (auth_map, surv_map) = materialized
                                .get_or_insert_with(|| materialize_compact(&parent.rep));
                            record_parent_homes(
                                &predecessors,
                                &lifetimes[*child],
                                ParentHomes::Flat(auth_map),
                                surv_map.as_deref().map(ParentHomes::Flat),
                                &mut *dependencies,
                                &mut *live,
                                dead_pos_active,
                            );
                        }
                        let authorities = auth_at_pos.get_or_insert_with(|| {
                            let mut list = Vec::new();
                            auth_set.for_each_bit(|id| {
                                list.push(parent.rep.authorized.locs[id as usize].clone());
                            });
                            sort_dedup_if_needed(&mut list);
                            list
                        });
                        if parent.expansion.matches_input(input, authorities) {
                            let (auth_map, surv_map) = materialized
                                .get_or_insert_with(|| materialize_compact(&parent.rep));
                            parent.expansion.for_each_matching_parent(
                                input,
                                authorities,
                                auth_map,
                                surv_map.as_deref().unwrap_or(&[]),
                                |mapped_auth, mapped_surv| {
                                    record_parent_homes(
                                        &predecessors,
                                        &lifetimes[*child],
                                        ParentHomes::Flat(mapped_auth),
                                        Some(ParentHomes::Flat(mapped_surv)),
                                        &mut *dependencies,
                                        &mut *live,
                                        dead_pos_active,
                                    );
                                },
                            );
                        }
                    }
                };
            if parent.rep.authorized.by_pos.len() + parent.rep.authorized.overflow.len()
                <= indexed_retained.len()
            {
                for &(pos_idx, ref auth_set) in &parent.rep.authorized.by_pos {
                    let raw = retained_by_pos.by_pos[pos_idx as usize];
                    if let Some(index) = retained_input_index(raw) {
                        check_sym_match(auth_set, indexed_retained[index].2);
                    }
                }
                if !retained_by_pos.overflow.is_empty() {
                    for &(at, ref auth_set) in &parent.rep.authorized.overflow {
                        if let Some(&raw) = retained_by_pos.overflow.get(&at) {
                            check_sym_match(auth_set, indexed_retained[(raw - 1) as usize].2);
                        }
                    }
                }
            } else {
                for &(at, pos_idx, inputs) in &indexed_retained {
                    let auth_set = match pos_idx {
                        Some(position_index) => parent.rep.authorized.set_at_pos(position_index),
                        None => parent.rep.authorized.set_at_overflow(at),
                    };
                    if let Some(auth_set) = auth_set {
                        check_sym_match(auth_set, inputs);
                    }
                }
            }
        }
        for windows in windows_at.chunk_by(|left, right| left.0 == right.0) {
            if windows.len() < 2 {
                continue;
            }
            let (at, _, direct, _) = windows[0];
            let first_birth = windows[0].3.birth;
            if windows.iter().all(|entry| entry.3.birth == first_birth) {
                continue;
            }
            let edges = dependencies.entry_mut(at, &predecessors);
            if edges.len() <= direct {
                continue;
            }
            // An outer window also authorizes its descendants. Precompute the
            // unique innermost window once per distinct home in `windows`.
            let mut innermost_by_home: Vec<(&DescriptorLocation, Option<&SharedWindow>)> =
                Vec::new();
            for owners in windows.chunk_by(|left, right| left.1 == right.1) {
                let home = owners[0].1;
                let winner = if owners.len() == 1 {
                    Some(&owners[0].3)
                } else {
                    owners.iter().map(|entry| &entry.3).find(|candidate| {
                        owners.iter().all(|(_, _, _, other)| {
                            other.birth == candidate.birth
                                || other
                                    .loan
                                    .authorized
                                    .get(&candidate.birth)
                                    .is_some_and(|names| names.contains(candidate.input))
                        })
                    })
                };
                innermost_by_home.push((home, winner));
            }
            let innermost = |name: &DescriptorLocation| -> Option<&SharedWindow> {
                let home_index = innermost_by_home
                    .binary_search_by_key(&name, |(home, _)| *home)
                    .ok()?;
                innermost_by_home[home_index].1
            };
            let mut index = 0;
            edges.retain(|(child, parent)| {
                index += 1;
                index <= direct
                    || !matches!(
                        (innermost(child), innermost(parent)),
                        (Some(left), Some(right)) if left.birth != right.birth
                            && !left.supplies(right) && !right.supplies(left)
                    )
            });
        }
    }
    sort_dedup_if_needed(dead_locations);
    for lifetime in lifetimes.drain(..) {
        for (at, locations) in lifetime.authorized {
            if locations.is_empty() || !lifetime.live.contains(&at) {
                continue;
            }
            let active = predecessors.position_index(at).map_or_else(
                || {
                    has_overflow_dead
                        && dead_locations
                            .binary_search_by_key(&at, |(position, _)| *position)
                            .is_ok()
                },
                |position_index| dead_or_dep.is_marked(position_index),
            );
            if active {
                live.entry_mut(at, &predecessors).extend(locations);
            }
        }
    }
    if any_dead_or_dep {
        for lifetime in compact_lifetimes.iter() {
            if lifetime.live_pos.is_empty() || lifetime.authorized.by_pos.is_empty() {
                continue;
            }
            let mut live_cursor = 0usize;
            let live_pos = &lifetime.live_pos;
            for &(pos_idx, ref set) in &lifetime.authorized.by_pos {
                if !dead_or_dep.is_marked(pos_idx) {
                    continue;
                }
                while live_cursor < live_pos.len() && live_pos[live_cursor] < pos_idx {
                    live_cursor += 1;
                }
                if live_cursor < live_pos.len() && live_pos[live_cursor] == pos_idx {
                    let target = &mut live.by_pos[pos_idx as usize];
                    set.for_each_bit(|id| {
                        target.push(lifetime.authorized.locs[id as usize].clone());
                    });
                }
            }
        }
        for sym in &symmetry_lifetimes {
            if sym.rep.live_pos.is_empty() || sym.rep.authorized.by_pos.is_empty() {
                continue;
            }
            let mut live_cursor = 0usize;
            let live_pos = &sym.rep.live_pos;
            for &(pos_idx, ref set) in &sym.rep.authorized.by_pos {
                if !dead_or_dep.is_marked(pos_idx) {
                    continue;
                }
                while live_cursor < live_pos.len() && live_pos[live_cursor] < pos_idx {
                    live_cursor += 1;
                }
                if live_cursor < live_pos.len() && live_pos[live_cursor] == pos_idx {
                    let target = &mut live.by_pos[pos_idx as usize];
                    set.for_each_bit(|id| {
                        let loc = &sym.rep.authorized.locs[id as usize];
                        sym.expansion.for_each_expanded(loc, |expanded| {
                            target.push(expanded);
                        });
                        target.push(loc.clone());
                    });
                }
            }
        }
    }
    for (position, bucket) in live.by_pos[..positions.len()].iter_mut().enumerate() {
        if dead_or_dep.is_marked(position as u32) {
            sort_dedup_if_needed(bucket);
        }
    }
    if has_overflow_dead {
        for (_, bucket) in live.iter_overflow_mut() {
            sort_dedup_if_needed(bucket);
        }
    }
    // A parent descriptor backs every child, even when the parent has no
    // direct observation left. Closing only its own use interval would erase
    // the resource the child's permission still depends on.
    let live_parents = &mut scratch.live_parents;
    for (position, edges) in dependencies.by_pos[..positions.len()]
        .iter_mut()
        .enumerate()
    {
        if dead_or_dep.is_marked(position as u32) && !edges.is_empty() {
            sort_dedup_if_needed(edges);
            live_parents.propagate(edges, &mut live.by_pos[position]);
        }
    }
    if has_overflow_dead {
        for (position, edges) in dependencies.iter_overflow_mut() {
            if !edges.is_empty() {
                sort_dedup_if_needed(edges);
                live_parents.propagate(edges, live.entry_mut(position, &predecessors));
            }
        }
    }
    let mut resolved_segments_by_type: StructuralTypeTable<ResolvedSegmentTable> =
        StructuralTypeTable::new();
    let mut candidates = Candidates::new();
    let selected = &mut scratch.selected;
    let release_order = &mut scratch.release_order;
    let mut dead_drain = dead_locations.drain(..).peekable();
    while let Some(&(at, _)) = dead_drain.peek() {
        let live_slice = live.get(at, &predecessors).map_or(&[][..], Vec::as_slice);
        let mut live_cursor = 0usize;
        selected.clear();
        'locations: while let Some((_, location)) =
            dead_drain.next_if(|(position, _)| *position == at)
        {
            while live_cursor < live_slice.len() && live_slice[live_cursor] < location {
                live_cursor += 1;
            }
            if live_slice.get(live_cursor) == Some(&location) {
                continue;
            }
            let root_type = prepared
                .place_types
                .get(&location.root)
                .copied()
                .ok_or_else(|| {
                    Error::at_position_in(
                        machine.id,
                        body,
                        at,
                        None,
                        ErrorKind::InvalidIdentity,
                        "reference disposition lost its root type",
                    )
                })?;
            let segment_table = resolved_segments_by_type
                .get_or_insert_with(root_type, ResolvedSegmentTable::default);
            let Some(resolved_segments) =
                segment_table.get_or_try_insert_with(&location.path, || {
                    let (resolved_seq, _) = type_index
                        .resolved_path(root_type, &location.path, |_, view, _| {
                            match type_index.find(view)?.shape {
                                terminal_psi::StructuralTypeShape::ElementView {
                                    element, ..
                                } => Some(element),
                                _ => None,
                            }
                        })
                        .ok_or_else(|| {
                            Error::at_position_in(
                                machine.id,
                                body,
                                at,
                                None,
                                ErrorKind::InvalidIdentity,
                                "reference disposition has no exact owned path",
                            )
                        })?;
                    if !crate::projection_stays_in_inline_storage(
                        type_index,
                        root_type,
                        &resolved_seq,
                    ) {
                        return Ok(None);
                    }
                    let Some(tip) =
                        crate::runtime_structural_path_tip(type_index, root_type, &resolved_seq)
                    else {
                        return Err(Error::at_position_in(
                            machine.id,
                            body,
                            at,
                            None,
                            ErrorKind::InvalidIdentity,
                            "reference disposition lost its leaf type",
                        ));
                    };
                    Ok(tip.shape.is_borrowed_descriptor().then_some(resolved_seq))
                })?
            else {
                continue;
            };
            for (position, segment) in location.path.iter().enumerate() {
                let crate::descriptor_lifetimes::DescriptorPathSegment::Case(case) = segment else {
                    continue;
                };
                let predicate = crate::descriptor_results::DescriptorCasePredicate {
                    subject: DescriptorLocation {
                        root: location.root,
                        path: location.path[..position].to_vec(),
                    }
                    .into(),
                    case: *case,
                };
                // A possible payload is not an actual descriptor. Propose an
                // inline release only for an established case; ordinary
                // guarded whole-carrier cleanup still owns the other paths.
                if !analysis.case_is_established(machine.id, at, &predicate) {
                    continue 'locations;
                }
            }
            let root = location.root;
            selected.push((
                location,
                Some(Candidate {
                    argument: StructuralArgument {
                        place: root,
                        path: resolved_segments.into(),
                        access: StructuralAccess::Owned,
                    },
                }),
            ));
        }
        if selected.is_empty() {
            continue;
        }
        let dependencies_here = dependencies
            .get(at, &predecessors)
            .map(Vec::as_slice)
            .unwrap_or_default();
        if dependencies_here.is_empty() {
            candidates.releases.extend(
                selected
                    .drain(..)
                    .map(|(_, candidate)| candidate.expect("unpruned reference end")),
            );
        } else if !release_order.emit(selected, dependencies_here, &mut candidates.releases) {
            let fallback_operation = cyclic_birth_operation_in(body, retained_inputs, selected);
            return Err(Error::at_position_in(
                machine.id,
                body,
                at,
                fallback_operation,
                ErrorKind::CyclicAncestry,
                "reference disposition has cyclic descriptor-storage ancestry",
            ));
        }
        candidates.finish_append(at);
    }
    Ok(candidates)
}
