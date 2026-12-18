// Builds a call `Summary` for `PrepareWorker` targets by validating that every
// worker result slot only retains entry-argument or independent origins.

use super::*;

struct WorkerPacket<'a> {
    slot_index: usize, // Index into `PrepareWorker::contents` holding the activation packet.
    origin_index: usize, // Index into that slot's `origins` pointing to the `ProducedContents` owner.
    backing: &'a ActivationBacking<DescriptorStoredOrigin>, // Declared worker-result table whose rows must all be populated by the worker body.
}

fn find_worker_packet(contents: &[DescriptorResultSlot]) -> Option<WorkerPacket<'_>> {
    for (slot_index, slot) in contents.iter().enumerate() {
        for (origin_index, origin) in slot.origins.iter().enumerate() {
            if let DescriptorStoredOrigin::ProducedContents(owner) = origin
                && let Some(backing) = &owner.activation_backing
            {
                return Some(WorkerPacket {
                    slot_index,
                    origin_index,
                    backing,
                });
            }
        }
    }
    None
}

// Preparation retains the worker's entry argument and independent storage only.
fn origin_allowed_in_prepared_worker(origin: &DescriptorStoredOrigin) -> bool {
    matches!(
        origin,
        DescriptorStoredOrigin::IncomingSlot { position: 0, .. }
            | DescriptorStoredOrigin::Literal { .. }
            | DescriptorStoredOrigin::Empty
    )
}

/// Preserve the same entry-argument sources that ordinary body analysis proved
/// for each result slot. A worker can return those loans after its owner has
/// parked and resumed in other callers. Preparation only takes custody.
pub(super) fn prepared_worker_summary(
    target: &DescriptorInvocationTarget,
    body: &Summary,
) -> Option<Summary> {
    let DescriptorInvocationTarget::PrepareWorker {
        results, contents, ..
    } = target
    else {
        return None;
    };
    if !body.result.unknown().is_empty() {
        return None;
    }
    let packet = find_worker_packet(contents)?;
    let backing = packet.backing;
    let slots = body.result.slots().map_or(&[][..], Vec::as_slice);
    let body_contents = body.result.contents();
    let body_slots = || slots.iter().chain(body_contents);

    // Resolve each path once. One scratch slice holds the destination of
    // each body slot and the number of additional origins per packet row.
    let slot_count = slots.len() + body_contents.len();
    let scratch_len = slot_count + backing.worker_result.len();
    let mut inline = [0usize; 16];
    let mut larger;
    let scratch = if scratch_len <= inline.len() {
        &mut inline[..scratch_len]
    } else {
        larger = vec![0; scratch_len];
        larger.as_mut_slice()
    };
    let (destinations, additions) = scratch.split_at_mut(slot_count);
    for (slot, destination) in body_slots().zip(destinations.iter_mut()) {
        let index = backing.worker_result_index(&slot.path)?;
        if !slot.origins.iter().all(origin_allowed_in_prepared_worker) {
            return None;
        }
        *destination = index;
        additions[index] += slot.origins.len();
    }
    if backing
        .worker_result
        .iter()
        .zip(additions.iter())
        .any(|((_, sources), &count)| sources.is_empty() && count == 0)
    {
        return None;
    }

    // Every result is covered. The clone preserves the packet's row order.
    let mut contents = contents.clone();
    let DescriptorStoredOrigin::ProducedContents(owner) =
        &mut contents[packet.slot_index].origins[packet.origin_index]
    else {
        return None;
    };
    let output_backing = owner.activation_backing.as_mut()?;
    output_backing.worker_result.append_sources_by_row(
        additions,
        body_slots()
            .zip(destinations.iter())
            .map(|(slot, &destination)| (destination, slot.origins.as_slice())),
    );
    Some(Summary {
        result: ResultObservations::Observed {
            slots: Some(results.clone()),
            contents,
            unknown: Vec::new(),
        },
        result_cases: Default::default(),
        effects: EffectObservations::Observed(Vec::new()),
        invalidates_contents: false,
        storage_frame: StorageFrame::unknown(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BoundaryMachineId, OperationId};

    fn worker_target(
        worker_result: Vec<(Vec<DescriptorPathSegment>, Vec<DescriptorStoredOrigin>)>,
    ) -> DescriptorInvocationTarget {
        let worker = MachineId::new(1).unwrap();
        let mut worker_result_table = super::super::WorkerResultTable::default();
        for (path, origins) in worker_result {
            worker_result_table.push(&path, origins);
        }
        let owner = ProducedContents {
            producer: DescriptorInvocationSite {
                machine: MachineId::new(2).unwrap(),
                owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
            },
            path: vec![DescriptorPathSegment::UnknownContents],
            structural_type: StructuralTypeId::new(1).unwrap(),
            lifetime_dependencies: Vec::new(),
            activation_backing: Some(ActivationBacking {
                preparation: BoundaryMachineId::new(1).unwrap(),
                sources: vec![],
                worker_result: worker_result_table,
            }),
        };
        DescriptorInvocationTarget::PrepareWorker {
            worker,
            results: Vec::new(),
            contents: vec![DescriptorResultSlot {
                path: owner.path.clone(),
                origins: vec![DescriptorStoredOrigin::ProducedContents(owner)],
            }],
        }
    }

    #[test]
    fn worker_packet_selects_the_first_backed_origin_within_its_slot() {
        let DescriptorInvocationTarget::PrepareWorker { mut contents, .. } =
            worker_target(Vec::new())
        else {
            panic!("expected a prepared worker");
        };
        let mut unbacked = contents[0].clone();
        let DescriptorStoredOrigin::ProducedContents(owner) = &mut unbacked.origins[0] else {
            panic!("expected produced contents");
        };
        owner.activation_backing = None;
        assert!(find_worker_packet(std::slice::from_ref(&unbacked)).is_none());
        contents[0].origins.insert(0, DescriptorStoredOrigin::Empty);
        contents.insert(0, unbacked);
        contents.push(contents[1].clone());
        let packet = find_worker_packet(&contents).unwrap();
        assert_eq!((packet.slot_index, packet.origin_index), (1, 1));
        assert!(!origin_allowed_in_prepared_worker(&contents[1].origins[1]));
    }

    #[test]
    fn entry_contents_are_not_an_incoming_slot() {
        let contents = DescriptorStoredOrigin::IncomingContents {
            position: 0,
            steps: Vec::new(),
            projection: Projection::new(&[]),
        };
        assert!(!origin_allowed_in_prepared_worker(&contents));
        assert!(origin_allowed_in_prepared_worker(
            &DescriptorStoredOrigin::Empty
        ));
        assert!(origin_allowed_in_prepared_worker(
            &DescriptorStoredOrigin::Literal {
                machine: MachineId::new(1).unwrap(),
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            }
        ));
    }

    #[test]
    fn only_the_selected_workers_entry_loans_can_be_returned_by_preparation() {
        let value_path = Vec::new();
        let target = worker_target(vec![(value_path.clone(), Vec::new())]);
        let body = |position| Summary {
            result: ResultObservations::Observed {
                slots: Some(vec![DescriptorResultSlot {
                    path: value_path.clone(),
                    origins: vec![DescriptorStoredOrigin::IncomingSlot {
                        position,
                        path: vec![],
                    }],
                }]),
                contents: vec![],
                unknown: vec![],
            },
            result_cases: Default::default(),
            effects: EffectObservations::Incomplete {
                observed: vec![],
                unobserved: None,
            },
            invalidates_contents: true,
            storage_frame: StorageFrame::unknown(),
        };
        let summary = prepared_worker_summary(&target, &body(0)).unwrap();
        let [result] = summary.result.contents() else {
            panic!("one prepared owner")
        };
        let [DescriptorStoredOrigin::ProducedContents(owner)] = result.origins.as_slice() else {
            panic!("owner keeps its inputs")
        };
        let sources = owner
            .activation_backing
            .as_ref()
            .unwrap()
            .worker_result_get(&value_path)
            .unwrap();
        assert!(matches!(
            sources,
            [DescriptorStoredOrigin::IncomingSlot { position: 0, .. }]
        ));
        assert!(summary.effects.observed().unwrap().is_empty());
        assert!(!summary.invalidates_contents);
        assert!(prepared_worker_summary(&target, &body(1)).is_none());

        // Empty body results leave `worker_result` unfilled and fail closed.
        let empty_body = Summary {
            result: ResultObservations::Observed {
                slots: Some(Vec::new()),
                contents: Vec::new(),
                unknown: Vec::new(),
            },
            result_cases: Default::default(),
            effects: EffectObservations::Observed(Vec::new()),
            invalidates_contents: false,
            storage_frame: StorageFrame::unknown(),
        };
        assert!(prepared_worker_summary(&target, &empty_body).is_none());
    }

    #[test]
    fn worker_bindings_cover_each_path_before_reusing_the_packet() {
        let path = |index| vec![DescriptorPathSegment::FixedIndex(index)];
        for count in [2, 10] {
            let target = worker_target((0..count).map(|index| (path(index), Vec::new())).collect());
            let partial = |index| DescriptorResultSlot {
                path: path(index),
                origins: vec![DescriptorStoredOrigin::Empty],
            };
            let body = |slots, contents| Summary {
                result: ResultObservations::Observed {
                    slots: Some(slots),
                    contents,
                    unknown: Vec::new(),
                },
                result_cases: Default::default(),
                effects: EffectObservations::Observed(Vec::new()),
                invalidates_contents: false,
                storage_frame: StorageFrame::unknown(),
            };
            let prefix = || (0..count - 1).rev().map(partial).collect();
            assert!(prepared_worker_summary(&target, &body(prefix(), vec![])).is_none());
            assert!(
                prepared_worker_summary(&target, &body(vec![], vec![partial(count - 1)])).is_none()
            );
            assert!(
                prepared_worker_summary(&target, &body(prefix(), vec![partial(count)])).is_none()
            );

            let repeated = DescriptorResultSlot {
                path: path(0),
                origins: vec![DescriptorStoredOrigin::IncomingSlot {
                    position: 0,
                    path: vec![],
                }],
            };
            let complete = body(prefix(), vec![partial(count - 1), repeated]);
            let summary = prepared_worker_summary(&target, &complete).unwrap();
            let DescriptorStoredOrigin::ProducedContents(owner) =
                &summary.result.contents()[0].origins[0]
            else {
                panic!("prepared owner")
            };
            let backing = owner.activation_backing.as_ref().unwrap();
            assert!(matches!(
                backing.worker_result_get(&path(0)).unwrap(),
                [
                    DescriptorStoredOrigin::Empty,
                    DescriptorStoredOrigin::IncomingSlot { position: 0, .. }
                ]
            ));
            for index in 1..count {
                assert!(matches!(
                    backing.worker_result_get(&path(index)).unwrap(),
                    [DescriptorStoredOrigin::Empty]
                ));
            }

            let prefilled = worker_target(vec![
                (path(0), vec![DescriptorStoredOrigin::Empty]),
                (path(1), Vec::new()),
            ]);
            assert!(prepared_worker_summary(&prefilled, &body(vec![partial(1)], vec![])).is_some());
            let mut unknown = complete;
            if let ResultObservations::Observed { unknown, .. } = &mut unknown.result {
                unknown.push(path(0));
            }
            assert!(prepared_worker_summary(&target, &unknown).is_none());
        }
    }
}
