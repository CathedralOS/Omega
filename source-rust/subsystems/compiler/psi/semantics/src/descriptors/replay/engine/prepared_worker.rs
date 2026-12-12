use super::*;

/// Preserve the same entry-argument sources that ordinary body replay proved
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
    let (packet_slot_index, packet_origin_index, packet_ref) =
        contents.iter().enumerate().find_map(|(slot_index, slot)| {
            slot.origins
                .iter()
                .enumerate()
                .find_map(|(origin_index, origin)| {
                    let DescriptorStoredOrigin::ProducedContents(owner) = origin else {
                        return None;
                    };
                    let backing = owner.activation_backing.as_ref()?;
                    Some((slot_index, origin_index, backing))
                })
        })?;
    let body_slots = || {
        body.result
            .slots()
            .into_iter()
            .flatten()
            .chain(body.result.contents())
    };
    let mut has_any_origin = false;
    for slot in body_slots() {
        if !packet_ref.worker_result_contains(&slot.path) {
            return None;
        }
        for origin in &slot.origins {
            // These denote actual entry values, or independent literal/empty
            // storage. Other origins can be created or modified while running.
            if !matches!(
                origin,
                DescriptorStoredOrigin::IncomingSlot { position: 0, .. }
                    | DescriptorStoredOrigin::Literal { .. }
                    | DescriptorStoredOrigin::Empty
            ) {
                return None;
            }
            has_any_origin = true;
        }
    }
    if !has_any_origin && packet_ref.has_empty_worker_result() {
        return None;
    }
    let mut contents = contents.clone();
    let DescriptorStoredOrigin::ProducedContents(owner) =
        &mut contents[packet_slot_index].origins[packet_origin_index]
    else {
        return None;
    };
    let packet = owner.activation_backing.as_mut()?;
    for slot in body_slots() {
        let binding = packet.worker_result_get_mut(&slot.path)?;
        binding.extend(slot.origins.iter().cloned());
    }
    if packet.has_empty_worker_result() {
        return None;
    }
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

    #[test]
    fn only_the_selected_workers_entry_loans_can_be_returned_by_preparation() {
        let worker = MachineId::new(1).unwrap();
        let value_path = Vec::new();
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
                worker_result: vec![(value_path.clone(), Vec::new())],
            }),
        };
        let target = DescriptorInvocationTarget::PrepareWorker {
            worker,
            results: Vec::new(),
            contents: vec![DescriptorResultSlot {
                path: owner.path.clone(),
                origins: vec![DescriptorStoredOrigin::ProducedContents(owner)],
            }],
        };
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
}
