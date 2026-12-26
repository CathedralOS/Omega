// Support for descriptor_results::invocation: builds descriptor invocations for owned-activation lifecycle calls (prepare, step, resume, lease) that carry an execution owner's loans and caller-supplied stack.
use super::*;
use crate::calls::owned_activation::{
    self, OpenLeaseShape, PreparationShape, ResumeLeaseShape, ResumeShape, StepShape,
};
use crate::descriptors::descriptor_lifetimes::descriptor_location;
use language_core::sealed_intrinsics::ActivationOperation;
use semantic_vocabulary::{BoundaryMachineId, StructuralCaseId, StructuralFieldId};
use terminal_psi::{BoundaryMachineDeclaration, BoundaryMachineResult, TerminalMachineResult};

enum Transfer {
    Prepare(PreparationShape),
    Step(StepShape),
    Resume(ResumeShape),
    OpenLease(OpenLeaseShape),
    ResumeLease(ResumeLeaseShape),
}

impl Transfer {
    fn checked(
        module: &TerminalModule,
        boundary: &BoundaryMachineDeclaration,
        control: ActivationOperation,
    ) -> Result<Self, &'static str> {
        match control {
            ActivationOperation::Prepare => {
                owned_activation::prepare_shape(module, boundary).map(Self::Prepare)
            }
            ActivationOperation::StepFixed
            | ActivationOperation::StepFixedProgress
            | ActivationOperation::StepSplit
            | ActivationOperation::StepSplitProgress => owned_activation::step_shape(
                module,
                boundary,
                owned_activation::preparation_for(module, boundary)?,
            )
            .map(Self::Step),
            ActivationOperation::Resume => owned_activation::resume_shape(
                module,
                boundary,
                owned_activation::preparation_for(module, boundary)?,
            )
            .map(Self::Resume),
            ActivationOperation::OpenLease => owned_activation::open_lease_shape(
                module,
                boundary,
                owned_activation::preparation_for(module, boundary)?,
            )
            .map(Self::OpenLease),
            ActivationOperation::ResumeLease => owned_activation::resume_lease_shape(
                module,
                boundary,
                owned_activation::preparation_for(module, boundary)?,
            )
            .map(Self::ResumeLease),
            ActivationOperation::Park
            | ActivationOperation::ParkShared
            | ActivationOperation::ParkMutable
            | ActivationOperation::LeaseGet
            | ActivationOperation::LeaseGetMutable => {
                Err("operation does not transfer an execution owner")
            }
        }
    }
}

fn field(case: StructuralCaseId, member: StructuralFieldId) -> [DescriptorPathSegment; 2] {
    [
        DescriptorPathSegment::Case(case),
        DescriptorPathSegment::Field(member),
    ]
}

fn backing_from_owner(
    preparation: BoundaryMachineId,
    worker_result: Option<Vec<DescriptorPathSegment>>,
) -> DescriptorStoredOrigin {
    DescriptorStoredOrigin::OwnerBacking(dataflow::OwnerBacking {
        preparation,
        worker_result,
        owner: std::sync::Arc::new(DescriptorStoredOrigin::IncomingSlot {
            position: 0,
            path: vec![DescriptorPathSegment::UnknownContents],
        }),
        projection: Projection::new(&[]),
    })
}

// Sort in the packet's own storage. Only unique paths need an owner query.
fn worker_result_rows(
    inventory: dataflow::DescriptorSlotInventory,
    incoming_preparation: Option<BoundaryMachineId>,
) -> dataflow::WorkerResultTable<DescriptorStoredOrigin> {
    let mut paths: Vec<Vec<DescriptorPathSegment>> =
        Vec::with_capacity(inventory.slots.len() + inventory.unknown_contents.len());
    paths.extend(inventory.into_observations().map(|location| location.path));
    if !paths.is_sorted_by(|left, right| left < right) {
        paths.sort_unstable();
        paths.dedup();
    }
    let mut table = dataflow::WorkerResultTable::default();
    for path in paths {
        if let Some(preparation) = incoming_preparation {
            let origin = backing_from_owner(preparation, Some(path.clone()));
            table.push(&path, std::iter::once(origin));
        } else {
            table.push(&path, std::iter::empty());
        }
    }
    table
}

pub(super) fn invocation(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    boundary: &BoundaryMachineDeclaration,
    kind: DescriptorSlotKind,
    failure_detail: &mut Option<&'static str>,
    step: &mut crate::descriptor_lifetimes::DescriptorFlowStep,
) -> Option<DescriptorInvocation> {
    let terminal_psi::CheckedBoundaryExecution::OwnedActivation(control) =
        boundary.declaration.as_ref()?.execution
    else {
        return None;
    };
    let transfer = Transfer::checked(module, boundary, control)
        .inspect_err(|detail| *failure_detail = Some(*detail))
        .ok()?;
    let terminal_psi::OperationResult::Structural(out) = &operation.result else {
        return None;
    };
    let BoundaryMachineResult::Structural(expected) = &boundary.result else {
        return None;
    };
    let OperationKind::BoundaryCall {
        structural_arguments,
        ..
    } = &operation.kind
    else {
        return None;
    };
    let formals = &boundary.structural_parameters;
    let (result, next, owner_type, preparation) = match &transfer {
        Transfer::Prepare(shape) => (
            shape.result,
            Some(field(shape.ready, shape.owner)),
            shape.owner_type,
            shape.selected.preparation,
        ),
        Transfer::Step(shape) => (
            shape.result,
            Some(field(shape.parked, shape.owner)),
            shape.suspended_owner,
            shape.selected.preparation,
        ),
        Transfer::Resume(shape) => (
            shape.result,
            Some(field(shape.ready, shape.ready_field)),
            shape.ready_owner,
            shape.selected.preparation,
        ),
        Transfer::OpenLease(shape) => (
            shape.result,
            Some(field(shape.leased, shape.leased_field)),
            shape.lease_owner,
            shape.selected.preparation,
        ),
        Transfer::ResumeLease(shape) => (
            shape.ready_owner,
            None,
            shape.ready_owner,
            shape.selected.preparation,
        ),
    };
    if out.structural_type != result
        || out.multiplicity != expected.multiplicity
        || out.qualifications != expected.qualifications
        || out.projected_qualifications != expected.projected_qualifications
        || structural_arguments.len() != formals.len()
    {
        return None;
    }
    let types = &module.types.structural_types;
    let owner = DescriptorInvocationOwner::Operation(operation.id);
    let mut arguments = Vec::with_capacity(formals.len());
    let mut argument_contents = Vec::with_capacity(formals.len());
    let mut results = Vec::new();
    let mut contents = Vec::new();
    let mut structural_positions =
        boundary
            .parameter_order
            .iter()
            .enumerate()
            .filter_map(|(position, kind)| {
                (*kind == terminal_psi::BoundaryParameterKind::Structural).then_some(position)
            });
    for (position, (actual, formal)) in structural_arguments.iter().zip(formals).enumerate() {
        let source_position = structural_positions.next()?;
        if actual.access != formal.access {
            return None;
        }
        let root = machine.structural_place_type(actual.place)?;
        let tip = crate::runtime_structural_path_tip(types.iter(), root, &actual.path)?;
        if formal.structural_type != tip.id {
            return None;
        }
        arguments.push(Some(descriptor_location(
            types,
            actual.place,
            root,
            &actual.path,
            None,
        )?));
        argument_contents.push(Some(descriptor_contents_query(
            types,
            actual.place,
            root,
            &actual.path,
            None,
        )?));
        let path = match (&transfer, source_position) {
            (Transfer::Prepare(shape), 0) => field(shape.rejected, shape.arguments),
            (Transfer::Prepare(shape), 1) => field(shape.rejected, shape.retained),
            (Transfer::Resume(shape), 0) => field(shape.mismatch, shape.mismatch_owner),
            (Transfer::Resume(shape), 1) => field(shape.mismatch, shape.mismatch_permit),
            (Transfer::Resume(shape), 2) => field(shape.mismatch, shape.mismatch_value),
            (Transfer::OpenLease(shape), 0) => field(shape.mismatch, shape.mismatch_owner),
            (Transfer::OpenLease(shape), 1) => field(shape.mismatch, shape.mismatch_permit),
            (Transfer::Step(shape), 0) => {
                if let Some((rejected_case, rejected_owner)) = shape.rejected {
                    field(rejected_case, rejected_owner)
                } else {
                    continue;
                }
            }
            (Transfer::Step(shape), 1) if shape.rejected.is_some() => continue,
            (Transfer::ResumeLease(_), 0 | 1) => continue,
            _ => return None,
        };
        let forward = |tail: Vec<DescriptorPathSegment>| {
            let mut destination = Vec::with_capacity(path.len() + tail.len());
            destination.extend_from_slice(&path);
            destination.extend_from_slice(&tail);
            DescriptorResultSlot {
                path: destination,
                origins: vec![DescriptorStoredOrigin::IncomingSlot {
                    position,
                    path: tail,
                }],
            }
        };
        let inputs = kind.owned_inventory(types, formal.place, formal.structural_type)?;
        results.extend(inputs.slots.into_iter().map(|slot| forward(slot.path)));
        contents.extend(
            inputs
                .unknown_contents
                .into_iter()
                .map(|slot| forward(slot.location.path)),
        );
    }
    if structural_positions.next().is_some() {
        return None;
    }

    let selected = match &transfer {
        Transfer::Prepare(shape) => shape.selected,
        Transfer::Step(shape) => shape.selected,
        Transfer::Resume(shape) => shape.selected,
        Transfer::OpenLease(shape) => shape.selected,
        Transfer::ResumeLease(shape) => shape.selected,
    };
    use crate::descriptor_lifetimes::ActivationAccess;
    let access = match &transfer {
        Transfer::Prepare(_) => {
            // Its exclusive byte view funds the private stack. The runtime can
            // save and restore frames there for the lifetime of this owner.
            let stack = arguments.last()?.as_ref()?.clone();
            step.inputs.push((
                Some(stack.clone()),
                Some((
                    access_vocabulary::AccessOperation::CompoundMutation,
                    stack.into(),
                )),
            ));
            ActivationAccess::Prepare(selected.entry_machine)
        }
        Transfer::Step(shape) => {
            if shape.rejected.is_some() {
                let execution = arguments.get(1)?.as_ref()?.clone();
                step.inputs.push((
                    Some(execution.clone()),
                    Some((
                        access_vocabulary::AccessOperation::CompoundMutation,
                        execution.into(),
                    )),
                ));
            }
            ActivationAccess::Step(selected.entry_machine)
        }
        Transfer::Resume(shape) => {
            // Compare the address in the permit with the parked request. Neither
            // the referent nor the pointer in the publication is overwritten.
            let mut anchor = arguments.get(1)?.as_ref()?.clone();
            anchor
                .path
                .push(DescriptorPathSegment::Field(shape.permit.anchor));
            step.inputs.push((
                Some(anchor.clone()),
                Some((access_vocabulary::AccessOperation::Read, anchor.into())),
            ));
            ActivationAccess::Resume
        }
        Transfer::OpenLease(shape) => {
            let mut anchor = arguments.get(1)?.as_ref()?.clone();
            anchor.path.push(DescriptorPathSegment::Field(shape.anchor));
            step.inputs.push((
                Some(anchor.clone()),
                Some((access_vocabulary::AccessOperation::Read, anchor.into())),
            ));
            ActivationAccess::Resume
        }
        Transfer::ResumeLease(_) => ActivationAccess::Resume,
    };
    step.activation_access = Some((operation.id, access));
    let worker = module.machine(selected.entry_machine)?;
    let preparing = matches!(transfer, Transfer::Prepare(_));
    let worker_result = if let TerminalMachineResult::Structural(value) = &worker.result {
        let inventory = kind.owned_inventory(types, value.place, value.structural_type)?;
        worker_result_rows(inventory, (!preparing).then_some(preparation))
    } else {
        dataflow::WorkerResultTable::default()
    };
    // `Prepare` snapshots the worker's future result slots via `PrepareWorker`
    // because the worker has not run yet; later `Step` calls release the
    // returned stack and value from `OwnerBacking`.
    let bind_worker_result = preparing && !worker_result.is_empty();
    if let Transfer::Step(shape) = &transfer {
        let returned_stack = field(shape.returned, shape.retained);
        let returned_value = field(shape.returned, shape.value);
        let inventory = kind.owned_inventory(types, out.place, result)?;
        let result_slot = |path: Vec<DescriptorPathSegment>| -> Option<DescriptorResultSlot> {
            let projected = path.strip_prefix(returned_value.as_slice())?;
            let result_index = worker_result.index_of(projected)?;
            let origins = worker_result.sources(result_index).to_vec();
            Some(DescriptorResultSlot { path, origins })
        };
        for slot in inventory.slots {
            if slot.path.as_slice() == returned_stack.as_slice() {
                results.push(DescriptorResultSlot {
                    path: slot.path,
                    origins: vec![backing_from_owner(preparation, None)],
                });
            } else if slot.path.starts_with(&returned_value) {
                results.push(result_slot(slot.path)?);
            }
        }
        for slot in inventory.unknown_contents {
            if slot.location.path.starts_with(&returned_value) {
                contents.push(result_slot(slot.location.path)?);
            }
        }
    }
    let mut stack_sources = Vec::new();
    if kind.tracks_views() {
        stack_sources.push(match transfer {
            Transfer::Prepare(_) => DescriptorStoredOrigin::IncomingSlot {
                position: formals.len().checked_sub(1)?,
                path: Vec::new(),
            },
            _ => backing_from_owner(preparation, None),
        });
    }
    let stack = (!stack_sources.is_empty() || !worker_result.is_empty()).then_some(
        dataflow::ActivationBacking {
            preparation,
            sources: stack_sources,
            worker_result,
        },
    );
    let mut hidden = Vec::with_capacity(if next.is_some() { 3 } else { 1 });
    if let Some(prefix) = next {
        hidden.extend_from_slice(&prefix);
    }
    hidden.push(DescriptorPathSegment::UnknownContents);
    let packet = dataflow::ProducedContents {
        producer: DescriptorInvocationSite {
            machine: machine.id,
            owner,
        },
        path: hidden.clone(),
        structural_type: owner_type,
        activation_backing: stack,
        lifetime_dependencies: dataflow::retained_parameter_debts(
            types,
            formals.iter().enumerate().filter(|(_, formal)| {
                // A successful reply or lease open consumes the answer permit. Its
                // slot's loan lives on mismatch, whose result above preserves it.
                !matches!(transfer, Transfer::Resume(_) | Transfer::OpenLease(_))
                    || formal.position != 1
            }),
        )?,
    };
    contents.push(DescriptorResultSlot {
        path: hidden,
        origins: vec![DescriptorStoredOrigin::ProducedContents(packet)],
    });
    Some(DescriptorInvocation {
        owner,
        arguments,
        argument_contents,
        native_address_arguments: Vec::new(),
        scalar_arguments: Vec::new(),
        target: if bind_worker_result {
            DescriptorInvocationTarget::PrepareWorker {
                worker: selected.entry_machine,
                results,
                contents,
            }
        } else {
            DescriptorInvocationTarget::Public {
                effects_machine: None,
                realizations: Vec::new(),
                extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
                results,
                contents,
                invalidates_contents: false,
            }
        },
        result: Some(DescriptorLocation::whole(out.place)),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::PlaceId;

    #[test]
    fn preparation_keeps_the_root_and_leaves_rows_unbound() {
        let root = PlaceId::new(1).unwrap();
        let inventory = dataflow::DescriptorSlotInventory {
            slots: vec![
                DescriptorLocation::whole(root),
                DescriptorLocation::whole(root),
            ],
            unknown_contents: Vec::new(),
        };
        let rows = worker_result_rows(inventory, None);
        assert_eq!(rows.len(), 1);
        assert!(rows.path(0).is_empty());
        assert!(rows.sources(0).is_empty());
        assert!(worker_result_rows(Default::default(), None).is_empty());
    }

    #[test]
    fn incoming_owner_binds_each_distinct_path_once_across_both_inventory_parts() {
        let root = PlaceId::new(1).unwrap();
        let preparation = BoundaryMachineId::new(1).unwrap();
        let contents = DescriptorLocation {
            root,
            path: vec![DescriptorPathSegment::UnknownContents],
        };
        let inventory = dataflow::DescriptorSlotInventory {
            slots: vec![contents.clone(), DescriptorLocation::whole(root)],
            unknown_contents: vec![dataflow::UnknownDescriptorContents {
                location: contents.clone(),
                kind: dataflow::UnknownContentsKind::Value,
            }],
        };
        let rows = worker_result_rows(inventory, Some(preparation));
        assert_eq!(rows.len(), 2);
        assert!(rows.path(0).is_empty());
        assert_eq!(rows.path(1), contents.path.as_slice());
        for (path, origins) in rows.iter() {
            let [DescriptorStoredOrigin::OwnerBacking(backing)] = origins else {
                panic!("expected one owner query per path");
            };
            assert_eq!(backing.preparation, preparation);
            assert_eq!(backing.worker_result.as_deref(), Some(path));
        }
    }
}
