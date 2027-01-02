// Call-site splicing, caller value substitution, dead CPU-feature probe folding,
// and trivial jump-block merging.

use super::*;

#[cfg(test)]
pub(super) fn inline_call_site(
    caller: &mut AbstractFunction,
    site: &InlineSite,
    callee: &AbstractFunction,
    caller_roots: &mut DenseIdMap<PlaceId, StructuralScalarStoreDestination>,
    structural_types: &[StructuralTypeDeclaration],
    allocator: &mut IdAllocator,
) -> Option<isize> {
    let mut scratch = InlineScratch::default();
    for (place, root) in caller_roots.iter() {
        scratch.caller_roots.insert(place.get(), root.clone());
    }
    scratch.caller_roots_ready = true;
    let delta = inline_call_site_with_scratch(
        caller,
        site,
        callee,
        callee_has_window_store_ops(callee),
        callee_has_boundary_call(callee),
        structural_types,
        allocator,
        &mut scratch,
    )?;
    apply_pending_caller_substs(caller, &mut scratch);
    for root in scratch.caller_roots.values_iter() {
        caller_roots.insert(root.place(), root.clone());
    }
    Some(delta)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn inline_call_site_with_scratch(
    caller: &mut AbstractFunction,
    site: &InlineSite,
    callee: &AbstractFunction,
    callee_has_window_stores: bool,
    callee_has_boundary_ops: bool,
    structural_types: &[StructuralTypeDeclaration],
    allocator: &mut IdAllocator,
    scratch: &mut InlineScratch,
) -> Option<isize> {
    let block_index = site.block_index;
    let op_idx = site.operation_index;
    let AbstractOperation::CallStructural {
        psi_operation,
        arguments,
        structural_arguments,
        result,
        ..
    } = &caller.blocks[block_index].operations[op_idx]
    else {
        return None;
    };
    let outcome = match result {
        AbstractStructuralCallResult::Unit => CallOutcome::Unit,
        AbstractStructuralCallResult::Scalar(scalar_result) => CallOutcome::Scalar {
            value: scalar_result.value,
            scalar_type: scalar_result.scalar_type,
        },
        AbstractStructuralCallResult::Structural { result, .. } => CallOutcome::Structural {
            call_op: *psi_operation,
            result: result.clone(),
        },
    };
    let (scalar_args, structural_args) = (arguments.clone(), structural_arguments.clone());

    let scalar_result_pinned = match &outcome {
        CallOutcome::Scalar { value, .. } => {
            if !scratch.boundary_pinned_ready {
                collect_boundary_pinned_values(caller, &mut scratch.boundary_pinned_values);
                scratch.boundary_pinned_ready = true;
            }
            scratch
                .boundary_pinned_values
                .contains_key(FastId(value.get()))
        }
        CallOutcome::Unit | CallOutcome::Structural { .. } => false,
    };
    // This only selects the straight-line splice. Branching helpers use
    // fresh blocks and a continuation with explicit result bindings below.
    let single_block_splice = !scalar_result_pinned
        && callee.blocks.len() == 1
        && match callee.blocks[0].operations.last() {
            Some(AbstractOperation::Return {
                cleanup_actions, ..
            })
            | Some(AbstractOperation::ReturnUnit {
                cleanup_actions, ..
            })
            | Some(AbstractOperation::ReturnStructural {
                cleanup_actions, ..
            }) => cleanup_actions.is_empty(),
            _ => false,
        };

    let direct_return_place: Option<(PlaceId, OperationId)> =
        find_direct_return_place(callee, &outcome, single_block_splice);

    let call_site_op = caller.blocks[block_index].operations[op_idx].psi_operation();

    scratch.reset_for_site();
    for (param, &arg) in callee.parameters.iter().zip(&scalar_args) {
        let resolved_arg = resolve_pending_value(&scratch.pending_value_substs, arg);
        scratch
            .value_map
            .insert(FastId(param.value.get()), resolved_arg.get());
    }

    let mut pending_materialized_copies: Vec<(
        OperationId,
        StructuralOperationResult,
        &StructuralArgument,
    )> = Vec::with_capacity(site.copies.count());
    let call_origin = if site.copies.count() != 0 {
        call_site_op.map(|call_op| {
            caller
                .inlined_origins
                .operations()
                .iter()
                .find(|row| row.operation == call_op)
                .map_or((caller.machine, call_op), |row| {
                    (row.origin_machine, row.origin_operation)
                })
        })
    } else {
        None
    };
    for (param, arg) in callee.structural_parameters.iter().zip(&structural_args) {
        if let Some(&copy_index) = site.copies.by_parameter.get(&param.place) {
            if let Some((_, existing_result, _)) = pending_materialized_copies.get(copy_index) {
                scratch
                    .place_map
                    .insert(param.place.get(), PlaceSubst::Fresh(existing_result.place));
                continue;
            }
            let copy_operation = allocator.alloc_op();
            let copy_place = allocator.alloc_place();
            if let Some((origin_machine, origin_operation)) = call_origin {
                caller
                    .inlined_origins
                    .push_operation(InlinedOperationOrigin {
                        operation: copy_operation,
                        origin_machine,
                        origin_operation,
                    });
            }
            let copy_result = StructuralOperationResult {
                place: copy_place,
                structural_type: param.structural_type,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            };
            scratch
                .place_map
                .insert(param.place.get(), PlaceSubst::Fresh(copy_place));
            if callee_has_window_stores {
                scratch.new_window_roots.insert(
                    copy_place.get(),
                    StructuralScalarStoreDestination::OwnedResult {
                        producer: copy_operation,
                        result: copy_result.clone(),
                    },
                );
            }
            pending_materialized_copies.push((copy_operation, copy_result, arg));
        } else {
            let root = if callee_has_window_stores || !arg.path.is_empty() {
                scratch.caller_roots.get(arg.place.get()).cloned()
            } else {
                None
            };
            scratch.place_map.insert(
                param.place.get(),
                PlaceSubst::CallerArg {
                    arg: arg.clone(),
                    root,
                },
            );
        }
    }
    if let (
        CallOutcome::Structural {
            result: caller_res, ..
        },
        Some((callee_ret_place, _)),
    ) = (&outcome, direct_return_place)
    {
        scratch
            .place_map
            .insert(callee_ret_place.get(), PlaceSubst::Fresh(caller_res.place));
    }

    let caller_block_id = caller.blocks[block_index].block;
    if single_block_splice {
        scratch
            .block_map
            .insert(FastId(callee.blocks[0].block.get()), caller_block_id.get());
    } else {
        for block in &callee.blocks {
            let fresh_block = allocator.alloc_block();
            scratch
                .block_map
                .insert(FastId(block.block.get()), fresh_block.get());
            let (origin_machine, origin_block) = callee
                .inlined_origins
                .resolve_block(callee.machine, block.block);
            caller.inlined_origins.push_block(InlinedBlockOrigin {
                block: fresh_block,
                origin_machine,
                origin_block,
            });
        }
    }

    let mut new_value_origins: Vec<InlinedValueOrigin> = Vec::new();
    for block in &callee.blocks {
        let mapped_block = BlockId::new(
            scratch
                .block_map
                .get(FastId(block.block.get()))
                .expect("remapped block"),
        )
        .expect("remapped block id must be nonzero");
        for parameter in &block.parameters {
            if !scratch
                .value_map
                .contains_key(FastId(parameter.value.get()))
            {
                let fresh_value = allocator.alloc_value();
                let (origin_machine, origin_value) = callee
                    .inlined_origins
                    .resolve_value(callee.machine, parameter.value);
                new_value_origins.push(InlinedValueOrigin {
                    value: fresh_value,
                    origin_machine,
                    origin_value,
                });
                scratch
                    .value_map
                    .insert(FastId(parameter.value.get()), fresh_value.get());
            }
        }
        for parameter in &block.structural_parameters {
            let fresh = match scratch.place_map.get(parameter.place.get()) {
                Some(PlaceSubst::Fresh(fresh_place)) => *fresh_place,
                Some(PlaceSubst::CallerArg { arg, .. }) => arg.place,
                None => {
                    let fresh_place = allocator.alloc_place();
                    scratch
                        .place_map
                        .insert(parameter.place.get(), PlaceSubst::Fresh(fresh_place));
                    fresh_place
                }
            };
            if callee_has_window_stores {
                let mut remapped_parameter = parameter.clone();
                remapped_parameter.place = fresh;
                let root = if parameter.access == StructuralAccess::Owned {
                    StructuralScalarStoreDestination::OwnedBlockParameter {
                        block: mapped_block,
                        parameter: remapped_parameter,
                    }
                } else {
                    StructuralScalarStoreDestination::Parameter(remapped_parameter)
                };
                scratch.new_window_roots.insert(fresh.get(), root);
            }
        }
        for operation in &block.operations {
            if let Some(op_id) = operation.psi_operation() {
                let fresh_op = allocator.alloc_op();
                scratch.op_map.insert(FastId(op_id.get()), fresh_op.get());
                let (origin_machine, origin_operation) = callee
                    .inlined_origins
                    .resolve_operation(callee.machine, op_id);
                caller
                    .inlined_origins
                    .push_operation(InlinedOperationOrigin {
                        operation: fresh_op,
                        origin_machine,
                        origin_operation,
                    });
            }
            if let Some((value, _)) = optimization_unit::operation_definition(operation)
                && !scratch.value_map.contains_key(FastId(value.get()))
            {
                let fresh_value = allocator.alloc_value();
                let (origin_machine, origin_value) =
                    callee.inlined_origins.resolve_value(callee.machine, value);
                new_value_origins.push(InlinedValueOrigin {
                    value: fresh_value,
                    origin_machine,
                    origin_value,
                });
                scratch
                    .value_map
                    .insert(FastId(value.get()), fresh_value.get());
            }
            if let Some((op_id, scalar_result)) = operation_structural_result(operation) {
                let fresh_place = match scratch.place_map.get(scalar_result.place.get()) {
                    Some(PlaceSubst::Fresh(fresh_place)) => *fresh_place,
                    Some(PlaceSubst::CallerArg { arg, .. }) => arg.place,
                    None => {
                        let fresh_place = allocator.alloc_place();
                        scratch
                            .place_map
                            .insert(scalar_result.place.get(), PlaceSubst::Fresh(fresh_place));
                        fresh_place
                    }
                };
                if callee_has_window_stores {
                    let mut remapped_res = scalar_result.clone();
                    remapped_res.place = fresh_place;
                    let producer = OperationId::new(
                        scratch
                            .op_map
                            .get(FastId(op_id.get()))
                            .expect("remapped op"),
                    )
                    .expect("remapped op id must be nonzero");
                    scratch.new_window_roots.insert(
                        fresh_place.get(),
                        StructuralScalarStoreDestination::OwnedResult {
                            producer,
                            result: remapped_res,
                        },
                    );
                }
            }
            match operation {
                AbstractOperation::EstablishByteSequenceLiteral { place, .. }
                | AbstractOperation::EstablishTrivialAffineLocal { place, .. } => {
                    if !scratch.place_map.contains_key(place.id.get()) {
                        scratch
                            .place_map
                            .insert(place.id.get(), PlaceSubst::Fresh(allocator.alloc_place()));
                    }
                }
                AbstractOperation::ReturnStructural {
                    psi_edge,
                    trivial_affine_locals,
                    ..
                } => {
                    let fresh_edge = allocator.alloc_edge();
                    scratch
                        .edge_map
                        .insert(FastId(psi_edge.get()), fresh_edge.get());
                    let (origin_machine, origin_edge) = callee
                        .inlined_origins
                        .resolve_edge(callee.machine, *psi_edge);
                    caller.inlined_origins.push_edge(InlinedEdgeOrigin {
                        edge: fresh_edge,
                        origin_machine,
                        origin_edge,
                    });
                    for (local_op, place, _) in trivial_affine_locals {
                        let fresh_op = allocator.alloc_op();
                        scratch
                            .op_map
                            .insert(FastId(local_op.get()), fresh_op.get());
                        let (origin_machine, origin_operation) = callee
                            .inlined_origins
                            .resolve_operation(callee.machine, *local_op);
                        caller
                            .inlined_origins
                            .push_operation(InlinedOperationOrigin {
                                operation: fresh_op,
                                origin_machine,
                                origin_operation,
                            });
                        if !scratch.place_map.contains_key(place.id.get()) {
                            scratch
                                .place_map
                                .insert(place.id.get(), PlaceSubst::Fresh(allocator.alloc_place()));
                        }
                    }
                }
                AbstractOperation::Jump { psi_edge, .. }
                | AbstractOperation::Return { psi_edge, .. }
                | AbstractOperation::ReturnUnit { psi_edge, .. }
                | AbstractOperation::EliminateEmpty { psi_edge, .. }
                | AbstractOperation::InvokeNoNormal { psi_edge, .. }
                | AbstractOperation::Crash { psi_edge, .. } => {
                    let fresh_edge = allocator.alloc_edge();
                    scratch
                        .edge_map
                        .insert(FastId(psi_edge.get()), fresh_edge.get());
                    let (origin_machine, origin_edge) = callee
                        .inlined_origins
                        .resolve_edge(callee.machine, *psi_edge);
                    caller.inlined_origins.push_edge(InlinedEdgeOrigin {
                        edge: fresh_edge,
                        origin_machine,
                        origin_edge,
                    });
                }
                AbstractOperation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for edge in [when_true.psi_edge, when_false.psi_edge] {
                        let fresh_edge = allocator.alloc_edge();
                        scratch
                            .edge_map
                            .insert(FastId(edge.get()), fresh_edge.get());
                        let (origin_machine, origin_edge) =
                            callee.inlined_origins.resolve_edge(callee.machine, edge);
                        caller.inlined_origins.push_edge(InlinedEdgeOrigin {
                            edge: fresh_edge,
                            origin_machine,
                            origin_edge,
                        });
                    }
                }
                AbstractOperation::StructuralCase { cases, .. } => {
                    for case_edge in cases {
                        let fresh_edge = allocator.alloc_edge();
                        scratch
                            .edge_map
                            .insert(FastId(case_edge.psi_edge.get()), fresh_edge.get());
                        let (origin_machine, origin_edge) = callee
                            .inlined_origins
                            .resolve_edge(callee.machine, case_edge.psi_edge);
                        caller.inlined_origins.push_edge(InlinedEdgeOrigin {
                            edge: fresh_edge,
                            origin_machine,
                            origin_edge,
                        });
                    }
                }
                AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::ObserveStorageLocation { .. }
                | AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishStructuralArray { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::PrimitiveLocalStore { .. }
                | AbstractOperation::PrimitiveScalarRead { .. }
                | AbstractOperation::StructuralCaseMembership { .. }
                | AbstractOperation::ByteSequenceSubslice { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::ByteSequencePredicate { .. }
                | AbstractOperation::ByteSequenceEqual { .. }
                | AbstractOperation::ByteSequenceWrite { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::ByteSequenceStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                | AbstractOperation::StructuralByteViewFieldStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::EstablishElementView { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::ElementViewWrite { .. }
                | AbstractOperation::ElementViewSubslice { .. }
                | AbstractOperation::ElementViewFixedArray { .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                | AbstractOperation::StructuralScalarFieldStore { .. }
                | AbstractOperation::MoveStructuralField { .. }
                | AbstractOperation::MoveStructuralValue { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::TransformContent { .. }
                | AbstractOperation::PackedIntegerUnary { .. }
                | AbstractOperation::PackedIntegerBinary { .. }
                | AbstractOperation::PackedFloatUnary { .. }
                | AbstractOperation::PackedFloatBinary { .. }
                | AbstractOperation::PackedIntegerTernary { .. }
                | AbstractOperation::PackedFloatTernary { .. }
                | AbstractOperation::StructuralLeafCopy { .. }
                | AbstractOperation::StoreStructuralField { .. }
                | AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::EstablishCase { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::EstablishRecord { .. }
                | AbstractOperation::CallStructural { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::BoundaryCall { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::RegisterAccess { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::WideIntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::ScalarSelect { .. }
                | AbstractOperation::ScalarClassify { .. }
                | AbstractOperation::ScalarDeclassify { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::EstablishAccessReference { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::UpgradeMutability { .. }
                | AbstractOperation::EstablishReference { .. }
                | AbstractOperation::ReleaseReference { .. }
                | AbstractOperation::ExternalCompletion { .. }
                | AbstractOperation::PrivilegeExit { .. } => {}
            }
        }
    }

    caller.inlined_origins.extend_values(new_value_origins);

    let mut caller_obligation_origins = Vec::new();
    if let Some(call_op) = call_site_op {
        for arg in &structural_args {
            for seg in &arg.path {
                if let StructuralPathSegment::RuntimeIndex { obligation, .. } = seg
                    && !caller_obligation_origins
                        .iter()
                        .any(|(obl, _)| obl == obligation)
                {
                    let resolved = caller.inlined_origins.resolve_obligation_unsorted(
                        caller.machine,
                        call_op,
                        *obligation,
                    );
                    caller_obligation_origins.push((*obligation, resolved));
                }
            }
        }
    }

    caller.inlined_origins.extend_obligations(
        callee
            .inlined_origins
            .obligations()
            .iter()
            .filter_map(|row| {
                scratch
                    .op_map
                    .get(FastId(row.operation.get()))
                    .map(|raw_op| InlinedObligationOrigin {
                        operation: OperationId::new(raw_op)
                            .expect("remapped op id must be nonzero"),
                        obligation: row.obligation,
                        origin_machine: row.origin_machine,
                        origin_operation: row.origin_operation,
                        origin_obligation: row.origin_obligation,
                    })
            }),
    );

    let remapper = Remapper {
        structural_types,
        value_map: &scratch.value_map,
        place_map: &scratch.place_map,
        op_map: &scratch.op_map,
        edge_map: &scratch.edge_map,
        block_map: &scratch.block_map,
        new_window_roots: &scratch.new_window_roots,
        pending_value_substs: &scratch.pending_value_substs,
        caller_obligation_origins: &caller_obligation_origins,
        current_op: Cell::new(None),
        next_obligation: Cell::new(allocator.next_obligation),
        emitted_obligation_origins: RefCell::new(Vec::new()),
    };

    let mut materialized_copy_ops: Vec<AbstractOperation> =
        Vec::with_capacity(pending_materialized_copies.len());
    for (copy_operation, copy_result, source_arg) in pending_materialized_copies {
        remapper.current_op.set(Some(copy_operation));
        let mut copy_path = Vec::with_capacity(source_arg.path.len());
        remapper.push_caller_arg_path(&mut copy_path, &source_arg.path);
        materialized_copy_ops.push(AbstractOperation::StructuralLeafCopy {
            psi_operation: copy_operation,
            result: copy_result,
            source: source_arg.place,
            path: StructuralCopyPath::Ordinary(copy_path),
            package_storage_type: None,
        });
    }
    remapper.current_op.set(None);

    if single_block_splice {
        let callee_block = &callee.blocks[0];
        let body_len = callee_block.operations.len() - 1;
        let mut spliced_ops: Vec<AbstractOperation> =
            Vec::with_capacity(materialized_copy_ops.len() + body_len + 2);
        spliced_ops.extend(materialized_copy_ops);
        for operation in &callee_block.operations[..body_len] {
            spliced_ops.push(remapper.map_operation(operation));
        }

        let mut scalar_subst: Option<(ValueId, ValueId)> = None;
        let mut producer_subst: Option<(OperationId, StructuralScalarStoreDestination)> = None;

        match (callee_block.operations.last().unwrap(), &outcome) {
            (
                AbstractOperation::Return { value, .. },
                CallOutcome::Scalar {
                    value: call_res, ..
                },
            ) => {
                scalar_subst = Some((*call_res, remapper.map_value(*value)));
            }
            (AbstractOperation::ReturnUnit { .. }, CallOutcome::Unit) => {}
            (
                AbstractOperation::ReturnStructural {
                    source,
                    trivial_affine_locals,
                    ..
                },
                CallOutcome::Structural { call_op, result },
            ) => {
                for (local_op, place, ty) in trivial_affine_locals {
                    let mut mapped_place = *place;
                    mapped_place.id = remapper.map_fresh_place(place.id);
                    spliced_ops.push(AbstractOperation::EstablishTrivialAffineLocal {
                        psi_operation: remapper.map_op(*local_op),
                        place: mapped_place,
                        structural_type: ty.clone(),
                    });
                }
                if let Some((_, callee_def_op)) = direct_return_place {
                    let new_def_op = remapper.map_op(callee_def_op);
                    let new_root = StructuralScalarStoreDestination::OwnedResult {
                        producer: new_def_op,
                        result: result.clone(),
                    };
                    producer_subst = Some((*call_op, new_root));
                } else {
                    let move_source = remapper.map_structural_arg(&StructuralArgument {
                        place: *source,
                        path: Vec::new().into(),
                        access: StructuralAccess::Owned,
                    });
                    spliced_ops.push(AbstractOperation::MoveStructuralValue {
                        psi_operation: *call_op,
                        result: result.clone(),
                        source: move_source,
                        package_storage_type: None,
                        reclassify_storage: false,
                    });
                }
            }
            _ => return None,
        }

        let spliced_len = spliced_ops.len();
        merge_inlined_secret_values(caller, callee, &remapper);
        allocator.next_obligation = remapper.next_obligation.get();
        let emitted_obligations = remapper.emitted_obligation_origins.into_inner();
        caller
            .inlined_origins
            .extend_obligations(emitted_obligations);
        caller.blocks[block_index]
            .operations
            .splice(op_idx..=op_idx, spliced_ops);

        for operation in &caller.blocks[block_index].operations[op_idx..op_idx + spliced_len] {
            if scratch.caller_roots_ready
                && let Some((op_id, result)) = operation_structural_result(operation)
            {
                scratch.caller_roots.insert(
                    result.place.get(),
                    StructuralScalarStoreDestination::OwnedResult {
                        producer: op_id,
                        result: result.clone(),
                    },
                );
            }
            if callee_has_boundary_ops && scratch.boundary_pinned_ready {
                record_boundary_pinned_values_from_op(
                    operation,
                    &mut scratch.boundary_pinned_values,
                );
            }
        }
        if let Some((old_val, new_val)) = scalar_subst {
            let resolved_new = resolve_pending_value(&scratch.pending_value_substs, new_val);
            if old_val != resolved_new {
                scratch
                    .pending_value_substs
                    .insert(old_val.get(), resolved_new.get());
            }
        }
        if let Some((old_producer, new_root)) = producer_subst {
            if let CallOutcome::Structural { result, .. } = &outcome {
                scratch
                    .caller_roots
                    .insert(result.place.get(), new_root.clone());
            }
            scratch
                .pending_producer_substs
                .insert(old_producer.get(), new_root);
        }
        return Some(spliced_len as isize - 1);
    }

    let direct_tail_return_structural = direct_return_place.is_none()
        && caller.blocks[block_index].operations.len() == op_idx + 2
        && if let (
            CallOutcome::Structural { result, .. },
            AbstractOperation::ReturnStructural {
                source,
                returned_claims,
                trivial_affine_locals,
                cleanup_actions,
                ..
            },
        ) = (&outcome, &caller.blocks[block_index].operations[op_idx + 1])
        {
            *source == result.place
                && returned_claims.is_empty()
                && trivial_affine_locals.is_empty()
                && cleanup_actions.is_empty()
        } else {
            false
        }
        && if let (Some(caller_res), Some(callee_res)) =
            (caller.result.structural(), callee.result.structural())
        {
            caller_res.structural_type == callee_res.structural_type
                && caller_res.multiplicity == callee_res.multiplicity
                && caller_res.qualifications == callee_res.qualifications
                && caller_res.projected_qualifications == callee_res.projected_qualifications
                && caller_res.reference_sources.is_empty()
                && callee_res.reference_sources.is_empty()
        } else {
            false
        }
        && callee.blocks.iter().all(|block| {
            let Some(last_op) = block.operations.last() else {
                return true;
            };
            if let AbstractOperation::ReturnStructural {
                source,
                returned_claims,
                trivial_affine_locals,
                ..
            } = last_op
            {
                returned_claims.is_empty()
                    && trivial_affine_locals.is_empty()
                    && matches!(
                        remapper.place_map.get(source.get()),
                        Some(PlaceSubst::Fresh(_))
                    )
            } else {
                !matches!(
                    last_op,
                    AbstractOperation::Return { .. } | AbstractOperation::ReturnUnit { .. }
                )
            }
        });

    let continuation_block_id = (!direct_tail_return_structural).then(|| allocator.alloc_block());
    let entry_jump_edge = allocator.alloc_edge();
    let callee_entry_block_id = remapper.map_block(callee.entry);

    let mut continuation_parameters: Vec<AbstractParameter> = Vec::new();
    let mut continuation_structural_parameters: Vec<StructuralParameterDeclaration> = Vec::new();
    let mut producer_subst: Option<(OperationId, StructuralScalarStoreDestination)> = None;

    if !direct_tail_return_structural {
        let cont_id = continuation_block_id.expect("allocated above");
        match &outcome {
            CallOutcome::Unit => {}
            CallOutcome::Scalar { value, scalar_type } => {
                continuation_parameters.push(AbstractParameter {
                    value: *value,
                    scalar_type: *scalar_type,
                });
            }
            CallOutcome::Structural { call_op, result } => {
                if let Some((_, callee_def_op)) = direct_return_place {
                    let new_def_op = remapper.map_op(callee_def_op);
                    producer_subst = Some((
                        *call_op,
                        StructuralScalarStoreDestination::OwnedResult {
                            producer: new_def_op,
                            result: result.clone(),
                        },
                    ));
                } else {
                    let continuation_parameter = StructuralParameterDeclaration {
                        place: result.place,
                        position: 0,
                        structural_type: result.structural_type,
                        access: StructuralAccess::Owned,
                        multiplicity: result.multiplicity,
                        qualifications: result.qualifications.clone(),
                        projected_qualifications: result.projected_qualifications.clone(),
                        additional_input_qualifications: terminal_psi::ThinList::new(),
                    };
                    producer_subst = Some((
                        *call_op,
                        StructuralScalarStoreDestination::OwnedBlockParameter {
                            block: cont_id,
                            parameter: continuation_parameter.clone(),
                        },
                    ));
                    continuation_structural_parameters.push(continuation_parameter);
                }
            }
        }
    }

    let materialized_copy_count = materialized_copy_ops.len();
    let mut tail_ops = if direct_tail_return_structural {
        caller.blocks[block_index].operations.truncate(op_idx);
        Vec::new()
    } else {
        let tail = caller.blocks[block_index].operations.split_off(op_idx + 1);
        caller.blocks[block_index].operations.pop();
        tail
    };
    let mut pending_copy_roots: Vec<(PlaceId, StructuralScalarStoreDestination)> =
        Vec::with_capacity(materialized_copy_ops.len());
    for operation in &materialized_copy_ops {
        if let Some((copy_op_id, copy_result)) = operation_structural_result(operation) {
            pending_copy_roots.push((
                copy_result.place,
                StructuralScalarStoreDestination::OwnedResult {
                    producer: copy_op_id,
                    result: copy_result.clone(),
                },
            ));
        }
    }
    caller.blocks[block_index]
        .operations
        .extend(materialized_copy_ops);
    caller.blocks[block_index]
        .operations
        .push(AbstractOperation::Jump {
            psi_edge: entry_jump_edge,
            target: callee_entry_block_id,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        });

    if let Some(cont_id) = continuation_block_id
        && let Some(AbstractOperation::StructuralCase { psi_block, .. }) = tail_ops.last_mut()
        && *psi_block == caller_block_id
    {
        let (origin_machine, origin_block) = caller
            .inlined_origins
            .resolve_block(caller.machine, caller_block_id);
        *psi_block = cont_id;
        caller.inlined_origins.push_block(InlinedBlockOrigin {
            block: cont_id,
            origin_machine,
            origin_block,
        });
    }

    let mut new_blocks: Vec<AbstractBlock> =
        Vec::with_capacity(callee.blocks.len() + usize::from(continuation_block_id.is_some()));
    for callee_block in &callee.blocks {
        let mapped_block_id = remapper.map_block(callee_block.block);
        let mapped_parameters: Vec<AbstractParameter> = callee_block
            .parameters
            .iter()
            .map(|parameter| AbstractParameter {
                value: remapper.map_value(parameter.value),
                scalar_type: parameter.scalar_type,
            })
            .collect();
        let mapped_structural_parameters: Vec<StructuralParameterDeclaration> = callee_block
            .structural_parameters
            .iter()
            .map(|parameter| {
                let mut out = parameter.clone();
                out.place = remapper.map_fresh_place(parameter.place);
                out
            })
            .collect();
        let mut mapped_ops: Vec<AbstractOperation> =
            Vec::with_capacity(callee_block.operations.len() + 2);
        let body_len = callee_block.operations.len().saturating_sub(1);
        for operation in &callee_block.operations[..body_len] {
            mapped_ops.push(remapper.map_operation(operation));
        }
        if let Some(term) = callee_block.operations.last() {
            match term {
                AbstractOperation::Return {
                    psi_edge,
                    value,
                    cleanup_actions,
                    ..
                } => {
                    let cont_id =
                        continuation_block_id.expect("scalar return requires continuation");
                    let bindings = match &outcome {
                        CallOutcome::Scalar {
                            value: call_res,
                            scalar_type,
                        } => vec![ValueBinding {
                            parameter: *call_res,
                            argument: remapper.map_value(*value),
                            scalar_type: *scalar_type,
                        }],
                        CallOutcome::Unit | CallOutcome::Structural { .. } => Vec::new(),
                    };
                    mapped_ops.push(AbstractOperation::Jump {
                        psi_edge: remapper.map_edge(*psi_edge),
                        target: cont_id,
                        bindings,
                        structural_bindings: Vec::new(),
                        cleanup_actions: remapper.map_cleanup_actions(cleanup_actions),
                    });
                }
                AbstractOperation::ReturnUnit {
                    psi_edge,
                    cleanup_actions,
                } => {
                    let cont_id = continuation_block_id.expect("unit return requires continuation");
                    mapped_ops.push(AbstractOperation::Jump {
                        psi_edge: remapper.map_edge(*psi_edge),
                        target: cont_id,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        cleanup_actions: remapper.map_cleanup_actions(cleanup_actions),
                    });
                }
                AbstractOperation::ReturnStructural {
                    psi_edge,
                    source,
                    trivial_affine_locals,
                    cleanup_actions,
                    ..
                } => {
                    if direct_tail_return_structural {
                        mapped_ops.push(AbstractOperation::ReturnStructural {
                            psi_edge: remapper.map_edge(*psi_edge),
                            source: remapper.map_fresh_place(*source),
                            returned_claims: Vec::new(),
                            trivial_affine_locals: Vec::new(),
                            cleanup_actions: remapper.map_cleanup_actions(cleanup_actions),
                        });
                    } else {
                        let cont_id = continuation_block_id
                            .expect("non-tail structural return requires continuation");
                        for (local_op, place, ty) in trivial_affine_locals {
                            let mut mapped_place = *place;
                            mapped_place.id = remapper.map_fresh_place(place.id);
                            mapped_ops.push(AbstractOperation::EstablishTrivialAffineLocal {
                                psi_operation: remapper.map_op(*local_op),
                                place: mapped_place,
                                structural_type: ty.clone(),
                            });
                        }
                        let structural_bindings = match &outcome {
                            CallOutcome::Structural { .. } if direct_return_place.is_some() => {
                                Vec::new()
                            }
                            CallOutcome::Structural { result, .. } => {
                                vec![AbstractStructuralBinding {
                                    parameter: result.place,
                                    argument: remapper.map_structural_arg(&StructuralArgument {
                                        place: *source,
                                        path: Vec::new().into(),
                                        access: StructuralAccess::Owned,
                                    }),
                                }]
                            }
                            CallOutcome::Unit | CallOutcome::Scalar { .. } => Vec::new(),
                        };
                        mapped_ops.push(AbstractOperation::Jump {
                            psi_edge: remapper.map_edge(*psi_edge),
                            target: cont_id,
                            bindings: Vec::new(),
                            structural_bindings,
                            cleanup_actions: remapper.map_cleanup_actions(cleanup_actions),
                        });
                    }
                }
                other @ (AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::ObserveStorageLocation { .. }
                | AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishStructuralArray { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::PrimitiveLocalStore { .. }
                | AbstractOperation::PrimitiveScalarRead { .. }
                | AbstractOperation::StructuralCaseMembership { .. }
                | AbstractOperation::ByteSequenceSubslice { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::ByteSequencePredicate { .. }
                | AbstractOperation::ByteSequenceEqual { .. }
                | AbstractOperation::ByteSequenceWrite { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::ByteSequenceStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                | AbstractOperation::StructuralByteViewFieldStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::EstablishElementView { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::ElementViewWrite { .. }
                | AbstractOperation::ElementViewSubslice { .. }
                | AbstractOperation::ElementViewFixedArray { .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                | AbstractOperation::StructuralScalarFieldStore { .. }
                | AbstractOperation::MoveStructuralField { .. }
                | AbstractOperation::MoveStructuralValue { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::TransformContent { .. }
                | AbstractOperation::PackedIntegerUnary { .. }
                | AbstractOperation::PackedIntegerBinary { .. }
                | AbstractOperation::PackedFloatUnary { .. }
                | AbstractOperation::PackedFloatBinary { .. }
                | AbstractOperation::PackedIntegerTernary { .. }
                | AbstractOperation::PackedFloatTernary { .. }
                | AbstractOperation::StructuralLeafCopy { .. }
                | AbstractOperation::StoreStructuralField { .. }
                | AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::EstablishCase { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::EstablishRecord { .. }
                | AbstractOperation::CallStructural { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::BoundaryCall { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::RegisterAccess { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::WideIntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::ScalarSelect { .. }
                | AbstractOperation::ScalarClassify { .. }
                | AbstractOperation::ScalarDeclassify { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::Jump { .. }
                | AbstractOperation::Conditional { .. }
                | AbstractOperation::StructuralCase { .. }
                | AbstractOperation::EstablishAccessReference { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::UpgradeMutability { .. }
                | AbstractOperation::EstablishReference { .. }
                | AbstractOperation::ReleaseReference { .. }
                | AbstractOperation::EliminateEmpty { .. }
                | AbstractOperation::InvokeNoNormal { .. }
                | AbstractOperation::ExternalCompletion { .. }
                | AbstractOperation::Crash { .. }
                | AbstractOperation::PrivilegeExit { .. }) => {
                    mapped_ops.push(remapper.map_operation(other));
                }
            }
        }
        new_blocks.push(AbstractBlock {
            block: mapped_block_id,
            structural_parameters: mapped_structural_parameters,
            parameters: mapped_parameters,
            operations: mapped_ops,
        });
    }

    if let Some(cont_id) = continuation_block_id {
        new_blocks.push(AbstractBlock {
            block: cont_id,
            structural_parameters: continuation_structural_parameters,
            parameters: continuation_parameters,
            operations: tail_ops,
        });
    }

    merge_inlined_secret_values(caller, callee, &remapper);
    allocator.next_obligation = remapper.next_obligation.get();
    let emitted_obligations = remapper.emitted_obligation_origins.into_inner();
    for (copy_place, copy_root) in pending_copy_roots {
        scratch.caller_roots.insert(copy_place.get(), copy_root);
    }
    let prev_blocks = caller.blocks.len();
    let callee_block_count = callee.blocks.len();
    let new_ops: usize = new_blocks.iter().map(|block| block.operations.len()).sum();
    let op_delta = if direct_tail_return_structural {
        new_ops as isize + materialized_copy_count as isize - 1
    } else {
        let prev_tail_len = new_blocks.last().map_or(0, |block| block.operations.len());
        new_ops as isize - prev_tail_len as isize + materialized_copy_count as isize
    };
    caller.blocks.extend(new_blocks);

    // Only newly spliced callee blocks introduce fresh operations; the final
    // continuation block only contributes its own `structural_parameters`
    // because `tail_ops` were already recorded in `scratch.caller_roots`.
    if scratch.caller_roots_ready || (callee_has_boundary_ops && scratch.boundary_pinned_ready) {
        for block in &caller.blocks[prev_blocks..prev_blocks + callee_block_count] {
            if scratch.caller_roots_ready {
                for param in &block.structural_parameters {
                    let root = if param.access == StructuralAccess::Owned {
                        StructuralScalarStoreDestination::OwnedBlockParameter {
                            block: block.block,
                            parameter: param.clone(),
                        }
                    } else {
                        StructuralScalarStoreDestination::Parameter(param.clone())
                    };
                    scratch.caller_roots.insert(param.place.get(), root);
                }
            }
            for operation in &block.operations {
                if scratch.caller_roots_ready
                    && let Some((op_id, result)) = operation_structural_result(operation)
                {
                    scratch.caller_roots.insert(
                        result.place.get(),
                        StructuralScalarStoreDestination::OwnedResult {
                            producer: op_id,
                            result: result.clone(),
                        },
                    );
                }
                if callee_has_boundary_ops && scratch.boundary_pinned_ready {
                    record_boundary_pinned_values_from_op(
                        operation,
                        &mut scratch.boundary_pinned_values,
                    );
                }
            }
        }
        if scratch.caller_roots_ready && continuation_block_id.is_some() {
            let continuation_block = &caller.blocks[prev_blocks + callee_block_count];
            for param in &continuation_block.structural_parameters {
                let root = if param.access == StructuralAccess::Owned {
                    StructuralScalarStoreDestination::OwnedBlockParameter {
                        block: continuation_block.block,
                        parameter: param.clone(),
                    }
                } else {
                    StructuralScalarStoreDestination::Parameter(param.clone())
                };
                scratch.caller_roots.insert(param.place.get(), root);
            }
        }
    }
    caller
        .inlined_origins
        .extend_obligations(emitted_obligations);
    if let Some((old_producer, new_root)) = producer_subst {
        if let CallOutcome::Structural { result, .. } = &outcome {
            scratch
                .caller_roots
                .insert(result.place.get(), new_root.clone());
        }
        scratch
            .pending_producer_substs
            .insert(old_producer.get(), new_root);
    }
    Some(op_delta)
}

fn merge_inlined_secret_values(
    caller: &mut AbstractFunction,
    callee: &AbstractFunction,
    remapper: &Remapper<'_>,
) {
    if !callee.secret_values.scalars.is_empty() {
        let mut scalars: Vec<ValueId> = caller.secret_values.scalars.to_vec();
        scalars.reserve(callee.secret_values.scalars.len());
        for &value in callee.secret_values.scalars.iter() {
            if let Some(raw) = remapper.value_map.get(FastId(value.get())) {
                scalars.push(ValueId::new(raw).expect("remapped value id must be nonzero"));
            }
        }
        scalars.sort_unstable();
        scalars.dedup();
        caller.secret_values.scalars = scalars.into();
    }
    if !callee.secret_values.packed_types.is_empty() {
        let mut packed_types: Vec<StructuralTypeId> = caller.secret_values.packed_types.to_vec();
        packed_types.extend_from_slice(&callee.secret_values.packed_types);
        packed_types.sort_unstable();
        packed_types.dedup();
        caller.secret_values.packed_types = packed_types.into();
    }
}

fn cleanup_mentions_place(actions: &[TerminalAffineCleanupAction], target: PlaceId) -> bool {
    actions.iter().any(|action| match action {
        TerminalAffineCleanupAction::DiscardRoot(place)
        | TerminalAffineCleanupAction::RetireHome(place) => *place == target,
        TerminalAffineCleanupAction::DiscardResidual(discard) => discard.place == target,
        TerminalAffineCleanupAction::InvokeOwned(_) => true,
    })
}

/// Identifies a callee-owned structural local that can be constructed directly
/// in the caller's result place (NRVO), avoiding continuation block parameters
/// and return-edge aggregate copies for both single-block and multi-block callees.
fn find_direct_return_place(
    callee: &AbstractFunction,
    outcome: &CallOutcome,
    single_block_splice: bool,
) -> Option<(PlaceId, OperationId)> {
    let CallOutcome::Structural {
        result: caller_result,
        ..
    } = outcome
    else {
        return None;
    };
    if single_block_splice {
        let Some(AbstractOperation::ReturnStructural { source, .. }) =
            callee.blocks[0].operations.last()
        else {
            return None;
        };
        let is_param = callee
            .structural_parameters
            .iter()
            .any(|parameter| parameter.place == *source);
        if is_param {
            return None;
        }
        return callee.blocks[0].operations.iter().find_map(|operation| {
            operation_structural_result(operation)
                .filter(|(_, res)| res.place == *source)
                .map(|(op_id, _)| (*source, op_id))
        });
    }

    let mut return_place: Option<PlaceId> = None;
    let mut entry_has_predecessor = false;
    let mut targets = Vec::new();
    for block in &callee.blocks {
        targets.clear();
        block_successor_targets(block, &mut targets);
        if targets.contains(&callee.entry) {
            entry_has_predecessor = true;
        }
        let last_operation = block.operations.last()?;
        if let AbstractOperation::ReturnStructural {
            source,
            returned_claims,
            cleanup_actions,
            ..
        } = last_operation
        {
            if !returned_claims.is_empty() || cleanup_mentions_place(cleanup_actions, *source) {
                return None;
            }
            if let Some(existing) = return_place {
                if existing != *source {
                    return None;
                }
            } else {
                return_place = Some(*source);
            }
        } else if !matches!(
            last_operation,
            AbstractOperation::Jump { .. }
                | AbstractOperation::Conditional { .. }
                | AbstractOperation::StructuralCase { .. }
                | AbstractOperation::Crash { .. }
                | AbstractOperation::InvokeNoNormal { .. }
                | AbstractOperation::ExternalCompletion { .. }
                | AbstractOperation::PrivilegeExit { .. }
        ) {
            return None;
        }
    }
    let callee_return_place = return_place?;
    if entry_has_predecessor
        || callee
            .structural_parameters
            .iter()
            .any(|parameter| parameter.place == callee_return_place)
        || callee.blocks.iter().any(|block| {
            block
                .structural_parameters
                .iter()
                .any(|parameter| parameter.place == callee_return_place)
        })
    {
        return None;
    }

    let mut defining_op: Option<(BlockId, OperationId, &StructuralOperationResult)> = None;
    for block in &callee.blocks {
        for operation in &block.operations {
            if let Some((op_id, res)) = operation_structural_result(operation)
                && res.place == callee_return_place
            {
                if defining_op.is_some() {
                    return None;
                }
                defining_op = Some((block.block, op_id, res));
            }
        }
    }
    let (def_block, def_op, def_res) = defining_op?;
    if def_block != callee.entry
        || def_res.structural_type != caller_result.structural_type
        || def_res.multiplicity != caller_result.multiplicity
    {
        return None;
    }
    Some((callee_return_place, def_op))
}

pub(super) fn apply_pending_caller_substs(
    caller: &mut AbstractFunction,
    scratch: &mut InlineScratch,
) {
    if !scratch.pending_value_substs.is_empty() {
        substitute_caller_values_with_map(caller, &scratch.pending_value_substs);
        scratch.pending_value_substs.clear();
    }
    if !scratch.pending_producer_substs.is_empty() {
        substitute_caller_producers_with_map(caller, &scratch.pending_producer_substs);
        scratch.pending_producer_substs.clear();
    }
}

fn substitute_caller_producers_with_map(
    caller: &mut AbstractFunction,
    pending_producers: &EpochValueMap<StructuralScalarStoreDestination>,
) {
    let rewrite = |dest: &mut StructuralScalarStoreDestination| {
        let mut hops = 0usize;
        while let StructuralScalarStoreDestination::OwnedResult { producer, .. } = dest {
            let Some(next) = pending_producers.get(producer.get()) else {
                break;
            };
            *dest = next.clone();
            hops += 1;
            if hops > pending_producers.len() {
                break;
            }
        }
    };
    for block in &mut caller.blocks {
        for operation in &mut block.operations {
            match operation {
                AbstractOperation::StoreStructuralField { destination, .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { destination, .. }
                | AbstractOperation::StructuralScalarFieldStore { destination, .. }
                | AbstractOperation::MoveStructuralField {
                    source: destination,
                    ..
                } => rewrite(destination),
                AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::ObserveStorageLocation { .. }
                | AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishStructuralArray { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::PrimitiveLocalStore { .. }
                | AbstractOperation::PrimitiveScalarRead { .. }
                | AbstractOperation::StructuralCaseMembership { .. }
                | AbstractOperation::ByteSequenceSubslice { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::ByteSequencePredicate { .. }
                | AbstractOperation::ByteSequenceEqual { .. }
                | AbstractOperation::ByteSequenceWrite { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::ByteSequenceStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                | AbstractOperation::StructuralByteViewFieldStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::EstablishElementView { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::ElementViewWrite { .. }
                | AbstractOperation::ElementViewSubslice { .. }
                | AbstractOperation::ElementViewFixedArray { .. }
                | AbstractOperation::MoveStructuralValue { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::TransformContent { .. }
                | AbstractOperation::PackedIntegerUnary { .. }
                | AbstractOperation::PackedIntegerBinary { .. }
                | AbstractOperation::PackedFloatUnary { .. }
                | AbstractOperation::PackedFloatBinary { .. }
                | AbstractOperation::PackedIntegerTernary { .. }
                | AbstractOperation::PackedFloatTernary { .. }
                | AbstractOperation::StructuralLeafCopy { .. }
                | AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::EstablishCase { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::EstablishRecord { .. }
                | AbstractOperation::CallStructural { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::BoundaryCall { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::RegisterAccess { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::WideIntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::ScalarSelect { .. }
                | AbstractOperation::ScalarClassify { .. }
                | AbstractOperation::ScalarDeclassify { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::Jump { .. }
                | AbstractOperation::Conditional { .. }
                | AbstractOperation::StructuralCase { .. }
                | AbstractOperation::Return { .. }
                | AbstractOperation::ReturnUnit { .. }
                | AbstractOperation::ReturnStructural { .. }
                | AbstractOperation::EstablishAccessReference { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::UpgradeMutability { .. }
                | AbstractOperation::EstablishReference { .. }
                | AbstractOperation::ReleaseReference { .. }
                | AbstractOperation::EliminateEmpty { .. }
                | AbstractOperation::InvokeNoNormal { .. }
                | AbstractOperation::ExternalCompletion { .. }
                | AbstractOperation::Crash { .. }
                | AbstractOperation::PrivilegeExit { .. } => {}
            }
        }
    }
}

#[inline]
fn record_boundary_pinned_values_from_op(
    operation: &AbstractOperation,
    pinned: &mut arena::DirectProbeTable<FastId, u8>,
) {
    if let AbstractOperation::BoundaryCall {
        arguments,
        structural_arguments,
        ..
    }
    | AbstractOperation::ExternalCompletion {
        arguments,
        structural_arguments,
        ..
    } = operation
    {
        for &arg in arguments {
            pinned.insert(FastId(arg.get()), 1);
        }
        for sarg in structural_arguments {
            for seg in &sarg.path {
                if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                    pinned.insert(FastId(index.get()), 1);
                }
            }
        }
    }
}

fn collect_boundary_pinned_values(
    caller: &AbstractFunction,
    pinned: &mut arena::DirectProbeTable<FastId, u8>,
) {
    pinned.clear();
    for block in &caller.blocks {
        for operation in &block.operations {
            record_boundary_pinned_values_from_op(operation, pinned);
        }
    }
}

fn substitute_caller_values_with_map(
    caller: &mut AbstractFunction,
    pending_values: &PendingValueSubsts,
) {
    let sub = |value: &mut ValueId| {
        *value = resolve_pending_value(pending_values, *value);
    };
    let sub_path = |path: &mut [StructuralPathSegment]| {
        for seg in path {
            if let StructuralPathSegment::RuntimeIndex { index, .. } = seg {
                *index = resolve_pending_value(pending_values, *index);
            }
        }
    };
    let sub_arg = |arg: &mut StructuralArgument| {
        sub_path(&mut arg.path);
    };
    let sub_bseq = |operand: &mut ByteSequenceOperand| {
        sub_arg(operand.argument_mut());
        operand.remap_length(&mut |value| resolve_pending_value(pending_values, value));
    };
    let sub_fields = |fields: &mut [RecordFieldInitializer]| {
        for field in fields {
            match &mut field.value {
                RecordFieldValue::Uninitialized => {}
                RecordFieldValue::PendingScalar { value }
                | RecordFieldValue::Scalar { value, .. } => {
                    *value = resolve_pending_value(pending_values, *value);
                }
                RecordFieldValue::Structural(arg) => sub_arg(arg),
            }
        }
    };
    let sub_bindings = |bindings: &mut [ValueBinding]| {
        for binding in bindings {
            binding.argument = resolve_pending_value(pending_values, binding.argument);
        }
    };
    let sub_sbindings = |bindings: &mut [AbstractStructuralBinding]| {
        for binding in bindings {
            sub_arg(&mut binding.argument);
        }
    };
    let sub_succ = |succ: &mut AbstractSuccessor| {
        sub_bindings(&mut succ.bindings);
        sub_sbindings(&mut succ.structural_bindings);
    };

    for block in &mut caller.blocks {
        for operation in &mut block.operations {
            match operation {
                AbstractOperation::EstablishActivationClaim { committed, .. } => sub(committed),
                AbstractOperation::SplitActivationClaim { committed_at, .. } => sub(committed_at),
                AbstractOperation::ActivateTaskRegister {
                    gdt,
                    task_state,
                    selector,
                    scratch,
                    ..
                } => {
                    sub_arg(gdt);
                    sub_arg(task_state);
                    sub(selector);
                    sub_arg(scratch);
                }
                AbstractOperation::ReloadSegmentDescriptors {
                    gdt,
                    selector,
                    scratch,
                    ..
                } => {
                    sub_arg(gdt);
                    sub(selector);
                    sub_arg(scratch);
                }
                AbstractOperation::GlobalDescriptorTable { source, .. }
                | AbstractOperation::FxState { source, .. }
                | AbstractOperation::ReleaseActivationClaim { source, .. }
                | AbstractOperation::ByteSequenceLength { source, .. }
                | AbstractOperation::ElementViewLength { source, .. }
                | AbstractOperation::MoveStructuralValue { source, .. }
                | AbstractOperation::PackedIntegerUnary { source, .. }
                | AbstractOperation::PackedFloatUnary { source, .. }
                | AbstractOperation::EstablishAccessReference { source, .. }
                | AbstractOperation::UpgradeMutability { source, .. } => sub_arg(source),
                AbstractOperation::EstablishReference {
                    source, storage, ..
                } => {
                    sub_arg(source);
                    if let Some(view) = storage {
                        sub(&mut view.byte_offset);
                        if let Some((window_end, _)) = &mut view.window_end {
                            sub(window_end);
                        }
                    }
                }
                AbstractOperation::MergeActivationClaim { lower, upper, .. } => {
                    sub_arg(lower);
                    sub_arg(upper);
                }
                AbstractOperation::ObserveStorageLocation { path, .. }
                | AbstractOperation::PrimitiveScalarRead { path, .. }
                | AbstractOperation::StructuralCaseMembership { path, .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { path, .. }
                | AbstractOperation::StructuralByteViewFieldStore { path, .. }
                | AbstractOperation::MoveStructuralField { path, .. }
                | AbstractOperation::ReleaseReference { path, .. }
                | AbstractOperation::EliminateEmpty { path, .. } => sub_path(path),
                AbstractOperation::EstablishScalarArray { elements, .. } => {
                    for element in elements {
                        sub(element);
                    }
                }
                AbstractOperation::EstablishStructuralArray { elements, .. } => {
                    for element in elements {
                        sub_arg(element);
                    }
                }
                AbstractOperation::EstablishPrimitiveLocal { value, .. }
                | AbstractOperation::PrimitiveLocalStore { value, .. } => sub(&mut value.value),
                AbstractOperation::ByteSequenceSubslice {
                    source,
                    start,
                    end,
                    length,
                    ..
                }
                | AbstractOperation::ElementViewSubslice {
                    source,
                    start,
                    end,
                    length,
                    ..
                } => {
                    sub_arg(source);
                    sub(start);
                    sub(end);
                    sub(length);
                }
                AbstractOperation::ByteSequenceRead {
                    source,
                    index,
                    length,
                    ..
                } => {
                    sub_arg(source);
                    sub(index);
                    sub(length);
                }
                AbstractOperation::ByteSequencePredicate { operand, .. } => sub_bseq(operand),
                AbstractOperation::ByteSequenceEqual { left, right, .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { left, right, .. } => {
                    sub_bseq(left);
                    sub_bseq(right);
                }
                AbstractOperation::ByteSequenceWrite {
                    destination,
                    index,
                    value,
                    length,
                    ..
                } => {
                    sub_arg(destination);
                    sub(index);
                    sub(value);
                    sub(length);
                }
                AbstractOperation::StructuralByteSequenceFieldByteStore {
                    path,
                    index,
                    value,
                    length,
                    ..
                } => {
                    sub_path(path);
                    sub(index);
                    sub(value);
                    sub(length);
                }
                AbstractOperation::ByteSequenceStore { length, .. } => sub(length),
                AbstractOperation::StructuralByteSequenceFieldStore { path, length, .. } => {
                    sub_path(path);
                    sub(length);
                }
                AbstractOperation::StructuralByteSequenceFieldRead {
                    path,
                    index,
                    length,
                    ..
                } => {
                    sub_path(path);
                    sub(index);
                    sub(length);
                }
                AbstractOperation::EstablishElementView { source, region, .. } => {
                    sub_arg(source);
                    match region {
                        ElementViewRegion::WholeCollection => {}
                        ElementViewRegion::WholeRepresentation { source_length, .. } => {
                            sub(source_length);
                        }
                        ElementViewRegion::RepresentationBytes { start, end, .. } => {
                            sub(start);
                            sub(end);
                        }
                    }
                }
                AbstractOperation::ElementViewRead {
                    source,
                    index,
                    length,
                    path,
                    ..
                } => {
                    sub_arg(source);
                    sub(index);
                    sub(length);
                    sub_path(path);
                }
                AbstractOperation::ElementViewWrite {
                    path,
                    destination,
                    index,
                    value,
                    length,
                    ..
                } => {
                    sub_path(path);
                    sub_arg(destination);
                    sub(index);
                    sub(value);
                    sub(length);
                }
                AbstractOperation::ElementViewFixedArray { source, length, .. } => {
                    sub_arg(source);
                    sub(length);
                }
                AbstractOperation::WriteOnlyPrimitiveStore { path, value, .. }
                | AbstractOperation::StructuralScalarFieldStore { path, value, .. } => {
                    sub_path(path);
                    sub(&mut value.value);
                }
                AbstractOperation::DecomposeStructuralValue { subject, .. } => sub_arg(subject),
                AbstractOperation::TransformContent {
                    source, parents, ..
                } => {
                    sub_arg(source);
                    for parent_argument in parents {
                        sub_arg(parent_argument);
                    }
                }
                AbstractOperation::PackedIntegerBinary { left, right, .. }
                | AbstractOperation::PackedFloatBinary { left, right, .. } => {
                    sub_arg(left);
                    sub_arg(right);
                }
                AbstractOperation::PackedIntegerTernary {
                    a: first_operand,
                    b: second_operand,
                    c: third_operand,
                    ..
                }
                | AbstractOperation::PackedFloatTernary {
                    a: first_operand,
                    b: second_operand,
                    c: third_operand,
                    ..
                } => {
                    sub_arg(first_operand);
                    sub_arg(second_operand);
                    sub_arg(third_operand);
                }
                AbstractOperation::StructuralLeafCopy { path, .. } => {
                    if let StructuralCopyPath::Ordinary(segs) = path {
                        sub_path(segs);
                    }
                }
                AbstractOperation::StoreStructuralField { path, value, .. } => {
                    sub_path(path);
                    sub_arg(value);
                }
                AbstractOperation::AtomicEvent { event, .. } => match event {
                    AbstractAtomicEvent::Load { location, .. } => sub_path(&mut location.path),
                    AbstractAtomicEvent::Store {
                        location, value, ..
                    }
                    | AbstractAtomicEvent::Swap {
                        location, value, ..
                    } => {
                        sub_path(&mut location.path);
                        sub(value);
                    }
                    AbstractAtomicEvent::ReadModifyWrite {
                        location, operand, ..
                    } => {
                        sub_path(&mut location.path);
                        sub(operand);
                    }
                    AbstractAtomicEvent::CompareExchange {
                        location,
                        expected,
                        replacement,
                        ..
                    }
                    | AbstractAtomicEvent::CompareExchangeOnce {
                        location,
                        expected,
                        replacement,
                        ..
                    } => {
                        sub_path(&mut location.path);
                        sub(expected);
                        sub(replacement);
                    }
                    AbstractAtomicEvent::Fence { .. } => {}
                },
                AbstractOperation::EstablishCase { fields, .. }
                | AbstractOperation::EstablishRecord { fields, .. } => sub_fields(fields),
                AbstractOperation::CallStructural {
                    callee,
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    if let AbstractCallTarget::Callable { callee, .. } = callee {
                        sub(callee);
                    }
                    for argument in arguments {
                        sub(argument);
                    }
                    for structural_argument in structural_arguments {
                        sub_arg(structural_argument);
                    }
                }
                AbstractOperation::BoundaryCall {
                    arguments,
                    structural_arguments,
                    ..
                }
                | AbstractOperation::InvokeNoNormal {
                    arguments,
                    structural_arguments,
                    ..
                }
                | AbstractOperation::ExternalCompletion {
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    for argument in arguments {
                        sub(argument);
                    }
                    for structural_argument in structural_arguments {
                        sub_arg(structural_argument);
                    }
                }
                AbstractOperation::RegisterAccess { event, .. } => match event {
                    RegisterAccessEvent::Write { value, .. }
                    | RegisterAccessEvent::Aarch64RestoreDit { value } => sub(value),
                    RegisterAccessEvent::PortRead { port }
                    | RegisterAccessEvent::PortRead16 { port }
                    | RegisterAccessEvent::PortRead32 { port } => sub(port),
                    RegisterAccessEvent::PortWrite { port, value }
                    | RegisterAccessEvent::PortWrite16 { port, value }
                    | RegisterAccessEvent::PortWrite32 { port, value } => {
                        sub(port);
                        sub(value);
                    }
                    RegisterAccessEvent::ModelSpecificRead { index }
                    | RegisterAccessEvent::ModelSpecificEntryWrite { index, .. } => sub(index),
                    RegisterAccessEvent::ModelSpecificWrite { index, value } => {
                        sub(index);
                        sub(value);
                    }
                    RegisterAccessEvent::CpuPause
                    | RegisterAccessEvent::CpuNop
                    | RegisterAccessEvent::Aarch64ReadDit
                    | RegisterAccessEvent::Aarch64EnableDit
                    | RegisterAccessEvent::Aarch64SpeculationBarrier
                    | RegisterAccessEvent::PrefetchRead { .. }
                    | RegisterAccessEvent::ProcessorHalt
                    | RegisterAccessEvent::SwapGsBase
                    | RegisterAccessEvent::SoftwareInterrupt { .. }
                    | RegisterAccessEvent::MemoryFence { .. }
                    | RegisterAccessEvent::InterruptControl { .. }
                    | RegisterAccessEvent::Read { .. }
                    | RegisterAccessEvent::CpuFeatureProbe(_)
                    | RegisterAccessEvent::TimeStampCounterRead => {}
                },
                AbstractOperation::IntegerConstant { observed, .. } => {
                    if let Some(arg) = observed {
                        sub_arg(arg);
                    }
                }
                AbstractOperation::WideIntegerConstant { .. } => {}
                AbstractOperation::FloatResultPolicy { policy, .. } => {
                    policy.map_operands(&mut |value| resolve_pending_value(pending_values, value));
                }
                AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
                    left,
                    right,
                    addend,
                    ..
                } => {
                    sub(left);
                    sub(right);
                    sub(addend);
                }
                AbstractOperation::IeeeFloatCompare { left, right, .. }
                | AbstractOperation::BooleanEqual { left, right, .. }
                | AbstractOperation::IntegerEqual { left, right, .. }
                | AbstractOperation::IntegerLessThan { left, right, .. }
                | AbstractOperation::IntegerLessOrEqual { left, right, .. }
                | AbstractOperation::IntegerBitwiseAnd { left, right, .. }
                | AbstractOperation::IntegerBitwiseOr { left, right, .. }
                | AbstractOperation::IntegerBitwiseXor { left, right, .. }
                | AbstractOperation::IntegerArithmetic { left, right, .. } => {
                    sub(left);
                    sub(right);
                }
                AbstractOperation::BooleanNot { operand, .. }
                | AbstractOperation::IntegerBitwiseNot { operand, .. }
                | AbstractOperation::IntegerBitOp { operand, .. }
                | AbstractOperation::IntegerWiden { operand, .. }
                | AbstractOperation::IntegerExactCast { operand, .. }
                | AbstractOperation::ScalarRepresentationView { operand, .. } => sub(operand),
                AbstractOperation::ScalarClassify { value, .. }
                | AbstractOperation::ScalarDeclassify { value, .. } => sub(value),
                AbstractOperation::ScalarSelect {
                    condition,
                    when_true,
                    when_false,
                    ..
                } => {
                    sub(condition);
                    sub(when_true);
                    sub(when_false);
                }
                AbstractOperation::IntegerShift { value, count, .. } => {
                    sub(value);
                    sub(count);
                }
                AbstractOperation::TrappingInteger { operation, .. } => match operation {
                    TrappingIntegerOperation::Add { left, right }
                    | TrappingIntegerOperation::Subtract { left, right }
                    | TrappingIntegerOperation::Multiply { left, right }
                    | TrappingIntegerOperation::Divide { left, right }
                    | TrappingIntegerOperation::Remainder { left, right } => {
                        sub(left);
                        sub(right);
                    }
                    TrappingIntegerOperation::ShiftLeft { value, count }
                    | TrappingIntegerOperation::ShiftRight { value, count } => {
                        sub(value);
                        sub(count);
                    }
                    TrappingIntegerOperation::Convert { operand } => sub(operand),
                },
                AbstractOperation::Jump {
                    bindings,
                    structural_bindings,
                    ..
                } => {
                    sub_bindings(bindings);
                    sub_sbindings(structural_bindings);
                }
                AbstractOperation::Conditional {
                    condition,
                    when_true,
                    when_false,
                } => {
                    sub(condition);
                    sub_succ(when_true);
                    sub_succ(when_false);
                }
                AbstractOperation::StructuralCase { path, cases, .. } => {
                    sub_path(path);
                    for case_edge in cases {
                        sub_sbindings(&mut case_edge.structural_bindings);
                    }
                }
                AbstractOperation::Return { value, .. } => sub(value),
                AbstractOperation::BorrowAt {
                    address,
                    element_count,
                    ..
                } => {
                    sub(address);
                    if let Some(count_value) = element_count {
                        sub(count_value);
                    }
                }
                AbstractOperation::PrivilegeExit {
                    operands,
                    restored_registers,
                    ..
                } => {
                    for operand in operands {
                        sub(operand);
                    }
                    if let Some(arg) = restored_registers {
                        sub_arg(arg);
                    }
                }
                AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::ReturnUnit { .. }
                | AbstractOperation::ReturnStructural { .. }
                | AbstractOperation::Crash { .. } => {}
            }
        }
    }
    if !caller.secret_values.scalars.is_empty() {
        let mut scalars: Vec<ValueId> = caller.secret_values.scalars.to_vec();
        for value in &mut scalars {
            *value = resolve_pending_value(pending_values, *value);
        }
        scalars.sort_unstable();
        scalars.dedup();
        caller.secret_values.scalars = scalars.into();
    }
}

fn cpu_feature_impossible_on_target(
    feature: target::CpuFeature,
    target: target::NativeTarget,
) -> bool {
    match feature {
        target::CpuFeature::X86_64(_) => target.architecture != target::Architecture::X86_64,
        target::CpuFeature::Aarch64(_) => target.architecture != target::Architecture::Aarch64,
    }
}

fn operation_introduced_places(operation: &AbstractOperation, out: &mut Vec<PlaceId>) {
    match operation {
        AbstractOperation::EstablishRecord { result, .. }
        | AbstractOperation::EstablishCase { result, .. }
        | AbstractOperation::EstablishScalarArray { result, .. }
        | AbstractOperation::EstablishStructuralArray { result, .. }
        | AbstractOperation::EstablishZeroedStructural { result, .. }
        | AbstractOperation::EstablishStructuralLocal { result, .. }
        | AbstractOperation::EstablishPrimitiveLocal { result, .. }
        | AbstractOperation::PackedIntegerUnary { result, .. }
        | AbstractOperation::PackedIntegerBinary { result, .. }
        | AbstractOperation::PackedIntegerTernary { result, .. }
        | AbstractOperation::PackedFloatUnary { result, .. }
        | AbstractOperation::PackedFloatBinary { result, .. }
        | AbstractOperation::PackedFloatTernary { result, .. }
        | AbstractOperation::StructuralLeafCopy { result, .. }
        | AbstractOperation::MoveStructuralField { result, .. }
        | AbstractOperation::MoveStructuralValue { result, .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { result, .. }
        | AbstractOperation::EstablishNativeCodeLayout { result, .. }
        | AbstractOperation::EstablishActivationClaim { result, .. }
        | AbstractOperation::SplitActivationClaim { result, .. }
        | AbstractOperation::MergeActivationClaim { result, .. }
        | AbstractOperation::TransformContent { result, .. }
        | AbstractOperation::EstablishElementView { result, .. }
        | AbstractOperation::ByteSequenceSubslice { result, .. }
        | AbstractOperation::ElementViewSubslice { result, .. }
        | AbstractOperation::ElementViewFixedArray { result, .. }
        | AbstractOperation::EstablishReference { result, .. }
        | AbstractOperation::EstablishAccessReference { result, .. }
        | AbstractOperation::UpgradeMutability { result, .. }
        | AbstractOperation::BorrowAt { result, .. } => {
            out.push(result.place);
        }
        AbstractOperation::EstablishByteSequenceLiteral { place, .. }
        | AbstractOperation::EstablishTrivialAffineLocal { place, .. } => {
            out.push(place.id);
        }
        AbstractOperation::CallStructural { result, .. } => {
            if let AbstractStructuralCallResult::Structural { result, .. } = result {
                out.push(result.place);
            }
        }
        AbstractOperation::BoundaryCall { result, .. } => {
            if let AbstractBoundaryResult::Structural(result) = result {
                out.push(result.place);
            }
        }
        AbstractOperation::AtomicEvent { event, .. } => {
            if let AbstractAtomicEvent::CompareExchangeOnce { outcome, .. } = event {
                out.push(outcome.place);
            }
        }
        AbstractOperation::ReturnStructural {
            trivial_affine_locals,
            ..
        } => {
            for (_, place, _) in trivial_affine_locals {
                out.push(place.id);
            }
        }
        AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::ActivateTaskRegister { .. }
        | AbstractOperation::ReloadSegmentDescriptors { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::ObserveStorageLocation { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | AbstractOperation::PrimitiveScalarRead { .. }
        | AbstractOperation::StructuralCaseMembership { .. }
        | AbstractOperation::ByteSequenceRead { .. }
        | AbstractOperation::ByteSequencePredicate { .. }
        | AbstractOperation::ByteSequenceEqual { .. }
        | AbstractOperation::ByteSequenceWrite { .. }
        | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | AbstractOperation::ByteSequenceStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | AbstractOperation::ByteSequenceLength { .. }
        | AbstractOperation::ElementViewLength { .. }
        | AbstractOperation::ElementViewRead { .. }
        | AbstractOperation::ElementViewWrite { .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | AbstractOperation::StructuralScalarFieldStore { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::RegisterAccess { .. }
        | AbstractOperation::InvokeNoNormal { .. }
        | AbstractOperation::ExternalCompletion { .. }
        | AbstractOperation::PrivilegeExit { .. }
        | AbstractOperation::IntegerConstant { .. }
        | AbstractOperation::WideIntegerConstant { .. }
        | AbstractOperation::IeeeFloatConstant { .. }
        | AbstractOperation::FloatResultPolicy { .. }
        | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | AbstractOperation::IeeeFloatCompare { .. }
        | AbstractOperation::BooleanConstant { .. }
        | AbstractOperation::StructuralScalarFieldRead { .. }
        | AbstractOperation::BooleanNot { .. }
        | AbstractOperation::BooleanEqual { .. }
        | AbstractOperation::IntegerEqual { .. }
        | AbstractOperation::IntegerLessThan { .. }
        | AbstractOperation::IntegerLessOrEqual { .. }
        | AbstractOperation::IntegerBitwiseNot { .. }
        | AbstractOperation::IntegerBitOp { .. }
        | AbstractOperation::IntegerWiden { .. }
        | AbstractOperation::IntegerExactCast { .. }
        | AbstractOperation::ScalarRepresentationView { .. }
        | AbstractOperation::ScalarSelect { .. }
        | AbstractOperation::ScalarClassify { .. }
        | AbstractOperation::ScalarDeclassify { .. }
        | AbstractOperation::IntegerBitwiseAnd { .. }
        | AbstractOperation::IntegerBitwiseOr { .. }
        | AbstractOperation::IntegerBitwiseXor { .. }
        | AbstractOperation::IntegerShift { .. }
        | AbstractOperation::IntegerArithmetic { .. }
        | AbstractOperation::TrappingInteger { .. }
        | AbstractOperation::Jump { .. }
        | AbstractOperation::Conditional { .. }
        | AbstractOperation::StructuralCase { .. }
        | AbstractOperation::Return { .. }
        | AbstractOperation::ReturnUnit { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::Crash { .. } => {}
    }
}

#[cfg(test)]
pub(super) fn fold_impossible_cpu_feature_probes(
    function: &mut AbstractFunction,
    target: target::NativeTarget,
    structural_types: &[StructuralTypeDeclaration],
) -> bool {
    let mut scratch = InlineScratch::default();
    fold_impossible_cpu_feature_probes_with_scratch(
        function,
        target,
        structural_types,
        true,
        &mut scratch,
    )
}

pub(super) fn fold_impossible_cpu_feature_probes_with_scratch(
    function: &mut AbstractFunction,
    target: target::NativeTarget,
    structural_types: &[StructuralTypeDeclaration],
    recompute_place_facts: bool,
    scratch: &mut InlineScratch,
) -> bool {
    // Folding a probe changes no edge or storage claim. Record its value now,
    // then materialize it only after the control-flow edits pass the claim check.
    // Merging jumps moves operations but cannot introduce new constants.
    let impossible_probe = |operation: &AbstractOperation| {
        if let AbstractOperation::RegisterAccess {
            psi_operation,
            event: RegisterAccessEvent::CpuFeatureProbe(feature),
            result: Some(result),
            ..
        } = operation
            && cpu_feature_impossible_on_target(*feature, target)
        {
            Some((*psi_operation, result.value, result.scalar_type))
        } else {
            None
        }
    };
    let mut any_folded_probe = false;
    let mut any_conditional = false;
    let mut any_bool_logic_or_jump_binding = false;
    scratch.const_bools.clear();
    for block in &function.blocks {
        if let Some(AbstractOperation::Conditional { .. }) = block.operations.last() {
            any_conditional = true;
        } else if let Some(AbstractOperation::Jump { bindings, .. }) = block.operations.last()
            && !bindings.is_empty()
        {
            any_bool_logic_or_jump_binding = true;
        }
        for operation in &block.operations {
            if let Some((_, result, _)) = impossible_probe(operation) {
                scratch.const_bools.insert(FastId(result.get()), 0);
                any_folded_probe = true;
            } else if let AbstractOperation::BooleanConstant { result, value, .. } = operation {
                if !scratch.const_bools.contains_key(FastId(result.get())) {
                    scratch
                        .const_bools
                        .insert(FastId(result.get()), u8::from(*value));
                }
            } else if matches!(
                operation,
                AbstractOperation::BooleanNot { .. } | AbstractOperation::BooleanEqual { .. }
            ) {
                any_bool_logic_or_jump_binding = true;
            }
        }
    }
    if scratch.const_bools.is_empty() || (!any_folded_probe && !any_conditional) {
        return false;
    }
    // Fast skip: if no probe folded and no boolean logic / jump bindings exist
    // to derive new constant booleans, check directly whether any Conditional
    // actually tests a known constant boolean before running CFG passes.
    if !any_folded_probe && !any_bool_logic_or_jump_binding {
        let has_const_cond = function.blocks.iter().any(|block| {
            matches!(
                block.operations.last(),
                Some(AbstractOperation::Conditional { condition, .. })
                    if scratch.const_bools.contains_key(FastId(condition.get()))
            )
        });
        if !has_const_cond {
            return false;
        }
    }
    let mut claim_rollback = None;
    let mut any_folded_branch = false;
    let mut targets = Vec::new();
    let mut eliminated_places = Vec::new();
    let mut pred_counts: Vec<u32> = Vec::new();
    for round in 0..8 {
        let folded_probe = round == 0 && any_folded_probe;
        let mut propagated = false;
        let mut pred_counts_built = false;
        for _ in 0..4 {
            let mut inner_progressed = false;
            for block in &function.blocks {
                if any_bool_logic_or_jump_binding {
                    for operation in &block.operations {
                        match operation {
                            AbstractOperation::BooleanNot {
                                result, operand, ..
                            } => {
                                if !scratch.const_bools.contains_key(FastId(result.get()))
                                    && let Some(value) =
                                        scratch.const_bools.get(FastId(operand.get()))
                                {
                                    scratch
                                        .const_bools
                                        .insert(FastId(result.get()), u8::from(value == 0));
                                    inner_progressed = true;
                                }
                            }
                            AbstractOperation::BooleanEqual {
                                result,
                                left,
                                right,
                                ..
                            } => {
                                if !scratch.const_bools.contains_key(FastId(result.get()))
                                    && let (Some(left_bool), Some(right_bool)) = (
                                        scratch.const_bools.get(FastId(left.get())),
                                        scratch.const_bools.get(FastId(right.get())),
                                    )
                                {
                                    scratch.const_bools.insert(
                                        FastId(result.get()),
                                        u8::from(left_bool == right_bool),
                                    );
                                    inner_progressed = true;
                                }
                            }
                            AbstractOperation::EstablishActivationClaim { .. }
                            | AbstractOperation::ReleaseActivationClaim { .. }
                            | AbstractOperation::SplitActivationClaim { .. }
                            | AbstractOperation::MergeActivationClaim { .. }
                            | AbstractOperation::EstablishNativeCodeLayout { .. }
                            | AbstractOperation::MachineAddress { .. }
                            | AbstractOperation::ActivateTaskRegister { .. }
                            | AbstractOperation::ReloadSegmentDescriptors { .. }
                            | AbstractOperation::ReadSegmentSelector { .. }
                            | AbstractOperation::ReadTaskRegister { .. }
                            | AbstractOperation::GlobalDescriptorTable { .. }
                            | AbstractOperation::FxState { .. }
                            | AbstractOperation::ObserveStorageLocation { .. }
                            | AbstractOperation::EstablishScalarArray { .. }
                            | AbstractOperation::EstablishStructuralArray { .. }
                            | AbstractOperation::EstablishPrimitiveLocal { .. }
                            | AbstractOperation::PrimitiveLocalStore { .. }
                            | AbstractOperation::PrimitiveScalarRead { .. }
                            | AbstractOperation::StructuralCaseMembership { .. }
                            | AbstractOperation::ByteSequenceSubslice { .. }
                            | AbstractOperation::ByteSequenceRead { .. }
                            | AbstractOperation::ByteSequencePredicate { .. }
                            | AbstractOperation::ByteSequenceEqual { .. }
                            | AbstractOperation::ByteSequenceWrite { .. }
                            | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                            | AbstractOperation::ByteSequenceStore { .. }
                            | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                            | AbstractOperation::StructuralByteViewFieldStore { .. }
                            | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                            | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                            | AbstractOperation::ByteSequenceLength { .. }
                            | AbstractOperation::EstablishElementView { .. }
                            | AbstractOperation::ElementViewLength { .. }
                            | AbstractOperation::ElementViewRead { .. }
                            | AbstractOperation::ElementViewWrite { .. }
                            | AbstractOperation::ElementViewSubslice { .. }
                            | AbstractOperation::ElementViewFixedArray { .. }
                            | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                            | AbstractOperation::StructuralScalarFieldStore { .. }
                            | AbstractOperation::MoveStructuralField { .. }
                            | AbstractOperation::MoveStructuralValue { .. }
                            | AbstractOperation::DecomposeStructuralValue { .. }
                            | AbstractOperation::TransformContent { .. }
                            | AbstractOperation::PackedIntegerUnary { .. }
                            | AbstractOperation::PackedIntegerBinary { .. }
                            | AbstractOperation::PackedFloatUnary { .. }
                            | AbstractOperation::PackedFloatBinary { .. }
                            | AbstractOperation::PackedIntegerTernary { .. }
                            | AbstractOperation::PackedFloatTernary { .. }
                            | AbstractOperation::StructuralLeafCopy { .. }
                            | AbstractOperation::StoreStructuralField { .. }
                            | AbstractOperation::AtomicEvent { .. }
                            | AbstractOperation::EstablishCase { .. }
                            | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                            | AbstractOperation::EstablishByteSequenceLiteral { .. }
                            | AbstractOperation::EstablishTrivialAffineLocal { .. }
                            | AbstractOperation::EstablishZeroedStructural { .. }
                            | AbstractOperation::EstablishStructuralLocal { .. }
                            | AbstractOperation::EstablishRecord { .. }
                            | AbstractOperation::CallStructural { .. }
                            | AbstractOperation::SelectMachine { .. }
                            | AbstractOperation::BoundaryCall { .. }
                            | AbstractOperation::PortWrite { .. }
                            | AbstractOperation::RegisterAccess { .. }
                            | AbstractOperation::IntegerConstant { .. }
                            | AbstractOperation::WideIntegerConstant { .. }
                            | AbstractOperation::IeeeFloatConstant { .. }
                            | AbstractOperation::FloatResultPolicy { .. }
                            | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                            | AbstractOperation::IeeeFloatCompare { .. }
                            | AbstractOperation::BooleanConstant { .. }
                            | AbstractOperation::StructuralScalarFieldRead { .. }
                            | AbstractOperation::IntegerEqual { .. }
                            | AbstractOperation::IntegerLessThan { .. }
                            | AbstractOperation::IntegerLessOrEqual { .. }
                            | AbstractOperation::IntegerBitwiseNot { .. }
                            | AbstractOperation::IntegerBitOp { .. }
                            | AbstractOperation::IntegerWiden { .. }
                            | AbstractOperation::IntegerExactCast { .. }
                            | AbstractOperation::ScalarRepresentationView { .. }
                            | AbstractOperation::ScalarSelect { .. }
                            | AbstractOperation::ScalarClassify { .. }
                            | AbstractOperation::ScalarDeclassify { .. }
                            | AbstractOperation::IntegerBitwiseAnd { .. }
                            | AbstractOperation::IntegerBitwiseOr { .. }
                            | AbstractOperation::IntegerBitwiseXor { .. }
                            | AbstractOperation::IntegerShift { .. }
                            | AbstractOperation::IntegerArithmetic { .. }
                            | AbstractOperation::TrappingInteger { .. }
                            | AbstractOperation::Jump { .. }
                            | AbstractOperation::Conditional { .. }
                            | AbstractOperation::StructuralCase { .. }
                            | AbstractOperation::Return { .. }
                            | AbstractOperation::ReturnUnit { .. }
                            | AbstractOperation::ReturnStructural { .. }
                            | AbstractOperation::EstablishAccessReference { .. }
                            | AbstractOperation::BorrowAt { .. }
                            | AbstractOperation::UpgradeMutability { .. }
                            | AbstractOperation::EstablishReference { .. }
                            | AbstractOperation::ReleaseReference { .. }
                            | AbstractOperation::EliminateEmpty { .. }
                            | AbstractOperation::InvokeNoNormal { .. }
                            | AbstractOperation::ExternalCompletion { .. }
                            | AbstractOperation::Crash { .. }
                            | AbstractOperation::PrivilegeExit { .. } => {}
                        }
                    }
                }
                if let Some(AbstractOperation::Jump {
                    target: jump_target,
                    bindings,
                    ..
                }) = block.operations.last()
                    && !bindings.is_empty()
                    && *jump_target != function.entry
                    && bindings.iter().any(|binding| {
                        !scratch
                            .const_bools
                            .contains_key(FastId(binding.parameter.get()))
                            && scratch
                                .const_bools
                                .contains_key(FastId(binding.argument.get()))
                    })
                {
                    if !pred_counts_built {
                        scratch.block_pos.clear();
                        for (idx, b) in function.blocks.iter().enumerate() {
                            scratch.block_pos.insert(FastId(b.block.get()), idx as u32);
                        }
                        pred_counts.clear();
                        pred_counts.resize(function.blocks.len(), 0);
                        for b in &function.blocks {
                            targets.clear();
                            block_successor_targets(b, &mut targets);
                            for target_block in &targets {
                                if let Some(idx) = scratch.block_pos.get(FastId(target_block.get()))
                                {
                                    pred_counts[idx as usize] += 1;
                                }
                            }
                        }
                        pred_counts_built = true;
                    }
                    if scratch
                        .block_pos
                        .get(FastId(jump_target.get()))
                        .is_some_and(|idx| pred_counts[idx as usize] == 1)
                    {
                        for binding in bindings {
                            if !scratch
                                .const_bools
                                .contains_key(FastId(binding.parameter.get()))
                                && let Some(value) =
                                    scratch.const_bools.get(FastId(binding.argument.get()))
                            {
                                scratch
                                    .const_bools
                                    .insert(FastId(binding.parameter.get()), value);
                                inner_progressed = true;
                            }
                        }
                    }
                }
            }
            if !inner_progressed {
                break;
            }
            propagated = true;
        }
        let mut folded_branch = false;
        for block_index in 0..function.blocks.len() {
            if let Some(AbstractOperation::Conditional { condition, .. }) =
                function.blocks[block_index].operations.last()
                && let Some(cond_u8) = scratch.const_bools.get(FastId(condition.get()))
            {
                let cond = cond_u8 != 0;
                if !any_folded_branch && !function.block_entry_claims.is_empty() {
                    claim_rollback =
                        Some((function.blocks.clone(), function.inlined_origins.clone()));
                }
                let block = &mut function.blocks[block_index];
                let Some(AbstractOperation::Conditional {
                    when_true,
                    when_false,
                    ..
                }) = block.operations.pop()
                else {
                    unreachable!("the inspected terminator is conditional")
                };
                let chosen = if cond { when_true } else { when_false };
                block.operations.push(AbstractOperation::Jump {
                    psi_edge: chosen.psi_edge,
                    target: chosen.target,
                    bindings: chosen.bindings,
                    structural_bindings: chosen.structural_bindings,
                    cleanup_actions: chosen.cleanup_actions,
                });
                folded_branch = true;
                any_folded_branch = true;
            }
        }
        if folded_branch {
            scratch.block_pos.clear();
            for (block_index, block) in function.blocks.iter().enumerate() {
                scratch
                    .block_pos
                    .insert(FastId(block.block.get()), block_index as u32);
            }
            let mut reachable = vec![false; function.blocks.len()];
            let mut worklist: Vec<usize> = Vec::new();
            if let Some(entry_idx) = scratch.block_pos.get(FastId(function.entry.get())) {
                let idx = entry_idx as usize;
                reachable[idx] = true;
                worklist.push(idx);
            }
            while let Some(block_index) = worklist.pop() {
                targets.clear();
                block_successor_targets(&function.blocks[block_index], &mut targets);
                for target_block in &targets {
                    if let Some(next_idx_u32) = scratch.block_pos.get(FastId(target_block.get())) {
                        let next_idx = next_idx_u32 as usize;
                        if !reachable[next_idx] {
                            reachable[next_idx] = true;
                            worklist.push(next_idx);
                        }
                    }
                }
            }
            if reachable.iter().any(|&keep| !keep) {
                if !function.block_entry_claims.is_empty() {
                    eliminated_places.clear();
                    for (block_index, block) in function.blocks.iter().enumerate() {
                        if !reachable[block_index] {
                            for parameter in &block.structural_parameters {
                                eliminated_places.push(parameter.place);
                            }
                            for operation in &block.operations {
                                operation_introduced_places(operation, &mut eliminated_places);
                            }
                        }
                    }
                    if function
                        .block_entry_claims
                        .iter()
                        .any(|claim| eliminated_places.contains(&claim.input))
                    {
                        if let Some((orig_blocks, orig_origins)) = claim_rollback {
                            function.blocks = orig_blocks;
                            function.inlined_origins = orig_origins;
                        }
                        return false;
                    }
                }
                let mut cursor = 0usize;
                function.blocks.retain(|_| {
                    let keep = reachable[cursor];
                    cursor += 1;
                    keep
                });
            }
            merge_trivial_jump_blocks_with_scratch(function, scratch);
        }
        if !folded_probe && !propagated && !folded_branch {
            break;
        }
    }
    if !any_folded_probe && !any_folded_branch {
        return false;
    }
    if any_folded_probe {
        for block in &mut function.blocks {
            for operation in &mut block.operations {
                if let Some((psi_operation, result, result_type)) = impossible_probe(operation) {
                    *operation = AbstractOperation::BooleanConstant {
                        psi_operation,
                        result,
                        result_type,
                        value: false,
                    };
                }
            }
        }
    }
    if any_folded_branch
        && function.blocks.len() > 1
        && !function.blocks.is_sorted_by_key(|block| block.block)
    {
        function.blocks.sort_by_key(|block| block.block);
    }
    if recompute_place_facts {
        function.place_facts = compute_function_place_facts(function, structural_types);
    }
    true
}

/// Collapse `A -> Jump(target: B)` when `B` is not the entry block, has
/// exactly one predecessor (`A`), has no block parameters, and the jump carries
/// no bindings or cleanup actions. Preserves `StructuralCase.psi_block` and
/// `inlined_origins` so terminator obligation resolution remains exact.
#[cfg(test)]
pub(super) fn merge_trivial_jump_blocks(function: &mut AbstractFunction) {
    let mut scratch = InlineScratch::default();
    merge_trivial_jump_blocks_with_scratch(function, &mut scratch);
}

pub(super) fn merge_trivial_jump_blocks_with_scratch(
    function: &mut AbstractFunction,
    scratch: &mut InlineScratch,
) {
    let block_count = function.blocks.len();
    if block_count <= 1 {
        return;
    }
    // Fast skip: if no block ends with a trivial non-self, non-entry jump, no
    // merge is possible and we skip building `block_pos` and `pred_counts`.
    let has_trivial_jump_candidate = function.blocks.iter().any(|block| {
        matches!(
            block.operations.last(),
            Some(AbstractOperation::Jump {
                target,
                bindings,
                structural_bindings,
                cleanup_actions,
                ..
            }) if bindings.is_empty()
                && structural_bindings.is_empty()
                && cleanup_actions.is_empty()
                && *target != function.entry
                && *target != block.block
        )
    });
    if !has_trivial_jump_candidate {
        return;
    }
    scratch.block_pos.clear();
    for (block_index, block) in function.blocks.iter().enumerate() {
        scratch
            .block_pos
            .insert(FastId(block.block.get()), block_index as u32);
    }
    let mut pred_counts = vec![0u32; block_count];
    for block in &function.blocks {
        match block.operations.last() {
            Some(AbstractOperation::Jump { target, .. }) => {
                if let Some(target_idx) = scratch.block_pos.get(FastId(target.get())) {
                    pred_counts[target_idx as usize] += 1;
                }
            }
            Some(AbstractOperation::Conditional {
                when_true,
                when_false,
                ..
            }) => {
                for target in [when_true.target, when_false.target] {
                    if let Some(target_idx) = scratch.block_pos.get(FastId(target.get())) {
                        pred_counts[target_idx as usize] += 1;
                    }
                }
            }
            Some(AbstractOperation::StructuralCase { cases, .. }) => {
                for case_edge in cases {
                    if let Some(target_idx) = scratch.block_pos.get(FastId(case_edge.target.get()))
                    {
                        pred_counts[target_idx as usize] += 1;
                    }
                }
            }
            Some(
                AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::ObserveStorageLocation { .. }
                | AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishStructuralArray { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::PrimitiveLocalStore { .. }
                | AbstractOperation::PrimitiveScalarRead { .. }
                | AbstractOperation::StructuralCaseMembership { .. }
                | AbstractOperation::ByteSequenceSubslice { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::ByteSequencePredicate { .. }
                | AbstractOperation::ByteSequenceEqual { .. }
                | AbstractOperation::ByteSequenceWrite { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::ByteSequenceStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                | AbstractOperation::StructuralByteViewFieldStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::EstablishElementView { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::ElementViewWrite { .. }
                | AbstractOperation::ElementViewSubslice { .. }
                | AbstractOperation::ElementViewFixedArray { .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                | AbstractOperation::StructuralScalarFieldStore { .. }
                | AbstractOperation::MoveStructuralField { .. }
                | AbstractOperation::MoveStructuralValue { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::TransformContent { .. }
                | AbstractOperation::PackedIntegerUnary { .. }
                | AbstractOperation::PackedIntegerBinary { .. }
                | AbstractOperation::PackedFloatUnary { .. }
                | AbstractOperation::PackedFloatBinary { .. }
                | AbstractOperation::PackedIntegerTernary { .. }
                | AbstractOperation::PackedFloatTernary { .. }
                | AbstractOperation::StructuralLeafCopy { .. }
                | AbstractOperation::StoreStructuralField { .. }
                | AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::EstablishCase { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::EstablishRecord { .. }
                | AbstractOperation::CallStructural { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::BoundaryCall { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::RegisterAccess { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::WideIntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::ScalarSelect { .. }
                | AbstractOperation::ScalarClassify { .. }
                | AbstractOperation::ScalarDeclassify { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::Return { .. }
                | AbstractOperation::ReturnUnit { .. }
                | AbstractOperation::ReturnStructural { .. }
                | AbstractOperation::EstablishAccessReference { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::UpgradeMutability { .. }
                | AbstractOperation::EstablishReference { .. }
                | AbstractOperation::ReleaseReference { .. }
                | AbstractOperation::EliminateEmpty { .. }
                | AbstractOperation::InvokeNoNormal { .. }
                | AbstractOperation::ExternalCompletion { .. }
                | AbstractOperation::Crash { .. }
                | AbstractOperation::PrivilegeExit { .. },
            )
            | None => {}
        }
    }
    let mut removed = vec![false; block_count];
    let mut any_removed = false;
    for pred_index in 0..block_count {
        if removed[pred_index] {
            continue;
        }
        loop {
            let pred_block_id = function.blocks[pred_index].block;
            let succ_target = match function.blocks[pred_index].operations.last() {
                Some(AbstractOperation::Jump {
                    target,
                    bindings,
                    structural_bindings,
                    cleanup_actions,
                    ..
                }) if bindings.is_empty()
                    && structural_bindings.is_empty()
                    && cleanup_actions.is_empty()
                    && *target != function.entry
                    && *target != pred_block_id =>
                {
                    *target
                }
                _ => break,
            };
            let Some(succ_idx_u32) = scratch.block_pos.get(FastId(succ_target.get())) else {
                break;
            };
            let succ_idx = succ_idx_u32 as usize;
            if pred_counts[succ_idx] != 1 {
                break;
            }
            if removed[succ_idx] || succ_idx == pred_index {
                break;
            }
            let succ = &function.blocks[succ_idx];
            if !succ.parameters.is_empty() || !succ.structural_parameters.is_empty() {
                break;
            }
            let succ_block_id = succ.block;
            let mut succ_ops = std::mem::take(&mut function.blocks[succ_idx].operations);
            removed[succ_idx] = true;
            any_removed = true;
            // If succ's terminator is a `StructuralCase`, update its `psi_block` to `pred_block_id`
            // and preserve its block origin.
            if let Some(AbstractOperation::StructuralCase { psi_block, .. }) = succ_ops.last_mut()
                && *psi_block == succ_block_id
            {
                let (origin_machine, origin_block) = function
                    .inlined_origins
                    .resolve_block(function.machine, succ_block_id);
                *psi_block = pred_block_id;
                function.inlined_origins.push_block(InlinedBlockOrigin {
                    block: pred_block_id,
                    origin_machine,
                    origin_block,
                });
            }
            function.blocks[pred_index].operations.pop();
            function.blocks[pred_index].operations.extend(succ_ops);
        }
    }
    if any_removed {
        let mut cursor = 0usize;
        function.blocks.retain(|_| {
            let keep = !removed[cursor];
            cursor += 1;
            keep
        });
    }
}
