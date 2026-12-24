// Call-site splicing, caller value substitution, dead CPU-feature probe folding,
// and trivial jump-block merging.

use super::*;

pub(super) fn inline_call_site(
    caller: &mut AbstractFunction,
    block_idx: usize,
    op_idx: usize,
    callee: &AbstractFunction,
    caller_roots: &mut DenseIdMap<PlaceId, StructuralWindowRoot>,
    structural_types: &[StructuralTypeDeclaration],
    alloc: &mut IdAllocator,
) -> Option<isize> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only Call and StructuralCall operations can be spliced as inlined calls"
    )]
    let (scalar_args, structural_args, outcome) = match &caller.blocks[block_idx].operations[op_idx]
    {
        AbstractOperation::Call {
            result,
            scalar_type,
            arguments,
            ..
        } => (
            arguments.clone(),
            Vec::new(),
            CallOutcome::Scalar {
                value: *result,
                scalar_type: *scalar_type,
            },
        ),
        AbstractOperation::CallStructural {
            psi_operation,
            arguments,
            structural_arguments,
            result,
            ..
        } => {
            let outcome = match result {
                AbstractStructuralCallResult::Unit => CallOutcome::Unit,
                AbstractStructuralCallResult::Scalar(res) => CallOutcome::Scalar {
                    value: res.value,
                    scalar_type: res.scalar_type,
                },
                AbstractStructuralCallResult::Structural { result, .. } => {
                    CallOutcome::Structural {
                        call_op: *psi_operation,
                        result: result.clone(),
                    }
                }
            };
            (arguments.clone(), structural_arguments.clone(), outcome)
        }
        _ => return None,
    };

    let scalar_result_pinned = matches!(
        &outcome,
        CallOutcome::Scalar { value, .. } if value_pinned_by_boundary_evidence(caller, *value)
    );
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

    let direct_return_place: Option<(PlaceId, OperationId)> = if single_block_splice {
        if let (
            CallOutcome::Structural { .. },
            Some(AbstractOperation::ReturnStructural { source, .. }),
        ) = (&outcome, callee.blocks[0].operations.last())
        {
            let is_param = callee
                .structural_parameters
                .iter()
                .any(|p| p.place == *source);
            if !is_param {
                callee.blocks[0].operations.iter().find_map(|op| {
                    operation_structural_result(op)
                        .filter(|(_, res)| res.place == *source)
                        .map(|(op_id, _)| (*source, op_id))
                })
            } else {
                None
            }
        } else {
            None
        }
    } else {
        None
    };

    let mut value_map: DenseIdMap<ValueId, ValueId> = DenseIdMap::new();
    for (param, &arg) in callee.parameters.iter().zip(&scalar_args) {
        value_map.insert(param.value, arg);
    }

    let mut place_map: DenseIdMap<PlaceId, PlaceSubst> = DenseIdMap::new();
    for (param, arg) in callee.structural_parameters.iter().zip(&structural_args) {
        place_map.insert(
            param.place,
            PlaceSubst::CallerArg {
                arg: arg.clone(),
                root: caller_roots.get(&arg.place).cloned(),
            },
        );
    }
    if let (
        CallOutcome::Structural {
            result: caller_res, ..
        },
        Some((callee_ret_place, _)),
    ) = (&outcome, direct_return_place)
    {
        place_map.insert(callee_ret_place, PlaceSubst::Fresh(caller_res.place));
    }

    let mut op_map: DenseIdMap<OperationId, OperationId> = DenseIdMap::new();
    let mut edge_map: DenseIdMap<EdgeId, EdgeId> = DenseIdMap::new();
    let mut block_map: DenseIdMap<BlockId, BlockId> = DenseIdMap::new();
    let mut new_window_roots: DenseIdMap<PlaceId, StructuralWindowRoot> = DenseIdMap::new();

    let caller_block_id = caller.blocks[block_idx].block;
    if single_block_splice {
        block_map.insert(callee.blocks[0].block, caller_block_id);
    } else {
        for block in &callee.blocks {
            let fresh_block = alloc.alloc_block();
            block_map.insert(block.block, fresh_block);
            let (origin_machine, origin_block) = callee
                .inlined_origins
                .resolve_block(callee.machine, block.block);
            caller.inlined_origins.blocks.push(InlinedBlockOrigin {
                block: fresh_block,
                origin_machine,
                origin_block,
            });
        }
    }

    for block in &callee.blocks {
        let mapped_block = *block_map.get(&block.block).expect("remapped block");
        for p in &block.parameters {
            if !value_map.contains_key(&p.value) {
                value_map.insert(p.value, alloc.alloc_value());
            }
        }
        for p in &block.structural_parameters {
            let fresh = match place_map.get(&p.place) {
                Some(PlaceSubst::Fresh(f)) => *f,
                Some(PlaceSubst::CallerArg { arg, .. }) => arg.place,
                None => {
                    let f = alloc.alloc_place();
                    place_map.insert(p.place, PlaceSubst::Fresh(f));
                    f
                }
            };
            let mut remapped_param = p.clone();
            remapped_param.place = fresh;
            let root = if p.access == StructuralAccess::Owned {
                StructuralWindowRoot::OwnedBlockParameter {
                    block: mapped_block,
                    parameter: remapped_param,
                }
            } else {
                StructuralWindowRoot::Parameter(remapped_param)
            };
            new_window_roots.insert(fresh, root);
        }
        for op in &block.operations {
            if let Some(op_id) = op.psi_operation() {
                let fresh_op = alloc.alloc_op();
                op_map.insert(op_id, fresh_op);
                let (origin_machine, origin_operation) = callee
                    .inlined_origins
                    .resolve_operation(callee.machine, op_id);
                caller
                    .inlined_origins
                    .operations
                    .push(InlinedOperationOrigin {
                        operation: fresh_op,
                        origin_machine,
                        origin_operation,
                    });
            }
            if let Some((val, _)) = optimization_unit::operation_definition(op)
                && !value_map.contains_key(&val)
            {
                value_map.insert(val, alloc.alloc_value());
            }
            if let Some((op_id, res)) = operation_structural_result(op) {
                let fresh_place = match place_map.get(&res.place) {
                    Some(PlaceSubst::Fresh(f)) => *f,
                    Some(PlaceSubst::CallerArg { arg, .. }) => arg.place,
                    None => {
                        let f = alloc.alloc_place();
                        place_map.insert(res.place, PlaceSubst::Fresh(f));
                        f
                    }
                };
                let mut remapped_res = res.clone();
                remapped_res.place = fresh_place;
                new_window_roots.insert(
                    fresh_place,
                    StructuralWindowRoot::OwnedResult {
                        producer: *op_map.get(&op_id).expect("remapped op"),
                        result: remapped_res,
                    },
                );
            }
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only terminator operations carry Psi edges to remap"
            )]
            match op {
                AbstractOperation::EstablishByteSequenceLiteral { place, .. }
                | AbstractOperation::EstablishTrivialAffineLocal { place, .. } => {
                    if !place_map.contains_key(&place.id) {
                        place_map.insert(place.id, PlaceSubst::Fresh(alloc.alloc_place()));
                    }
                }
                AbstractOperation::ReturnStructural {
                    psi_edge,
                    trivial_affine_locals,
                    ..
                } => {
                    let fresh_edge = alloc.alloc_edge();
                    edge_map.insert(*psi_edge, fresh_edge);
                    let (origin_machine, origin_edge) = callee
                        .inlined_origins
                        .resolve_edge(callee.machine, *psi_edge);
                    caller.inlined_origins.edges.push(InlinedEdgeOrigin {
                        edge: fresh_edge,
                        origin_machine,
                        origin_edge,
                    });
                    for (local_op, place, _) in trivial_affine_locals {
                        let fresh_op = alloc.alloc_op();
                        op_map.insert(*local_op, fresh_op);
                        let (origin_machine, origin_operation) = callee
                            .inlined_origins
                            .resolve_operation(callee.machine, *local_op);
                        caller
                            .inlined_origins
                            .operations
                            .push(InlinedOperationOrigin {
                                operation: fresh_op,
                                origin_machine,
                                origin_operation,
                            });
                        if !place_map.contains_key(&place.id) {
                            place_map.insert(place.id, PlaceSubst::Fresh(alloc.alloc_place()));
                        }
                    }
                }
                AbstractOperation::Jump { psi_edge, .. }
                | AbstractOperation::Return { psi_edge, .. }
                | AbstractOperation::ReturnUnit { psi_edge, .. }
                | AbstractOperation::EliminateEmpty { psi_edge, .. }
                | AbstractOperation::InvokeNoNormal { psi_edge, .. }
                | AbstractOperation::Crash { psi_edge, .. } => {
                    let fresh_edge = alloc.alloc_edge();
                    edge_map.insert(*psi_edge, fresh_edge);
                    let (origin_machine, origin_edge) = callee
                        .inlined_origins
                        .resolve_edge(callee.machine, *psi_edge);
                    caller.inlined_origins.edges.push(InlinedEdgeOrigin {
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
                    for e in [when_true.psi_edge, when_false.psi_edge] {
                        let fresh_edge = alloc.alloc_edge();
                        edge_map.insert(e, fresh_edge);
                        let (origin_machine, origin_edge) =
                            callee.inlined_origins.resolve_edge(callee.machine, e);
                        caller.inlined_origins.edges.push(InlinedEdgeOrigin {
                            edge: fresh_edge,
                            origin_machine,
                            origin_edge,
                        });
                    }
                }
                AbstractOperation::StructuralCase { cases, .. } => {
                    for c in cases {
                        let fresh_edge = alloc.alloc_edge();
                        edge_map.insert(c.psi_edge, fresh_edge);
                        let (origin_machine, origin_edge) = callee
                            .inlined_origins
                            .resolve_edge(callee.machine, c.psi_edge);
                        caller.inlined_origins.edges.push(InlinedEdgeOrigin {
                            edge: fresh_edge,
                            origin_machine,
                            origin_edge,
                        });
                    }
                }
                _ => {}
            }
        }
    }

    let call_site_op = caller.blocks[block_idx].operations[op_idx].psi_operation();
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

    for row in &callee.inlined_origins.obligations {
        if let Some(&fresh_op) = op_map.get(&row.operation) {
            caller
                .inlined_origins
                .obligations
                .push(InlinedObligationOrigin {
                    operation: fresh_op,
                    obligation: row.obligation,
                    origin_machine: row.origin_machine,
                    origin_operation: row.origin_operation,
                    origin_obligation: row.origin_obligation,
                });
        }
    }

    let remapper = Remapper {
        structural_types,
        value_map,
        place_map,
        op_map,
        edge_map,
        block_map,
        new_window_roots,
        caller_obligation_origins: caller_obligation_origins.into_boxed_slice(),
        current_op: Cell::new(None),
        next_obligation: Cell::new(alloc.next_obligation),
        emitted_obligation_origins: RefCell::new(Vec::new()),
    };

    if single_block_splice {
        let callee_block = &callee.blocks[0];
        let body_len = callee_block.operations.len() - 1;
        let mut spliced_ops: Vec<AbstractOperation> = Vec::with_capacity(body_len + 2);
        for op in &callee_block.operations[..body_len] {
            spliced_ops.push(remapper.map_operation(op));
        }

        let mut scalar_subst: Option<(ValueId, ValueId)> = None;
        let mut producer_subst: Option<(OperationId, StructuralWindowRoot)> = None;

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
                    let mut p = *place;
                    p.id = remapper.map_fresh_place(place.id);
                    spliced_ops.push(AbstractOperation::EstablishTrivialAffineLocal {
                        psi_operation: remapper.map_op(*local_op),
                        place: p,
                        structural_type: ty.clone(),
                    });
                }
                if let Some((_, callee_def_op)) = direct_return_place {
                    let new_def_op = remapper.map_op(callee_def_op);
                    let new_root = StructuralWindowRoot::OwnedResult {
                        producer: new_def_op,
                        result: result.clone(),
                    };
                    producer_subst = Some((*call_op, new_root));
                } else {
                    let move_source = remapper.map_structural_arg(&StructuralArgument {
                        place: *source,
                        path: Vec::new(),
                        access: StructuralAccess::Owned,
                    });
                    spliced_ops.push(AbstractOperation::MoveStructuralValue {
                        psi_operation: *call_op,
                        result: result.clone(),
                        source: move_source,
                        package_storage_type: None,
                    });
                }
            }
            _ => return None,
        }

        let spliced_len = spliced_ops.len();
        alloc.next_obligation = remapper.next_obligation.get();
        caller
            .inlined_origins
            .obligations
            .extend(remapper.emitted_obligation_origins.into_inner());
        caller.blocks[block_idx]
            .operations
            .splice(op_idx..=op_idx, spliced_ops);

        for operation in &caller.blocks[block_idx].operations[op_idx..op_idx + spliced_len] {
            if let Some((op_id, result)) = operation_structural_result(operation) {
                caller_roots.insert(
                    result.place,
                    StructuralWindowRoot::OwnedResult {
                        producer: op_id,
                        result: result.clone(),
                    },
                );
            }
        }
        if let Some((old_val, new_val)) = scalar_subst {
            substitute_caller_value(caller, old_val, new_val);
        }
        if let Some((old_producer, new_root)) = producer_subst {
            if let CallOutcome::Structural { result, .. } = &outcome {
                caller_roots.insert(result.place, new_root.clone());
            }
            substitute_caller_producer(caller, old_producer, &new_root);
        }
        return Some(spliced_len as isize - 1);
    }

    let cont_block_id = alloc.alloc_block();
    let entry_jump_edge = alloc.alloc_edge();
    let callee_entry_block_id = remapper.map_block(callee.entry);

    let mut cont_parameters: Vec<AbstractParameter> = Vec::new();
    let mut cont_structural_parameters: Vec<StructuralParameterDeclaration> = Vec::new();
    let mut producer_subst: Option<(OperationId, StructuralWindowRoot)> = None;

    match &outcome {
        CallOutcome::Unit => {}
        CallOutcome::Scalar { value, scalar_type } => {
            cont_parameters.push(AbstractParameter {
                value: *value,
                scalar_type: *scalar_type,
            });
        }
        CallOutcome::Structural { call_op, result } => {
            let cont_param = StructuralParameterDeclaration {
                place: result.place,
                position: 0,
                structural_type: result.structural_type,
                access: StructuralAccess::Owned,
                multiplicity: result.multiplicity,
                qualifications: result.qualifications.clone(),
                projected_qualifications: result.projected_qualifications.clone(),
                additional_input_qualifications: Vec::new(),
            };
            producer_subst = Some((
                *call_op,
                StructuralWindowRoot::OwnedBlockParameter {
                    block: cont_block_id,
                    parameter: cont_param.clone(),
                },
            ));
            cont_structural_parameters.push(cont_param);
        }
    }

    let mut tail_ops = caller.blocks[block_idx].operations.split_off(op_idx + 1);
    caller.blocks[block_idx].operations.pop();
    caller.blocks[block_idx]
        .operations
        .push(AbstractOperation::Jump {
            psi_edge: entry_jump_edge,
            target: callee_entry_block_id,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        });

    if let Some(AbstractOperation::StructuralCase { psi_block, .. }) = tail_ops.last_mut()
        && *psi_block == caller_block_id
    {
        let (origin_machine, origin_block) = caller
            .inlined_origins
            .resolve_block(caller.machine, caller_block_id);
        *psi_block = cont_block_id;
        caller.inlined_origins.blocks.push(InlinedBlockOrigin {
            block: cont_block_id,
            origin_machine,
            origin_block,
        });
    }

    let mut new_blocks: Vec<AbstractBlock> = Vec::with_capacity(callee.blocks.len() + 1);
    for callee_block in &callee.blocks {
        let mapped_block_id = remapper.map_block(callee_block.block);
        let mapped_params: Vec<AbstractParameter> = callee_block
            .parameters
            .iter()
            .map(|p| AbstractParameter {
                value: remapper.map_value(p.value),
                scalar_type: p.scalar_type,
            })
            .collect();
        let mapped_structural_params: Vec<StructuralParameterDeclaration> = callee_block
            .structural_parameters
            .iter()
            .map(|p| {
                let mut out = p.clone();
                out.place = remapper.map_fresh_place(p.place);
                out
            })
            .collect();
        let mut mapped_ops: Vec<AbstractOperation> =
            Vec::with_capacity(callee_block.operations.len() + 2);
        let body_len = callee_block.operations.len().saturating_sub(1);
        for op in &callee_block.operations[..body_len] {
            mapped_ops.push(remapper.map_operation(op));
        }
        if let Some(term) = callee_block.operations.last() {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "all non-return operations are remapped verbatim via exhaustive Remapper::map_operation"
            )]
            match term {
                AbstractOperation::Return {
                    psi_edge,
                    value,
                    cleanup_actions,
                    ..
                } => {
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
                        target: cont_block_id,
                        bindings,
                        structural_bindings: Vec::new(),
                        cleanup_actions: remapper.map_cleanup_actions(cleanup_actions),
                    });
                }
                AbstractOperation::ReturnUnit {
                    psi_edge,
                    cleanup_actions,
                } => {
                    mapped_ops.push(AbstractOperation::Jump {
                        psi_edge: remapper.map_edge(*psi_edge),
                        target: cont_block_id,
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
                    for (local_op, place, ty) in trivial_affine_locals {
                        let mut p = *place;
                        p.id = remapper.map_fresh_place(place.id);
                        mapped_ops.push(AbstractOperation::EstablishTrivialAffineLocal {
                            psi_operation: remapper.map_op(*local_op),
                            place: p,
                            structural_type: ty.clone(),
                        });
                    }
                    let structural_bindings = match &outcome {
                        CallOutcome::Structural { result, .. } => vec![AbstractStructuralBinding {
                            parameter: result.place,
                            argument: remapper.map_structural_arg(&StructuralArgument {
                                place: *source,
                                path: Vec::new(),
                                access: StructuralAccess::Owned,
                            }),
                        }],
                        CallOutcome::Unit | CallOutcome::Scalar { .. } => Vec::new(),
                    };
                    mapped_ops.push(AbstractOperation::Jump {
                        psi_edge: remapper.map_edge(*psi_edge),
                        target: cont_block_id,
                        bindings: Vec::new(),
                        structural_bindings,
                        cleanup_actions: remapper.map_cleanup_actions(cleanup_actions),
                    });
                }
                other => {
                    mapped_ops.push(remapper.map_operation(other));
                }
            }
        }
        new_blocks.push(AbstractBlock {
            block: mapped_block_id,
            structural_parameters: mapped_structural_params,
            parameters: mapped_params,
            operations: mapped_ops,
        });
    }

    new_blocks.push(AbstractBlock {
        block: cont_block_id,
        structural_parameters: cont_structural_parameters,
        parameters: cont_parameters,
        operations: tail_ops,
    });

    let prev_blocks = caller.blocks.len();
    let new_ops: usize = new_blocks.iter().map(|b| b.operations.len()).sum();
    let prev_tail_len = new_blocks.last().map_or(0, |b| b.operations.len());
    let op_delta = new_ops as isize - prev_tail_len as isize;
    caller.blocks.extend(new_blocks);

    for block in &caller.blocks[prev_blocks..] {
        for param in &block.structural_parameters {
            let root = if param.access == StructuralAccess::Owned {
                StructuralWindowRoot::OwnedBlockParameter {
                    block: block.block,
                    parameter: param.clone(),
                }
            } else {
                StructuralWindowRoot::Parameter(param.clone())
            };
            caller_roots.insert(param.place, root);
        }
        for operation in &block.operations {
            if let Some((op_id, result)) = operation_structural_result(operation) {
                caller_roots.insert(
                    result.place,
                    StructuralWindowRoot::OwnedResult {
                        producer: op_id,
                        result: result.clone(),
                    },
                );
            }
        }
    }
    alloc.next_obligation = remapper.next_obligation.get();
    caller
        .inlined_origins
        .obligations
        .extend(remapper.emitted_obligation_origins.into_inner());
    if let Some((old_producer, new_root)) = producer_subst {
        if let CallOutcome::Structural { result, .. } = &outcome {
            caller_roots.insert(result.place, new_root.clone());
        }
        substitute_caller_producer(caller, old_producer, &new_root);
    }
    Some(op_delta)
}

fn substitute_caller_producer(
    caller: &mut AbstractFunction,
    old_producer: OperationId,
    new_root: &StructuralWindowRoot,
) {
    let rewrite = |dest: &mut StructuralWindowRoot| {
        if let StructuralWindowRoot::OwnedResult { producer, .. } = dest
            && *producer == old_producer
        {
            *dest = new_root.clone();
        }
    };
    for block in &mut caller.blocks {
        for op in &mut block.operations {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only StoreStructuralField, WriteOnlyPrimitiveStore, StructuralScalarFieldStore, and MoveStructuralField hold StructuralWindowRoot"
            )]
            match op {
                AbstractOperation::StoreStructuralField { destination, .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { destination, .. }
                | AbstractOperation::StructuralScalarFieldStore { destination, .. }
                | AbstractOperation::MoveStructuralField {
                    source: destination,
                    ..
                } => rewrite(destination),
                _ => {}
            }
        }
    }
}

fn value_pinned_by_boundary_evidence(caller: &AbstractFunction, target: ValueId) -> bool {
    let path_uses_target = |path: &[StructuralPathSegment]| {
        path.iter().any(|seg| {
            matches!(seg, StructuralPathSegment::RuntimeIndex { index, .. } if *index == target)
        })
    };
    for block in &caller.blocks {
        for op in &block.operations {
            if let AbstractOperation::BoundaryCall {
                arguments,
                structural_arguments,
                ..
            }
            | AbstractOperation::ExternalCompletion {
                arguments,
                structural_arguments,
                ..
            } = op
                && (arguments.contains(&target)
                    || structural_arguments
                        .iter()
                        .any(|arg| path_uses_target(&arg.path)))
            {
                return true;
            }
        }
    }
    false
}

fn substitute_caller_value(caller: &mut AbstractFunction, old_val: ValueId, new_val: ValueId) {
    if old_val == new_val {
        return;
    }
    let sub = |v: &mut ValueId| {
        if *v == old_val {
            *v = new_val;
        }
    };
    let sub_path = |path: &mut [StructuralPathSegment]| {
        for seg in path {
            if let StructuralPathSegment::RuntimeIndex { index, .. } = seg
                && *index == old_val
            {
                *index = new_val;
            }
        }
    };
    let sub_arg = |arg: &mut StructuralArgument| {
        sub_path(&mut arg.path);
    };
    let sub_bseq = |operand: &mut ByteSequenceOperand| {
        sub_arg(operand.argument_mut());
        operand.remap_length(&mut |v| if v == old_val { new_val } else { v });
    };
    let sub_fields = |fields: &mut [RecordFieldInitializer]| {
        for f in fields {
            match &mut f.value {
                RecordFieldValue::Uninitialized => {}
                RecordFieldValue::PendingScalar { value }
                | RecordFieldValue::Scalar { value, .. } => {
                    if *value == old_val {
                        *value = new_val;
                    }
                }
                RecordFieldValue::Structural(arg) => sub_arg(arg),
            }
        }
    };
    let sub_bindings = |bindings: &mut [ValueBinding]| {
        for b in bindings {
            if b.argument == old_val {
                b.argument = new_val;
            }
        }
    };
    let sub_sbindings = |bindings: &mut [AbstractStructuralBinding]| {
        for b in bindings {
            sub_arg(&mut b.argument);
        }
    };
    let sub_succ = |succ: &mut AbstractSuccessor| {
        sub_bindings(&mut succ.bindings);
        sub_sbindings(&mut succ.structural_bindings);
    };

    for block in &mut caller.blocks {
        for op in &mut block.operations {
            match op {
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
                    for e in elements {
                        sub(e);
                    }
                }
                AbstractOperation::EstablishStructuralArray { elements, .. } => {
                    for e in elements {
                        sub_arg(e);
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
                    for p in parents {
                        sub_arg(p);
                    }
                }
                AbstractOperation::PackedIntegerBinary { left, right, .. }
                | AbstractOperation::PackedFloatBinary { left, right, .. } => {
                    sub_arg(left);
                    sub_arg(right);
                }
                AbstractOperation::PackedIntegerTernary { a, b, c, .. }
                | AbstractOperation::PackedFloatTernary { a, b, c, .. } => {
                    sub_arg(a);
                    sub_arg(b);
                    sub_arg(c);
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
                    for a in arguments {
                        sub(a);
                    }
                    for s in structural_arguments {
                        sub_arg(s);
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
                    for a in arguments {
                        sub(a);
                    }
                    for s in structural_arguments {
                        sub_arg(s);
                    }
                }
                AbstractOperation::Call { arguments, .. } => {
                    for a in arguments {
                        sub(a);
                    }
                }
                AbstractOperation::RegisterAccess { event, .. } => match event {
                    RegisterAccessEvent::Write { value, .. } => sub(value),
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
                AbstractOperation::FloatResultPolicy { policy, .. } => {
                    policy.map_operands(&mut |v| if v == old_val { new_val } else { v });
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
                    for c in cases {
                        sub_sbindings(&mut c.structural_bindings);
                    }
                }
                AbstractOperation::Return { value, .. } => sub(value),
                AbstractOperation::BorrowAt {
                    address,
                    element_count,
                    ..
                } => {
                    sub(address);
                    if let Some(c) = element_count {
                        sub(c);
                    }
                }
                AbstractOperation::PrivilegeExit {
                    operands,
                    restored_registers,
                    ..
                } => {
                    for o in operands {
                        sub(o);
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

pub(super) fn fold_impossible_cpu_feature_probes(
    function: &mut AbstractFunction,
    target: target::NativeTarget,
    structural_types: &[StructuralTypeDeclaration],
) -> bool {
    if !function.block_entry_claims.is_empty() {
        return false;
    }
    let mut folded_probe = false;
    let mut const_bools: DenseIdMap<ValueId, bool> = DenseIdMap::new();
    for block in &mut function.blocks {
        for operation in &mut block.operations {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only CpuFeatureProbe and BooleanConstant feed target-impossible probe folding"
            )]
            match operation {
                AbstractOperation::RegisterAccess {
                    psi_operation,
                    event: RegisterAccessEvent::CpuFeatureProbe(feature),
                    result: Some(res),
                    ..
                } if cpu_feature_impossible_on_target(*feature, target) => {
                    let psi_op = *psi_operation;
                    let result_val = res.value;
                    let result_type = res.scalar_type;
                    *operation = AbstractOperation::BooleanConstant {
                        psi_operation: psi_op,
                        result: result_val,
                        result_type,
                        value: false,
                    };
                    const_bools.insert(result_val, false);
                    folded_probe = true;
                }
                AbstractOperation::BooleanConstant { result, value, .. } => {
                    const_bools.insert(*result, *value);
                }
                _ => {}
            }
        }
    }
    if const_bools.is_empty() {
        return false;
    }
    for _ in 0..4 {
        let mut progressed = false;
        for block in &function.blocks {
            for operation in &block.operations {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "only BooleanNot and BooleanEqual propagate constant boolean probes"
                )]
                match operation {
                    AbstractOperation::BooleanNot {
                        result, operand, ..
                    } => {
                        if !const_bools.contains_key(result)
                            && let Some(&val) = const_bools.get(operand)
                        {
                            const_bools.insert(*result, !val);
                            progressed = true;
                        }
                    }
                    AbstractOperation::BooleanEqual {
                        result,
                        left,
                        right,
                        ..
                    } => {
                        if !const_bools.contains_key(result)
                            && let (Some(&l), Some(&r)) =
                                (const_bools.get(left), const_bools.get(right))
                        {
                            const_bools.insert(*result, l == r);
                            progressed = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        if !progressed {
            break;
        }
    }
    let mut folded_branch = false;
    for block in &mut function.blocks {
        let constant_cond = match block.operations.last() {
            Some(AbstractOperation::Conditional { condition, .. }) => {
                const_bools.get(condition).copied()
            }
            _ => None,
        };
        if let Some(cond) = constant_cond
            && let Some(AbstractOperation::Conditional {
                when_true,
                when_false,
                ..
            }) = block.operations.pop()
        {
            let chosen = if cond { when_true } else { when_false };
            block.operations.push(AbstractOperation::Jump {
                psi_edge: chosen.psi_edge,
                target: chosen.target,
                bindings: chosen.bindings,
                structural_bindings: chosen.structural_bindings,
                cleanup_actions: chosen.cleanup_actions,
            });
            folded_branch = true;
        }
    }
    if !folded_probe && !folded_branch {
        return false;
    }
    if folded_branch {
        let mut block_pos: DenseIdMap<BlockId, usize> = DenseIdMap::new();
        for (idx, block) in function.blocks.iter().enumerate() {
            block_pos.insert(block.block, idx);
        }
        let mut reachable = vec![false; function.blocks.len()];
        let mut worklist = Vec::new();
        if let Some(&entry_idx) = block_pos.get(&function.entry) {
            reachable[entry_idx] = true;
            worklist.push(entry_idx);
        }
        let mut targets = Vec::new();
        while let Some(idx) = worklist.pop() {
            targets.clear();
            block_successor_targets(&function.blocks[idx], &mut targets);
            for target_block in &targets {
                if let Some(&next_idx) = block_pos.get(target_block)
                    && !reachable[next_idx]
                {
                    reachable[next_idx] = true;
                    worklist.push(next_idx);
                }
            }
        }
        if reachable.iter().any(|&keep| !keep) {
            let mut cursor = 0usize;
            function.blocks.retain(|_| {
                let keep = reachable[cursor];
                cursor += 1;
                keep
            });
        }
        merge_trivial_jump_blocks(function);
        if function.blocks.len() > 1 && !function.blocks.is_sorted_by_key(|block| block.block) {
            function.blocks.sort_by_key(|block| block.block);
        }
    }
    function.place_facts = compute_function_place_facts(function, structural_types);
    true
}

/// Collapse `A -> Jump(target: B)` when `B` is not the entry block, has
/// exactly one predecessor (`A`), has no block parameters, and the jump carries
/// no bindings or cleanup actions. Preserves `StructuralCase.psi_block` and
/// `inlined_origins` so terminator obligation resolution remains exact.
pub(super) fn merge_trivial_jump_blocks(function: &mut AbstractFunction) {
    let block_count = function.blocks.len();
    if block_count <= 1 {
        return;
    }
    let mut pred_counts: DenseIdMap<BlockId, usize> = DenseIdMap::new();
    let mut block_pos: DenseIdMap<BlockId, usize> = DenseIdMap::new();
    for (idx, block) in function.blocks.iter().enumerate() {
        block_pos.insert(block.block, idx);
        match block.operations.last() {
            Some(AbstractOperation::Jump { target, .. }) => {
                let count = pred_counts.get(target).copied().unwrap_or(0) + 1;
                pred_counts.insert(*target, count);
            }
            Some(AbstractOperation::Conditional {
                when_true,
                when_false,
                ..
            }) => {
                for target in [when_true.target, when_false.target] {
                    let count = pred_counts.get(&target).copied().unwrap_or(0) + 1;
                    pred_counts.insert(target, count);
                }
            }
            Some(AbstractOperation::StructuralCase { cases, .. }) => {
                for c in cases {
                    let count = pred_counts.get(&c.target).copied().unwrap_or(0) + 1;
                    pred_counts.insert(c.target, count);
                }
            }
            _ => {}
        }
    }
    let mut removed = vec![false; block_count];
    let mut any_removed = false;
    for pred_idx in 0..block_count {
        if removed[pred_idx] {
            continue;
        }
        loop {
            let pred_block_id = function.blocks[pred_idx].block;
            let succ_target = match function.blocks[pred_idx].operations.last() {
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
                    && *target != pred_block_id
                    && pred_counts.get(target).copied().unwrap_or(0) == 1 =>
                {
                    *target
                }
                _ => break,
            };
            let Some(&succ_idx) = block_pos.get(&succ_target) else {
                break;
            };
            if removed[succ_idx] || succ_idx == pred_idx {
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
                function.inlined_origins.blocks.push(InlinedBlockOrigin {
                    block: pred_block_id,
                    origin_machine,
                    origin_block,
                });
            }
            function.blocks[pred_idx].operations.pop();
            function.blocks[pred_idx].operations.extend(succ_ops);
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
