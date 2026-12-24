// Interprocedural tail-chained single-loop machine fusion.
// Mirrors Omega `abstract_lowering/loop_fusion_tail_chain.omg`.

use super::*;

/// Fuse tail-chained unit-stride `0..n` counted-loop machines across a lowered
/// `AbstractOperationPlan`'s functions.
///
/// In Omega, loops are authored as mutually-recursive state machines. Two
/// consecutive counted loops `L1` and `L2` lower to two `AbstractFunction`s
/// where `L1`'s exit block tail-calls `L2(..., n, 0)` and immediately returns
/// `Unit`. When every reachable call site of `L1` starts at `0`, `L1` and `L2`
/// iterate over the exact same `0..n` range with unit stride `+1`, and all
/// cross-loop memory dependencies are same-index (`i`), we fuse `L2`'s loop
/// body directly into `L1`'s loop body, forward same-index `tmp[i]` reads in
/// SSA, and remove the tail call to `L2`.
pub(crate) fn fuse_tail_chained_loop_machines(
    functions: &mut [AbstractFunction],
    entry: MachineId,
    exposed_machines: &[MachineId],
) -> usize {
    if functions.len() < 2 {
        return 0;
    }
    let max_rounds = functions.len();
    let mut fused = 0;
    for _ in 0..max_rounds {
        let Some(plan) = find_fusable_tail_chain(functions, entry, exposed_machines) else {
            break;
        };
        apply_tail_chain_fusion(functions, plan);
        fused += 1;
    }
    fused
}

fn is_only_retire_home(actions: &[TerminalAffineCleanupAction]) -> bool {
    actions
        .iter()
        .all(|a| matches!(a, TerminalAffineCleanupAction::RetireHome(_)))
}

fn collect_reachable_and_address_taken(
    functions: &[AbstractFunction],
    entry: MachineId,
    exposed_machines: &[MachineId],
) -> Option<(arena::IdSet<MachineId>, arena::IdSet<MachineId>)> {
    let by_id: FlatMap<MachineId, &AbstractFunction> =
        functions.iter().map(|f| (f.machine, f)).collect();
    let mut address_taken = arena::IdSet::new();
    for &machine in exposed_machines {
        address_taken.insert(machine);
    }
    for f in functions {
        for op in f.operations() {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only address-taking and indirect-selection AbstractOperation variants expose machine targets"
            )]
            match op {
                AbstractOperation::MachineAddress { machine, .. }
                | AbstractOperation::EstablishNativeCodeLayout { machine, .. } => {
                    address_taken.insert(*machine);
                }
                AbstractOperation::RegisterAccess {
                    event: RegisterAccessEvent::ModelSpecificEntryWrite { target, .. },
                    ..
                } => {
                    address_taken.insert(*target);
                }
                AbstractOperation::SelectMachine { .. } => {
                    // A selector exposes every producer, so no pair can be fused.
                    return None;
                }
                _ => {}
            }
        }
    }
    let mut reachable = arena::IdSet::new();
    let mut worklist = Vec::with_capacity(1 + exposed_machines.len());
    worklist.push(entry);
    worklist.extend_from_slice(exposed_machines);
    while let Some(mid) = worklist.pop() {
        if !reachable.insert(mid) {
            continue;
        }
        if let Some(f) = by_id.get(&mid) {
            for op in f.operations() {
                if let Some(inv) = op.module_invocation()
                    && !reachable.contains(inv.callee)
                {
                    worklist.push(inv.callee);
                }
            }
        }
    }
    Some((reachable, address_taken))
}

fn recognize_single_loop_machine(function: &AbstractFunction) -> Option<SingleLoopMachine> {
    if function.result != AbstractFunctionResult::Unit || !function.block_entry_claims.is_empty() {
        return None;
    }
    let preds = build_predecessor_map(function);
    let consts = collect_integer_constants(function);

    // Entry block must jump directly to `header` with empty cleanup actions and pure ops only.
    let entry_block = function.block(function.entry)?;
    for op in &entry_block.operations[..entry_block.operations.len().saturating_sub(1)] {
        if !is_pure_header_op(op) {
            return None;
        }
    }
    let AbstractOperation::Jump {
        target: header_id,
        bindings: entry_bindings,
        structural_bindings: entry_struct_bindings,
        cleanup_actions: entry_cleanup,
        ..
    } = entry_block.operations.last()?
    else {
        return None;
    };
    if *header_id == function.entry || !entry_cleanup.is_empty() {
        return None;
    }

    // Header must have exactly 2 predecessors: entry and body.
    let header_preds = preds.get(header_id)?;
    if header_preds.len() != 2 {
        return None;
    }
    let header = function.block(*header_id)?;
    let AbstractOperation::Conditional {
        condition,
        when_true,
        when_false,
    } = header.operations.last()?
    else {
        return None;
    };
    if !is_only_retire_home(&when_true.cleanup_actions)
        || !is_only_retire_home(&when_false.cleanup_actions)
    {
        return None;
    }

    // Check header ops: pure + IntegerLessThan { left: iv_header, right: bound_header }.
    let mut iv_header = None;
    let mut bound_header = None;
    for op in &header.operations[..header.operations.len() - 1] {
        if !is_pure_header_op(op) {
            return None;
        }
        if let AbstractOperation::IntegerLessThan {
            result,
            left,
            right,
            ..
        } = op
            && *result == *condition
        {
            iv_header = Some(*left);
            bound_header = Some(*right);
        }
    }
    let iv_header = iv_header?;
    let bound_header = bound_header?;
    let iv_param = header.parameters.iter().find(|p| p.value == iv_header)?;
    let ScalarType::Integer(iv_type) = iv_param.scalar_type else {
        return None;
    };

    // Resolve `when_true`: either directly to `body` or via a leaf-copy trampoline `T -> body`.
    let (body_id, h_to_b_scalar, h_to_b_place, tramp_leaf_copies) = {
        let target_blk = function.block(when_true.target)?;
        if preds
            .get(&target_blk.block)
            .is_some_and(|p| p == &[*header_id])
            && let Some(AbstractOperation::Jump {
                target: next_target,
                bindings,
                structural_bindings,
                cleanup_actions,
                ..
            }) = target_blk.operations.last()
            && *next_target != *header_id
            && is_only_retire_home(cleanup_actions)
            && target_blk.operations[..target_blk.operations.len() - 1]
                .iter()
                .all(|op| {
                    matches!(
                        op,
                        AbstractOperation::StructuralLeafCopy {
                            path: StructuralCopyPath::Ordinary(p),
                            ..
                        } if p.is_empty()
                    )
                })
        {
            let mut copies = FlatMap::new();
            for op in &target_blk.operations[..target_blk.operations.len() - 1] {
                if let AbstractOperation::StructuralLeafCopy { result, source, .. } = op {
                    copies.insert(result.place, *source);
                }
            }
            let sb = map_place_bindings(structural_bindings)?;
            (*next_target, map_scalar_bindings(bindings), sb, copies)
        } else {
            (
                when_true.target,
                map_scalar_bindings(&when_true.bindings),
                map_place_bindings(&when_true.structural_bindings)?,
                FlatMap::new(),
            )
        }
    };

    // Body must be the other predecessor of header and jump back to header.
    if !header_preds.contains(&body_id) || body_id == function.entry || body_id == *header_id {
        return None;
    }
    let body = function.block(body_id)?;
    let AbstractOperation::Jump {
        target: back_target,
        bindings: back_bindings,
        structural_bindings: back_struct_bindings,
        cleanup_actions: back_cleanup,
        ..
    } = body.operations.last()?
    else {
        return None;
    };
    if *back_target != *header_id || !is_only_retire_home(back_cleanup) {
        return None;
    }

    // Track leaf copies inside body (used for shared-borrow descriptor forwarding on backedge).
    let mut body_leaf_copies = FlatMap::new();
    for op in &body.operations[..body.operations.len() - 1] {
        if let AbstractOperation::StructuralLeafCopy {
            result,
            source,
            path: StructuralCopyPath::Ordinary(p),
            ..
        } = op
            && p.is_empty()
        {
            body_leaf_copies.insert(result.place, *source);
            continue;
        }
        if !is_allowed_body_op(op) {
            return None;
        }
    }

    // Map entry scalar/structural bindings back to function parameter indices.
    let entry_scalar = map_scalar_bindings(entry_bindings);
    let entry_place = map_place_bindings(entry_struct_bindings)?;
    let back_scalar = map_scalar_bindings(back_bindings);
    let back_place = map_place_bindings(back_struct_bindings)?;

    let mut header_val_to_param_idx = FlatMap::new();
    let mut param_idx_to_body_val = FlatMap::new();
    for param in &header.parameters {
        let entry_arg = *entry_scalar.get(&param.value)?;
        let idx = function
            .parameters
            .iter()
            .position(|fp| fp.value == entry_arg)?;
        header_val_to_param_idx.insert(param.value, idx);
        let body_val = h_to_b_scalar
            .iter()
            .find_map(|(&bp, &arg)| (arg == param.value).then_some(bp))
            .unwrap_or(param.value);
        param_idx_to_body_val.insert(idx, body_val);
    }
    let iv_param_idx = *header_val_to_param_idx.get(&iv_header)?;
    let bound_param_idx = *header_val_to_param_idx.get(&bound_header)?;
    let iv_body = *param_idx_to_body_val.get(&iv_param_idx)?;

    // Verify `iv_next = iv_body + 1` and all other scalar header params are invariant.
    let iv_next = *back_scalar.get(&iv_header)?;
    let mut found_inc = false;
    for op in &body.operations[..body.operations.len() - 1] {
        if let AbstractOperation::IntegerArithmetic {
            result,
            scalar_type,
            arithmetic,
            left,
            right,
            ..
        } = op
            && *result == iv_next
            && *scalar_type == iv_type
            && arithmetic.operator() == IntegerArithmeticOperator::Add
            && (((*left == iv_body || *left == iv_header) && is_one_const(&consts, *right))
                || ((*right == iv_body || *right == iv_header) && is_one_const(&consts, *left)))
        {
            found_inc = true;
            break;
        }
    }
    if !found_inc {
        return None;
    }
    for param in &header.parameters {
        if param.value == iv_header {
            continue;
        }
        let back_arg = *back_scalar.get(&param.value)?;
        let resolved = h_to_b_scalar.get(&back_arg).copied().unwrap_or(back_arg);
        if resolved != param.value {
            return None;
        }
    }

    // Map structural parameters: func_param_idx <-> header_place <-> body_place.
    let mut struct_idx_to_header_place = FlatMap::new();
    let mut struct_idx_to_body_place = FlatMap::new();
    let mut place_to_struct_idx = FlatMap::new();
    for (idx, fp) in function.structural_parameters.iter().enumerate() {
        place_to_struct_idx.insert(fp.place, idx);
    }
    for hp in &header.structural_parameters {
        let entry_p = *entry_place.get(&hp.place)?;
        let idx = *place_to_struct_idx.get(&entry_p)?;
        if struct_idx_to_header_place.insert(idx, hp.place).is_some() {
            return None;
        }
        place_to_struct_idx.insert(hp.place, idx);
    }
    for (&dst_p, &src_p) in &tramp_leaf_copies {
        let idx = *place_to_struct_idx.get(&src_p)?;
        place_to_struct_idx.insert(dst_p, idx);
    }
    for (&bp, &arg_p) in &h_to_b_place {
        let idx = *place_to_struct_idx.get(&arg_p)?;
        if struct_idx_to_body_place.insert(idx, bp).is_some() {
            return None;
        }
        place_to_struct_idx.insert(bp, idx);
    }
    for (&dst_p, &src_p) in &body_leaf_copies {
        let idx = *place_to_struct_idx.get(&src_p)?;
        place_to_struct_idx.insert(dst_p, idx);
    }
    // Verify structural header params are loop-invariant on backedge.
    for hp in &header.structural_parameters {
        let back_p = *back_place.get(&hp.place)?;
        if place_to_struct_idx.get(&back_p) != place_to_struct_idx.get(&hp.place) {
            return None;
        }
    }

    // Walk the exit chain from `when_false.target` (up to 4 unique-predecessor pure blocks).
    let mut cur_id = when_false.target;
    let mut exit = None;
    for _ in 0..4 {
        let blk = function.block(cur_id)?;
        if cur_id == function.entry || cur_id == *header_id || cur_id == body_id {
            return None;
        }
        let blk_preds = preds.get(&cur_id)?;
        if blk_preds.len() != 1 {
            return None;
        }
        let ops = &blk.operations;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "exit chain recognizer only admits Jump and ReturnUnit terminators"
        )]
        match ops.last()? {
            AbstractOperation::Jump {
                target,
                cleanup_actions,
                ..
            } if cleanup_actions.is_empty() => {
                for op in &ops[..ops.len() - 1] {
                    if !is_pure_header_op(op) {
                        return None;
                    }
                }
                cur_id = *target;
            }
            AbstractOperation::ReturnUnit {
                cleanup_actions, ..
            } if cleanup_actions.is_empty() => {
                let mut tail_call = None;
                for (i, op) in ops[..ops.len() - 1].iter().enumerate() {
                    if is_pure_header_op(op) {
                        continue;
                    }
                    if tail_call.is_none()
                        && let AbstractOperation::CallStructural {
                            callee: AbstractCallTarget::Machine(callee),
                            opening: None,
                            arguments,
                            structural_arguments,
                            claim_transfers,
                            result: AbstractStructuralCallResult::Unit,
                            crash_continuations,
                            ..
                        } = op
                        && claim_transfers.is_empty()
                        && crash_continuations.is_empty()
                    {
                        tail_call = Some((
                            i,
                            *callee,
                            arguments.clone().into_boxed_slice(),
                            structural_arguments.clone().into_boxed_slice(),
                        ));
                    } else {
                        return None;
                    }
                }
                exit = Some(match tail_call {
                    None => MachineLoopExit::ReturnUnit,
                    Some((call_index, callee, arguments, structural_arguments)) => {
                        MachineLoopExit::TailCall {
                            exit_block: cur_id,
                            call_index,
                            callee,
                            arguments,
                            structural_arguments,
                        }
                    }
                });
                break;
            }
            _ => return None,
        }
    }

    Some(SingleLoopMachine {
        body: body_id,
        iv_param_idx,
        bound_param_idx,
        iv_header,
        iv_body,
        iv_next,
        iv_type,
        bound_header,
        param_idx_to_body_val,
        header_val_to_param_idx,
        struct_idx_to_header_place,
        struct_idx_to_body_place,
        place_to_struct_idx,
        consts,
        exit: exit?,
    })
}

fn is_noop_return_unit_machine(function: &AbstractFunction) -> bool {
    function.result == AbstractFunctionResult::Unit
        && function.parameters.is_empty()
        && function.structural_parameters.is_empty()
        && function.block_entry_claims.is_empty()
        && function.blocks.len() == 1
        && function.blocks[0].operations.len() == 1
        && matches!(
            &function.blocks[0].operations[0],
            AbstractOperation::ReturnUnit { cleanup_actions, .. } if cleanup_actions.is_empty()
        )
}

fn allowed_body_op_place_mapped(
    op: &AbstractOperation,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) -> bool {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only allowlisted body AbstractOperation variants are accepted; all other variants fail closed"
    )]
    match op {
        AbstractOperation::ByteSequenceLength { source, .. }
        | AbstractOperation::ElementViewLength { source, .. }
        | AbstractOperation::ByteSequenceRead { source, .. }
        | AbstractOperation::ElementViewRead { source, .. } => {
            place_map.contains_key(&source.place)
        }
        AbstractOperation::ByteSequenceWrite { destination, .. }
        | AbstractOperation::ElementViewWrite { destination, .. } => {
            place_map.contains_key(&destination.place)
        }
        AbstractOperation::PrimitiveScalarRead { source, .. } => place_map.contains_key(source),
        AbstractOperation::WriteOnlyPrimitiveStore { destination, .. } => match destination {
            StructuralScalarStoreDestination::Parameter(param) => {
                place_map.contains_key(&param.place)
            }
            StructuralScalarStoreDestination::OwnedResult { .. }
            | StructuralScalarStoreDestination::OwnedBlockParameter { .. } => false,
        },
        _ => is_pure_header_op(op),
    }
}

fn find_fusable_tail_chain(
    functions: &[AbstractFunction],
    entry: MachineId,
    exposed_machines: &[MachineId],
) -> Option<TailChainFusionPlan> {
    // A pair requires distinct unit machines with a jump into each loop.
    let mut candidates = functions.iter().filter(|function| {
        function.result == AbstractFunctionResult::Unit
            && function.block_entry_claims.is_empty()
            && matches!(
                function
                    .block(function.entry)
                    .and_then(|block| block.operations.last()),
                Some(AbstractOperation::Jump { .. })
            )
    });
    candidates.nth(1)?;
    let (reachable, address_taken) =
        collect_reachable_and_address_taken(functions, entry, exposed_machines)?;
    let noop_machines: FlatSet<MachineId> = functions
        .iter()
        .filter(|f| is_noop_return_unit_machine(f))
        .map(|f| f.machine)
        .collect();
    let mut loops: FlatMap<MachineId, (usize, SingleLoopMachine)> = FlatMap::new();
    for (idx, func) in functions.iter().enumerate() {
        if !reachable.contains(func.machine) {
            continue;
        }
        if let Some(slm) = recognize_single_loop_machine(func) {
            loops.insert(func.machine, (idx, slm));
        }
    }

    if loops.len() < 2 {
        return None;
    }
    // Only loop producers need a proof. Include calls from dormant functions,
    // just as for the original whole-module check. None means no caller.
    let mut zero_starts = vec![None; functions.len()];
    for caller in functions {
        let constants = std::cell::LazyCell::new(|| collect_integer_constants(caller));
        for invocation in caller
            .operations()
            .filter_map(AbstractOperation::module_invocation)
        {
            if let Some((position, producer)) = loops.get(&invocation.callee) {
                let starts_at_zero = invocation
                    .arguments
                    .get(producer.iv_param_idx)
                    .is_some_and(|&argument| is_zero_const(&constants, argument));
                *zero_starts[*position].get_or_insert(true) &= starts_at_zero;
            }
        }
    }

    for (&m1, (f1_idx, l1)) in &loops {
        if m1 == entry || address_taken.contains(m1) {
            continue;
        }
        let MachineLoopExit::TailCall {
            exit_block: f1_exit_block,
            call_index: f1_call_index,
            callee: m2,
            arguments: call_args,
            structural_arguments: call_struct_args,
        } = &l1.exit
        else {
            continue;
        };
        if *m2 == m1 {
            continue;
        }
        let Some(&(f2_idx, ref l2)) = loops.get(m2) else {
            continue;
        };
        let l2_exits_cleanly = match &l2.exit {
            MachineLoopExit::ReturnUnit => true,
            MachineLoopExit::TailCall {
                callee,
                arguments,
                structural_arguments,
                ..
            } => {
                arguments.is_empty()
                    && structural_arguments.is_empty()
                    && noop_machines.contains(callee)
            }
        };
        if !l2_exits_cleanly {
            continue;
        }
        if l1.iv_type != l2.iv_type {
            continue;
        }

        // Prove EVERY reachable call site to F1 starts `iv1` at 0.
        if zero_starts[*f1_idx] != Some(true) {
            continue;
        }

        // Prove the tail call to F2 starts `iv2` at 0 and uses the exact same bound `n`.
        let Some(&f2_init_arg) = call_args.get(l2.iv_param_idx) else {
            continue;
        };
        if !is_zero_const(&l1.consts, f2_init_arg) {
            continue;
        }
        let Some(&f2_bound_arg) = call_args.get(l2.bound_param_idx) else {
            continue;
        };
        if f2_bound_arg != l1.bound_header {
            continue;
        }

        // Map F2's structural param indices -> F1's canonical structural param indices (no aliasing!).
        let f1 = &functions[*f1_idx];
        let f2 = &functions[f2_idx];
        if call_struct_args.len() != f2.structural_parameters.len() {
            continue;
        }
        let mut f2_sidx_to_f1_sidx = FlatMap::new();
        let mut used_f1_sidx = FlatSet::new();
        let mut struct_map_ok = true;
        for (f2_sidx, arg) in call_struct_args.iter().enumerate() {
            if !arg.path.is_empty() {
                struct_map_ok = false;
                break;
            }
            let Some(&f1_sidx) = l1.place_to_struct_idx.get(&arg.place) else {
                struct_map_ok = false;
                break;
            };
            if !used_f1_sidx.insert(f1_sidx) {
                struct_map_ok = false;
                break;
            }
            f2_sidx_to_f1_sidx.insert(f2_sidx, f1_sidx);
        }
        if !struct_map_ok {
            continue;
        }

        // Map F2's scalar param indices -> F1's body ValueIds.
        if call_args.len() != f2.parameters.len() {
            continue;
        }
        let mut f2_pidx_to_header_val = FlatMap::new();
        for (&h2_val, &pidx) in &l2.header_val_to_param_idx {
            f2_pidx_to_header_val.insert(pidx, h2_val);
        }
        let mut f2_body_val_to_f1_body_val = FlatMap::new();
        let mut scalar_map_ok = true;
        for (f2_pidx, &f2_arg) in call_args.iter().enumerate() {
            let target_f1_val = if f2_pidx == l2.iv_param_idx {
                l1.iv_body
            } else if let Some(&f1_pidx) = l1.header_val_to_param_idx.get(&f2_arg)
                && f1_pidx != l1.iv_param_idx
                && let Some(&f1_bval) = l1.param_idx_to_body_val.get(&f1_pidx)
            {
                // Passing `l1.iv_header` (which equals the exit bound `n`, not the
                // per-iteration counter `0..n-1`) as a loop-invariant argument to L2
                // must be refused above via `f1_pidx != l1.iv_param_idx`.
                f1_bval
            } else {
                scalar_map_ok = false;
                break;
            };
            f2_body_val_to_f1_body_val.insert(f2.parameters[f2_pidx].value, target_f1_val);
            if let Some(&h2_val) = f2_pidx_to_header_val.get(&f2_pidx) {
                f2_body_val_to_f1_body_val.insert(h2_val, target_f1_val);
            }
            if let Some(&f2_bval) = l2.param_idx_to_body_val.get(&f2_pidx) {
                f2_body_val_to_f1_body_val.insert(f2_bval, target_f1_val);
            }
        }
        if !scalar_map_ok {
            continue;
        }

        // Collect memory accesses in F1.body and F2.body, using F1's canonical root PlaceId.
        let f1_b1 = f1.block(l1.body)?;
        let f2_b2 = f2.block(l2.body)?;
        let f1_resolve = |p: PlaceId| -> PlaceId {
            l1.place_to_struct_idx
                .get(&p)
                .map(|&sidx| f1.structural_parameters[sidx].place)
                .unwrap_or(p)
        };
        let f2_resolve = |p: PlaceId| -> PlaceId {
            l2.place_to_struct_idx
                .get(&p)
                .and_then(|sidx| f2_sidx_to_f1_sidx.get(sidx))
                .map(|&f1_sidx| f1.structural_parameters[f1_sidx].place)
                .unwrap_or(p)
        };

        let mut f1_scalar_types = FlatMap::new();
        for p in &f1.parameters {
            f1_scalar_types.insert(p.value, p.scalar_type);
        }
        for blk in &f1.blocks {
            for p in &blk.parameters {
                f1_scalar_types.insert(p.value, p.scalar_type);
            }
            for op in &blk.operations {
                if let Some((v, ty)) = defined_scalar_value_and_type(op) {
                    f1_scalar_types.insert(v, ty);
                }
            }
        }

        let mut b1_place_access_flags: FlatMap<PlaceId, u8> = FlatMap::new();
        let mut b1_last_write_at_iv: FlatMap<PlaceId, (ValueId, Option<ScalarType>)> =
            FlatMap::new();
        let mut access_ok = true;
        for op in &f1_b1.operations[..f1_b1.operations.len() - 1] {
            if matches!(op, AbstractOperation::StructuralLeafCopy { .. }) {
                continue;
            }
            let Some(acc_opt) = classify_memory_access(op, l1.iv_header, l1.iv_body, &f1_resolve)
            else {
                access_ok = false;
                break;
            };
            if let Some(acc) = acc_opt {
                if acc.kind == AccessKind::Write && acc.index == IndexKind::Iv {
                    if let Some((wval, wty)) = written_scalar_value(op, &f1_scalar_types) {
                        b1_last_write_at_iv.insert(acc.root_place, (wval, wty));
                    } else {
                        b1_last_write_at_iv.remove(&acc.root_place);
                    }
                } else if acc.kind == AccessKind::Write {
                    b1_last_write_at_iv.remove(&acc.root_place);
                }
                record_loop1_access_flags(&mut b1_place_access_flags, &acc);
            }
        }
        if !access_ok {
            continue;
        }

        // Strict fail-closed cross-loop dependence check in O((|B1| + |B2|) log P1).
        for op in &f2_b2.operations[..f2_b2.operations.len() - 1] {
            if matches!(op, AbstractOperation::StructuralLeafCopy { .. }) {
                continue;
            }
            let Some(acc_opt) = classify_memory_access(op, l2.iv_header, l2.iv_body, &f2_resolve)
            else {
                access_ok = false;
                break;
            };
            if let Some(acc) = acc_opt
                && loop2_access_has_dependence_conflict(&b1_place_access_flags, &acc)
            {
                access_ok = false;
                break;
            }
        }
        if !access_ok {
            continue;
        }

        // Build F2 place -> F1 body place map.
        let f1_place_decls = collect_structural_param_decls(f1);
        let mut place_map = FlatMap::new();
        for (&f2_p, &f2_sidx) in &l2.place_to_struct_idx {
            let Some(&f1_sidx) = f2_sidx_to_f1_sidx.get(&f2_sidx) else {
                continue;
            };
            let target_p = l1
                .struct_idx_to_body_place
                .get(&f1_sidx)
                .or_else(|| l1.struct_idx_to_header_place.get(&f1_sidx))
                .copied()
                .unwrap_or(f1.structural_parameters[f1_sidx].place);
            place_map.insert(
                f2_p,
                PlaceTarget {
                    place: target_p,
                    param_decl: f1_place_decls.get(&target_p).cloned(),
                },
            );
        }

        // Identify F2 ops to skip: StructuralLeafCopy, iv2_next, and SSA-forwarded reads.
        let mut skip_indices = FlatSet::new();
        let mut live_forwarded = b1_last_write_at_iv;
        let mut val_map = f2_body_val_to_f1_body_val;
        for (idx, op) in f2_b2.operations[..f2_b2.operations.len() - 1]
            .iter()
            .enumerate()
        {
            if matches!(op, AbstractOperation::StructuralLeafCopy { .. })
                || defined_scalar_value(op) == Some(l2.iv_next)
            {
                skip_indices.insert(idx);
                continue;
            }
            if let Some(Some(acc)) =
                classify_memory_access(op, l2.iv_header, l2.iv_body, &f2_resolve)
            {
                match acc.kind {
                    AccessKind::Read if acc.index == IndexKind::Iv => {
                        if let Some((fval, fty)) = live_forwarded.get(&acc.root_place).copied()
                            && let Some((rval, rty)) = read_scalar_result(op)
                            && fty.is_some_and(|t| t == rty)
                        {
                            val_map.insert(rval, fval);
                            skip_indices.insert(idx);
                        }
                    }
                    AccessKind::Write => {
                        live_forwarded.remove(&acc.root_place);
                    }
                    _ => {}
                }
            }
        }

        // Also skip dead pure ops in F2.body (like the constant `1` for `iv2 + 1`, or
        // `ByteSequenceLength` only used by an eliminated forwarded read).
        let mut live_vals_in_b2 = FlatSet::new();
        for (idx, op) in f2_b2.operations[..f2_b2.operations.len() - 1]
            .iter()
            .enumerate()
            .rev()
        {
            if skip_indices.contains(&idx) {
                continue;
            }
            if is_pure_header_op(op)
                && let Some(def) = defined_scalar_value(op)
                && !live_vals_in_b2.contains(&def)
            {
                skip_indices.insert(idx);
                continue;
            }
            visit_used_scalar_values(op, |v| {
                live_vals_in_b2.insert(v);
            });
        }

        // Allocate fresh ValueIds and OperationIds above F1's maxima.
        let mut next_val = max_value_id(f1) + 1;
        let mut next_op = max_operation_id(f1) + 1;
        let mut cloned_b2_ops = Vec::new();
        let mut clone_ok = true;
        for (idx, op) in f2_b2.operations[..f2_b2.operations.len() - 1]
            .iter()
            .enumerate()
        {
            if skip_indices.contains(&idx) {
                continue;
            }
            // Fail closed if any operand or place used by this F2 body op lacks an
            // explicit mapping into F1 (for instance, values defined in F2's entry/header
            // or a skipped `iv2_next`), so raw F2 IDs can never collide with F1 IDs.
            let mut all_operands_mapped = allowed_body_op_place_mapped(op, &place_map);
            visit_used_scalar_values(op, |operand| {
                if !val_map.contains_key(&operand) {
                    all_operands_mapped = false;
                }
            });
            if !all_operands_mapped {
                clone_ok = false;
                break;
            }
            let mut cloned = op.clone();
            if !substitute_op(&mut cloned, &val_map, &place_map) {
                clone_ok = false;
                break;
            }
            let new_op_id = OperationId::new(next_op)?;
            next_op += 1;
            set_operation_id(&mut cloned, new_op_id);
            if let Some(old_def) = defined_scalar_value(&cloned) {
                let new_val = ValueId::new(next_val)?;
                next_val += 1;
                set_defined_scalar_value(&mut cloned, new_val);
                val_map.insert(old_def, new_val);
            }
            cloned_b2_ops.push(cloned);
        }
        if !clone_ok {
            continue;
        }

        return Some(TailChainFusionPlan {
            f1_index: *f1_idx,
            f1_body: l1.body,
            f1_exit_block: *f1_exit_block,
            f1_call_index: *f1_call_index,
            cloned_b2_ops: cloned_b2_ops.into_boxed_slice(),
        });
    }

    None
}

fn apply_tail_chain_fusion(functions: &mut [AbstractFunction], plan: TailChainFusionPlan) {
    let f1 = &mut functions[plan.f1_index];
    // 1. Append cloned B2 ops into F1's loop body before its backedge Jump.
    if let Ok(b1_idx) = f1.blocks.binary_search_by_key(&plan.f1_body, |b| b.block) {
        let ops = &mut f1.blocks[b1_idx].operations;
        let term = ops.pop().expect("F1 body has terminator");
        ops.extend(plan.cloned_b2_ops.into_vec());
        ops.push(term);
    }
    // 2. Remove the tail call to F2 from F1's exit block.
    if let Ok(exit_idx) = f1
        .blocks
        .binary_search_by_key(&plan.f1_exit_block, |b| b.block)
    {
        f1.blocks[exit_idx].operations.remove(plan.f1_call_index);
    }
}

fn max_value_id(function: &AbstractFunction) -> u64 {
    let mut max = 0u64;
    for p in &function.parameters {
        max = max.max(p.value.get());
    }
    for blk in &function.blocks {
        for p in &blk.parameters {
            max = max.max(p.value.get());
        }
        for op in &blk.operations {
            if let Some(v) = defined_scalar_value(op) {
                max = max.max(v.get());
            }
        }
    }
    max
}

fn max_operation_id(function: &AbstractFunction) -> u64 {
    function
        .operations()
        .filter_map(AbstractOperation::psi_operation)
        .map(OperationId::get)
        .max()
        .unwrap_or(0)
}

fn set_operation_id(op: &mut AbstractOperation, id: OperationId) {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only called on is_allowed_body_op operations cloned during tail-chained loop fusion"
    )]
    match op {
        AbstractOperation::IntegerConstant { psi_operation, .. }
        | AbstractOperation::BooleanConstant { psi_operation, .. }
        | AbstractOperation::IeeeFloatConstant { psi_operation, .. }
        | AbstractOperation::ByteSequenceLength { psi_operation, .. }
        | AbstractOperation::ElementViewLength { psi_operation, .. }
        | AbstractOperation::ByteSequenceRead { psi_operation, .. }
        | AbstractOperation::ByteSequenceWrite { psi_operation, .. }
        | AbstractOperation::ElementViewRead { psi_operation, .. }
        | AbstractOperation::ElementViewWrite { psi_operation, .. }
        | AbstractOperation::PrimitiveScalarRead { psi_operation, .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { psi_operation, .. }
        | AbstractOperation::IntegerEqual { psi_operation, .. }
        | AbstractOperation::IntegerLessThan { psi_operation, .. }
        | AbstractOperation::IntegerLessOrEqual { psi_operation, .. }
        | AbstractOperation::BooleanNot { psi_operation, .. }
        | AbstractOperation::BooleanEqual { psi_operation, .. }
        | AbstractOperation::IntegerWiden { psi_operation, .. }
        | AbstractOperation::IntegerBitwiseNot { psi_operation, .. }
        | AbstractOperation::IntegerBitOp { psi_operation, .. }
        | AbstractOperation::IntegerBitwiseAnd { psi_operation, .. }
        | AbstractOperation::IntegerBitwiseOr { psi_operation, .. }
        | AbstractOperation::IntegerBitwiseXor { psi_operation, .. }
        | AbstractOperation::IntegerShift { psi_operation, .. }
        | AbstractOperation::IntegerArithmetic { psi_operation, .. } => *psi_operation = id,
        _ => {}
    }
}

fn set_defined_scalar_value(op: &mut AbstractOperation, new_val: ValueId) {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only called on is_allowed_body_op operations cloned during tail-chained loop fusion"
    )]
    match op {
        AbstractOperation::IntegerConstant { result, .. }
        | AbstractOperation::BooleanConstant { result, .. }
        | AbstractOperation::IeeeFloatConstant { result, .. }
        | AbstractOperation::IntegerEqual { result, .. }
        | AbstractOperation::IntegerLessThan { result, .. }
        | AbstractOperation::IntegerLessOrEqual { result, .. }
        | AbstractOperation::BooleanNot { result, .. }
        | AbstractOperation::BooleanEqual { result, .. }
        | AbstractOperation::IntegerWiden { result, .. }
        | AbstractOperation::IntegerBitwiseNot { result, .. }
        | AbstractOperation::IntegerBitOp { result, .. }
        | AbstractOperation::IntegerBitwiseAnd { result, .. }
        | AbstractOperation::IntegerBitwiseOr { result, .. }
        | AbstractOperation::IntegerBitwiseXor { result, .. }
        | AbstractOperation::IntegerShift { result, .. }
        | AbstractOperation::IntegerArithmetic { result, .. } => *result = new_val,
        AbstractOperation::ByteSequenceLength { result, .. }
        | AbstractOperation::ElementViewLength { result, .. }
        | AbstractOperation::ByteSequenceRead { result, .. }
        | AbstractOperation::ElementViewRead { result, .. }
        | AbstractOperation::PrimitiveScalarRead { result, .. } => result.value = new_val,
        _ => {}
    }
}
