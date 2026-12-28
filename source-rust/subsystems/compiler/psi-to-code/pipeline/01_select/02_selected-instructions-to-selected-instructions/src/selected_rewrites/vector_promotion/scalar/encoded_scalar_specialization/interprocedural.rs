// Bounded interprocedural codec-lattice and pointer-mutation worklists.

use super::*;

pub(super) fn resolve_qword(
    analyses: &[FuncAnalysis],
    externally_callable: &[bool],
    local_safe: &FunctionSetBuckets<LocalStorageSlotId>,
    param_mutated_at_8: &FunctionSetBuckets<ParamPtrNode>,
    lattices: &InterproceduralCodecLattices,
    f_idx: usize,
    source: QwordSource,
    depth: u8,
) -> ConstLattice {
    let mut current = source;
    let mut remaining = depth;
    loop {
        match current {
            QwordSource::Const(constant) => return ConstLattice::Const(constant),
            QwordSource::EntryDirect(view) => {
                return if lattices.failed_closed || externally_callable[f_idx] {
                    ConstLattice::Top
                } else {
                    lattices.param_direct.get(f_idx, view)
                };
            }
            QwordSource::EntryDeref8(view) => {
                return if lattices.failed_closed
                    || externally_callable[f_idx]
                    || param_mutated_at_8.contains(f_idx, ParamPtrNode::EntryView(view))
                {
                    ConstLattice::Top
                } else {
                    lattices.param_deref8.get(f_idx, view)
                };
            }
            QwordSource::IncomingDirect8(param_idx) => {
                return if lattices.failed_closed
                    || externally_callable[f_idx]
                    || param_mutated_at_8.contains(f_idx, ParamPtrNode::IncomingDirect(param_idx))
                {
                    ConstLattice::Top
                } else {
                    lattices.incoming_direct8.get(f_idx, param_idx)
                };
            }
            QwordSource::IncomingDeref8(param_idx) => {
                return if lattices.failed_closed
                    || externally_callable[f_idx]
                    || param_mutated_at_8.contains(f_idx, ParamPtrNode::IncomingDeref(param_idx))
                {
                    ConstLattice::Top
                } else {
                    lattices.incoming_deref8.get(f_idx, param_idx)
                };
            }
            QwordSource::LocalSlot(slot, byte_offset) => {
                // `param_mutated_at_8` only proves that callees do not mutate bytes `[8, 16)`
                // of a pointer passed at offset 0. Any other offset of a slot passed to a call
                // may have been overwritten by the callee.
                if remaining == 0
                    || !local_safe.contains(f_idx, slot)
                    || (byte_offset != 8
                        && analyses[f_idx].local_passed_to_call.contains_key(&slot))
                {
                    return ConstLattice::Top;
                }
                match analyses[f_idx]
                    .local_qwords
                    .get(&(slot, byte_offset))
                    .copied()
                    .unwrap_or(QwordLattice::Top)
                {
                    QwordLattice::Known(next) => {
                        current = next;
                        remaining -= 1;
                    }
                    QwordLattice::Bottom | QwordLattice::Top => return ConstLattice::Top,
                }
            }
        }
    }
}

pub(super) fn resolve_ptr_deref8(
    analyses: &[FuncAnalysis],
    externally_callable: &[bool],
    local_safe: &FunctionSetBuckets<LocalStorageSlotId>,
    param_mutated_at_8: &FunctionSetBuckets<ParamPtrNode>,
    lattices: &InterproceduralCodecLattices,
    f_idx: usize,
    orig: PtrOriginKind,
) -> ConstLattice {
    match orig {
        PtrOriginKind::Local { slot, offset } => {
            if let Some(off8) = offset.checked_add(8) {
                resolve_qword(
                    analyses,
                    externally_callable,
                    local_safe,
                    param_mutated_at_8,
                    lattices,
                    f_idx,
                    QwordSource::LocalSlot(slot, off8),
                    4,
                )
            } else {
                ConstLattice::Top
            }
        }
        PtrOriginKind::EntryView { view, offset: 0 } => resolve_qword(
            analyses,
            externally_callable,
            local_safe,
            param_mutated_at_8,
            lattices,
            f_idx,
            QwordSource::EntryDeref8(view),
            4,
        ),
        PtrOriginKind::Incoming {
            parameter_index,
            offset: 0,
        } => resolve_qword(
            analyses,
            externally_callable,
            local_safe,
            param_mutated_at_8,
            lattices,
            f_idx,
            QwordSource::IncomingDirect8(parameter_index),
            4,
        ),
        PtrOriginKind::IncomingDeref {
            parameter_index,
            offset: 0,
        } => resolve_qword(
            analyses,
            externally_callable,
            local_safe,
            param_mutated_at_8,
            lattices,
            f_idx,
            QwordSource::IncomingDeref8(parameter_index),
            4,
        ),
        PtrOriginKind::EntryView { .. }
        | PtrOriginKind::Incoming { .. }
        | PtrOriginKind::IncomingDeref { .. } => ConstLattice::Top,
    }
}

/// Bounded interprocedural fixpoint for uniform constant codecs on internal function parameters.
///
/// Fails closed by poisoning all interprocedural lattices to `ConstLattice::Top` if any function
/// reaches `max_pops` before convergence, so an unpropagated `Const -> Top` invalidation can never
/// leave a downstream callee with a stale constant codec.
pub(super) fn propagate_interprocedural_const_lattices(
    analyses: &[FuncAnalysis],
    externally_callable: &[bool],
    local_safe: &FunctionSetBuckets<LocalStorageSlotId>,
    param_mutated_at_8: &FunctionSetBuckets<ParamPtrNode>,
    max_pops: u8,
) -> InterproceduralCodecLattices {
    let function_count = analyses.len();
    let has_internal_callee = externally_callable.iter().any(|&ext| !ext)
        && analyses
            .iter()
            .any(|analysis| !analysis.direct_calls.is_empty());
    let mut lattices = InterproceduralCodecLattices::new(function_count, has_internal_callee);
    if !has_internal_callee {
        return lattices;
    }

    // Collect register and stack-passed parameter indices referenced by each internal
    // callee so any caller missing an argument (or stripped invocation_sites) widens
    // that parameter to Top instead of silently contributing Bottom.
    let mut callee_entry_direct: Vec<Vec<RegisterViewId>> = vec![Vec::new(); function_count];
    let mut callee_entry_deref8: Vec<Vec<RegisterViewId>> = vec![Vec::new(); function_count];
    let mut callee_incoming_direct8: Vec<Vec<u32>> = vec![Vec::new(); function_count];
    let mut callee_incoming_deref8: Vec<Vec<u32>> = vec![Vec::new(); function_count];
    for (callee_index, analysis) in analyses.iter().enumerate() {
        if externally_callable[callee_index] {
            continue;
        }
        let mut entry_direct = Vec::new();
        let mut entry_deref8 = Vec::new();
        let mut direct8 = Vec::new();
        let mut deref8 = Vec::new();
        let record_src = |source: QwordSource,
                          entry_direct: &mut Vec<RegisterViewId>,
                          entry_deref8: &mut Vec<RegisterViewId>,
                          direct8: &mut Vec<u32>,
                          deref8: &mut Vec<u32>| match source {
            QwordSource::EntryDirect(view) => entry_direct.push(view),
            QwordSource::EntryDeref8(view) => entry_deref8.push(view),
            QwordSource::IncomingDirect8(param_index) => direct8.push(param_index),
            QwordSource::IncomingDeref8(param_index) => deref8.push(param_index),
            QwordSource::Const(_) | QwordSource::LocalSlot(_, _) => {}
        };
        let record_ptr = |orig: PtrOriginKind,
                          entry_deref8: &mut Vec<RegisterViewId>,
                          direct8: &mut Vec<u32>,
                          deref8: &mut Vec<u32>| match orig {
            PtrOriginKind::EntryView { view, .. } => entry_deref8.push(view),
            PtrOriginKind::Incoming {
                parameter_index, ..
            } => direct8.push(parameter_index),
            PtrOriginKind::IncomingDeref {
                parameter_index, ..
            } => deref8.push(parameter_index),
            PtrOriginKind::Local { .. } => {}
        };
        for (_, &source) in analysis.vreg_qword.iter() {
            record_src(
                source,
                &mut entry_direct,
                &mut entry_deref8,
                &mut direct8,
                &mut deref8,
            );
        }
        for (_, &orig) in analysis.ptr_origin.iter() {
            record_ptr(orig, &mut entry_deref8, &mut direct8, &mut deref8);
        }
        for (_, &lat) in analysis.local_qwords.iter() {
            if let QwordLattice::Known(source) = lat {
                record_src(
                    source,
                    &mut entry_direct,
                    &mut entry_deref8,
                    &mut direct8,
                    &mut deref8,
                );
            }
        }
        for (_, &lat) in analysis.outgoing_qwords.iter() {
            if let QwordLattice::Known(source) = lat {
                record_src(
                    source,
                    &mut entry_direct,
                    &mut entry_deref8,
                    &mut direct8,
                    &mut deref8,
                );
            }
        }
        for (_, &maybe_orig) in analysis.outgoing_ptrs.iter() {
            if let Some(orig) = maybe_orig {
                record_ptr(orig, &mut entry_deref8, &mut direct8, &mut deref8);
            }
        }
        for node in analysis.param_forwarded.keys() {
            match node {
                ParamPtrNode::EntryView(view) => entry_deref8.push(view),
                ParamPtrNode::IncomingDirect(param_index) => direct8.push(param_index),
                ParamPtrNode::IncomingDeref(param_index) => deref8.push(param_index),
            }
        }
        entry_direct.sort_unstable();
        entry_direct.dedup();
        entry_deref8.sort_unstable();
        entry_deref8.dedup();
        direct8.sort_unstable();
        direct8.dedup();
        deref8.sort_unstable();
        deref8.dedup();
        callee_entry_direct[callee_index] = entry_direct;
        callee_entry_deref8[callee_index] = entry_deref8;
        callee_incoming_direct8[callee_index] = direct8;
        callee_incoming_deref8[callee_index] = deref8;
    }

    let mut has_internal_call = vec![false; function_count];
    let mut in_worklist = vec![false; function_count];
    let mut pop_counts = vec![0u8; function_count];
    let mut worklist = std::collections::VecDeque::new();
    for (caller_index, caller_analysis) in analyses.iter().enumerate() {
        if caller_analysis
            .direct_calls
            .iter()
            .any(|call| !externally_callable[call.callee_idx])
        {
            has_internal_call[caller_index] = true;
            in_worklist[caller_index] = true;
            worklist.push_back(caller_index);
        }
    }

    while let Some(caller_index) = worklist.pop_front() {
        in_worklist[caller_index] = false;
        if pop_counts[caller_index] >= max_pops {
            lattices.poison_all();
            return lattices;
        }
        pop_counts[caller_index] += 1;
        let caller_analysis = &analyses[caller_index];
        for call in &caller_analysis.direct_calls {
            let callee = call.callee_idx;
            if externally_callable[callee] {
                continue;
            }
            let mut callee_changed = false;
            for &(view, arg_vreg) in &call.reg_args {
                let direct_val = caller_analysis.vreg_qword.get(&arg_vreg).copied().map_or(
                    ConstLattice::Top,
                    |source| {
                        resolve_qword(
                            analyses,
                            externally_callable,
                            local_safe,
                            param_mutated_at_8,
                            &lattices,
                            caller_index,
                            source,
                            4,
                        )
                    },
                );
                if lattices.param_direct.join(callee, view, direct_val) {
                    callee_changed = true;
                }

                let deref8_val = caller_analysis.ptr_origin.get(&arg_vreg).copied().map_or(
                    ConstLattice::Top,
                    |orig| {
                        resolve_ptr_deref8(
                            analyses,
                            externally_callable,
                            local_safe,
                            param_mutated_at_8,
                            &lattices,
                            caller_index,
                            orig,
                        )
                    },
                );
                if lattices.param_deref8.join(callee, view, deref8_val) {
                    callee_changed = true;
                }
            }
            let has_out_qwords = !caller_analysis.outgoing_qwords.is_empty();
            let has_out_ptrs = !caller_analysis.outgoing_ptrs.is_empty();
            if has_out_qwords || has_out_ptrs {
                for &site in &call.invocation_sites {
                    if has_out_qwords {
                        for &((row_site, arg_idx, byte_offset), lat) in caller_analysis
                            .outgoing_qwords
                            .range_from(|(row_site, _, _)| *row_site < site)
                        {
                            if row_site != site {
                                break;
                            }
                            if byte_offset == 8 {
                                let resolved_value = match lat {
                                    QwordLattice::Known(source) => resolve_qword(
                                        analyses,
                                        externally_callable,
                                        local_safe,
                                        param_mutated_at_8,
                                        &lattices,
                                        caller_index,
                                        source,
                                        4,
                                    ),
                                    QwordLattice::Bottom | QwordLattice::Top => ConstLattice::Top,
                                };
                                if lattices
                                    .incoming_direct8
                                    .join(callee, arg_idx, resolved_value)
                                {
                                    callee_changed = true;
                                }
                            }
                        }
                    }
                    if has_out_ptrs {
                        for &((row_site, arg_idx), maybe_orig) in caller_analysis
                            .outgoing_ptrs
                            .range_from(|(row_site, _)| *row_site < site)
                        {
                            if row_site != site {
                                break;
                            }
                            let resolved_value = maybe_orig.map_or(ConstLattice::Top, |orig| {
                                resolve_ptr_deref8(
                                    analyses,
                                    externally_callable,
                                    local_safe,
                                    param_mutated_at_8,
                                    &lattices,
                                    caller_index,
                                    orig,
                                )
                            });
                            if lattices
                                .incoming_deref8
                                .join(callee, arg_idx, resolved_value)
                            {
                                callee_changed = true;
                            }
                        }
                    }
                }
            }
            for &view in &callee_entry_direct[callee] {
                if !call.reg_args.iter().any(|&(arg_view, _)| arg_view == view)
                    && lattices.param_direct.join(callee, view, ConstLattice::Top)
                {
                    callee_changed = true;
                }
            }
            for &view in &callee_entry_deref8[callee] {
                if !call.reg_args.iter().any(|&(arg_view, _)| arg_view == view)
                    && lattices.param_deref8.join(callee, view, ConstLattice::Top)
                {
                    callee_changed = true;
                }
            }
            for &arg_idx in &callee_incoming_direct8[callee] {
                let caller_provided = call.invocation_sites.iter().any(|&site| {
                    caller_analysis
                        .outgoing_qwords
                        .contains_key(&(site, arg_idx, 8))
                });
                if !caller_provided
                    && lattices
                        .incoming_direct8
                        .join(callee, arg_idx, ConstLattice::Top)
                {
                    callee_changed = true;
                }
            }
            for &arg_idx in &callee_incoming_deref8[callee] {
                let caller_provided = call
                    .invocation_sites
                    .iter()
                    .any(|&site| caller_analysis.outgoing_ptrs.contains_key(&(site, arg_idx)));
                if !caller_provided
                    && lattices
                        .incoming_deref8
                        .join(callee, arg_idx, ConstLattice::Top)
                {
                    callee_changed = true;
                }
            }
            if callee_changed && has_internal_call[callee] && !in_worklist[callee] {
                if pop_counts[callee] >= max_pops {
                    lattices.poison_all();
                    return lattices;
                }
                in_worklist[callee] = true;
                worklist.push_back(callee);
            }
        }
    }

    lattices
}

/// O((V + E) log E) reverse-edge worklist BFS for propagating `param_mutated_at_8`
/// backward from callees to callers along forwarded parameter-pointer call edges.
pub(super) fn propagate_param_mutated_worklist(
    forwarded_param_edges: &mut [(usize, ParamPtrNode, usize, ParamPtrNode)],
    param_mutated_at_8: &mut FunctionSetBuckets<ParamPtrNode>,
) {
    if !forwarded_param_edges
        .is_sorted_by_key(|&(_, _, callee_idx, callee_node)| (callee_idx, callee_node))
    {
        forwarded_param_edges
            .sort_unstable_by_key(|&(_, _, callee_idx, callee_node)| (callee_idx, callee_node));
    }
    let mut worklist: Vec<(usize, ParamPtrNode)> = param_mutated_at_8
        .nodes
        .iter()
        .map(|&(fn_index, node, _)| (fn_index, node))
        .collect();
    while let Some((callee_index, callee_node)) = worklist.pop() {
        let start = forwarded_param_edges.partition_point(|&(_, _, edge_callee, edge_node)| {
            (edge_callee, edge_node) < (callee_index, callee_node)
        });
        for &(caller_index, caller_node, edge_callee, edge_node) in &forwarded_param_edges[start..]
        {
            if edge_callee != callee_index || edge_node != callee_node {
                break;
            }
            if param_mutated_at_8.insert(caller_index, caller_node) {
                worklist.push((caller_index, caller_node));
            }
        }
    }
}
