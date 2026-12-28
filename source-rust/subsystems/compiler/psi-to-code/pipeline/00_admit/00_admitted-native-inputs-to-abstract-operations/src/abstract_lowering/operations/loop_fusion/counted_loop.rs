// Counted-loop recognition, legality/dependence planning, bridge hoisting,
// and adjacent counted-loop fusion.

use super::*;

pub(super) fn recognize_counted_loop(
    function: &AbstractFunction,
    header_id: BlockId,
    predecessors: &Predecessors,
    consts: &FlatMap<ValueId, IntegerValue>,
    defs: &FlatMap<ValueId, Option<BlockId>>,
) -> Option<CountedLoop> {
    if header_id == function.entry {
        return None;
    }
    let header_preds = predecessors.get(&header_id)?;
    if header_preds.len() != 2 {
        return None;
    }
    let header = function.block(header_id)?;
    let AbstractOperation::Conditional {
        condition,
        when_true,
        when_false,
    } = header.operations.last()?
    else {
        return None;
    };
    if !when_true.cleanup_actions.is_empty() || !when_false.cleanup_actions.is_empty() {
        return None;
    }
    let body_id = when_true.target;
    let exit_id = when_false.target;
    if body_id == header_id || exit_id == header_id || exit_id == body_id {
        return None;
    }

    // Identify preheader and body among header's 2 predecessors.
    let preheader_id = if header_preds[0] == body_id && header_preds[1] != body_id {
        header_preds[1]
    } else if header_preds[1] == body_id && header_preds[0] != body_id {
        header_preds[0]
    } else {
        return None;
    };
    if preheader_id == header_id {
        return None;
    }

    // Body must be a single block with unique predecessor `header` jumping back to `header`.
    let body_preds = predecessors.get(&body_id)?;
    if body_id == function.entry || body_preds != [header_id] {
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
    if *back_target != header_id || !back_cleanup.is_empty() {
        return None;
    }

    // Preheader -> Header edge bindings.
    let preheader = function.block(preheader_id)?;
    let preheader_term = preheader.operations.last()?;
    let (entry_bindings, entry_struct_bindings, entry_cleanup) =
        extract_edge_bindings(preheader_term, header_id)?;
    if !entry_cleanup.is_empty() {
        return None;
    }

    // Header must contain only pure scalar/length ops before its Conditional terminator,
    // and `condition` must be `IntegerLessThan { left: iv_header, right: bound }`.
    let mut iv_header = None;
    let mut bound = None;
    for operation in &header.operations[..header.operations.len() - 1] {
        if !is_pure_header_op(operation) {
            return None;
        }
        if let AbstractOperation::IntegerLessThan {
            result,
            left,
            right,
            ..
        } = operation
            && *result == *condition
        {
            iv_header = Some(*left);
            bound = Some(*right);
        }
    }
    let iv_header = iv_header?;
    let bound = bound?;

    // `iv_header` must be a scalar parameter of `header` with integer type.
    let iv_param = header
        .parameters
        .iter()
        .find(|parameter| parameter.value == iv_header)?;
    let ScalarType::Integer(iv_type) = iv_param.scalar_type else {
        return None;
    };

    // Bound must not be defined in `body` (loop-invariant).
    if defs.get(&bound).copied().flatten() == Some(body_id) {
        return None;
    }

    let entry_scalar_bindings = map_scalar_bindings(entry_bindings);
    let body_scalar_bindings = map_scalar_bindings(&when_true.bindings);
    let backedge_scalar_bindings = map_scalar_bindings(back_bindings);

    let entry_place_bindings = map_place_bindings(entry_struct_bindings)?;
    let body_place_bindings = map_place_bindings(&when_true.structural_bindings)?;
    let backedge_place_bindings = map_place_bindings(back_struct_bindings)?;

    // Start value of `iv_header` must be 0.
    let initial_value = *entry_scalar_bindings.get(&iv_header)?;
    if !is_zero_const(consts, initial_value) {
        return None;
    }

    // Determine `iv_body`: either a parameter of `body` bound to `iv_header`, or `iv_header` itself.
    let iv_body = body_scalar_bindings
        .iter()
        .find_map(|(&bp, &arg)| (arg == iv_header).then_some(bp))
        .unwrap_or(iv_header);

    // Backedge must bind `iv_header` to `iv_next = iv_body + 1` (or `iv_header + 1`).
    let iv_next = *backedge_scalar_bindings.get(&iv_header)?;
    let mut found_inc = false;
    for operation in &body.operations[..body.operations.len() - 1] {
        if let AbstractOperation::IntegerArithmetic {
            result,
            scalar_type,
            arithmetic,
            left,
            right,
            ..
        } = operation
            && *result == iv_next
            && *scalar_type == iv_type
            && arithmetic.operator() == IntegerArithmeticOperator::Add
            && (((*left == iv_body || *left == iv_header) && is_one_const(consts, *right))
                || ((*right == iv_body || *right == iv_header) && is_one_const(consts, *left)))
        {
            found_inc = true;
            break;
        }
    }
    if !found_inc {
        return None;
    }

    // Every other scalar parameter of `header` must be loop-invariant on the backedge.
    for param in &header.parameters {
        if param.value == iv_header {
            continue;
        }
        let back_argument = *backedge_scalar_bindings.get(&param.value)?;
        let resolved_back = body_scalar_bindings
            .get(&back_argument)
            .copied()
            .unwrap_or(back_argument);
        if resolved_back != param.value {
            return None;
        }
    }

    // Every structural parameter of `header` must be loop-invariant on the backedge.
    for param in &header.structural_parameters {
        let back_place = *backedge_place_bindings.get(&param.place)?;
        let resolved_back = body_place_bindings
            .get(&back_place)
            .copied()
            .unwrap_or(back_place);
        if resolved_back != param.place {
            return None;
        }
    }

    Some(CountedLoop {
        preheader: preheader_id,
        header: header_id,
        body: body_id,
        exit: exit_id,
        iv_header,
        iv_body,
        iv_next,
        iv_type,
        bound,
        cond: *condition,
        entry_scalar_bindings,
        body_scalar_bindings,
        entry_place_bindings,
        body_place_bindings,
        exit_successor: when_false.clone(),
    })
}

pub(super) fn check_legality_and_plan(
    function: &AbstractFunction,
    l1: &CountedLoop,
    l2: &CountedLoop,
    bridge: Option<BlockId>,
    _preds: &Predecessors,
    consts: &FlatMap<ValueId, IntegerValue>,
    defs: &FlatMap<ValueId, Option<BlockId>>,
    place_decls: &FlatMap<PlaceId, StructuralParameterDeclaration>,
    length_sources: &FlatMap<ValueId, PlaceId>,
) -> Option<FusionPlan> {
    // Disjoint loop blocks.
    if l1.header == l2.header || l1.body == l2.body || l1.body == l2.header || l1.header == l2.body
    {
        return None;
    }
    if l1.iv_type != l2.iv_type {
        return None;
    }

    // Fail closed if `block_entry_claims` references any eliminated block's structural places.
    let mut eliminated_blocks: FlatSet<BlockId> = [l2.header, l2.body].into_iter().collect();
    if let Some(bridge_block) = bridge {
        eliminated_blocks.insert(bridge_block);
    }
    let mut eliminated_places: FlatSet<PlaceId> = FlatSet::new();
    for &bid in &eliminated_blocks {
        if let Some(blk) = function.block(bid) {
            for parameter in &blk.structural_parameters {
                eliminated_places.insert(parameter.place);
            }
        }
    }
    for claim in function.block_entry_claims.iter() {
        if eliminated_places.contains(&claim.input) {
            return None;
        }
    }

    // Check bridge block (if present): must have only pure loop-invariant ops,
    // no cleanup actions, and empty-path structural bindings.
    let mut bridge_scalar_map: FlatMap<ValueId, ValueId> = FlatMap::new();
    let mut bridge_place_map: FlatMap<PlaceId, PlaceId> = FlatMap::new();
    let mut hoisted_bridge_ops = Vec::new();
    let l1_blocks: FlatSet<BlockId> = [l1.header, l1.body].into_iter().collect();

    if let Some(bridge_id) = bridge {
        let bridge_block = function.block(bridge_id)?;
        bridge_scalar_map = map_scalar_bindings(&l1.exit_successor.bindings);
        bridge_place_map = map_place_bindings(&l1.exit_successor.structural_bindings)?;

        let bridge_body_ops = &bridge_block.operations[..bridge_block.operations.len() - 1];
        if !bridge_body_ops.is_empty() {
            let (hoist_scalar_map, hoist_place_map) = build_bridge_hoist_maps(
                l1,
                &bridge_scalar_map,
                &bridge_place_map,
                &l1_blocks,
                defs,
                place_decls,
            )?;
            hoisted_bridge_ops.reserve(bridge_body_ops.len());
            for operation in bridge_body_ops {
                if !is_pure_header_op(operation) {
                    return None;
                }
                // Any operand used by a hoisted bridge op must not depend on L1's body or iv1.
                let mut op_copy = operation.clone();
                if !remap_bridge_op_for_hoist(
                    &mut op_copy,
                    l1,
                    &hoist_scalar_map,
                    &hoist_place_map,
                    &l1_blocks,
                    defs,
                ) {
                    return None;
                }
                hoisted_bridge_ops.push(op_copy);
            }
        }
    }

    // Build scalar origin map: trace loop-invariant parameters of H1, bridge, H2 back to pre-L1 values.
    let resolve_scalar_origin = |value: ValueId| -> ValueId {
        let mut current = value;
        for _ in 0..8 {
            if let Some(&prev) = l2.body_scalar_bindings.get(&current) {
                current = prev;
                continue;
            }
            if let Some(&prev) = l2.entry_scalar_bindings.get(&current) {
                current = prev;
                continue;
            }
            if let Some(&prev) = bridge_scalar_map.get(&current) {
                current = prev;
                continue;
            }
            if let Some(&prev) = l1.body_scalar_bindings.get(&current) {
                current = prev;
                continue;
            }
            // The producer's exit counter is not its initial zero.
            if current == l1.iv_header {
                break;
            }
            if let Some(&prev) = l1.entry_scalar_bindings.get(&current) {
                current = prev;
                continue;
            }
            break;
        }
        current
    };

    // Build canonical root-place map across H1, B1, bridge, H2, B2.
    let resolve_place_root = |place: PlaceId| -> PlaceId {
        let mut current = place;
        for _ in 0..8 {
            if let Some(&prev) = l2.body_place_bindings.get(&current) {
                current = prev;
                continue;
            }
            if let Some(&prev) = l2.entry_place_bindings.get(&current) {
                current = prev;
                continue;
            }
            if let Some(&prev) = bridge_place_map.get(&current) {
                current = prev;
                continue;
            }
            if let Some(&prev) = l1.body_place_bindings.get(&current) {
                current = prev;
                continue;
            }
            if let Some(&prev) = l1.entry_place_bindings.get(&current) {
                current = prev;
                continue;
            }
            break;
        }
        current
    };

    // Verify no aliasing among distinct structural parameters of H1 or H2.
    let h1_block = function.block(l1.header)?;
    let h2_block = function.block(l2.header)?;
    let b1_block = function.block(l1.body)?;
    let b2_block = function.block(l2.body)?;

    let mut h1_root_to_place: FlatMap<PlaceId, PlaceId> = FlatMap::new();
    for parameter in &h1_block.structural_parameters {
        let root = resolve_place_root(parameter.place);
        if h1_root_to_place.insert(root, parameter.place).is_some() {
            return None;
        }
    }
    let mut b1_root_to_place: FlatMap<PlaceId, PlaceId> = FlatMap::new();
    for parameter in &b1_block.structural_parameters {
        let root = resolve_place_root(parameter.place);
        if b1_root_to_place.insert(root, parameter.place).is_some() {
            return None;
        }
    }
    let mut h2_roots: FlatSet<PlaceId> = FlatSet::new();
    for parameter in &h2_block.structural_parameters {
        let root = resolve_place_root(parameter.place);
        if !h2_roots.insert(root) {
            return None;
        }
    }

    // Verify identical trip counts: bound1 == bound2.
    let b1_origin = resolve_scalar_origin(l1.bound);
    let b2_origin = resolve_scalar_origin(l2.bound);
    let same_bound = if b1_origin == b2_origin {
        true
    } else if let (Some(c1), Some(c2)) = (consts.get(&b1_origin), consts.get(&b2_origin)) {
        c1 == c2
    } else if let (Some(&p1), Some(&p2)) = (
        length_sources.get(&b1_origin),
        length_sources.get(&b2_origin),
    ) {
        resolve_place_root(p1) == resolve_place_root(p2)
    } else {
        false
    };
    if !same_bound {
        return None;
    }

    // Ensure no operation in H2 (other than its parameters) is used outside H2/B2.
    let h2_defined_ops: FlatSet<ValueId> = h2_block.operations[..h2_block.operations.len() - 1]
        .iter()
        .filter_map(defined_scalar_value)
        .collect();
    if !h2_defined_ops.items.is_empty() {
        for block in &function.blocks {
            if block.block == l2.header || block.block == l2.body {
                continue;
            }
            for operation in &block.operations {
                let mut leaked = false;
                visit_used_scalar_values(operation, |value| {
                    if h2_defined_ops.contains(&value) {
                        leaked = true;
                    }
                });
                if leaked {
                    return None;
                }
            }
        }
        // Also ensure H2's pure ops other than `cond2` are not used in B2 (or if they are
        // pure constants/lengths, fail closed unless unused in B2).
        for operation in &b2_block.operations {
            let mut uses_h2_op = false;
            visit_used_scalar_values(operation, |value| {
                if h2_defined_ops.contains(&value) {
                    uses_h2_op = true;
                }
            });
            if uses_h2_op {
                return None;
            }
        }
    }

    // The producer header runs once more on exit. Values derived from its
    // counter can differ from the ones observed inside the fused body.
    // Reuse the consumer definition set now that its escape check is complete.
    let mut producer_dependencies = h2_defined_ops;
    producer_dependencies.items.clear();
    for operation in &h1_block.operations[..h1_block.operations.len() - 1] {
        let mut varies = false;
        visit_used_scalar_values(operation, |operand| {
            varies |= operand == l1.iv_header || producer_dependencies.contains(&operand);
        });
        if varies {
            producer_dependencies.insert(defined_scalar_value(operation)?);
        }
    }
    let depends_on_producer =
        |value| value == l1.iv_header || producer_dependencies.contains(&value);

    // A bridge parameter can carry the exit value even when there is no work to hoist.
    if bridge.is_some()
        && l1
            .exit_successor
            .bindings
            .iter()
            .any(|binding| depends_on_producer(binding.argument))
    {
        return None;
    }

    // Verify every operation in B1 and B2 belongs to the safe allowlist and check cross-loop
    // dependences (RAW, WAR, WAW) via per-place 3-bit access summaries in O((|B1| + |B2|) log P1).
    let mut b1_place_access_flags: FlatMap<PlaceId, u8> = FlatMap::new();
    let mut b1_last_write_at_iv: FlatMap<PlaceId, (ValueId, Option<ScalarType>)> = FlatMap::new();
    let mut b1_scalar_types: Option<FlatMap<ValueId, ScalarType>> = None;

    for operation in &b1_block.operations[..b1_block.operations.len() - 1] {
        if !is_allowed_body_op(operation) {
            return None;
        }
        if let Some(access) =
            classify_memory_access(operation, l1.iv_header, l1.iv_body, &resolve_place_root)?
        {
            if access.kind == AccessKind::Write && access.index == IndexKind::Iv {
                let scalar_types = b1_scalar_types.get_or_insert_with(|| {
                    let mut rows = Vec::with_capacity(function.parameters.len());
                    for parameter in function.parameters.iter() {
                        rows.push((parameter.value, parameter.scalar_type));
                    }
                    for block in &function.blocks {
                        for parameter in &block.parameters {
                            rows.push((parameter.value, parameter.scalar_type));
                        }
                        for block_op in &block.operations {
                            if let Some((value, ty)) = defined_scalar_value_and_type(block_op) {
                                rows.push((value, ty));
                            }
                        }
                    }
                    FlatMap::from_rows(rows)
                });
                if let Some((written_val, written_ty)) =
                    written_scalar_value(operation, scalar_types)
                {
                    b1_last_write_at_iv.insert(access.root_place, (written_val, written_ty));
                } else {
                    b1_last_write_at_iv.remove(&access.root_place);
                }
            } else if access.kind == AccessKind::Write {
                b1_last_write_at_iv.remove(&access.root_place);
            }
            record_loop1_access_flags(&mut b1_place_access_flags, &access);
        }
    }

    for operation in &b2_block.operations[..b2_block.operations.len() - 1] {
        if !is_allowed_body_op(operation) {
            return None;
        }
        if let Some(access) =
            classify_memory_access(operation, l2.iv_header, l2.iv_body, &resolve_place_root)?
            && loop2_access_has_dependence_conflict(&b1_place_access_flags, &access)
        {
            return None;
        }
    }

    // Build scalar and place remappings for B2 -> B1 and for H1.when_false -> E2.
    let mut h1_origin_to_h1_param: FlatMap<ValueId, ValueId> = FlatMap::new();
    for parameter in &h1_block.parameters {
        if parameter.value != l1.iv_header {
            h1_origin_to_h1_param.insert(resolve_scalar_origin(parameter.value), parameter.value);
        }
    }
    let mut h1_param_to_b1_param: FlatMap<ValueId, ValueId> = FlatMap::new();
    for (&bp, &arg) in &l1.body_scalar_bindings {
        h1_param_to_b1_param.insert(arg, bp);
    }

    let map_h2_scalar_to_h1 = |value: ValueId| -> Option<ValueId> {
        if value == l2.iv_header {
            return Some(l1.iv_header);
        }
        // Check if `value` was initialized from a value in L1/bridge/outer scope.
        let origin = resolve_scalar_origin(value);
        if depends_on_producer(origin) {
            return None;
        }
        let defining_block = defs.get(&origin).copied().flatten();
        if defining_block == Some(l1.body) {
            return None;
        }
        if let Some(&parameter) = h1_origin_to_h1_param.get(&origin) {
            return Some(parameter);
        }
        // Only definitions outside the loops or hoisted out of the bridge dominate H1.
        if let Some(block) = defining_block
            && Some(block) != bridge
            && (l1_blocks.contains(&block) || eliminated_blocks.contains(&block))
        {
            return None;
        }
        Some(origin)
    };

    let map_place_to_h1 = |place: PlaceId| -> Option<PlaceTarget> {
        let root = resolve_place_root(place);
        if let Some(&h1_p) = h1_root_to_place.get(&root) {
            return Some(PlaceTarget {
                place: h1_p,
                param_decl: place_decls.get(&h1_p).cloned(),
            });
        }
        // Must not be an eliminated block's place!
        if eliminated_places.contains(&root) {
            return None;
        }
        Some(PlaceTarget {
            place: root,
            param_decl: place_decls.get(&root).cloned(),
        })
    };

    let map_place_to_b1 = |place: PlaceId| -> Option<PlaceTarget> {
        let root = resolve_place_root(place);
        if let Some(&b1_p) = b1_root_to_place.get(&root) {
            return Some(PlaceTarget {
                place: b1_p,
                param_decl: place_decls.get(&b1_p).cloned(),
            });
        }
        if let Some(&h1_p) = h1_root_to_place.get(&root) {
            return Some(PlaceTarget {
                place: h1_p,
                param_decl: place_decls.get(&h1_p).cloned(),
            });
        }
        if eliminated_places.contains(&root) {
            return None;
        }
        Some(PlaceTarget {
            place: root,
            param_decl: place_decls.get(&root).cloned(),
        })
    };

    let mut exit_value_map = FlatMap::new();
    let mut exit_place_map = FlatMap::new();
    for parameter in &h2_block.parameters {
        exit_value_map.insert(parameter.value, map_h2_scalar_to_h1(parameter.value)?);
    }
    for parameter in &h2_block.structural_parameters {
        exit_place_map.insert(parameter.place, map_place_to_h1(parameter.place)?);
    }
    if let Some(bridge_id) = bridge
        && let Some(bridge_block) = function.block(bridge_id)
    {
        for parameter in &bridge_block.parameters {
            let arg = *bridge_scalar_map.get(&parameter.value)?;
            exit_value_map.insert(parameter.value, arg);
        }
        for parameter in &bridge_block.structural_parameters {
            let arg = *bridge_place_map.get(&parameter.place)?;
            exit_place_map.insert(parameter.place, map_place_to_h1(arg)?);
        }
    }

    // Build B2 -> B1 maps.
    let mut body2_value_map = exit_value_map.clone();
    body2_value_map.insert(l2.iv_header, l1.iv_body);
    body2_value_map.insert(l2.iv_body, l1.iv_body);
    for parameter in &b2_block.parameters {
        if parameter.value == l2.iv_body {
            continue;
        }
        let h2_arg = *l2.body_scalar_bindings.get(&parameter.value)?;
        let h1_val = map_h2_scalar_to_h1(h2_arg)?;
        let b1_val = h1_param_to_b1_param.get(&h1_val).copied().unwrap_or(h1_val);
        body2_value_map.insert(parameter.value, b1_val);
    }
    for parameter in &h2_block.parameters {
        if parameter.value == l2.iv_header {
            continue;
        }
        let h1_val = map_h2_scalar_to_h1(parameter.value)?;
        let b1_val = h1_param_to_b1_param.get(&h1_val).copied().unwrap_or(h1_val);
        body2_value_map.insert(parameter.value, b1_val);
    }

    let mut body2_place_map = FlatMap::new();
    for parameter in &h2_block.structural_parameters {
        body2_place_map.insert(parameter.place, map_place_to_b1(parameter.place)?);
    }
    for parameter in &b2_block.structural_parameters {
        body2_place_map.insert(parameter.place, map_place_to_b1(parameter.place)?);
    }
    if let Some(bridge_id) = bridge
        && let Some(bridge_block) = function.block(bridge_id)
    {
        for parameter in &bridge_block.structural_parameters {
            body2_place_map.insert(parameter.place, map_place_to_b1(parameter.place)?);
        }
    }

    // Plan SSA forwarding for same-index producer-consumer reads in B2, and mark iv2_next to skip.
    let mut body2_skip_indices = FlatSet::new();
    let mut live_forwarded = b1_last_write_at_iv;
    for (index, operation) in b2_block.operations[..b2_block.operations.len() - 1]
        .iter()
        .enumerate()
    {
        if defined_scalar_value(operation) == Some(l2.iv_next) {
            body2_skip_indices.insert(index);
            continue;
        }
        if let Some(access) =
            classify_memory_access(operation, l2.iv_header, l2.iv_body, &resolve_place_root)?
        {
            match access.kind {
                AccessKind::Read if access.index == IndexKind::Iv => {
                    if let Some((forwarded_val, forwarded_ty)) =
                        live_forwarded.get(&access.root_place).copied()
                        && let Some((read_val, read_ty)) = read_scalar_result(operation)
                        && forwarded_ty.is_some_and(|ft| ft == read_ty)
                    {
                        body2_value_map.insert(read_val, forwarded_val);
                        body2_skip_indices.insert(index);
                    }
                }
                AccessKind::Write => {
                    // Once B2 writes to `root_place`, stop forwarding L1's value for it.
                    live_forwarded.remove(&access.root_place);
                }
                AccessKind::Read => {}
            }
        }
    }

    // A retained consumer must see the producer's exit values, including the
    // false loop condition. The condition is true during each iteration.
    for (index, operation) in b2_block.operations[..b2_block.operations.len() - 1]
        .iter()
        .enumerate()
    {
        if body2_skip_indices.contains(&index) {
            continue;
        }
        let mut uses_unavailable_value = false;
        visit_used_scalar_values(operation, |operand| {
            if operand == l2.iv_next || depends_on_producer(operand) {
                uses_unavailable_value = true;
            }
        });
        if uses_unavailable_value {
            return None;
        }
    }

    // Verify every surviving block can remap references to eliminated H2/bridge
    // parameters before committing to fusion.
    if (!exit_value_map.is_empty() || !exit_place_map.is_empty())
        && !can_substitute_surviving_ops(
            function,
            &eliminated_blocks,
            l1,
            &exit_value_map,
            &exit_place_map,
        )
    {
        return None;
    }

    Some(FusionPlan {
        l1: l1.clone(),
        l2: l2.clone(),
        bridge,
        hoisted_bridge_ops: hoisted_bridge_ops.into_boxed_slice(),
        body2_value_map,
        body2_place_map,
        body2_skip_indices,
        exit_value_map,
        exit_place_map,
    })
}

fn build_bridge_hoist_maps(
    l1: &CountedLoop,
    bridge_scalar_map: &FlatMap<ValueId, ValueId>,
    bridge_place_map: &FlatMap<PlaceId, PlaceId>,
    l1_blocks: &FlatSet<BlockId>,
    defs: &FlatMap<ValueId, Option<BlockId>>,
    place_decls: &FlatMap<PlaceId, StructuralParameterDeclaration>,
) -> Option<(FlatMap<ValueId, ValueId>, FlatMap<PlaceId, PlaceTarget>)> {
    let mut scalar_map = FlatMap::new();
    for (&bp, &h1_val) in bridge_scalar_map {
        let pre_val = l1
            .entry_scalar_bindings
            .get(&h1_val)
            .copied()
            .unwrap_or(h1_val);
        if defs
            .get(&pre_val)
            .copied()
            .flatten()
            .is_some_and(|block_id| l1_blocks.contains(&block_id))
        {
            return None;
        }
        scalar_map.insert(bp, pre_val);
    }
    for (&h1_p, &pre_val) in &l1.entry_scalar_bindings {
        if h1_p != l1.iv_header {
            scalar_map.insert(h1_p, pre_val);
        }
    }
    let mut place_map = FlatMap::new();
    for (&bp, &h1_p) in bridge_place_map {
        let pre_p = l1.entry_place_bindings.get(&h1_p).copied().unwrap_or(h1_p);
        place_map.insert(
            bp,
            PlaceTarget {
                place: pre_p,
                param_decl: place_decls.get(&pre_p).cloned(),
            },
        );
    }
    for (&h1_p, &pre_p) in &l1.entry_place_bindings {
        place_map.insert(
            h1_p,
            PlaceTarget {
                place: pre_p,
                param_decl: place_decls.get(&pre_p).cloned(),
            },
        );
    }
    Some((scalar_map, place_map))
}

fn remap_bridge_op_for_hoist(
    operation: &mut AbstractOperation,
    l1: &CountedLoop,
    scalar_map: &FlatMap<ValueId, ValueId>,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
    l1_blocks: &FlatSet<BlockId>,
    defs: &FlatMap<ValueId, Option<BlockId>>,
) -> bool {
    // Check that no used scalar is defined inside L1 (except remapped ones).
    let mut ok = true;
    visit_used_scalar_values(operation, |value| {
        if value == l1.iv_header
            || value == l1.iv_body
            || value == l1.iv_next
            || value == l1.cond
            || (!scalar_map.contains_key(&value)
                && defs
                    .get(&value)
                    .copied()
                    .flatten()
                    .is_some_and(|block_id| l1_blocks.contains(&block_id)))
        {
            ok = false;
        }
    });
    if !ok {
        return false;
    }
    substitute_op(operation, scalar_map, place_map)
}

pub(super) fn apply_fusion(function: &mut AbstractFunction, plan: FusionPlan) {
    // 1. Hoist pure bridge operations into L1's preheader (before its terminator).
    if !plan.hoisted_bridge_ops.is_empty()
        && let Ok(preheader_index) = function
            .blocks
            .binary_search_by_key(&plan.l1.preheader, |block| block.block)
    {
        let operations = &mut function.blocks[preheader_index].operations;
        let term = operations.pop().expect("preheader has terminator");
        operations.extend(plan.hoisted_bridge_ops.into_vec());
        operations.push(term);
    }

    // 2. Collect transformed B2 operations to append into B1.
    let b2_idx = function
        .blocks
        .binary_search_by_key(&plan.l2.body, |block| block.block)
        .expect("B2 exists");
    let mut b2_ops_to_append = Vec::new();
    let b2_len = function.blocks[b2_idx].operations.len();
    for (operation_index, operation) in function.blocks[b2_idx].operations[..b2_len - 1]
        .iter()
        .enumerate()
    {
        if plan.body2_skip_indices.contains(&operation_index) {
            continue;
        }
        let mut cloned = operation.clone();
        let ok = substitute_op(&mut cloned, &plan.body2_value_map, &plan.body2_place_map);
        debug_assert!(ok, "allowed B2 op must support substitution");
        b2_ops_to_append.push(cloned);
    }

    // 3. Append transformed B2 operations into B1 before B1's backedge Jump.
    let b1_idx = function
        .blocks
        .binary_search_by_key(&plan.l1.body, |block| block.block)
        .expect("B1 exists");
    {
        let operations = &mut function.blocks[b1_idx].operations;
        let term = operations.pop().expect("B1 has terminator");
        operations.extend(b2_ops_to_append);
        operations.push(term);
    }

    // 4. Rewrite H1's `when_false` edge to jump directly to L2's exit `E2`.
    let mut new_when_false = plan.l2.exit_successor.clone();
    for binding in &mut new_when_false.bindings {
        if let Some(&mapped) = plan.exit_value_map.get(&binding.argument) {
            binding.argument = mapped;
        }
    }
    for sb in &mut new_when_false.structural_bindings {
        if let Some(target) = plan.exit_place_map.get(&sb.argument.place) {
            sb.argument.place = target.place;
        }
        for seg in &mut sb.argument.path {
            if let StructuralPathSegment::RuntimeIndex { index, .. } = seg
                && let Some(&mapped) = plan.exit_value_map.get(index)
            {
                *index = mapped;
            }
        }
    }
    let h1_idx = function
        .blocks
        .binary_search_by_key(&plan.l1.header, |block| block.block)
        .expect("H1 exists");
    if let Some(AbstractOperation::Conditional { when_false, .. }) =
        function.blocks[h1_idx].operations.last_mut()
    {
        *when_false = new_when_false;
    }

    // 5. Remove eliminated blocks (`bridge`, `H2`, `B2`), preserving strictly increasing BlockId order.
    let mut removed: FlatSet<BlockId> = [plan.l2.header, plan.l2.body].into_iter().collect();
    if let Some(bridge_block) = plan.bridge {
        removed.insert(bridge_block);
    }
    function
        .blocks
        .retain(|block| !removed.contains(&block.block));

    // 6. Remap any remaining references to eliminated H2/bridge parameters in surviving blocks.
    if !plan.exit_value_map.is_empty() || !plan.exit_place_map.is_empty() {
        for block in &mut function.blocks {
            if block.block == plan.l1.header || block.block == plan.l1.body {
                continue;
            }
            for operation in &mut block.operations {
                let substituted =
                    substitute_op(operation, &plan.exit_value_map, &plan.exit_place_map);
                debug_assert!(
                    substituted,
                    "plan_fusion must validate surviving block substitution before apply_fusion"
                );
            }
        }
    }
}
