// Natural-loop discovery and loop-invariant scalar hoisting.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ScalarDefSite {
    MachineEntry,
    Block(BlockId),
}

pub(super) struct NaturalLoop {
    header: BlockId,        // Unique loop entry dominating every block in `blocks`.
    preheader: BlockId,     // Unique outside predecessor of `header` that dominates `header`.
    header_depth: usize, // Dominator-tree depth; sorted descending so inner loops hoist before outer loops.
    blocks: IdSet<BlockId>, // All blocks belonging to this reducible natural loop.
}

pub(super) fn hoistable_pure_scalar_operands(
    kind: &OperationKind,
) -> Option<(bool, [Option<ValueId>; 2])> {
    use OperationKind as Op;
    Some(match *kind {
        Op::BooleanConstant { .. } | Op::IntegerConstant { .. } => (true, [None, None]),
        Op::BooleanNot { operand }
        | Op::IntegerBitwiseNot { operand }
        | Op::IntegerBitOp { operand, .. }
        | Op::IntegerWiden { operand }
        | Op::ScalarRepresentationView {
            operand,
            landing_obligation: None,
        } => (false, [Some(operand), None]),
        Op::BooleanEqual { left, right }
        | Op::IntegerEqual { left, right }
        | Op::IntegerLessThan { left, right }
        | Op::IntegerLessOrEqual { left, right }
        | Op::IntegerBitwiseAnd { left, right }
        | Op::IntegerBitwiseOr { left, right }
        | Op::IntegerBitwiseXor { left, right }
        | Op::WrappingIntegerAdd { left, right }
        | Op::WrappingIntegerSubtract { left, right }
        | Op::WrappingIntegerMultiply { left, right }
        | Op::SaturatingIntegerAdd { left, right }
        | Op::SaturatingIntegerSubtract { left, right }
        | Op::SaturatingIntegerMultiply { left, right } => (false, [Some(left), Some(right)]),
        Op::WrappingIntegerShiftLeft { value, count }
        | Op::WrappingIntegerShiftRight { value, count } => (false, [Some(value), Some(count)]),
        Op::CpuSupports { .. }
        | Op::ActivateTaskRegister { .. }
        | Op::PackedIntegerUnary { .. }
        | Op::PackedIntegerBinary { .. }
        | Op::PackedIntegerTernary { .. }
        | Op::PackedFloatUnary { .. }
        | Op::PackedFloatBinary { .. }
        | Op::PackedFloatTernary { .. }
        | Op::ReadTaskRegister { .. }
        | Op::ReloadSegmentDescriptors { .. }
        | Op::ReadSegmentSelector { .. }
        | Op::ReadScalarApplication { .. }
        | Op::EstablishNativeCodeLayout { .. }
        | Op::MachineAddress { .. }
        | Op::BorrowAt { .. }
        | Op::UpgradeMutability { .. }
        | Op::StorageAddress { .. }
        | Op::StorageAlignment { .. }
        | Op::FixedArrayLength { .. }
        | Op::GlobalDescriptorTable { .. }
        | Op::FxState { .. }
        | Op::EstablishAccessReference { .. }
        | Op::EstablishReference { .. }
        | Op::ReleaseReference { .. }
        | Op::EstablishScalarArray { .. }
        | Op::EstablishActivationClaim { .. }
        | Op::ReleaseActivationClaim { .. }
        | Op::SplitActivationClaim { .. }
        | Op::MergeActivationClaim { .. }
        | Op::EstablishStructuralArray { .. }
        | Op::EstablishZeroedStructural { .. }
        | Op::EstablishStructuralLocal { .. }
        | Op::EstablishPrimitiveLocal { .. }
        | Op::PrimitiveScalarRead { .. }
        | Op::StructuralByteSequenceFieldLength { .. }
        | Op::StructuralByteSequenceFieldByteStore { .. }
        | Op::WriteOnlyPrimitiveStore { .. }
        | Op::ByteSequenceStore { .. }
        | Op::StructuralByteSequenceFieldStore { .. }
        | Op::StructuralByteViewFieldStore { .. }
        | Op::StructuralByteSequenceFieldRead { .. }
        | Op::StructuralScalarFieldStore { .. }
        | Op::MoveStructuralField { .. }
        | Op::StoreStructuralField { .. }
        | Op::EstablishScalarCase { .. }
        | Op::EstablishStructuralCase { .. }
        | Op::StructuralCaseMembership { .. }
        | Op::MoveStructuralValue { .. }
        | Op::DecomposeStructuralValue { .. }
        | Op::TransformContent { .. }
        | Op::StructuralLeafCopy { .. }
        | Op::StructuralCaseLeafCopy { .. }
        | Op::EstablishByteSequenceConcatenation { .. }
        | Op::EstablishByteSequenceLiteral { .. }
        | Op::ByteSequenceLength { .. }
        | Op::ByteSequenceRead { .. }
        | Op::ByteSequenceWrite { .. }
        | Op::ByteSequenceSubslice { .. }
        | Op::ByteSequencePredicate { .. }
        | Op::ByteSequenceEqual { .. }
        | Op::EstablishElementView { .. }
        | Op::EstablishMutableElementView { .. }
        | Op::ElementViewLength { .. }
        | Op::ElementViewRead { .. }
        | Op::ElementViewSubslice { .. }
        | Op::ElementViewFixedArray { .. }
        | Op::ElementViewWrite { .. }
        | Op::EstablishTrivialAffineLocal { .. }
        | Op::EstablishRecord { .. }
        | Op::SelectMachine { .. }
        | Op::CallMachine { .. }
        | Op::Call { .. }
        | Op::CallUnit { .. }
        | Op::CallStructuralScalar { .. }
        | Op::CallStructural { .. }
        | Op::CallStructuralWithScalarArguments { .. }
        | Op::BoundaryCall { .. }
        | Op::PortWrite { .. }
        | Op::RegisterAccess { .. }
        | Op::IeeeFloatConstant { .. }
        | Op::FloatResultPolicy { .. }
        | Op::IeeeFloatCompare { .. }
        | Op::ScalarRepresentationView { .. }
        | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
        | Op::ScalarStructuralField { .. }
        | Op::IntegerExactCast { .. }
        | Op::ExactIntegerShiftLeft { .. }
        | Op::ExactIntegerShiftRight { .. }
        | Op::ExactIntegerAdd { .. }
        | Op::ExactIntegerSubtract { .. }
        | Op::ExactIntegerMultiply { .. }
        | Op::ExactIntegerDivide { .. }
        | Op::ExactIntegerRemainder { .. }
        | Op::WrappingIntegerDivide { .. }
        | Op::WrappingIntegerRemainder { .. }
        | Op::SaturatingIntegerDivide { .. }
        | Op::SaturatingIntegerRemainder { .. }
        | Op::TrappingInteger { .. }
        | Op::AtomicAccess { .. }
        | Op::ScalarSelect { .. }
        | Op::ScalarClassify { .. }
        | Op::ScalarDeclassify { .. }
        | Op::ReclassifyStorage { .. }
        | Op::AtomicFence { .. } => return None,
    })
}

pub(super) struct HoistProtections {
    /// Operations pinned in place (proof checks, storage boundaries, or facts
    /// with loop-local premises).
    pinned_ops: IdSet<OperationId>,
    /// Operations with `OperationSemantics` in `tables.knowledge`; safe to move
    /// intact, but rewriting an operand via a loop alias would break the fact.
    semantics_ops: IdSet<OperationId>,
}

pub(super) fn hoist_protections(tables: &MachineTables) -> HoistProtections {
    let mut pinned_ops = IdSet::default();
    let mut semantics_ops = IdSet::default();
    for (_, row) in tables.obligations.iter() {
        if let ProgramPoint::AfterOperation(operation) = row.created_at {
            pinned_ops.insert(operation);
        }
    }
    for (_, row) in tables.knowledge.iter() {
        let is_unconditional_op_semantics = matches!(
            (row.available_from, row.justification),
            (
                ProgramPoint::AfterOperation(available),
                Justification::OperationSemantics(justified),
            ) if available == justified && row.premises.is_empty()
        );
        if is_unconditional_op_semantics {
            if let Justification::OperationSemantics(operation) = row.justification {
                semantics_ops.insert(operation);
            }
        } else {
            if let ProgramPoint::AfterOperation(operation) = row.available_from {
                pinned_ops.insert(operation);
            }
            if let Justification::OperationSemantics(operation) = row.justification {
                pinned_ops.insert(operation);
            }
        }
    }
    for (_, row) in tables.values.iter() {
        match row.origin {
            ValueOrigin::StorageContent {
                after: Some(operation),
                ..
            }
            | ValueOrigin::StorageCase {
                after: Some(operation),
                ..
            } => {
                pinned_ops.insert(operation);
            }
            ValueOrigin::MachineParameter { .. }
            | ValueOrigin::MachineResult
            | ValueOrigin::BlockParameter { .. }
            | ValueOrigin::Operation(_)
            | ValueOrigin::StorageContent { .. }
            | ValueOrigin::StorageCase { .. } => {}
        }
    }
    HoistProtections {
        pinned_ops,
        semantics_ops,
    }
}

pub(super) fn natural_loops(machine: &TerminalMachine, graph: &crate::Graph) -> Vec<NaturalLoop> {
    let mut back_edges: Vec<(usize, BlockId)> = Vec::new();
    for block in &machine.blocks {
        let Ok(latch_dom) = graph.dominance_of(block.id) else {
            continue;
        };
        for target in block.terminator.successor_targets() {
            if let Ok(header_dom) = graph.dominance_of(target)
                && header_dom.dominates(latch_dom)
            {
                back_edges.push((block_index(target), block.id));
            }
        }
    }
    if back_edges.is_empty() {
        return Vec::new();
    }
    if back_edges.len() > 1 && !back_edges.is_sorted_by_key(|&(header_slot, _)| header_slot) {
        back_edges.sort_by_key(|&(header_slot, _)| header_slot);
    }

    let mut loops = Vec::new();
    let mut run_start = 0usize;
    while run_start < back_edges.len() {
        let header_slot = back_edges[run_start].0;
        let mut run_end = run_start + 1;
        while run_end < back_edges.len() && back_edges[run_end].0 == header_slot {
            run_end += 1;
        }
        let latches = &back_edges[run_start..run_end];
        run_start = run_end;
        let header = machine.blocks[header_slot].id;
        if header == machine.entry {
            continue;
        }
        let Ok(header_dom) = graph.dominance_of(header) else {
            continue;
        };
        let mut blocks = IdSet::default();
        blocks.insert(header);
        let mut worklist = Vec::new();
        for &(_, latch) in latches {
            if blocks.insert(latch) {
                worklist.push(latch);
            }
        }
        while let Some(current) = worklist.pop() {
            let Ok(preds) = graph.predecessors(current) else {
                continue;
            };
            for &pred in preds {
                if blocks.insert(pred) {
                    worklist.push(pred);
                }
            }
        }
        let reducible = machine.blocks.iter().all(|block| {
            !blocks.contains(block.id)
                || graph
                    .dominance_of(block.id)
                    .is_ok_and(|dom| header_dom.dominates(dom))
        });
        if !reducible {
            continue;
        }
        let Ok(header_preds) = graph.predecessors(header) else {
            continue;
        };
        let mut outside_preheader: Option<BlockId> = None;
        let mut unique_preheader = true;
        for &pred in header_preds {
            if blocks.contains(pred) {
                continue;
            }
            match outside_preheader {
                None => outside_preheader = Some(pred),
                Some(existing) if existing == pred => {}
                Some(_) => {
                    unique_preheader = false;
                    break;
                }
            }
        }
        let Some(preheader) = outside_preheader.filter(|_| unique_preheader) else {
            continue;
        };
        if !graph
            .dominance_of(preheader)
            .is_ok_and(|pred_dom| pred_dom.dominates(header_dom))
        {
            continue;
        }
        loops.push(NaturalLoop {
            header,
            preheader,
            header_depth: header_dom.depth(),
            blocks,
        });
    }

    if loops.len() > 1
        && !loops.is_sorted_by_key(|natural_loop| {
            (Reverse(natural_loop.header_depth), natural_loop.header)
        })
    {
        loops.sort_unstable_by_key(|natural_loop| {
            (Reverse(natural_loop.header_depth), natural_loop.header)
        });
    }
    loops
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ParamSource {
    Unseen,
    Outside(ValueId),
    Varying,
}

impl ParamSource {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unseen, value) | (value, Self::Unseen) => value,
            (Self::Outside(left), Self::Outside(right)) if left == right => Self::Outside(left),
            _ => Self::Varying,
        }
    }
}

// Flat CSR table of scalar arguments arriving at each block across all predecessor edges.
pub(super) struct FlatIncomingArgs {
    block_arrival_offsets: std::sync::Arc<[usize]>, // Length `block_count + 1`; slices into `arrival_arg_spans`.
    arrival_arg_spans: std::sync::Arc<[(usize, usize)]>, // Half-open `(start, end)` ranges into `arg_values`.
    arg_values: std::sync::Arc<[ValueId]>, // Concatenated scalar argument lists for every incoming edge.
}

impl FlatIncomingArgs {
    fn from_machine(machine: &TerminalMachine) -> Self {
        let block_count = machine.blocks.len();
        let mut arrival_counts = vec![0usize; block_count];
        let mut raw_arrivals: Vec<(usize, usize, usize)> = Vec::new();
        let mut arg_values: Vec<ValueId> = Vec::new();
        let mut seen_targets = IdSet::default();
        for block in &machine.blocks {
            seen_targets.clear();
            for target in block.terminator.successor_targets() {
                if !seen_targets.insert(target) {
                    continue;
                }
                let target_slot = block_index(target);
                if machine.blocks[target_slot].parameters.is_empty() {
                    continue;
                }
                for arguments in block.terminator.scalar_arguments_to(target) {
                    let arg_start = arg_values.len();
                    arg_values.extend_from_slice(arguments);
                    arrival_counts[target_slot] += 1;
                    raw_arrivals.push((target_slot, arg_start, arg_values.len()));
                }
            }
        }
        let mut block_arrival_offsets = Vec::with_capacity(block_count + 1);
        let mut total_arrivals = 0usize;
        block_arrival_offsets.push(0);
        for &count in &arrival_counts {
            total_arrivals += count;
            block_arrival_offsets.push(total_arrivals);
        }
        let mut arrival_arg_spans = vec![(0usize, 0usize); total_arrivals];
        arrival_counts.copy_from_slice(&block_arrival_offsets[..block_count]);
        for (target_slot, arg_start, arg_end) in raw_arrivals {
            let cursor = arrival_counts[target_slot];
            arrival_arg_spans[cursor] = (arg_start, arg_end);
            arrival_counts[target_slot] = cursor + 1;
        }
        Self {
            block_arrival_offsets: std::sync::Arc::from(block_arrival_offsets),
            arrival_arg_spans: std::sync::Arc::from(arrival_arg_spans),
            arg_values: std::sync::Arc::from(arg_values),
        }
    }

    fn arrival_count(&self, block_slot: usize) -> usize {
        self.block_arrival_offsets[block_slot + 1] - self.block_arrival_offsets[block_slot]
    }

    fn arrivals(&self, block_slot: usize) -> impl Iterator<Item = &[ValueId]> {
        let start = self.block_arrival_offsets[block_slot];
        let end = self.block_arrival_offsets[block_slot + 1];
        self.arrival_arg_spans[start..end]
            .iter()
            .map(|&(arg_start, arg_end)| &self.arg_values[arg_start..arg_end])
    }
}

pub(super) fn solve_loop_param_sources_worklist(
    parameter_states: &mut [ParamSource],
    dep_edges: &mut Vec<(usize, usize)>,
) {
    let parameter_count = parameter_states.len();
    if parameter_count == 0 || dep_edges.is_empty() {
        return;
    }
    dep_edges.sort_unstable();
    dep_edges.dedup();
    let mut offsets = vec![0usize; parameter_count + 1];
    for &(source_param, _) in dep_edges.iter() {
        offsets[source_param + 1] += 1;
    }
    for parameter_index in 0..parameter_count {
        offsets[parameter_index + 1] += offsets[parameter_index];
    }
    let targets: Vec<usize> = dep_edges
        .iter()
        .map(|&(_, target_param)| target_param)
        .collect();

    let mut in_worklist = vec![false; parameter_count];
    let mut worklist = Vec::with_capacity(parameter_count);
    for (parameter_index, &state) in parameter_states.iter().enumerate() {
        if state != ParamSource::Unseen {
            in_worklist[parameter_index] = true;
            worklist.push(parameter_index);
        }
    }
    while let Some(source_param) = worklist.pop() {
        in_worklist[source_param] = false;
        let source_state = parameter_states[source_param];
        let start = offsets[source_param];
        let end = offsets[source_param + 1];
        for &target_param in &targets[start..end] {
            let next = parameter_states[target_param].join(source_state);
            if next != parameter_states[target_param] {
                parameter_states[target_param] = next;
                if !in_worklist[target_param] {
                    in_worklist[target_param] = true;
                    worklist.push(target_param);
                }
            }
        }
    }
}

/// Resolve loop-local block parameters that always carry the same outside
/// dominating value on every arrival into and within `natural_loop`.
pub(super) fn loop_invariant_block_parameters(
    machine: &TerminalMachine,
    tables: &MachineTables,
    graph: &crate::Graph,
    natural_loop: &NaturalLoop,
    incoming_arguments: &FlatIncomingArgs,
    outside_invariant: &IdSet<ValueId>,
    value_types: &IdTable<ValueId, Option<QualifiedScalarType>>,
) -> (IdTable<ValueId, Option<ValueId>>, bool) {
    let mut parameter_slot_by_id: IdTable<ValueId, Option<usize>> =
        runtime_value_table(machine, tables, None);
    let mut parameter_entries: Vec<(BlockId, usize, ValueId, QualifiedScalarType)> = Vec::new();
    for block in &machine.blocks {
        if !natural_loop.blocks.contains(block.id) || block.parameters.is_empty() {
            continue;
        }
        for (position, formal) in block.parameters.iter().enumerate() {
            let parameter_index = parameter_entries.len();
            if let Some(slot) = parameter_slot_by_id.get_mut(formal.id) {
                *slot = Some(parameter_index);
                parameter_entries.push((block.id, position, formal.id, formal.value_type()));
            }
        }
    }
    let mut resolved: IdTable<ValueId, Option<ValueId>> =
        runtime_value_table(machine, tables, None);
    if parameter_entries.is_empty() {
        return (resolved, false);
    }

    let mut param_states = vec![ParamSource::Unseen; parameter_entries.len()];
    let mut dep_edges: Vec<(usize, usize)> = Vec::new();
    for (parameter_index, &(block_id, position, formal_id, _)) in
        parameter_entries.iter().enumerate()
    {
        let block_slot = block_index(block_id);
        let arrival_count = incoming_arguments.arrival_count(block_slot);
        let expected_preds = graph
            .predecessors(block_id)
            .map(|predecessors| predecessors.len())
            .unwrap_or(0);
        let complete_arrivals = arrival_count > 0 && arrival_count == expected_preds;
        if !complete_arrivals {
            param_states[parameter_index] = ParamSource::Varying;
            continue;
        }
        let mut base = ParamSource::Unseen;
        for arguments in incoming_arguments.arrivals(block_slot) {
            let Some(&arg) = arguments.get(position) else {
                base = ParamSource::Varying;
                break;
            };
            if arg == formal_id {
                continue;
            }
            if outside_invariant.contains(arg) {
                base = base.join(ParamSource::Outside(arg));
                if base == ParamSource::Varying {
                    break;
                }
            } else if let Some(dep_param) = parameter_slot_by_id.get(arg).copied().flatten() {
                dep_edges.push((dep_param, parameter_index));
            } else {
                base = ParamSource::Varying;
                break;
            }
        }
        param_states[parameter_index] = base;
    }

    solve_loop_param_sources_worklist(&mut param_states, &mut dep_edges);

    let mut has_resolved = false;
    for (parameter_index, &(_, _, formal_id, formal_type)) in parameter_entries.iter().enumerate() {
        if let ParamSource::Outside(source) = param_states[parameter_index]
            && value_types.get(source).copied().flatten() == Some(formal_type)
            && let Some(slot) = resolved.get_mut(formal_id)
        {
            *slot = Some(source);
            has_resolved = true;
        }
    }
    (resolved, has_resolved)
}

/// Hoists pure, non-trapping, check-free loop-invariant scalar ops to the
/// loop's unique preheader; bare constants stay unless used by a hoisted op.
pub(super) fn hoist_loop_invariant_scalars_lazy(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    protected_cache: &mut LazyProtectedValues<'_>,
    snapshot: &mut LazyMachineSnapshot,
) {
    if machine.blocks.len() < 2 {
        return;
    }
    let Ok(graph) = crate::Graph::new(machine.id, machine, tables) else {
        return;
    };
    let loops = natural_loops(machine, &graph);
    if loops.is_empty() {
        return;
    }
    let Ok(rpo) = graph.reverse_postorder() else {
        return;
    };
    let protected_vals = protected_cache.get(machine, tables);
    let protections = hoist_protections(tables);

    let mut value_defs: IdTable<ValueId, Option<ScalarDefSite>> =
        runtime_value_table(machine, tables, None);
    let mut value_types: IdTable<ValueId, Option<QualifiedScalarType>> =
        runtime_value_table(machine, tables, None);
    for parameter in &machine.parameters {
        if let Some(slot) = value_defs.get_mut(parameter.id) {
            *slot = Some(ScalarDefSite::MachineEntry);
        }
        if let Some(slot) = value_types.get_mut(parameter.id) {
            *slot = Some(parameter.value_type());
        }
    }
    for block in &machine.blocks {
        for parameter in &block.parameters {
            if let Some(slot) = value_defs.get_mut(parameter.id) {
                *slot = Some(ScalarDefSite::Block(block.id));
            }
            if let Some(slot) = value_types.get_mut(parameter.id) {
                *slot = Some(parameter.value_type());
            }
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar() {
                if let Some(slot) = value_defs.get_mut(result.id) {
                    *slot = Some(ScalarDefSite::Block(block.id));
                }
                if let Some(slot) = value_types.get_mut(result.id) {
                    *slot = Some(result.value_type());
                }
            }
        }
    }

    let incoming_arguments = FlatIncomingArgs::from_machine(machine);

    for natural_loop in loops {
        let preheader = natural_loop.preheader;
        let Ok(preheader_dom) = graph.dominance_of(preheader) else {
            continue;
        };
        let mut outside_invariant = IdSet::default();
        for (value_id, def_site) in value_defs.iter() {
            let dominates_preheader = match *def_site {
                Some(ScalarDefSite::MachineEntry) => true,
                Some(ScalarDefSite::Block(def_block)) => {
                    !natural_loop.blocks.contains(def_block)
                        && graph
                            .dominance_of(def_block)
                            .is_ok_and(|dom| dom.dominates(preheader_dom))
                }
                None => false,
            };
            if dominates_preheader {
                outside_invariant.insert(value_id);
            }
        }

        let (parameter_aliases, has_param_aliases) = loop_invariant_block_parameters(
            machine,
            tables,
            &graph,
            &natural_loop,
            &incoming_arguments,
            &outside_invariant,
            &value_types,
        );
        let mut invariant_values = outside_invariant;
        if has_param_aliases {
            for (formal, alias) in parameter_aliases.iter() {
                if alias.is_some() {
                    invariant_values.insert(formal);
                }
            }
        }

        let loop_rpo: Vec<BlockId> = rpo
            .iter()
            .copied()
            .filter(|&block_id| natural_loop.blocks.contains(block_id))
            .collect();
        let mut invariant_ops = IdSet::default();
        let mut candidates: Vec<(BlockId, OperationId, ValueId, bool, [Option<ValueId>; 2])> =
            Vec::new();
        let mut pending_ops: Vec<(
            BlockId,
            OperationId,
            ValueId,
            bool,
            [Option<ValueId>; 2],
            u8,
        )> = Vec::new();
        let mut waiting_edges: Vec<(ValueId, usize)> = Vec::new();
        let mut ready_values: std::collections::VecDeque<ValueId> =
            std::collections::VecDeque::new();

        for &block_id in &loop_rpo {
            let block = &machine.blocks[block_index(block_id)];
            for operation in &block.operations {
                if invariant_ops.contains(operation.id)
                    || protections.pinned_ops.contains(operation.id)
                    || operation.static_reach_binding.is_some()
                    || operation.required_contract.is_some()
                    || operation.suspension_crossing.is_some()
                {
                    continue;
                }
                let Some(result) = operation.result.scalar() else {
                    continue;
                };
                let Some((is_constant, operands)) = hoistable_pure_scalar_operands(&operation.kind)
                else {
                    continue;
                };
                let rewrites_operand = has_param_aliases
                    && operands
                        .into_iter()
                        .flatten()
                        .any(|operand| parameter_aliases.get(operand).copied().flatten().is_some());
                let is_comparison_or_boolean = matches!(
                    operation.kind,
                    OperationKind::BooleanNot { .. }
                        | OperationKind::BooleanEqual { .. }
                        | OperationKind::IntegerEqual { .. }
                        | OperationKind::IntegerLessThan { .. }
                        | OperationKind::IntegerLessOrEqual { .. }
                );
                if rewrites_operand
                    && (is_comparison_or_boolean
                        || protected_vals.contains(result.id)
                        || protections.semantics_ops.contains(operation.id))
                {
                    continue;
                }
                let mut missing = [None; 2];
                let mut missing_count = 0u8;
                for operand in operands.into_iter().flatten() {
                    if !invariant_values.contains(operand)
                        && !missing[..missing_count as usize].contains(&Some(operand))
                    {
                        missing[missing_count as usize] = Some(operand);
                        missing_count += 1;
                    }
                }
                if missing_count == 0 {
                    invariant_ops.insert(operation.id);
                    invariant_values.insert(result.id);
                    candidates.push((block_id, operation.id, result.id, is_constant, operands));
                    ready_values.push_back(result.id);
                } else {
                    let pending_index = pending_ops.len();
                    pending_ops.push((
                        block_id,
                        operation.id,
                        result.id,
                        is_constant,
                        operands,
                        missing_count,
                    ));
                    for operand in missing.into_iter().flatten() {
                        waiting_edges.push((operand, pending_index));
                    }
                }
            }
        }
        if !pending_ops.is_empty() && !ready_values.is_empty() {
            waiting_edges.sort_unstable();
            while let Some(ready_value) = ready_values.pop_front() {
                let mut edge_index =
                    waiting_edges.partition_point(|&(operand, _)| operand < ready_value);
                while edge_index < waiting_edges.len() && waiting_edges[edge_index].0 == ready_value
                {
                    let pending_index = waiting_edges[edge_index].1;
                    edge_index += 1;
                    let entry = &mut pending_ops[pending_index];
                    if entry.5 > 0 {
                        entry.5 -= 1;
                        if entry.5 == 0 {
                            let (block_id, op_id, result_id, is_constant, operands, _) = *entry;
                            if invariant_ops.insert(op_id) {
                                invariant_values.insert(result_id);
                                candidates.push((
                                    block_id,
                                    op_id,
                                    result_id,
                                    is_constant,
                                    operands,
                                ));
                                ready_values.push_back(result_id);
                            }
                        }
                    }
                }
            }
        }

        let mut needed_constants = IdSet::default();
        let mut hoist_ids = IdSet::default();
        let mut hoist_order = Vec::new();
        for &(block_id, op_id, result_id, is_constant, operands) in candidates.iter().rev() {
            if !is_constant || needed_constants.contains(result_id) {
                hoist_ids.insert(op_id);
                hoist_order.push((block_id, op_id, result_id));
                for operand in operands.into_iter().flatten() {
                    needed_constants.insert(operand);
                }
            }
        }
        if hoist_order.is_empty() {
            continue;
        }
        hoist_order.reverse();
        snapshot.ensure_machine(machine);

        let mut extracted: Vec<Option<terminal_psi::Operation>> =
            vec![None; graph.operation_count()];
        for &block_id in &loop_rpo {
            let block = &mut machine.blocks[block_index(block_id)];
            let mut kept = Vec::with_capacity(block.operations.len());
            for operation in std::mem::take(&mut block.operations) {
                if hoist_ids.contains(operation.id) {
                    let slot =
                        usize::try_from(operation.id.get() - 1).expect("checked operation ordinal");
                    extracted[slot] = Some(operation);
                } else {
                    kept.push(operation);
                }
            }
            block.operations = kept.into();
        }

        let preheader_block = &mut machine.blocks[block_index(preheader)];
        for (_, op_id, result_id) in hoist_order {
            let slot = usize::try_from(op_id.get() - 1).expect("checked operation ordinal");
            if let Some(mut operation) = extracted[slot].take() {
                if has_param_aliases {
                    operation.kind.map_scalar_uses(&mut |id| {
                        parameter_aliases.get(id).copied().flatten().unwrap_or(id)
                    });
                }
                preheader_block.operations.push(operation);
                if let Some(slot) = value_defs.get_mut(result_id) {
                    *slot = Some(ScalarDefSite::Block(preheader));
                }
            }
        }
    }
}
