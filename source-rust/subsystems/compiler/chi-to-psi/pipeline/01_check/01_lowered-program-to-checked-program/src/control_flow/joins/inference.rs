// Join invariant inference, authored join admission, and settled join installation.
//
// Directory map (`inference/`):
// - `inference.rs`: entry points (`admit_authored`, `prepare`, `infer`,
//   `fit_inferred_predicate`), shared structs, and unit tests.
// - `forwarded_views.rs`: forwarded view root worklist, formal extent snapshots, and arrival helpers.
// - `monotone_bounds.rs`: `MonotoneInputBounds` discovery across join predecessors.
// - `recurrence_and_arguments.rs`: recurrence input invariants and argument literal-bound lookup.
// - `arrival_goals.rs`: pure-scalar checks and `arrival_goal` / `arrival_goal_reusing` builders.

// Prepares declared and inferred join predicates, computes view-root and monotone input bounds, and forms arrival goals.

use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, ObligationId, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};
use terminal_check_tables::{Checked, Construct, MachineTables, ProgramPoint, RefusalReason};
use terminal_psi::{ScalarBlockInvariant, TerminalMachine};

use super::description::{DominanceRowIndex, describe};
use super::scope::{arrival, connective, joined_predicate_with_arm_map, predicate_row, rename};
use super::{BlockPredicates, JoinPlan};
use crate::arrivals::{self, block};
use crate::graph::Graph;
use crate::refusal;

/// Prepares declared and inferred block-entry predicates for both normal checking
/// and private-input inference; `check` verifies every arrival before downstream use.
pub(super) fn admit_authored<'a, 'proof>(
    lowered: &TerminalMachine,
    id: MachineId,
    tables: &mut MachineTables,
    graph: &Graph,
    invariants: &'proof [ScalarBlockInvariant],
    storage: &crate::places::Storage<'a>,
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    predicates: &mut BlockPredicates<'proof>,
) -> Checked<()> {
    super::scope::for_each_machine_invariant(invariants, id, |invariant| {
        arrivals::admit(id, lowered, tables, invariant, graph)?;
        let header = block(lowered, invariant.header).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Block(invariant.header),
                "block predicate has no header",
            )
        })?;
        let arguments = header
            .structural_parameters
            .iter()
            .map(|formal| terminal_psi::StructuralArgument::whole(formal.place, formal.access))
            .collect::<Vec<_>>();
        let premises = crate::storage_conjuncts(
            &invariant.predicate,
            &mut storage.at_join(
                references,
                tables,
                &header.structural_parameters,
                &arguments,
                &[],
                ProgramPoint::BlockEntry(header.id),
                Construct::Block(header.id),
            )?,
            |_| None,
        )
        .map_err(|error| error.refusal(id, Construct::Block(header.id)))?;
        let predicate = tables.propositions.intern(connective(premises, true));
        predicates.append(tables, invariant.header, predicate);
        predicates.record_required(invariant.header, predicate);
        predicates.record_authored(invariant);
        Ok(())
    })
}

/// Prepares declared and inferred block-entry predicates for both normal checking
/// and private-input inference; `check` verifies every arrival before downstream use.
/// Returns the warm `KnowledgeIndex` built during inference when no later row
/// invalidated it, so `check` avoids rebuilding the exact same index immediately.
pub(super) fn prepare<'a, 'proof>(
    plan: &JoinPlan,
    lowered: &TerminalMachine,
    id: MachineId,
    tables: &mut MachineTables,
    graph: &Graph,
    context: &PropositionContext,
    invariants: &'proof [ScalarBlockInvariant],
    storage: &crate::places::Storage<'a>,
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    _allow_nested_parallel: bool,
    activity: &mut crate::ProofSearchActivity,
    predicates: &mut BlockPredicates<'proof>,
) -> Checked<Option<crate::KnowledgeIndex>> {
    admit_authored(
        lowered, id, tables, graph, invariants, storage, references, predicates,
    )?;
    infer(
        plan, lowered, id, tables, graph, context, storage, references, activity, predicates, None,
    )
}

// Keep the operand match exhaustive alongside OperationKind::map_scalar_uses.
fn visit_scalar_uses(kind: &terminal_psi::OperationKind, visit: &mut impl FnMut(ValueId)) {
    use terminal_psi::{ElementViewRegion, OperationKind as Kind, StructuralStorageUse};
    kind.visit_storage_uses_with_arguments(
        |_| true,
        |storage, _| {
            let path = match storage {
                StructuralStorageUse::Projection(projection) => projection.path,
                StructuralStorageUse::Element { descriptor, .. } => descriptor.path,
                StructuralStorageUse::Place(_)
                | StructuralStorageUse::Canonical { .. }
                | StructuralStorageUse::ObservedField { .. }
                | StructuralStorageUse::Type(_) => return,
            };
            for segment in path {
                if let Some((index, _)) = segment.runtime_index() {
                    visit(index);
                }
            }
        },
    );
    match kind {
        Kind::EstablishNativeCodeLayout { .. }
        | Kind::MachineAddress { .. }
        | Kind::ReleaseActivationClaim { .. }
        | Kind::MergeActivationClaim { .. }
        | Kind::PackedIntegerUnary { .. }
        | Kind::PackedIntegerBinary { .. }
        | Kind::PackedIntegerTernary { .. }
        | Kind::PackedFloatUnary { .. }
        | Kind::PackedFloatBinary { .. }
        | Kind::PackedFloatTernary { .. } => {}
        Kind::EstablishActivationClaim { committed, .. }
        | Kind::SplitActivationClaim {
            committed_at: committed,
            ..
        } => visit(*committed),
        Kind::BorrowAt {
            address,
            element_count,
        } => {
            visit(*address);
            if let Some(count) = element_count {
                visit(*count);
            }
        }
        Kind::EstablishReference {
            storage: Some(storage),
            ..
        } => {
            visit(storage.byte_offset);
            if let Some((end, _)) = &storage.window_end {
                visit(*end);
            }
        }
        Kind::EstablishReference { storage: None, .. }
        | Kind::UpgradeMutability { .. }
        | Kind::EstablishAccessReference { .. }
        | Kind::StorageAddress { .. }
        | Kind::StorageAlignment { .. }
        | Kind::FixedArrayLength { .. }
        | Kind::GlobalDescriptorTable { .. }
        | Kind::FxState { .. } => {}
        Kind::EstablishByteSequenceConcatenation { left, right, .. } => {
            visit(left.length());
            visit(right.length());
        }
        Kind::EstablishScalarArray { elements } => {
            for element in elements {
                visit(*element);
            }
        }
        Kind::EstablishScalarCase { fields, .. } => {
            for field in fields {
                visit(field.value);
            }
        }
        Kind::EstablishStructuralCase { fields, .. } | Kind::EstablishRecord { fields } => {
            for field in fields {
                if let terminal_psi::RecordFieldValue::Scalar { value, .. }
                | terminal_psi::RecordFieldValue::PendingScalar { value } = &field.value
                {
                    visit(*value);
                }
            }
        }
        Kind::EstablishPrimitiveLocal { value, .. }
        | Kind::WriteOnlyPrimitiveStore { value, .. }
        | Kind::StructuralScalarFieldStore { value, .. }
        | Kind::BooleanNot { operand: value }
        | Kind::IntegerBitwiseNot { operand: value }
        | Kind::IntegerBitOp { operand: value, .. }
        | Kind::IntegerWiden { operand: value }
        | Kind::IntegerExactCast { operand: value, .. }
        | Kind::ScalarRepresentationView { operand: value, .. } => visit(*value),
        Kind::StructuralByteSequenceFieldStore { length, .. }
        | Kind::ByteSequenceStore { length, .. } => {
            visit(*length);
        }
        Kind::StructuralByteSequenceFieldByteStore {
            index,
            value,
            length,
            ..
        }
        | Kind::ByteSequenceWrite {
            index,
            value,
            length,
            ..
        } => {
            visit(*index);
            visit(*value);
            visit(*length);
        }
        Kind::ByteSequenceRead { index, length, .. } => {
            visit(*index);
            visit(*length);
        }
        Kind::StructuralByteSequenceFieldRead { index, length, .. } => {
            visit(*index);
            visit(*length);
        }
        Kind::ByteSequencePredicate { operand, .. } => visit(operand.length()),
        Kind::ByteSequenceEqual { left, right } => {
            visit(left.length());
            visit(right.length());
        }
        Kind::EstablishElementView { region, .. }
        | Kind::EstablishMutableElementView { region, .. } => {
            if let ElementViewRegion::RepresentationBytes { start, end, .. } = region {
                visit(*start);
                visit(*end);
            } else if let ElementViewRegion::WholeRepresentation { source_length, .. } = region {
                visit(*source_length);
            }
        }
        Kind::ByteSequenceSubslice {
            start, end, length, ..
        }
        | Kind::ElementViewSubslice {
            start, end, length, ..
        } => {
            visit(*start);
            visit(*end);
            visit(*length);
        }
        Kind::ElementViewRead { index, length, .. } => {
            visit(*index);
            visit(*length);
        }
        Kind::ElementViewFixedArray { length, .. } => visit(*length),
        Kind::ElementViewWrite {
            index,
            value,
            length,
            ..
        } => {
            visit(*index);
            visit(*value);
            visit(*length);
        }
        Kind::BooleanEqual { left, right }
        | Kind::IeeeFloatCompare { left, right, .. }
        | Kind::IntegerEqual { left, right }
        | Kind::IntegerLessThan { left, right }
        | Kind::IntegerLessOrEqual { left, right }
        | Kind::IntegerBitwiseAnd { left, right }
        | Kind::IntegerBitwiseOr { left, right }
        | Kind::IntegerBitwiseXor { left, right }
        | Kind::WrappingIntegerAdd { left, right }
        | Kind::SaturatingIntegerAdd { left, right }
        | Kind::WrappingIntegerSubtract { left, right }
        | Kind::SaturatingIntegerSubtract { left, right }
        | Kind::WrappingIntegerMultiply { left, right }
        | Kind::SaturatingIntegerMultiply { left, right }
        | Kind::ExactIntegerAdd { left, right, .. }
        | Kind::ExactIntegerSubtract { left, right, .. }
        | Kind::ExactIntegerMultiply { left, right, .. }
        | Kind::ExactIntegerDivide { left, right, .. }
        | Kind::ExactIntegerRemainder { left, right, .. }
        | Kind::WrappingIntegerDivide { left, right, .. }
        | Kind::WrappingIntegerRemainder { left, right, .. }
        | Kind::SaturatingIntegerDivide { left, right, .. }
        | Kind::SaturatingIntegerRemainder { left, right, .. } => {
            visit(*left);
            visit(*right);
        }
        Kind::WrappingIntegerShiftLeft { value, count }
        | Kind::WrappingIntegerShiftRight { value, count }
        | Kind::ExactIntegerShiftLeft { value, count, .. }
        | Kind::ExactIntegerShiftRight { value, count, .. } => {
            visit(*value);
            visit(*count);
        }
        Kind::TrappingInteger { operation } => operation.operands().for_each(visit),
        Kind::FloatResultPolicy { policy } => policy.operands().for_each(visit),
        Kind::AtomicAccess { event, .. } => {
            let mut event = *event;
            event.map_operands(&mut |value| {
                visit(value);
                value
            });
        }
        Kind::ActivateTaskRegister { selector, .. }
        | Kind::ReloadSegmentDescriptors { selector, .. } => visit(*selector),
        Kind::ReadTaskRegister { .. } | Kind::ReadSegmentSelector { .. } => {}
        Kind::RegisterAccess { event, .. } => event.inputs().copied().for_each(visit),
        Kind::NearestIeeeFloatFusedMultiplyAdd {
            left,
            right,
            addend,
        } => {
            visit(*left);
            visit(*right);
            visit(*addend);
        }
        Kind::Call { arguments, .. }
        | Kind::CallUnit { arguments, .. }
        | Kind::CallStructuralScalar { arguments, .. }
        | Kind::CallStructuralWithScalarArguments { arguments, .. }
        | Kind::BoundaryCall { arguments, .. } => {
            for argument in arguments {
                visit(*argument);
            }
        }
        Kind::CallMachine {
            callee, arguments, ..
        } => {
            visit(*callee);
            for argument in arguments {
                visit(*argument);
            }
        }
        Kind::ScalarClassify { value } | Kind::ScalarDeclassify { value, .. } => {
            visit(*value);
        }
        Kind::ScalarSelect {
            condition,
            when_true,
            when_false,
        } => {
            visit(*condition);
            visit(*when_true);
            visit(*when_false);
        }
        Kind::SelectMachine { .. }
        | Kind::ReleaseReference { .. }
        | Kind::PrimitiveScalarRead { .. }
        | Kind::MoveStructuralField { .. }
        | Kind::MoveStructuralValue { .. }
        | Kind::ReclassifyStorage { .. }
        | Kind::DecomposeStructuralValue { .. }
        | Kind::TransformContent { .. }
        | Kind::StoreStructuralField { .. }
        | Kind::StructuralCaseMembership { .. }
        | Kind::StructuralLeafCopy { .. }
        | Kind::StructuralCaseLeafCopy { .. }
        | Kind::EstablishByteSequenceLiteral { .. }
        | Kind::ByteSequenceLength { .. }
        | Kind::ElementViewLength { .. }
        | Kind::StructuralByteSequenceFieldLength { .. }
        | Kind::StructuralByteViewFieldStore { .. }
        | Kind::EstablishTrivialAffineLocal { .. }
        | Kind::CallStructural { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence { .. }
        | Kind::IntegerConstant { .. }
        | Kind::ReadScalarApplication { .. }
        | Kind::BooleanConstant { .. }
        | Kind::CpuSupports { .. }
        | Kind::IeeeFloatConstant { .. }
        | Kind::EstablishStructuralArray { .. }
        | Kind::EstablishZeroedStructural { .. }
        | Kind::EstablishStructuralLocal { .. }
        | Kind::ScalarStructuralField { .. } => {}
    }
}

// Mark even intermediate uses, including values forwarded to other joins.
// Rank and erased obligations can consume values outside the runtime operand
// list, so leave speculation enabled when their demand is not explicit.
fn bound_consumers(
    lowered: &TerminalMachine,
    tables: &MachineTables,
) -> crate::places::InlineBitset {
    use terminal_check_tables::obligations::ObligationKind;
    let implicit = !tables.erased_field_terms.is_empty()
        || tables.obligations.iter().any(|(_, row)| {
            matches!(
                row.kind,
                ObligationKind::RankComparison { .. }
                    | ObligationKind::WellFoundedness { .. }
                    | ObligationKind::TheoremRequirement { .. }
                    | ObligationKind::RecordIndexCompatibility { .. }
                    | ObligationKind::IntegerWidthPositive { .. }
            )
        });
    if implicit {
        return crate::places::InlineBitset::all_ones(tables.values.len() + 1);
    }
    let mut used = crate::places::InlineBitset::new();
    let mut mark = |value: ValueId| {
        used.insert(value.get() as usize);
    };
    let return_demanded = !lowered.contract.ensures.is_empty()
        || tables.obligations.iter().any(|(_, row)| {
            matches!(
                row.kind,
                ObligationKind::NormalGuarantee { .. }
                    | ObligationKind::PublishedGuarantee { .. }
                    | ObligationKind::DataDomain { .. }
            )
        });
    for block in &lowered.blocks {
        if return_demanded || !matches!(block.terminator, terminal_psi::Terminator::Return { .. }) {
            block.terminator.visit_scalar_uses(&mut mark);
        }
        for operation in &block.operations {
            visit_scalar_uses(&operation.kind, &mut mark);
        }
    }
    for (_, row) in tables.knowledge.iter() {
        if let Some((inputs, true)) = tables.propositions.value_inputs(row.proposition) {
            for &value in inputs {
                mark(value);
            }
        } else if let Some(fact) = tables.propositions.get(row.proposition) {
            fact.visit_value_ids(&mut mark);
        }
    }
    used
}

/// Records inferred scalar join predicates as `BlockInvariant` knowledge at block
/// entries. `check` verifies arrivals first; declared predicates keep their scope.
pub(super) fn infer<'a>(
    plan: &JoinPlan,
    lowered: &TerminalMachine,
    id: MachineId,
    tables: &mut MachineTables,
    graph: &Graph,
    context: &PropositionContext,
    storage: &crate::places::Storage<'a>,
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    activity: &mut crate::ProofSearchActivity,
    predicates: &mut BlockPredicates<'_>,
    repair: Option<&crate::places::InlineBitset>,
) -> Checked<Option<crate::KnowledgeIndex>> {
    let mut dom_index: Option<DominanceRowIndex> = None;
    let mut order_trial = None;
    let mut cached_knowledge: Option<crate::KnowledgeIndex> = None;
    let mut dirty_blocks: Vec<BlockId> = Vec::new();
    let mut dominating_rows = Vec::new();
    let mut reaching_pool = crate::places::ReachingPool::default();
    let view_roots = ForwardedViewRoots::compute(storage.module(), lowered);
    let monotone_inputs = MonotoneInputBounds::compute(lowered, tables, graph, &view_roots)?;
    let mut demand = None;
    for candidate in &plan.candidates {
        if repair.is_some_and(|blocks| !blocks.contains(candidate.position)) {
            continue;
        }
        let join = &lowered.blocks[candidate.position];
        let snapshots = &plan.snapshots[candidate.snapshots.clone()];
        let byte_predicates = storage.byte_arrival_predicates(join)?;
        let indexed_inputs = if candidate.cyclic && candidate.all_arrivals_bound {
            storage.indexed_input_candidates(join.id, tables)?
        } else {
            Vec::new()
        };
        let view_extents = if candidate.all_arrivals_bound {
            view_roots.extents_for(lowered, tables, join, snapshots)
        } else {
            Vec::new()
        };
        let monotone_bounds = if candidate.all_arrivals_bound {
            monotone_inputs.bounds_for(join)
        } else {
            Vec::new()
        };
        if join.parameters.is_empty()
            && snapshots.is_empty()
            && byte_predicates.is_empty()
            && indexed_inputs.is_empty()
            && view_extents.is_empty()
            && monotone_bounds.is_empty()
        {
            continue;
        }
        let declared = predicates.row(join.id);
        let declared_is_truth = declared
            .and_then(|row| tables.knowledge.get(row))
            .is_some_and(|row| row.proposition == predicates.truth);
        let dominating_facts = (declared.is_none() || !candidate.cyclic).then_some(graph);
        // Single-arrival qualification edges (declaring Truth) still bind supplied values
        // inside outer loops without copying dominating facts across declared loop states.
        let binding_scope = dominating_facts
            .or_else(|| (declared_is_truth && candidate.edges.len() == 1).then_some(graph));
        let skip = candidate.skip;
        let has_int_parameters = !skip
            && join
                .parameters
                .iter()
                .any(|parameter| matches!(parameter.scalar_type, ScalarType::Integer(_)));
        let incoming = &plan.incoming[candidate.edges.clone()];
        // Top-of-join reads whose place differs across arrivals have no equation of their own;
        // each arrival binds what the read sees, just like a block parameter.
        let mut entry_reads = Vec::new();
        if !skip && !candidate.cyclic && incoming.len() >= 2 {
            for read in storage.entry_reads(join)? {
                if storage
                    .read_equation(references, tables, &join.operations[read.position])?
                    .is_none()
                {
                    entry_reads.push(read);
                }
            }
        }
        let entry_read_values: Vec<ValueId> = entry_reads.iter().map(|read| read.value).collect();
        if !skip && !incoming.is_empty() && dom_index.is_none() {
            dom_index = Some(DominanceRowIndex::new(graph, tables)?);
        }
        let used = if has_int_parameters && !candidate.cyclic {
            Some(&*demand.get_or_insert_with(|| bound_consumers(lowered, tables)))
        } else {
            None
        };
        // A single-predecessor non-scope-resetting block is strictly dominated
        // by its sole incoming edge: `describe` binds each parameter directly
        // to its dominating argument (`param == arg`), so every fact and
        // definition on `arg` already dominates the destination without
        // re-proving literal bounds per coercion/continuation edge.
        let need_knowledge = !skip
            && has_int_parameters
            && (incoming.len() > 1 || (incoming.len() == 1 && dominating_facts.is_none()))
            && join.parameters.iter().any(|parameter| {
                matches!(parameter.scalar_type, ScalarType::Integer(_))
                    && !used.is_some_and(|values| !values.contains(parameter.id.get() as usize))
            });
        if need_knowledge {
            let needs_rebuild = cached_knowledge.is_none()
                || (!dirty_blocks.is_empty()
                    && incoming.iter().any(|&(edge, _)| {
                        dirty_blocks.iter().any(|&dirty| {
                            graph.dominates(
                                ProgramPoint::BlockEntry(dirty),
                                ProgramPoint::Edge(edge),
                            ) != Ok(false)
                        })
                    }));
            if needs_rebuild {
                cached_knowledge = Some(match cached_knowledge.take() {
                    Some(existing) => {
                        crate::KnowledgeIndex::rebuild_reusing(Some(existing), graph, tables)?
                    }
                    None => {
                        crate::KnowledgeIndex::checkout_from(&mut activity.scratch, graph, tables)?
                    }
                });
                dirty_blocks.clear();
            }
        }
        let mut disjuncts = Vec::new();
        let mut reachable_bounds: Vec<
            Vec<(
                usize,
                Option<semantic_vocabulary::IntegerValue>,
                Option<semantic_vocabulary::IntegerValue>,
            )>,
        > = Vec::new();
        // Snapshot reads use mutable descriptor analysis in edge order.
        let mut prepare_edge = |edge: EdgeId, source: usize| {
            let (_, arguments) = arrival(&lowered.blocks[source].terminator, edge)
                .expect("the prepared arrival belongs to this body");
            let at_edge = ProgramPoint::Edge(edge);
            // Even when a later backedge or dispatch drops the predicate, still validate
            // snapshot arrivals without building unused disjuncts.
            let mut snapshot_bindings = Vec::new();
            if !snapshots.is_empty() || !entry_reads.is_empty() {
                let concerns = Construct::Edge(edge);
                let (target, _, structural) = storage.arrival(edge, concerns)?;
                if target != join.id || arguments.len() != join.parameters.len() {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "a snapshot arrival differs from its destination telescope",
                    ));
                }
                let renaming = join
                    .parameters
                    .iter()
                    .zip(arguments)
                    .map(|(formal, actual)| (formal.id, *actual))
                    .collect::<Vec<_>>();
                let mut inputs = storage
                    .at_join(
                        references,
                        tables,
                        &join.structural_parameters,
                        structural,
                        &renaming,
                        at_edge,
                        concerns,
                    )?
                    .with_reaching_pool(&mut reaching_pool);
                for &(value, scalar_type) in snapshots {
                    match crate::Bindings::value(&mut inputs, value, scalar_type) {
                        Ok(actual) => {
                            if !skip {
                                snapshot_bindings.push(Proposition::Equal(
                                    ScalarTerm::value(value, scalar_type),
                                    actual,
                                ));
                            }
                        }
                        Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {}
                        Err(crate::Unbound::Refused(refused)) => return Err(refused),
                    }
                }
                // Edge cleanup can write after the edge point, invalidating entry-read bindings.
                if !storage.edge_cleanup_writes(edge) {
                    for read in &entry_reads {
                        match inputs.entry_read(read) {
                            Ok(actual) => snapshot_bindings.push(Proposition::Equal(
                                ScalarTerm::value(read.value, read.scalar_type),
                                actual,
                            )),
                            Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {}
                            Err(crate::Unbound::Refused(refused)) => return Err(refused),
                        }
                    }
                }
            }
            Ok((arguments, snapshot_bindings))
        };
        for &(edge, source) in incoming {
            let (arguments, snapshot_bindings) = prepare_edge(edge, source)?;
            if skip {
                continue;
            }
            let at_edge = ProgramPoint::Edge(edge);
            let index = dom_index
                .as_mut()
                .expect("non-skipped incoming edges have a dominance index");
            index.prepare_rows(graph, tables, id, at_edge, join.id, &mut dominating_rows)?;
            let bounds = cached_knowledge
                .as_mut()
                .filter(|_| need_knowledge)
                .map_or_else(Vec::new, |knowledge| {
                    argument_bounds(
                        lowered,
                        id,
                        tables,
                        graph,
                        knowledge,
                        context,
                        join,
                        edge,
                        at_edge,
                        arguments,
                        used,
                        &dominating_rows,
                        activity,
                    )
                });
            let edge_intervals = extract_parameter_intervals(join, &bounds);
            let description = describe(
                lowered,
                id,
                tables,
                graph,
                index,
                &dominating_rows,
                context,
                join,
                dominating_facts,
                binding_scope,
                arguments,
                snapshot_bindings,
                &entry_read_values,
                bounds,
                &mut activity.scratch.worker().join_description,
            )?;
            if description != Proposition::Falsehood {
                reachable_bounds.push(edge_intervals);
            }
            disjuncts.push(description);
        }
        let mut edge_arms: Vec<Option<u32>> = Vec::new();
        let shared_literal_bounds = common_parameter_literal_bounds(join, &reachable_bounds);
        let predicate = if skip || disjuncts.is_empty() {
            let recurrence = candidate
                .recurrence
                .then(|| recurrence_input_invariant(lowered, join, &mut order_trial))
                .flatten();
            if recurrence.is_none()
                && view_extents.is_empty()
                && monotone_bounds.is_empty()
                && indexed_inputs.is_empty()
            {
                continue;
            }
            connective(
                recurrence
                    .into_iter()
                    .chain(indexed_inputs)
                    .chain(view_extents)
                    .chain(monotone_bounds)
                    .collect(),
                true,
            )
        } else {
            let (joined, arms) = joined_predicate_with_arm_map(disjuncts);
            edge_arms = arms;
            // Append byte predicates, forwarded view lengths, monotone input
            // bounds, and common parameter literal intervals as destination
            // conclusions checked on each arrival.
            connective(
                std::iter::once(joined)
                    .chain(byte_predicates)
                    .chain(indexed_inputs)
                    .chain(view_extents)
                    .chain(monotone_bounds)
                    .chain(shared_literal_bounds)
                    .collect(),
                true,
            )
        };
        if predicate != Proposition::Truth {
            if let Some(row) = declared {
                let previous = tables
                    .knowledge
                    .get(row)
                    .map(|row| row.proposition)
                    .and_then(|proposition| tables.propositions.get(proposition))
                    .ok_or_else(|| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            id,
                            Construct::Block(join.id),
                            "a declared block predicate has no proposition",
                        )
                    })?;
                let fitted = fit_inferred_predicate(Some(&previous), predicate.clone());
                if fitted != Proposition::Truth {
                    if edge_arms.len() == incoming.len() && preserves_arm_order(&predicate, &fitted)
                    {
                        for (&(edge, _), arm_opt) in incoming.iter().zip(&edge_arms) {
                            if let Some(arm_idx) = *arm_opt {
                                predicates.record_edge_arm_hint(edge, join.id, arm_idx);
                            }
                        }
                    }
                    let strengthened = connective(vec![previous, fitted], true);
                    let id = tables.propositions.intern(strengthened);
                    tables
                        .knowledge
                        .get_mut(row)
                        .expect("read the knowledge row above")
                        .proposition = id;
                    dirty_blocks.push(join.id);
                }
            } else {
                let fitted = fit_inferred_predicate(None, predicate.clone());
                if fitted != Proposition::Truth {
                    if edge_arms.len() == incoming.len() && preserves_arm_order(&predicate, &fitted)
                    {
                        for (&(edge, _), arm_opt) in incoming.iter().zip(&edge_arms) {
                            if let Some(arm_idx) = *arm_opt {
                                predicates.record_edge_arm_hint(edge, join.id, arm_idx);
                            }
                        }
                    }
                    let predicate = tables.propositions.intern(fitted);
                    let row = predicates.append(tables, join.id, predicate);
                    let pushed = if dirty_blocks.is_empty()
                        && let Some(index) = &mut cached_knowledge
                    {
                        index.try_push_block_entry_row(graph, tables, join.id, row)?
                    } else {
                        false
                    };
                    if !pushed {
                        dirty_blocks.push(join.id);
                    }
                    if let Some(index) = &mut dom_index {
                        index.push_block_entry(join.id, row);
                    }
                }
            }
        }
    }
    // Finish ordinary inference before trying result bounds. They must
    // neither affect other candidates nor displace existing facts.
    if let Some((head, bounds)) = order_trial
        && predicates.try_recurrence_bounds(tables, head, bounds)
    {
        dirty_blocks.push(head);
    }
    predicates.finalize_edge_arm_hints();
    Ok(if dirty_blocks.is_empty() {
        cached_knowledge
    } else {
        if let Some(index) = cached_knowledge {
            activity.scratch.return_knowledge(index);
        }
        None
    })
}

/// Extracts per-parameter `(lower, upper)` integer literal bounds emitted by
/// `argument_bounds` on one incoming edge of `join`.
fn extract_parameter_intervals(
    join: &terminal_psi::Block,
    bounds: &[Proposition],
) -> Vec<(
    usize,
    Option<semantic_vocabulary::IntegerValue>,
    Option<semantic_vocabulary::IntegerValue>,
)> {
    if bounds.is_empty() {
        return Vec::new();
    }
    let mut intervals = Vec::new();
    for (param_index, parameter) in join.parameters.iter().enumerate() {
        if !matches!(parameter.scalar_type, ScalarType::Integer(_)) {
            continue;
        }
        let mut lower = None;
        let mut upper = None;
        for bound in bounds {
            if let Proposition::LessOrEqual(left, right) = bound {
                if let (ScalarTerm::Integer { value, .. }, ScalarTerm::Value { id, .. }) =
                    (left, right)
                    && *id == parameter.id
                {
                    lower = Some(*value);
                } else if let (ScalarTerm::Value { id, .. }, ScalarTerm::Integer { value, .. }) =
                    (left, right)
                    && *id == parameter.id
                {
                    upper = Some(*value);
                }
            }
        }
        if lower.is_some() || upper.is_some() {
            intervals.push((param_index, lower, upper));
        }
    }
    intervals
}

/// Factors the tightest shared `[min(lower), max(upper)]` literal interval for
/// each integer join parameter when every reachable incoming edge supplies a
/// bound (even if arms have distinct tight bounds such as `< limit` vs `== limit`).
/// Kept as top-level non-disjunction conjuncts so `fit_inferred_predicate` never
/// drops them under `PredicateBudget` pressure on chained `match` expressions.
fn common_parameter_literal_bounds(
    join: &terminal_psi::Block,
    reachable_bounds: &[Vec<(
        usize,
        Option<semantic_vocabulary::IntegerValue>,
        Option<semantic_vocabulary::IntegerValue>,
    )>],
) -> Vec<Proposition> {
    if reachable_bounds.len() < 2 {
        return Vec::new();
    }
    let min_integer = |first: semantic_vocabulary::IntegerValue,
                       second: semantic_vocabulary::IntegerValue|
     -> Option<semantic_vocabulary::IntegerValue> {
        match (first, second) {
            (
                semantic_vocabulary::IntegerValue::Signed(left_val),
                semantic_vocabulary::IntegerValue::Signed(right_val),
            ) => Some(semantic_vocabulary::IntegerValue::Signed(
                left_val.min(right_val),
            )),
            (
                semantic_vocabulary::IntegerValue::Unsigned(left_val),
                semantic_vocabulary::IntegerValue::Unsigned(right_val),
            ) => Some(semantic_vocabulary::IntegerValue::Unsigned(
                left_val.min(right_val),
            )),
            (
                semantic_vocabulary::IntegerValue::Signed(_),
                semantic_vocabulary::IntegerValue::Unsigned(_),
            )
            | (
                semantic_vocabulary::IntegerValue::Unsigned(_),
                semantic_vocabulary::IntegerValue::Signed(_),
            ) => None,
        }
    };
    let max_integer = |first: semantic_vocabulary::IntegerValue,
                       second: semantic_vocabulary::IntegerValue|
     -> Option<semantic_vocabulary::IntegerValue> {
        match (first, second) {
            (
                semantic_vocabulary::IntegerValue::Signed(left_val),
                semantic_vocabulary::IntegerValue::Signed(right_val),
            ) => Some(semantic_vocabulary::IntegerValue::Signed(
                left_val.max(right_val),
            )),
            (
                semantic_vocabulary::IntegerValue::Unsigned(left_val),
                semantic_vocabulary::IntegerValue::Unsigned(right_val),
            ) => Some(semantic_vocabulary::IntegerValue::Unsigned(
                left_val.max(right_val),
            )),
            (
                semantic_vocabulary::IntegerValue::Signed(_),
                semantic_vocabulary::IntegerValue::Unsigned(_),
            )
            | (
                semantic_vocabulary::IntegerValue::Unsigned(_),
                semantic_vocabulary::IntegerValue::Signed(_),
            ) => None,
        }
    };
    let mut shared = Vec::new();
    for &(param_index, mut combined_lower, mut combined_upper) in &reachable_bounds[0] {
        let Some(parameter) = join.parameters.get(param_index) else {
            continue;
        };
        let ScalarType::Integer(integer) = parameter.scalar_type else {
            continue;
        };
        for arm in &reachable_bounds[1..] {
            let Some(&(_, arm_lower, arm_upper)) =
                arm.iter().find(|&&(index, _, _)| index == param_index)
            else {
                combined_lower = None;
                combined_upper = None;
                break;
            };
            combined_lower = combined_lower
                .zip(arm_lower)
                .and_then(|(left_val, right_val)| min_integer(left_val, right_val));
            combined_upper = combined_upper
                .zip(arm_upper)
                .and_then(|(left_val, right_val)| max_integer(left_val, right_val));
            if combined_lower.is_none() && combined_upper.is_none() {
                break;
            }
        }
        let subject = ScalarTerm::value(parameter.id, parameter.scalar_type);
        if let Some(lower_val) = combined_lower {
            shared.push(Proposition::LessOrEqual(
                ScalarTerm::Integer {
                    scalar_type: integer,
                    value: lower_val,
                },
                subject.clone(),
            ));
        }
        if let Some(upper_val) = combined_upper {
            shared.push(Proposition::LessOrEqual(
                subject,
                ScalarTerm::Integer {
                    scalar_type: integer,
                    value: upper_val,
                },
            ));
        }
    }
    shared
}

// Budget fitting only removes conjuncts, but rebuilding a connective also
// sorts and deduplicates its arms. Check the positional weakening after sorting.
fn preserves_arm_order(original: &Proposition, fitted: &Proposition) -> bool {
    fn choices(predicate: &Proposition) -> impl Iterator<Item = &[Proposition]> {
        let parts = if let Proposition::Conjunction(parts) = predicate {
            parts.as_slice()
        } else {
            std::slice::from_ref(predicate)
        };
        parts.iter().filter_map(|part| {
            if let Proposition::Disjunction(arms) = part {
                Some(arms.as_slice())
            } else {
                None
            }
        })
    }
    if fitted == original {
        return true;
    }
    let mut before = choices(original);
    let mut after = choices(fitted);
    let (Some(original), Some(fitted)) = (before.next(), after.next()) else {
        return false;
    };
    before.next().is_none()
        && after.next().is_none()
        && original.len() == fitted.len()
        && original.iter().zip(fitted).all(|(source, kept)| {
            if source == kept {
                return true;
            }
            let Proposition::Conjunction(parts) = source else {
                return false;
            };
            if let Proposition::Conjunction(retained) = kept {
                retained.iter().all(|part| parts.contains(part))
            } else {
                parts.contains(kept)
            }
        })
}

/// Trims an inferred join predicate to fit the kernel's evaluation budget alongside
/// any written `base` invariant. Dropping oversized inferred parts only weakens it;
/// `base` is never changed.
pub(crate) fn fit_inferred_predicate(
    base: Option<&Proposition>,
    inferred: Proposition,
) -> Proposition {
    if inferred == Proposition::Truth {
        return inferred;
    }
    let within_budget = |candidate: &Proposition| match base {
        Some(declared) => {
            // Match `connective(vec![previous, fitted], true)` in flattened form.
            let combined = connective(vec![declared.clone(), candidate.clone()], true);
            proof_admission::check_predicate_evaluation_size(std::iter::once(&combined)).is_ok()
        }
        None => {
            proof_admission::check_predicate_evaluation_size(std::iter::once(candidate)).is_ok()
        }
    };
    if within_budget(&inferred) {
        return inferred;
    }
    if let Some(declared) = base
        && proof_admission::check_predicate_evaluation_size(std::iter::once(declared)).is_err()
    {
        return Proposition::Truth;
    }
    let mut common = Vec::new();
    let mut disjunctions = Vec::new();
    let mut pending = vec![inferred];
    while let Some(mut part) = pending.pop() {
        match &mut part {
            Proposition::Conjunction(parts) => {
                pending.extend(std::mem::take(parts).into_iter().rev())
            }
            Proposition::Truth => {}
            Proposition::Disjunction(_) => disjunctions.push(part),
            Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => common.push(part),
        }
    }
    // Charge `base` and two sentinel nodes for the outer `Conjunction` wrapper(s)
    // once, then accumulate each kept item incrementally in O(N * nodes) instead
    // of re-walking the entire kept prefix for every candidate.
    let mut base_budget = proof_admission::PredicateBudget::default();
    if let Some(declared) = base
        && base_budget.proposition(declared, 0).is_err()
    {
        return Proposition::Truth;
    }
    if base_budget.proposition(&Proposition::Truth, 0).is_err()
        || base_budget.proposition(&Proposition::Truth, 0).is_err()
    {
        return Proposition::Truth;
    }
    // Test shared non-disjunction facts together first so oversized disjunctions drop cleanly.
    let mut budget = base_budget;
    let mut all_common_fit = !common.is_empty();
    if all_common_fit {
        let mut trial = budget;
        for part in &common {
            if trial.proposition(part, 0).is_err() {
                all_common_fit = false;
                break;
            }
        }
        if all_common_fit {
            budget = trial;
        }
    }
    let mut kept = if all_common_fit {
        common
    } else {
        let mut selected = Vec::new();
        for part in common {
            let mut trial = budget;
            if trial.proposition(&part, 0).is_ok() {
                budget = trial;
                selected.push(part);
            }
        }
        selected
    };
    for choice in disjunctions {
        let mut trial = budget;
        if trial.proposition(&choice, 0).is_ok() {
            budget = trial;
            kept.push(choice);
        } else if let Some(trimmed) = trim_disjunction_to_budget(choice, &mut budget) {
            kept.push(trimmed);
        }
    }
    // Verify exact final size and depth after wrapping in `Conjunction`.
    while !kept.is_empty() {
        let candidate = connective(kept.clone(), true);
        if within_budget(&candidate) {
            return candidate;
        }
        kept.pop();
    }
    Proposition::Truth
}

/// Weakens an oversized `Disjunction` to fit within `budget` by stripping
/// nested `Disjunction` conjuncts (and, if still over budget, the heaviest
/// scalar conjuncts) from `Conjunction` arms while keeping every arm non-empty.
/// Replacing any arm `A && B` with `A` strictly weakens `(A && B) || C` to
/// `A || C`, so every arrival that proved the original disjunction still proves
/// the trimmed disjunction. Never turns an arm into `Truth`.
fn trim_disjunction_to_budget(
    mut choice: Proposition,
    budget: &mut proof_admission::PredicateBudget,
) -> Option<Proposition> {
    let Proposition::Disjunction(ref mut arms) = choice else {
        return None;
    };
    let arms = std::mem::take(arms);
    if !arms
        .iter()
        .any(|arm| matches!(arm, Proposition::Conjunction(_)))
    {
        return None;
    }

    let mut trimmed_arms: Vec<Vec<Proposition>> = Vec::with_capacity(arms.len());
    let mut stripped_any = false;
    for mut arm in arms {
        match &mut arm {
            Proposition::Conjunction(parts) => {
                let parts = std::mem::take(parts);
                let mut kept = Vec::with_capacity(parts.len());
                for part in parts {
                    if matches!(part, Proposition::Disjunction(_)) {
                        stripped_any = true;
                    } else {
                        kept.push(part);
                    }
                }
                if kept.is_empty() {
                    return None;
                }
                trimmed_arms.push(kept);
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {
                trimmed_arms.push(vec![arm]);
            }
        }
    }

    let rebuild = |arm_lists: &[Vec<Proposition>]| -> Proposition {
        let rebuilt: Vec<Proposition> = arm_lists
            .iter()
            .map(|parts| connective(parts.clone(), true))
            .collect();
        connective(rebuilt, false)
    };

    if stripped_any {
        let candidate = rebuild(&trimmed_arms);
        if candidate != Proposition::Truth {
            let mut trial = *budget;
            if trial.proposition(&candidate, 0).is_ok() {
                *budget = trial;
                return Some(candidate);
            }
        }
    }

    fn proposition_node_count(proposition: &Proposition) -> usize {
        let mut nodes = 1usize;
        match proposition {
            Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                for part in parts {
                    nodes = nodes.saturating_add(proposition_node_count(part));
                }
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                nodes = nodes
                    .saturating_add(proposition_node_count(premise))
                    .saturating_add(proposition_node_count(conclusion));
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {}
        }
        nodes
    }

    fn proposition_weight(proposition: &Proposition) -> usize {
        let mut weight = proposition_node_count(proposition);
        proposition.visit_scalar_terms(|_| {
            weight = weight.saturating_add(1);
        });
        weight
    }

    for arm in &mut trimmed_arms {
        if arm.len() > 1 {
            arm.sort_by_key(proposition_weight);
        }
    }

    while let Some((arm_index, _)) = trimmed_arms
        .iter()
        .enumerate()
        .filter(|(_, arm)| arm.len() > 1)
        .max_by_key(|(_, arm)| (arm.last().map_or(0, proposition_weight), arm.len()))
    {
        let arm = &mut trimmed_arms[arm_index];
        let drop_count = if arm.len() > 32 { arm.len() / 2 } else { 1 };
        let new_len = arm.len().saturating_sub(drop_count).max(1);
        arm.truncate(new_len);

        let candidate = rebuild(&trimmed_arms);
        if candidate != Proposition::Truth {
            let mut trial = *budget;
            if trial.proposition(&candidate, 0).is_ok() {
                *budget = trial;
                return Some(candidate);
            }
        }
    }
    None
}

mod arrival_goals;
mod forwarded_views;
mod monotone_bounds;
mod recurrence_and_arguments;

pub(crate) use arrival_goals::arrival_goal;
pub(super) use arrival_goals::{arrival_goal_reusing, is_pure_scalar_renameable};
use forwarded_views::formal_extent_snapshot;
#[cfg(test)]
use forwarded_views::{
    finalize_unreached_view_roots, record_forwarded_view_arrival,
    solve_forwarded_view_roots_worklist,
};
use recurrence_and_arguments::{LiteralBoundPair, argument_bounds, recurrence_input_invariant};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ViewRoot {
    Unknown,
    /// Every arrival leads back to `formal`; `exact` holds when no subslice
    /// shrank the view along the way (`len == len(formal)` vs `len <= len(formal)`).
    Formal {
        place: semantic_vocabulary::PlaceId,
        exact: bool,
    },
    None,
}

/// Whole-machine ancestry of view-typed block parameters (`@[T]`, `@mutable [T]`,
/// `@[u8]`, `@mutable [u8]`) back to a single machine formal.
///
/// Each state of a nested-machine loop receives the slice as its own block
/// parameter and may forward it through whole copies, subslices, or sibling
/// states. Tracing arrivals once per machine lets every join propose
/// `len(parameter) == len(formal)` (or `<=` after subslicing), which every
/// incoming edge still proves before the block may assume it.
struct ForwardedViewRoots {
    roots: Vec<Option<ViewRoot>>, // Indexed by dense structural place slot (PlaceId - 1); None for non-view places.
}

/// Monotone bounds (`input <= param`, `param <= input`, or `param == input`)
/// relating integer block parameters across nested-machine loops to integer
/// machine inputs or formal view extents named in `ensures`.
///
/// Each proposed bound is still verified on entry and every backedge by the
/// ordinary `ArrivalInvariant` check before the destination may assume it.
struct MonotoneInputBounds {
    /// For each tracked `(input_value, scalar_type)`, dense per-`ValueId`
    /// `(lower: input <= v, upper: v <= input)` bitmasks (inline `u64` fast
    /// path for `<= 64` values, growable spill for `> 64`).
    entries: Vec<(
        ValueId,
        ScalarType,
        crate::storage::places::InlineBitset,
        crate::storage::places::InlineBitset,
    )>,
}

struct ArgumentBoundsLookup {
    map: arena::FlatFnvMap<u64, LiteralBoundPair>,
}

pub(super) struct PreparedTargetPredicate {
    fact: terminal_check_tables::PropId,
    predicate: Proposition,
    has_structural_term: bool,
    pure_scalar_renameable: bool,
    entry_reads: Vec<crate::places::bindings::join::EntryRead>,
}

#[cfg(test)]
mod tests {
    use super::{ViewRoot, solve_forwarded_view_roots_worklist};
    use crate::RouteVerdict;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarTerm};
    use terminal_check_tables::RefusalReason;
    use terminal_check_tables::obligations::ObligationKind;

    fn lower_entry(source: &str) -> terminal_check_tables::program::Elaboration {
        crate::test_pipeline::lower_entry_with_core(source)
    }

    const ERASED_JOIN_SOURCE: &str = r#"
machine entry(remaining: u64, cap [erased]: u64) -> u64
requires remaining <= cap
requires cap < 100u64
terminates by remaining
{
    transition remaining > 0u64 {
        true -> entry(remaining - 1u64, cap),
        false -> 0u64
    }
}
"#;

    #[test]
    fn declared_join_refuses_an_unproved_invariant_on_its_arrival() {
        let valid = lower_entry(ERASED_JOIN_SOURCE);
        let mut invalid = valid.clone();
        let machine = invalid.module.machines[0].id;
        let invariant = invalid
            .module
            .proofs
            .scalar_block_invariants
            .iter_mut()
            .find(|invariant| invariant.machine == machine && !invariant.arrivals.is_empty())
            .expect("lowered loop carries a declared invariant");
        let arrivals = invariant.arrivals.clone();
        invariant.predicate = semantic_vocabulary::Proposition::Falsehood;
        assert!(matches!(
            crate::judge(Ok(valid)).unwrap(),
            RouteVerdict::Accepted(_)
        ));
        let verdict = crate::judge(Ok(invalid)).expect("judge the declared loop invariant");
        assert!(
            matches!(
                &verdict,
                RouteVerdict::Rejected { unproved, .. } if unproved.iter().any(|failure| {
                    arrivals.iter().any(|arrival| {
                        failure.kind == ObligationKind::ArrivalInvariant { edge: arrival.edge }
                    })
                })
            ),
            "a reachable arrival must prove the declared predicate: {verdict:?}"
        );
    }

    #[test]
    fn erased_arithmetic_arrival_actuals_are_judged_on_join_edges() {
        let base = lower_entry(ERASED_JOIN_SOURCE);
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let one = ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(1)).unwrap();

        let rewrite_backedge_erased = |term_fn: &dyn Fn(ScalarTerm) -> ScalarTerm| {
            let mut form = base.clone();
            let machine = &mut form.module.machines[0];
            let entry = machine.entry;
            let mut updated = 0usize;
            for block in &mut machine.blocks {
                if block.id == entry {
                    continue;
                }
                if let terminal_psi::Terminator::Jump {
                    erased_arguments, ..
                } = &mut block.terminator
                    && let Some(arg) = erased_arguments.first_mut()
                {
                    *arg = term_fn(arg.clone());
                    updated += 1;
                }
            }
            assert_eq!(
                updated, 1,
                "expected one backedge erased argument to rewrite"
            );
            form
        };

        // Positive: `cap - 1u64` is an `ExactIntegerSubtract` erased arrival
        // actual; under `remaining > 0 && remaining <= cap && cap < 100`, both
        // `remaining - 1 <= cap - 1` and `cap - 1 < 100` hold on the backedge.
        let valid = rewrite_backedge_erased(&|cap| {
            ScalarTerm::exact_integer_subtract(u64_ty, cap, one.clone()).unwrap()
        });
        let accepted = crate::judge(Ok(valid)).expect("judge valid erased arithmetic join");
        assert!(
            matches!(accepted, RouteVerdict::Accepted(_)),
            "erased arithmetic arrival actual on join edge must be judged: {accepted:?}"
        );

        // Negative twin: `cap + 1u64` breaks `requires cap < 100u64` when `cap == 99`.
        let invalid = rewrite_backedge_erased(&|cap| {
            ScalarTerm::exact_integer_add(u64_ty, cap, one.clone()).unwrap()
        });
        let rejected = crate::judge(Ok(invalid)).expect("judge invalid erased arithmetic join");
        assert!(
            matches!(
                rejected,
                RouteVerdict::Rejected { ref unproved, .. }
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::ArrivalInvariant { .. }))
            ),
            "violated erased arithmetic join invariant must reject at ArrivalInvariant: {rejected:?}"
        );

        // Malformed IR: a `bool` erased arrival actual for a `u64` formal
        // reports `ForeignIdentity`, not `Unsupported`.
        let mismatched = rewrite_backedge_erased(&|_| ScalarTerm::Boolean(true));
        let refused = crate::judge(Ok(mismatched)).expect_err("type mismatch must refuse");
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn ranked_cursor_keeps_the_entry_bound_on_each_recursive_edge() {
        let forward = r#"
machine entry(bytes: @[u8], cursor: u64) -> u64
requires cursor <= bytes.length
ensures cursor <= result, result <= bytes.length
terminates by bytes.length - cursor
{
    transition {
        cursor == bytes.length -> cursor,
        bytes[cursor] == 123 -> cursor,
        bytes[cursor] == 32 -> entry(bytes, bytes.length),
        _ -> entry(bytes, cursor + 1)
    }
}
"#;
        let backward = r#"
machine entry(bytes: @[u8], cursor: u64) -> u64
requires cursor <= bytes.length
ensures result <= cursor
terminates by cursor
{
    transition {
        cursor == 0 -> cursor,
        bytes[cursor - 1] == 123 -> cursor,
        bytes[cursor - 1] == 32 -> entry(bytes, 0),
        _ -> entry(bytes, cursor - 1)
    }
}
"#;
        let conjunction = forward.replace("result, result", "result && result");
        for source in [forward, backward, &conjunction] {
            let verdict = crate::judge(Ok(lower_entry(source))).expect("judge ranked cursor");
            assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
        }

        // Fuel proves termination independently. Resetting the cursor now
        // violates the guessed invariant, even though the other edge advances.
        let reset = r#"
machine entry(bytes: @[u8], cursor: u64, remaining: u64) -> u64
requires cursor <= bytes.length
ensures cursor <= result, result <= bytes.length
terminates by remaining
{
    transition {
        remaining == 0 || cursor == bytes.length -> cursor,
        bytes[cursor] == 123 -> cursor,
        bytes[cursor] == 32 -> entry(bytes, 0, remaining - 1),
        _ -> entry(bytes, cursor + 1, remaining - 1)
    }
}
"#;
        // Returning the extent instead is valid despite the reset. Its
        // proof still needs the forwarded view's original extent.
        let endpoint = reset.replace("-> cursor,", "-> bytes.length,");
        let verdict = crate::judge(Ok(lower_entry(&endpoint))).expect("judge reset to endpoint");
        assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

        for source in [
            forward.replace("123 -> cursor", "123 -> 0"),
            forward.replace("cursor <= result", "cursor < result"),
            reset.to_owned(),
        ] {
            let verdict = crate::judge(Ok(lower_entry(&source))).expect("judge invalid cursor");
            assert!(
                matches!(
                    verdict,
                    RouteVerdict::Rejected { ref unproved, .. } if unproved.iter().any(|row|
                        matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
                ),
                "an invalid cursor bound must fail at the exit: {verdict:?}"
            );
        }
    }

    #[test]
    fn record_field_postcondition_preserves_entry_bounds_across_recursive_cursor_advance() {
        let cursor_repro = r#"
public data Row [copy] {
    next: u64;
}

public machine entry(
    input: @[u8],
    i: u64,
    start: u64
) -> Row
    requires start <= i, i <= input.length
    ensures start <= result.next, result.next <= input.length
    terminates by input.length - i
    reaches none
{
    transition {
        i == input.length -> Row { next: start },
        i > 2 -> Row { next: i },
        _ -> entry(input, i + 1, i)
    }
}
"#;
        let multi_field_both_bounds = r#"
public data Span [copy] {
    next: u64;
    limit: u64;
}

public machine entry(
    input: @[u8],
    cursor: u64,
    start: u64,
    end: u64
) -> Span
    requires start <= cursor, cursor <= end, end <= input.length
    ensures start <= result.next, result.next <= result.limit, result.limit <= end
    terminates by end - cursor
    reaches none
{
    transition {
        cursor == end -> Span { next: start, limit: end },
        cursor > 2 && cursor < end -> Span { next: cursor, limit: end },
        cursor + 1 == end -> Span { next: cursor, limit: end },
        _ -> entry(input, cursor + 1, cursor, end - 1)
    }
}
"#;
        let nested_record = r#"
public data Inner [copy] {
    next: u64;
}

public data Outer [copy] {
    inner: Inner;
}

public machine entry(
    input: @[u8],
    i: u64,
    start: u64
) -> Outer
    requires start <= i, i <= input.length
    ensures start <= result.inner.next, result.inner.next <= input.length
    terminates by input.length - i
    reaches none
{
    transition {
        i == input.length -> Outer { inner: Inner { next: start } },
        i > 2 -> Outer { inner: Inner { next: i } },
        _ -> entry(input, i + 1, i)
    }
}
"#;
        let guarded_postcondition = r#"
public data Scan [copy] {
    found: bool8;
    next: u64;
}

public machine entry(
    input: @[u8],
    i: u64,
    start: u64
) -> Scan
    requires start <= i, i <= input.length
    ensures !result.found || start <= result.next, result.next <= input.length
    terminates by input.length - i
    reaches none
{
    transition {
        i == input.length -> Scan { found: false, next: 0 },
        i > 2 -> Scan { found: true, next: i },
        _ -> entry(input, i + 1, i)
    }
}
"#;
        let partial_survival = r#"
public data Pair [copy] {
    next: u64;
    cap: u64;
}

public machine entry(
    input: @[u8],
    i: u64,
    start: u64,
    other: u64
) -> Pair
    requires start <= i, i <= input.length, other <= input.length
    ensures start <= result.next, other <= result.cap, result.next <= input.length
    terminates by input.length - i
    reaches none
{
    transition {
        i == input.length -> Pair { next: start, cap: input.length },
        i > 2 -> Pair { next: i, cap: input.length },
        _ -> entry(input, i + 1, i, 0)
    }
}
"#;
        let computed_field = r#"
public data Row [copy] {
    next: u64;
}

public machine entry(
    input: @[u8],
    i: u64,
    start: u64
) -> Row
    requires start <= i, i <= input.length, input.length < 1000
    ensures start <= result.next + 1, result.next <= input.length
    terminates by input.length - i
    reaches none
{
    transition {
        i == input.length -> Row { next: start },
        i > 2 -> Row { next: i },
        _ -> entry(input, i + 1, i)
    }
}
"#;
        for (label, source) in [
            ("cursor_repro", cursor_repro),
            ("multi_field_both_bounds", multi_field_both_bounds),
            ("nested_record", nested_record),
            ("guarded_postcondition", guarded_postcondition),
            ("partial_survival", partial_survival),
            ("computed_field", computed_field),
        ] {
            let verdict = crate::judge(Ok(lower_entry(source))).expect("judge record bound");
            assert!(
                matches!(verdict, RouteVerdict::Accepted(_)),
                "positive case `{label}` must verify: {verdict:?}"
            );
        }

        // Negative twins: returning a lower value, lowering `start` across a recursive
        // edge, claiming a strict inequality, or violating an upper bound must all fail
        // at the exit postcondition obligation.
        let invalid_return_zero =
            cursor_repro.replace("i > 2 -> Row { next: i }", "i > 2 -> Row { next: 0 }");
        let invalid_reset_start =
            cursor_repro.replace("entry(input, i + 1, i)", "entry(input, i + 1, 0)");
        let invalid_decrement_start = r#"
public data Row [copy] {
    next: u64;
}

public machine entry(
    input: @[u8],
    i: u64,
    start: u64
) -> Row
    requires start <= i, i <= input.length
    ensures start <= result.next, result.next <= input.length
    terminates by input.length - i
    reaches none
{
    transition {
        i == input.length -> Row { next: start },
        start > 0 -> entry(input, i + 1, start - 1),
        _ -> entry(input, i + 1, i)
    }
}
"#;
        let invalid_strict_bound =
            cursor_repro.replace("start <= result.next", "start < result.next");
        let invalid_upper_bound = r#"
public data Span [copy] {
    next: u64;
    limit: u64;
}

public machine entry(
    input: @[u8],
    cursor: u64,
    start: u64,
    end: u64
) -> Span
    requires start <= cursor, cursor <= end, end < 1000, end <= input.length
    ensures start <= result.next, result.limit <= end
    terminates by end - cursor
    reaches none
{
    transition {
        cursor == end -> Span { next: start, limit: end + 1 },
        cursor > 2 -> Span { next: cursor, limit: end },
        _ -> entry(input, cursor + 1, cursor, end)
    }
}
"#;
        for (label, source) in [
            ("invalid_return_zero", invalid_return_zero.as_str()),
            ("invalid_reset_start", invalid_reset_start.as_str()),
            ("invalid_decrement_start", invalid_decrement_start),
            ("invalid_strict_bound", invalid_strict_bound.as_str()),
            ("invalid_upper_bound", invalid_upper_bound),
        ] {
            let verdict =
                crate::judge(Ok(lower_entry(source))).expect("judge invalid record bound");
            assert!(
                matches!(
                    verdict,
                    RouteVerdict::Rejected { ref unproved, .. } if unproved.iter().any(|row|
                        matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
                ),
                "negative twin `{label}` must reject at NormalGuarantee: {verdict:?}"
            );
        }
    }

    #[test]
    fn recurrence_bounds_leave_the_existing_predicate_intact_when_over_budget() {
        use semantic_vocabulary::{BlockId, Proposition, PropositionId};
        let mut tables = terminal_check_tables::MachineTables::default();
        let mut predicates = super::BlockPredicates::new(1, &mut tables);
        let head = BlockId::new(1).unwrap();
        let atoms = |start: u64| {
            Proposition::Conjunction(
                (start..start + 2500)
                    .map(|number| Proposition::Atom(PropositionId::new(number).unwrap()))
                    .collect(),
            )
        };
        let original = atoms(1);
        let extra = atoms(2501);
        assert!(proof_admission::check_predicate_evaluation_size([&original]).is_ok());
        assert!(proof_admission::check_predicate_evaluation_size([&extra]).is_ok());
        assert!(proof_admission::check_predicate_evaluation_size([&original, &extra]).is_err());
        let base = tables.propositions.intern(original);
        let row = predicates.append(&mut tables, head, base);
        assert!(!predicates.try_recurrence_bounds(&mut tables, head, extra));
        assert_eq!(tables.knowledge.get(row).unwrap().proposition, base);
    }

    #[test]
    fn unsigned_midpoint_binary_search_proves_both_endpoint_bounds() {
        let div_source = r#"
machine entry(arr: @[u64; 16], lo: u64, hi: u64, target: u64) -> u64
requires lo <= hi && hi <= 16u64
ensures result >= lo, result <= hi
terminates?
{
    transition lo < hi {
        true -> entry_advance(arr, lo, hi, target),
        _ -> lo
    }

    machine entry_advance(arr: @[u64; 16], lo: u64, hi: u64, target: u64) -> u64
requires lo <= hi && hi <= 16u64
ensures result >= lo, result <= hi
terminates?
        requires lo < hi {
            let mid: u64 = lo + ((hi - lo) / 2u64);
            transition arr[mid] < target {
                true -> entry(arr, mid + 1u64, hi, target),
                _ -> entry(arr, lo, mid, target)
            }
        }
}
"#;
        let accepted_div =
            crate::judge(Ok(lower_entry(div_source))).expect("judge division midpoint search");
        assert!(
            matches!(accepted_div, RouteVerdict::Accepted(_)),
            "division midpoint binary search must prove result >= lo and result <= hi: {accepted_div:?}"
        );

        let halve_source = r#"
machine entry(n: u64) -> u64
ensures result <= n
terminates?
{
    transition n > 1u64 {
        true -> entry(n / 2u64),
        _ -> n
    }
}
"#;
        let accepted_halve =
            crate::judge(Ok(lower_entry(halve_source))).expect("judge unsigned halving loop");
        assert!(
            matches!(accepted_halve, RouteVerdict::Accepted(_)),
            "unsigned halving loop must prove result <= n: {accepted_halve:?}"
        );

        // Negative twin: returning `lo + 1u64` violates `result <= hi` when `lo == hi`.
        let invalid_source = r#"
machine entry(arr: @[u64; 16], lo: u64, hi: u64, target: u64) -> u64
requires lo <= hi && hi < 16u64
ensures result >= lo, result <= hi
terminates?
{
    transition lo < hi {
        true -> entry_advance(arr, lo, hi, target),
        _ -> entry_finish(lo, hi)
    }

    machine entry_advance(arr: @[u64; 16], lo: u64, hi: u64, target: u64) -> u64
requires lo <= hi && hi < 16u64
ensures result >= lo, result <= hi
terminates?
        requires lo < hi {
            let mid: u64 = lo + ((hi - lo) / 2u64);
            transition arr[mid] < target {
                true -> entry(arr, mid + 1u64, hi, target),
                _ -> entry(arr, lo, mid, target)
            }
        }

    machine entry_finish(lo: u64, hi: u64) -> u64
requires lo <= hi && hi < 16u64
ensures result >= lo, result <= hi
terminates?
        requires lo >= hi { lo + 1u64 }
}
"#;
        let rejected =
            crate::judge(Ok(lower_entry(invalid_source))).expect("judge invalid midpoint search");
        assert!(
            matches!(
                rejected,
                RouteVerdict::Rejected { ref unproved, .. }
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
            ),
            "out-of-range binary search exit must still reject at NormalGuarantee: {rejected:?}"
        );
    }

    #[test]
    fn forwarded_view_roots_worklist_handles_subslice_cycles_and_conflicts() {
        use super::{ViewRoot, solve_forwarded_view_roots_worklist};
        use semantic_vocabulary::PlaceId;

        let formal_a = PlaceId::new(10).unwrap();
        let formal_b = PlaceId::new(20).unwrap();
        let mut roots = vec![
            Some(ViewRoot::Formal {
                place: formal_a,
                exact: true,
            }),
            Some(ViewRoot::Unknown),
            Some(ViewRoot::Unknown),
            Some(ViewRoot::Formal {
                place: formal_b,
                exact: true,
            }),
            Some(ViewRoot::Unknown),
        ];
        let mut dep_edges = vec![
            (0, 1, true),
            (1, 2, true),
            (2, 1, false),
            (2, 3, true),
            (3, 4, true),
            (0, 1, true),
        ];
        solve_forwarded_view_roots_worklist(&mut roots, &mut dep_edges);
        assert_eq!(
            roots,
            vec![
                Some(ViewRoot::Formal {
                    place: formal_a,
                    exact: true,
                }),
                Some(ViewRoot::Formal {
                    place: formal_a,
                    exact: false,
                }),
                Some(ViewRoot::Formal {
                    place: formal_a,
                    exact: false,
                }),
                Some(ViewRoot::None),
                Some(ViewRoot::None),
            ]
        );
    }

    #[test]
    fn argument_bounds_lookup_matches_inline_and_open_spill() {
        let mut lookup = super::ArgumentBoundsLookup::with_capacity(40);
        for raw in 1u64..=40u64 {
            let value_id = semantic_vocabulary::ValueId::new(raw).unwrap();
            let bound = (
                Some(semantic_vocabulary::IntegerValue::Unsigned(u128::from(raw))),
                Some(semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                    raw + 10,
                ))),
            );
            assert_eq!(lookup.get(value_id), None);
            lookup.insert(value_id, bound);
            assert_eq!(lookup.get(value_id), Some(bound));
        }
        assert_eq!(lookup.map.len(), 40);
        for raw in 1u64..=40u64 {
            let value_id = semantic_vocabulary::ValueId::new(raw).unwrap();
            assert_eq!(
                lookup.get(value_id),
                Some((
                    Some(semantic_vocabulary::IntegerValue::Unsigned(u128::from(raw))),
                    Some(semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                        raw + 10
                    ))),
                ))
            );
        }
        assert_eq!(
            lookup.get(semantic_vocabulary::ValueId::new(999).unwrap()),
            None
        );
    }

    #[test]
    fn streamed_forwarded_view_arrivals_match_worklist_inputs() {
        let formal_a = semantic_vocabulary::PlaceId::new(10).expect("nonzero place");
        let p0 = semantic_vocabulary::PlaceId::new(1).expect("nonzero place");
        let p1 = semantic_vocabulary::PlaceId::new(2).expect("nonzero place");
        let unknown = semantic_vocabulary::PlaceId::new(99).expect("nonzero place");
        let mut roots = vec![
            Some(ViewRoot::Unknown),
            Some(ViewRoot::Unknown),
            Some(ViewRoot::Unknown),
            None,
        ];
        let mut has_arrival = crate::storage::places::InlineBitset::new();
        let mut dep_edges = Vec::new();
        let slot_of = |p: semantic_vocabulary::PlaceId| match p.get() {
            1 => Some(0),
            2 => Some(1),
            3 => Some(2),
            _ => None,
        };
        let is_formal = |p: semantic_vocabulary::PlaceId| p == formal_a;

        super::record_forwarded_view_arrival(
            0,
            Some((formal_a, true)),
            &mut roots,
            &mut has_arrival,
            &mut dep_edges,
            slot_of,
            is_formal,
        );
        super::record_forwarded_view_arrival(
            1,
            Some((p0, false)),
            &mut roots,
            &mut has_arrival,
            &mut dep_edges,
            slot_of,
            is_formal,
        );
        super::record_forwarded_view_arrival(
            3,
            Some((unknown, true)),
            &mut roots,
            &mut has_arrival,
            &mut dep_edges,
            slot_of,
            is_formal,
        );
        super::finalize_unreached_view_roots(&mut roots, &has_arrival);
        solve_forwarded_view_roots_worklist(&mut roots, &mut dep_edges);

        assert_eq!(
            roots,
            vec![
                Some(ViewRoot::Formal {
                    place: formal_a,
                    exact: true,
                }),
                Some(ViewRoot::Formal {
                    place: formal_a,
                    exact: false,
                }),
                Some(ViewRoot::None),
                None,
            ]
        );
        assert_eq!(p1.get(), 2);
    }
}

#[cfg(test)]
mod cascade_tests {
    use super::*;

    #[test]
    fn eight_short_circuit_guards_preserve_the_required_bound() {
        let source = "public machine bounded(value: u64) -> u64 requires value < 100u64 { value }
            public machine entry(value: u64) -> u64 {
                let result_value: u64 = match value >= 1u64 && value >= 2u64 && value >= 3u64 && value >= 4u64 && value >= 5u64 && value >= 6u64 && value >= 7u64 && value >= 8u64 && value < 100u64 {
                    true -> bounded(value), false -> 0u64
                };
                result_value
            }";
        for broken in [false, true] {
            let text = if broken {
                source.replace("&& value < 100u64", "|| value < 100u64")
            } else {
                source.to_owned()
            };
            let verdicts = crate::test_pipeline::judge_compilation_source(&text, Some("entry"));
            if broken {
                assert!(verdicts.iter().any(|verdict| matches!(verdict, crate::RouteVerdict::Rejected {unproved,..} if unproved.iter().any(|failure| matches!(failure.kind, terminal_check_tables::obligations::ObligationKind::CallRequirement {..})))), "{verdicts:?}");
            } else {
                assert!(
                    verdicts
                        .iter()
                        .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
                    "{verdicts:?}"
                );
            }
        }
    }

    #[test]
    fn trimmed_arms_keep_only_positional_hints() {
        let flag = ScalarTerm::value(
            ValueId::new(1).unwrap(),
            ScalarType::boolean_storage_type(13).unwrap(),
        );
        let arm = |truth| Proposition::Equal(flag.clone(), ScalarTerm::Boolean(truth));
        let nested = Proposition::Disjunction(vec![arm(true); 4096]);
        let original = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![arm(false), nested.clone()]),
            Proposition::Conjunction(vec![arm(true), nested]),
        ]);
        let fitted = fit_inferred_predicate(None, original.clone());
        assert_eq!(
            fitted,
            Proposition::Disjunction(vec![arm(false), arm(true)])
        );
        assert!(preserves_arm_order(&original, &fitted));
        assert!(!preserves_arm_order(
            &original,
            &Proposition::Disjunction(vec![arm(true), arm(false)])
        ));
        assert!(!preserves_arm_order(&original, &arm(false)));
    }
}

#[test]
fn borrowed_scalar_uses_match_remapping() {
    use terminal_psi::OperationKind;
    let left = ValueId::new(1).unwrap();
    let right = ValueId::new(2).unwrap();
    for mut kind in [
        OperationKind::IntegerEqual { left, right },
        OperationKind::IntegerWiden { operand: right },
        OperationKind::WrappingIntegerShiftLeft {
            value: right,
            count: left,
        },
        OperationKind::NearestIeeeFloatFusedMultiplyAdd {
            left,
            right,
            addend: left,
        },
    ] {
        let mut actual = Vec::new();
        visit_scalar_uses(&kind, &mut |value| actual.push(value));
        let mut expected = Vec::new();
        kind.map_scalar_uses(&mut |value| {
            expected.push(value);
            value
        });
        assert_eq!(actual, expected);
    }
}
