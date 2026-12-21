// Sparse indexed linear custody (`SparseEach` / `SparseEachAt`) interval-domain
// verification in Stage 06.
//
// `SparseEach` and `SparseEachAt` track a finite set of half-open index intervals
// `[start, end)` per live custody carrier within a machine. Every sparse operation
// discharges its domain obligation directly against the machine's live
// `KnowledgeIndex` via `decide_storage_predicate`, failing closed whenever
// disjointness, membership, emptiness, or contiguous range reassembly cannot be
// proved.

use super::goals::{DecisionContext, decide_storage_predicate};
use super::knowledge_index::KnowledgeIndex;
use super::refusal;
use crate::control_flow::graph::Graph;
use crate::{ProofSearchActivity, StorageUse};
use language_core::sealed_intrinsics::CoreEachOperation;
use semantic_vocabulary::{
    BlockId, IntegerMathLiteral, IntegerMathTerm, MachineId, OperationId, PlaceId, Proposition,
    PropositionContext, ScalarTerm, StructuralFieldId, StructuralTypeId, ValueId,
};
use terminal_check_tables::{Checked, Construct, MachineTables, ProgramPoint, RefusalReason};
use terminal_psi::{
    CheckedBoundaryExecution, OperationKind, OperationResult, RecordFieldValue, StructuralAccess,
    StructuralArgument, StructuralParameterDeclaration, StructuralPathSegment, StructuralTypeShape,
    TerminalIdentityIndex, TerminalMachine, TerminalModule, Terminator,
};

#[derive(Clone, PartialEq, Eq)]
struct SparseKey {
    place: PlaceId,
    fields: Vec<TerminalIdentityIndex>,
}

#[derive(Clone, PartialEq, Eq)]
struct SparseDomain {
    intervals: Vec<(IntegerMathTerm, IntegerMathTerm)>,
}

#[derive(Clone, Default)]
struct SparseState {
    domains: Vec<(SparseKey, SparseDomain)>,
    reference_aliases: Vec<(PlaceId, SparseKey)>,
}

impl SparseState {
    fn resolve_argument(&self, argument: &StructuralArgument) -> Option<SparseKey> {
        let mut place = argument.place;
        let mut fields = Vec::new();
        let mut path_iter = argument.path.iter().peekable();
        if matches!(path_iter.peek(), Some(StructuralPathSegment::Referent)) {
            path_iter.next();
            if let Some((_, target)) = self
                .reference_aliases
                .iter()
                .find(|(alias, _)| *alias == place)
            {
                place = target.place;
                fields.extend_from_slice(&target.fields);
            } else {
                return None;
            }
        }
        for segment in path_iter {
            match segment {
                StructuralPathSegment::Field(field_identity) => fields.push(*field_identity),
                StructuralPathSegment::Referent => {
                    if !fields.is_empty() {
                        return None;
                    }
                    if let Some((_, target)) = self
                        .reference_aliases
                        .iter()
                        .find(|(alias, _)| *alias == place)
                    {
                        place = target.place;
                        fields.extend_from_slice(&target.fields);
                    } else {
                        return None;
                    }
                }
                StructuralPathSegment::AllElements
                | StructuralPathSegment::Case(_)
                | StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::RepresentationView { .. } => return None,
            }
        }
        Some(SparseKey { place, fields })
    }

    fn resolve_place_path(
        &self,
        field_identities: &[(StructuralFieldId, TerminalIdentityIndex)],
        place: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<StructuralFieldId>,
    ) -> Option<SparseKey> {
        let mut resolved = self.resolve_argument(&StructuralArgument {
            place,
            path: path.to_vec(),
            access: StructuralAccess::Owned,
        })?;
        if let Some(field_id) = field {
            let identity = lookup_field_identity(field_identities, field_id)?;
            resolved.fields.push(identity);
        }
        Some(resolved)
    }

    fn get(&self, key: &SparseKey) -> Option<&SparseDomain> {
        self.domains
            .iter()
            .find(|(existing, _)| existing == key)
            .map(|(_, domain)| domain)
    }

    fn set(&mut self, key: SparseKey, domain: SparseDomain) {
        if let Some((_, slot)) = self
            .domains
            .iter_mut()
            .find(|(existing, _)| existing == &key)
        {
            *slot = domain;
        } else {
            self.domains.push((key, domain));
        }
    }

    fn set_alias(&mut self, alias: PlaceId, target: SparseKey) {
        if let Some((_, slot)) = self
            .reference_aliases
            .iter_mut()
            .find(|(existing, _)| *existing == alias)
        {
            *slot = target;
        } else {
            self.reference_aliases.push((alias, target));
        }
    }

    fn remove_subtree(
        &mut self,
        root: &SparseKey,
    ) -> Vec<(Vec<TerminalIdentityIndex>, SparseDomain)> {
        let mut moved = Vec::new();
        let mut index = 0;
        while index < self.domains.len() {
            let matches_prefix = self.domains[index].0.place == root.place
                && self.domains[index].0.fields.starts_with(&root.fields);
            if matches_prefix {
                let (key, domain) = self.domains.swap_remove(index);
                let suffix = key.fields[root.fields.len()..].to_vec();
                moved.push((suffix, domain));
            } else {
                index += 1;
            }
        }
        moved
    }

    fn move_subtree(&mut self, source: &SparseKey, destination: &SparseKey) {
        let moved = self.remove_subtree(source);
        self.remove_subtree(destination);
        for (suffix, domain) in moved {
            let mut fields = destination.fields.clone();
            fields.extend(suffix);
            self.set(
                SparseKey {
                    place: destination.place,
                    fields,
                },
                domain,
            );
        }
    }

    fn intersect(states: &[&SparseState]) -> SparseState {
        let Some((first, rest)) = states.split_first() else {
            return SparseState::default();
        };
        let mut domains = Vec::new();
        for (key, domain) in &first.domains {
            if rest
                .iter()
                .all(|other| other.get(key).is_some_and(|candidate| candidate == domain))
            {
                domains.push((key.clone(), domain.clone()));
            }
        }
        let mut reference_aliases = Vec::new();
        for (alias, target) in &first.reference_aliases {
            if rest.iter().all(|other| {
                other
                    .reference_aliases
                    .iter()
                    .any(|(other_alias, other_target)| {
                        other_alias == alias && other_target == target
                    })
            }) {
                reference_aliases.push((*alias, target.clone()));
            }
        }
        SparseState {
            domains,
            reference_aliases,
        }
    }
}

fn collect_field_identities(
    module: &TerminalModule,
) -> Vec<(StructuralFieldId, TerminalIdentityIndex)> {
    let mut table = Vec::new();
    for structural in &module.types.structural_types {
        match &structural.shape {
            StructuralTypeShape::Record { fields, .. } => {
                for field in fields {
                    table.push((field.id, field.identity));
                }
            }
            StructuralTypeShape::Sum { cases } => {
                for case in cases {
                    for field in &case.fields {
                        table.push((field.id, field.identity));
                    }
                }
            }
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                for field in fields {
                    table.push((field.id, field.identity));
                }
                for case in cases {
                    for field in &case.fields {
                        table.push((field.id, field.identity));
                    }
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {}
        }
    }
    table.sort_unstable_by_key(|(id, _)| *id);
    table
}

fn lookup_field_identity(
    field_identities: &[(StructuralFieldId, TerminalIdentityIndex)],
    field_id: StructuralFieldId,
) -> Option<TerminalIdentityIndex> {
    field_identities
        .binary_search_by_key(&field_id, |(id, _)| *id)
        .ok()
        .map(|slot| field_identities[slot].1)
}

fn core_each_operation(module: &TerminalModule, kind: &OperationKind) -> Option<CoreEachOperation> {
    let OperationKind::BoundaryCall { boundary, .. } = kind else {
        return None;
    };
    let declaration = module.boundary_machine(*boundary)?.declaration.as_ref()?;
    match declaration.execution {
        CheckedBoundaryExecution::CoreEach(each_op) => Some(each_op),
        CheckedBoundaryExecution::Provider
        | CheckedBoundaryExecution::NumericPrimitive
        | CheckedBoundaryExecution::LayoutTargetFacts
        | CheckedBoundaryExecution::OwnedActivation(_)
        | CheckedBoundaryExecution::HostedPrimitive { .. }
        | CheckedBoundaryExecution::AccessInitialize
        | CheckedBoundaryExecution::AccessMoveOut
        | CheckedBoundaryExecution::AccessRelocate
        | CheckedBoundaryExecution::AccessView
        | CheckedBoundaryExecution::EmptyRunRelease
        | CheckedBoundaryExecution::RunPartition(_)
        | CheckedBoundaryExecution::RunSlice(_)
        | CheckedBoundaryExecution::ByteRun(_)
        | CheckedBoundaryExecution::ZeroedRun { .. }
        | CheckedBoundaryExecution::CoreResident(_)
        | CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
        | CheckedBoundaryExecution::StaticInterruptInstall
        | CheckedBoundaryExecution::StaticInterruptContext
        | CheckedBoundaryExecution::StaticInterruptBeginCompletion
        | CheckedBoundaryExecution::StaticInterruptFinishCompletion
        | CheckedBoundaryExecution::StaticInterruptArrivalFrame
        | CheckedBoundaryExecution::AlphaConsoleReadByte
        | CheckedBoundaryExecution::AlphaConsoleWriteByte => None,
    }
}

fn embed_value(tables: &MachineTables, value_id: ValueId) -> Option<IntegerMathTerm> {
    let row = tables.values.get(value_id)?;
    IntegerMathTerm::embed(ScalarTerm::value(value_id, row.scalar_type))
}

fn math_one() -> IntegerMathTerm {
    IntegerMathTerm::IntegerLiteral(
        IntegerMathLiteral::new(false, 1).expect("literal 1 fits in IntegerMathLiteral"),
    )
}

fn rest_field_of_split_result(
    module: &TerminalModule,
    result_type: StructuralTypeId,
) -> Option<TerminalIdentityIndex> {
    let structural = module.structural_type(result_type)?;
    let StructuralTypeShape::Record { fields, .. } = &structural.shape else {
        return None;
    };
    fields
        .iter()
        .find(|field| module.identities.text(field.identity) == Some("rest"))
        .map(|field| field.identity)
}

fn prove_at(
    decision: &mut DecisionContext<'_, '_>,
    operation_id: OperationId,
    point: ProgramPoint,
    proposition: &Proposition,
) -> Checked<bool> {
    decide_storage_predicate(
        decision,
        Construct::Operation(operation_id),
        point,
        proposition,
    )
}

fn prove_equal_terms(
    decision: &mut DecisionContext<'_, '_>,
    operation_id: OperationId,
    point: ProgramPoint,
    left: &IntegerMathTerm,
    right: &IntegerMathTerm,
) -> Checked<bool> {
    if left == right {
        return Ok(true);
    }
    if prove_at(
        decision,
        operation_id,
        point,
        &Proposition::IntegerMathEqual(left.clone(), right.clone()),
    )? {
        return Ok(true);
    }
    Ok(prove_at(
        decision,
        operation_id,
        point,
        &Proposition::IntegerMathLessOrEqual(left.clone(), right.clone()),
    )? && prove_at(
        decision,
        operation_id,
        point,
        &Proposition::IntegerMathLessOrEqual(right.clone(), left.clone()),
    )?)
}

fn prove_empty_interval(
    decision: &mut DecisionContext<'_, '_>,
    operation_id: OperationId,
    point: ProgramPoint,
    interval: &(IntegerMathTerm, IntegerMathTerm),
) -> Checked<bool> {
    prove_equal_terms(decision, operation_id, point, &interval.0, &interval.1)
}

fn prove_disjoint_intervals(
    decision: &mut DecisionContext<'_, '_>,
    operation_id: OperationId,
    point: ProgramPoint,
    left: &(IntegerMathTerm, IntegerMathTerm),
    right: &(IntegerMathTerm, IntegerMathTerm),
) -> Checked<bool> {
    if prove_empty_interval(decision, operation_id, point, left)?
        || prove_empty_interval(decision, operation_id, point, right)?
    {
        return Ok(true);
    }
    let left_before_right = Proposition::IntegerMathLessOrEqual(left.1.clone(), right.0.clone());
    if prove_at(decision, operation_id, point, &left_before_right)? {
        return Ok(true);
    }
    let right_before_left = Proposition::IntegerMathLessOrEqual(right.1.clone(), left.0.clone());
    if prove_at(decision, operation_id, point, &right_before_left)? {
        return Ok(true);
    }
    prove_at(
        decision,
        operation_id,
        point,
        &Proposition::Disjunction(vec![
            Proposition::IntegerMathEqual(left.0.clone(), left.1.clone()),
            Proposition::IntegerMathEqual(right.0.clone(), right.1.clone()),
            left_before_right,
            right_before_left,
        ]),
    )
}

fn prove_contains_index(
    decision: &mut DecisionContext<'_, '_>,
    operation_id: OperationId,
    point: ProgramPoint,
    interval: &(IntegerMathTerm, IntegerMathTerm),
    index: &IntegerMathTerm,
) -> Checked<bool> {
    let lower_ok = prove_at(
        decision,
        operation_id,
        point,
        &Proposition::IntegerMathLessOrEqual(interval.0.clone(), index.clone()),
    )?;
    if !lower_ok {
        return Ok(false);
    }
    prove_at(
        decision,
        operation_id,
        point,
        &Proposition::IntegerMathLessThan(index.clone(), interval.1.clone()),
    )
}

fn sparse_refusal(
    machine_id: MachineId,
    operation_id: OperationId,
    detail: &'static str,
) -> StorageUse {
    let at = Construct::Operation(operation_id);
    StorageUse {
        at,
        verdict: Err(refusal(
            RefusalReason::Unestablished,
            machine_id,
            at,
            detail,
        )),
    }
}

/// Checks every `SparseEach` / `SparseEachAt` custody operation in `lowered`
/// against the machine's live `KnowledgeIndex`.
#[allow(clippy::too_many_arguments)]
pub(super) fn check_sparse_each_custody(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    machine_id: MachineId,
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex,
    activity: &mut ProofSearchActivity,
) -> Checked<Vec<StorageUse>> {
    let has_sparse = lowered.blocks.iter().any(|block| {
        block.operations.iter().any(|operation| {
            core_each_operation(module, &operation.kind).is_some_and(CoreEachOperation::is_sparse)
        })
    });
    if !has_sparse {
        return Ok(Vec::new());
    }

    let field_identities = collect_field_identities(module);
    let rpo = graph.reverse_postorder()?;
    let block_count = lowered.blocks.len();
    let mut exit_states: Vec<Option<SparseState>> = vec![None; block_count];
    let mut verdicts = Vec::new();
    let mut decision = DecisionContext {
        context,
        graph,
        tables,
        knowledge,
        id: machine_id,
        activity,
    };

    for &block_id in rpo {
        let block_slot = usize::try_from(block_id.get() - 1).expect("block id fits in usize");
        let Some(block) = lowered.blocks.get(block_slot) else {
            continue;
        };
        let predecessors = graph.predecessors(block_id)?;
        let mut state = if predecessors.is_empty() {
            SparseState::default()
        } else {
            let mut incoming: Vec<SparseState> = Vec::with_capacity(predecessors.len());
            let mut all_ready = true;
            for &pred in predecessors {
                let pred_slot = usize::try_from(pred.get() - 1).expect("block id fits in usize");
                let Some(pred_state) = exit_states.get(pred_slot).and_then(Option::as_ref) else {
                    all_ready = false;
                    break;
                };
                let Some(pred_block) = lowered.blocks.get(pred_slot) else {
                    all_ready = false;
                    break;
                };
                let edges = terminator_edges_to(&pred_block.terminator, block_id);
                if edges.is_empty() {
                    incoming.push(pred_state.clone());
                } else {
                    for edge_args in edges {
                        incoming.push(apply_edge_bindings(
                            pred_state,
                            edge_args,
                            &block.structural_parameters,
                        ));
                    }
                }
            }
            if all_ready && !incoming.is_empty() {
                let refs: Vec<&SparseState> = incoming.iter().collect();
                SparseState::intersect(&refs)
            } else {
                SparseState::default()
            }
        };

        let mut prior_point = ProgramPoint::BlockEntry(block_id);
        for operation in &block.operations {
            if let Some(each_op) = core_each_operation(module, &operation.kind)
                && each_op.is_sparse()
            {
                let OperationKind::BoundaryCall {
                    arguments,
                    structural_arguments,
                    ..
                } = &operation.kind
                else {
                    prior_point = ProgramPoint::AfterOperation(operation.id);
                    continue;
                };
                check_sparse_operation(
                    module,
                    machine_id,
                    operation.id,
                    prior_point,
                    each_op,
                    arguments,
                    structural_arguments,
                    &operation.result,
                    &mut state,
                    &mut decision,
                    &mut verdicts,
                )?;
                prior_point = ProgramPoint::AfterOperation(operation.id);
                continue;
            }
            step_non_sparse_operation(&mut state, &field_identities, operation);
            prior_point = ProgramPoint::AfterOperation(operation.id);
        }
        exit_states[block_slot] = Some(state);
    }

    Ok(verdicts)
}

#[allow(clippy::too_many_arguments)]
fn check_sparse_operation(
    module: &TerminalModule,
    machine_id: MachineId,
    operation_id: OperationId,
    point: ProgramPoint,
    each_op: CoreEachOperation,
    arguments: &[ValueId],
    structural_arguments: &[StructuralArgument],
    result: &OperationResult,
    state: &mut SparseState,
    decision: &mut DecisionContext<'_, '_>,
    verdicts: &mut Vec<StorageUse>,
) -> Checked<()> {
    match each_op {
        CoreEachOperation::SparseEmpty => {
            if let Some(dest) = result.as_structural() {
                state.set(
                    SparseKey {
                        place: dest.place,
                        fields: Vec::new(),
                    },
                    SparseDomain {
                        intervals: Vec::new(),
                    },
                );
            }
        }
        CoreEachOperation::SparseFromOne => {
            let Some(&index_value) = arguments.get(2) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_from_one is missing its index argument",
                ));
                return Ok(());
            };
            let Some(index_term) = embed_value(decision.tables, index_value) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_from_one index is not an integer value",
                ));
                return Ok(());
            };
            let next_term =
                IntegerMathTerm::Add(Box::new(index_term.clone()), Box::new(math_one()));
            if let Some(dest) = result.as_structural() {
                state.set(
                    SparseKey {
                        place: dest.place,
                        fields: Vec::new(),
                    },
                    SparseDomain {
                        intervals: vec![(index_term, next_term)],
                    },
                );
            }
        }
        CoreEachOperation::SparseFromRange => {
            let (Some(&start_value), Some(&end_value)) = (arguments.get(2), arguments.get(3))
            else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_from_range is missing its start or end argument",
                ));
                return Ok(());
            };
            let (Some(start_term), Some(end_term)) = (
                embed_value(decision.tables, start_value),
                embed_value(decision.tables, end_value),
            ) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_from_range bounds are not integer values",
                ));
                return Ok(());
            };
            if let Some(dest) = result.as_structural() {
                let intervals = if start_term == end_term {
                    Vec::new()
                } else {
                    vec![(start_term, end_term)]
                };
                state.set(
                    SparseKey {
                        place: dest.place,
                        fields: Vec::new(),
                    },
                    SparseDomain { intervals },
                );
            }
        }
        CoreEachOperation::SparseMerge => {
            let [left_arg, right_arg] = structural_arguments else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_merge requires two sparse custody arguments",
                ));
                return Ok(());
            };
            let (Some(left_key), Some(right_key)) = (
                state.resolve_argument(left_arg),
                state.resolve_argument(right_arg),
            ) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_merge operands do not resolve to tracked sparse custody",
                ));
                return Ok(());
            };
            let (Some(left_dom), Some(right_dom)) = (
                state.get(&left_key).cloned(),
                state.get(&right_key).cloned(),
            ) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_merge requires statically tracked sparse domains on both operands",
                ));
                return Ok(());
            };
            let mut disjoint = true;
            'pairs: for left_interval in &left_dom.intervals {
                for right_interval in &right_dom.intervals {
                    if !prove_disjoint_intervals(
                        decision,
                        operation_id,
                        point,
                        left_interval,
                        right_interval,
                    )? {
                        disjoint = false;
                        break 'pairs;
                    }
                }
            }
            state.remove_subtree(&left_key);
            state.remove_subtree(&right_key);
            if !disjoint {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "cannot prove disjointness of sparse custody domains in sparse_merge",
                ));
                return Ok(());
            }
            let mut merged =
                Vec::with_capacity(left_dom.intervals.len() + right_dom.intervals.len());
            for interval in left_dom.intervals.into_iter().chain(right_dom.intervals) {
                if !prove_empty_interval(decision, operation_id, point, &interval)? {
                    merged.push(interval);
                }
            }
            if let Some(dest) = result.as_structural() {
                state.set(
                    SparseKey {
                        place: dest.place,
                        fields: Vec::new(),
                    },
                    SparseDomain { intervals: merged },
                );
            }
        }
        CoreEachOperation::SparseSplitOne => {
            let [each_arg] = structural_arguments else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_split_one requires one sparse custody argument",
                ));
                return Ok(());
            };
            let Some(&index_value) = arguments.get(2) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_split_one is missing its index argument",
                ));
                return Ok(());
            };
            let Some(index_term) = embed_value(decision.tables, index_value) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_split_one index is not an integer value",
                ));
                return Ok(());
            };
            let Some(each_key) = state.resolve_argument(each_arg) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_split_one operand does not resolve to tracked sparse custody",
                ));
                return Ok(());
            };
            let Some(each_dom) = state.get(&each_key).cloned() else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_split_one requires a statically tracked sparse custody domain",
                ));
                return Ok(());
            };
            let mut matched_slot = None;
            for (slot, interval) in each_dom.intervals.iter().enumerate() {
                if prove_contains_index(decision, operation_id, point, interval, &index_term)? {
                    matched_slot = Some(slot);
                    break;
                }
            }
            state.remove_subtree(&each_key);
            let Some(slot) = matched_slot else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "cannot prove that index belongs to the sparse custody domain in sparse_split_one",
                ));
                return Ok(());
            };
            let next_term =
                IntegerMathTerm::Add(Box::new(index_term.clone()), Box::new(math_one()));
            let mut rest_intervals = Vec::with_capacity(each_dom.intervals.len() + 1);
            for (interval_index, (start, end)) in each_dom.intervals.into_iter().enumerate() {
                if interval_index != slot {
                    rest_intervals.push((start, end));
                    continue;
                }
                let lower_half = (start, index_term.clone());
                if !prove_empty_interval(decision, operation_id, point, &lower_half)? {
                    rest_intervals.push(lower_half);
                }
                let upper_half = (next_term.clone(), end);
                if !prove_empty_interval(decision, operation_id, point, &upper_half)? {
                    rest_intervals.push(upper_half);
                }
            }
            if let Some(dest) = result.as_structural()
                && let Some(rest_field) = rest_field_of_split_result(module, dest.structural_type)
            {
                state.set(
                    SparseKey {
                        place: dest.place,
                        fields: vec![rest_field],
                    },
                    SparseDomain {
                        intervals: rest_intervals,
                    },
                );
            }
        }
        CoreEachOperation::SparseBorrowOne | CoreEachOperation::SparseBorrowOneMut => {
            let [each_arg] = structural_arguments else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_borrow_one requires one sparse custody argument",
                ));
                return Ok(());
            };
            let Some(&index_value) = arguments.get(2) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_borrow_one is missing its index argument",
                ));
                return Ok(());
            };
            let Some(index_term) = embed_value(decision.tables, index_value) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_borrow_one index is not an integer value",
                ));
                return Ok(());
            };
            let Some(each_key) = state.resolve_argument(each_arg) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_borrow_one operand does not resolve to tracked sparse custody",
                ));
                return Ok(());
            };
            let Some(each_dom) = state.get(&each_key) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_borrow_one requires a statically tracked sparse custody domain",
                ));
                return Ok(());
            };
            let mut contained = false;
            for interval in &each_dom.intervals {
                if prove_contains_index(decision, operation_id, point, interval, &index_term)? {
                    contained = true;
                    break;
                }
            }
            if !contained {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "cannot prove that index belongs to the sparse custody domain in sparse_borrow_one",
                ));
            }
        }
        CoreEachOperation::SparseRetireEmpty => {
            let [each_arg] = structural_arguments else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_retire_empty requires one sparse custody argument",
                ));
                return Ok(());
            };
            let Some(each_key) = state.resolve_argument(each_arg) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_retire_empty operand does not resolve to tracked sparse custody",
                ));
                return Ok(());
            };
            let Some(each_dom) = state.get(&each_key).cloned() else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_retire_empty requires a statically tracked sparse custody domain",
                ));
                return Ok(());
            };
            state.remove_subtree(&each_key);
            for interval in &each_dom.intervals {
                if !prove_empty_interval(decision, operation_id, point, interval)? {
                    verdicts.push(sparse_refusal(
                        machine_id,
                        operation_id,
                        "cannot prove that sparse custody domain is empty in sparse_retire_empty",
                    ));
                    return Ok(());
                }
            }
        }
        CoreEachOperation::SparseIntoRange => {
            let [each_arg] = structural_arguments else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_into_range requires one sparse custody argument",
                ));
                return Ok(());
            };
            let (Some(&start_value), Some(&end_value)) = (arguments.get(2), arguments.get(3))
            else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_into_range is missing its start or end argument",
                ));
                return Ok(());
            };
            let (Some(start_term), Some(end_term)) = (
                embed_value(decision.tables, start_value),
                embed_value(decision.tables, end_value),
            ) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_into_range bounds are not integer values",
                ));
                return Ok(());
            };
            let Some(each_key) = state.resolve_argument(each_arg) else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_into_range operand does not resolve to tracked sparse custody",
                ));
                return Ok(());
            };
            let Some(each_dom) = state.get(&each_key).cloned() else {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "sparse_into_range requires a statically tracked sparse custody domain",
                ));
                return Ok(());
            };
            state.remove_subtree(&each_key);
            let mut remaining = Vec::with_capacity(each_dom.intervals.len());
            for interval in each_dom.intervals {
                if !prove_empty_interval(decision, operation_id, point, &interval)? {
                    remaining.push(interval);
                }
            }
            if remaining.is_empty() {
                if !prove_empty_interval(decision, operation_id, point, &(start_term, end_term))? {
                    verdicts.push(sparse_refusal(
                        machine_id,
                        operation_id,
                        "cannot prove empty sparse custody matches non-empty target range in sparse_into_range",
                    ));
                }
                return Ok(());
            }
            loop {
                let mut coalesced = false;
                'outer: for left_slot in 0..remaining.len() {
                    for right_slot in 0..remaining.len() {
                        if left_slot == right_slot {
                            continue;
                        }
                        let adjacent = prove_equal_terms(
                            decision,
                            operation_id,
                            point,
                            &remaining[left_slot].1,
                            &remaining[right_slot].0,
                        )?;
                        if adjacent {
                            let new_end = remaining[right_slot].1.clone();
                            remaining[left_slot].1 = new_end;
                            remaining.remove(right_slot);
                            coalesced = true;
                            break 'outer;
                        }
                    }
                }
                if !coalesced {
                    break;
                }
            }
            let exact_match = if let [(final_start, final_end)] = remaining.as_slice() {
                let start_ok =
                    prove_equal_terms(decision, operation_id, point, final_start, &start_term)?;
                start_ok && prove_equal_terms(decision, operation_id, point, final_end, &end_term)?
            } else {
                false
            };
            if !exact_match {
                verdicts.push(sparse_refusal(
                    machine_id,
                    operation_id,
                    "cannot prove sparse custody coalesces to target range [start, end) in sparse_into_range",
                ));
            }
        }
        CoreEachOperation::EmptyQuantity
        | CoreEachOperation::RetireEmptyQuantity
        | CoreEachOperation::FromOneQuantity
        | CoreEachOperation::IntoOneQuantity
        | CoreEachOperation::SplitQuantity
        | CoreEachOperation::MergeQuantity
        | CoreEachOperation::Empty
        | CoreEachOperation::RetireEmpty
        | CoreEachOperation::FromOne
        | CoreEachOperation::IntoOne
        | CoreEachOperation::Split
        | CoreEachOperation::Merge
        | CoreEachOperation::ShiftLeft
        | CoreEachOperation::ShiftRight
        | CoreEachOperation::BorrowOne
        | CoreEachOperation::BorrowOneMut => {}
    }
    Ok(())
}

fn step_non_sparse_operation(
    state: &mut SparseState,
    field_identities: &[(StructuralFieldId, TerminalIdentityIndex)],
    operation: &terminal_psi::Operation,
) {
    match &operation.kind {
        OperationKind::MoveStructuralValue { source }
        | OperationKind::TransformContent { source, .. } => {
            if let Some(dest) = operation.result.as_structural() {
                if let Some(source_key) = state.resolve_argument(source) {
                    state.move_subtree(
                        &source_key,
                        &SparseKey {
                            place: dest.place,
                            fields: Vec::new(),
                        },
                    );
                } else {
                    state.remove_subtree(&SparseKey {
                        place: dest.place,
                        fields: Vec::new(),
                    });
                }
            }
        }
        OperationKind::MoveStructuralField {
            source,
            path,
            field,
        } => {
            if let Some(dest) = operation.result.as_structural() {
                if let Some(source_key) =
                    state.resolve_place_path(field_identities, *source, path, *field)
                {
                    state.move_subtree(
                        &source_key,
                        &SparseKey {
                            place: dest.place,
                            fields: Vec::new(),
                        },
                    );
                } else {
                    state.remove_subtree(&SparseKey {
                        place: dest.place,
                        fields: Vec::new(),
                    });
                }
            }
        }
        OperationKind::StoreStructuralField {
            destination,
            path,
            field,
            value,
            ..
        } => {
            if let Some(dest_key) =
                state.resolve_place_path(field_identities, *destination, path, *field)
            {
                if let Some(source_key) = state.resolve_argument(value) {
                    state.move_subtree(&source_key, &dest_key);
                } else {
                    state.remove_subtree(&dest_key);
                }
            }
        }
        OperationKind::EstablishRecord { fields }
        | OperationKind::EstablishStructuralCase { fields, .. } => {
            if let Some(dest) = operation.result.as_structural() {
                state.remove_subtree(&SparseKey {
                    place: dest.place,
                    fields: Vec::new(),
                });
                for initializer in fields {
                    if let RecordFieldValue::Structural(source_arg) = &initializer.value
                        && let Some(source_key) = state.resolve_argument(source_arg)
                        && let Some(field_identity) =
                            lookup_field_identity(field_identities, initializer.field)
                    {
                        state.move_subtree(
                            &source_key,
                            &SparseKey {
                                place: dest.place,
                                fields: vec![field_identity],
                            },
                        );
                    }
                }
            }
        }
        OperationKind::EstablishReference { source, .. } => {
            if let Some(dest) = operation.result.as_structural()
                && let Some(source_key) = state.resolve_argument(source)
            {
                state.set_alias(dest.place, source_key);
            }
        }
        OperationKind::CpuSupports { .. }
        | OperationKind::ActivateTaskRegister { .. }
        | OperationKind::PackedIntegerUnary { .. }
        | OperationKind::PackedIntegerBinary { .. }
        | OperationKind::PackedIntegerTernary { .. }
        | OperationKind::PackedFloatUnary { .. }
        | OperationKind::PackedFloatBinary { .. }
        | OperationKind::PackedFloatTernary { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReloadSegmentDescriptors { .. }
        | OperationKind::ReadSegmentSelector { .. }
        | OperationKind::ReadScalarApplication { .. }
        | OperationKind::EstablishNativeCodeLayout { .. }
        | OperationKind::MachineAddress { .. }
        | OperationKind::BorrowAt { .. }
        | OperationKind::UpgradeMutability { .. }
        | OperationKind::StorageAddress { .. }
        | OperationKind::StorageAlignment { .. }
        | OperationKind::FixedArrayLength { .. }
        | OperationKind::GlobalDescriptorTable { .. }
        | OperationKind::FxState { .. }
        | OperationKind::EstablishAccessReference { .. }
        | OperationKind::ReleaseReference { .. }
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::EstablishPrimitiveLocal { .. }
        | OperationKind::PrimitiveScalarRead { .. }
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::WriteOnlyPrimitiveStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. }
        | OperationKind::StructuralScalarFieldStore { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::DecomposeStructuralValue { .. }
        | OperationKind::StructuralLeafCopy { .. }
        | OperationKind::StructuralCaseLeafCopy { .. }
        | OperationKind::EstablishByteSequenceConcatenation { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::ByteSequenceLength { .. }
        | OperationKind::ByteSequenceRead { .. }
        | OperationKind::ByteSequenceWrite { .. }
        | OperationKind::ByteSequenceSubslice { .. }
        | OperationKind::ByteSequencePredicate { .. }
        | OperationKind::ByteSequenceEqual { .. }
        | OperationKind::EstablishElementView { .. }
        | OperationKind::EstablishMutableElementView { .. }
        | OperationKind::ElementViewLength { .. }
        | OperationKind::ElementViewRead { .. }
        | OperationKind::ElementViewSubslice { .. }
        | OperationKind::ElementViewFixedArray { .. }
        | OperationKind::ElementViewWrite { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::CallMachine { .. }
        | OperationKind::Call { .. }
        | OperationKind::CallUnit { .. }
        | OperationKind::CallStructuralScalar { .. }
        | OperationKind::CallStructural { .. }
        | OperationKind::CallStructuralWithScalarArguments { .. }
        | OperationKind::BoundaryCall { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::BooleanStructuralField { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | OperationKind::IntegerBitwiseNot { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::IntegerWiden { .. }
        | OperationKind::IntegerExactCast { .. }
        | OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::IntegerBitwiseXor { .. }
        | OperationKind::WrappingIntegerShiftLeft { .. }
        | OperationKind::WrappingIntegerShiftRight { .. }
        | OperationKind::ExactIntegerShiftLeft { .. }
        | OperationKind::ExactIntegerShiftRight { .. }
        | OperationKind::ExactIntegerAdd { .. }
        | OperationKind::ExactIntegerSubtract { .. }
        | OperationKind::ExactIntegerMultiply { .. }
        | OperationKind::ExactIntegerDivide { .. }
        | OperationKind::ExactIntegerRemainder { .. }
        | OperationKind::WrappingIntegerDivide { .. }
        | OperationKind::WrappingIntegerRemainder { .. }
        | OperationKind::SaturatingIntegerDivide { .. }
        | OperationKind::SaturatingIntegerRemainder { .. }
        | OperationKind::WrappingIntegerAdd { .. }
        | OperationKind::SaturatingIntegerAdd { .. }
        | OperationKind::WrappingIntegerSubtract { .. }
        | OperationKind::SaturatingIntegerSubtract { .. }
        | OperationKind::WrappingIntegerMultiply { .. }
        | OperationKind::SaturatingIntegerMultiply { .. }
        | OperationKind::TrappingInteger { .. }
        | OperationKind::AtomicAccess { .. }
        | OperationKind::AtomicFence { .. } => {
            if let Some(dest) = operation.result.as_structural() {
                state.remove_subtree(&SparseKey {
                    place: dest.place,
                    fields: Vec::new(),
                });
            }
        }
    }
}

fn terminator_edges_to(terminator: &Terminator, target: BlockId) -> Vec<&[StructuralArgument]> {
    let mut edges = Vec::new();
    match terminator {
        Terminator::Jump {
            target: jump_target,
            structural_arguments,
            ..
        } => {
            if *jump_target == target {
                edges.push(structural_arguments.as_slice());
            }
        }
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            if when_true.target == target {
                edges.push(when_true.structural_arguments.as_slice());
            }
            if when_false.target == target {
                edges.push(when_false.structural_arguments.as_slice());
            }
        }
        Terminator::StructuralCase { cases, .. } => {
            for case_edge in cases {
                if case_edge.target == target {
                    edges.push(case_edge.structural_arguments.as_slice());
                }
            }
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => {}
    }
    edges
}

fn apply_edge_bindings(
    pred_state: &SparseState,
    structural_arguments: &[StructuralArgument],
    structural_parameters: &[StructuralParameterDeclaration],
) -> SparseState {
    if structural_arguments.is_empty() || structural_parameters.is_empty() {
        return pred_state.clone();
    }
    let mut state = pred_state.clone();
    // Resolve and remove owned sources before installing destinations so
    // simultaneous edge bindings cannot clobber each other.
    let resolved: Vec<_> = structural_arguments
        .iter()
        .zip(structural_parameters)
        .map(|(argument, parameter)| {
            let source_key = state.resolve_argument(argument);
            let moved = if argument.access == StructuralAccess::Owned {
                source_key.as_ref().map(|key| state.remove_subtree(key))
            } else {
                None
            };
            (argument.access, parameter.place, source_key, moved)
        })
        .collect();
    for (access, parameter_place, source_key, moved) in resolved {
        let destination = SparseKey {
            place: parameter_place,
            fields: Vec::new(),
        };
        state.remove_subtree(&destination);
        if access == StructuralAccess::Owned {
            if let Some(entries) = moved {
                for (suffix, domain) in entries {
                    state.set(
                        SparseKey {
                            place: parameter_place,
                            fields: suffix,
                        },
                        domain,
                    );
                }
            }
        } else if let Some(target_key) = source_key {
            state.set_alias(parameter_place, target_key);
        }
    }
    state
}
