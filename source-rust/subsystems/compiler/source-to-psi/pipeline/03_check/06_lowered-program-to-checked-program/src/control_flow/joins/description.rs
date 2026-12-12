//! Arrival fact collection and dominator-tree knowledge row indexing for join inference.

use std::cell::LazyCell;

use proof_admission::CheckedValueEquations;
use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, Proposition, PropositionContext, ScalarTerm, ScalarType, ValueId,
};
use terminal_check_tables::values::{Justification, ValueOrigin};
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, ProgramPoint, RefusalReason,
};
use terminal_psi::TerminalMachine;

use super::scope::{
    available_value, connective, in_scope, project, rename_if_changed, rename_in_place,
};
use crate::graph::Graph;
use crate::refusal;

/// Lightweight dominator-tree index of knowledge rows for `joins::describe`.
/// Built once per `joins::infer` call and updated in O(1) when a new
/// `BlockInvariant` row is appended at a block entry.
pub(super) struct DominanceRowIndex {
    row_ids: Vec<KnowledgeId>,
    row_points: Vec<ProgramPoint>,
    row_block: Vec<Option<(BlockId, usize)>>,
    edge_target: Vec<Option<BlockId>>,
    block_rows: Vec<Vec<(usize, u32)>>,
    edge_target_rows: Vec<Vec<u32>>,
    exact_edge_rows: Vec<(EdgeId, u32)>,
    cleanup_rows: Vec<u32>,
    kept: Vec<u32>,
}

impl DominanceRowIndex {
    pub(super) fn new(graph: &Graph, tables: &MachineTables) -> Checked<Self> {
        let block_count = graph.block_count();
        let row_count = tables.knowledge.len();
        let mut row_ids = Vec::with_capacity(row_count);
        let mut row_points = Vec::with_capacity(row_count);
        let mut row_block = Vec::with_capacity(row_count);
        let mut edge_target = Vec::with_capacity(row_count);
        let mut block_rows = vec![Vec::new(); block_count];
        let mut edge_target_rows = vec![Vec::new(); block_count];
        let mut exact_edge_rows = Vec::new();
        let mut cleanup_rows = Vec::new();
        for (row_pos, (row_id, row)) in tables.knowledge.iter().enumerate() {
            let row_idx = u32::try_from(row_pos).unwrap_or(u32::MAX);
            row_ids.push(row_id);
            row_points.push(row.available_from);
            match row.available_from {
                ProgramPoint::BlockEntry(_) | ProgramPoint::AfterOperation(_) => {
                    let (block, pos, _) = graph.locate_with_dominance_info(row.available_from)?;
                    block_rows[usize::try_from(block.get() - 1).unwrap_or(usize::MAX)]
                        .push((pos, row_idx));
                    row_block.push(Some((block, pos)));
                    edge_target.push(None);
                }
                ProgramPoint::Edge(edge) => {
                    exact_edge_rows.push((edge, row_idx));
                    row_block.push(None);
                    if let Some(target) = graph.edge_dominator(edge)? {
                        edge_target_rows[usize::try_from(target.get() - 1).unwrap_or(usize::MAX)]
                            .push(row_idx);
                        edge_target.push(Some(target));
                    } else {
                        edge_target.push(None);
                    }
                }
                ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. } => {
                    cleanup_rows.push(row_idx);
                    row_block.push(None);
                    edge_target.push(None);
                }
            }
        }
        for rows in &mut block_rows {
            if rows.len() > 1 && !rows.is_sorted() {
                rows.sort_unstable();
            }
        }
        if exact_edge_rows.len() > 1 && !exact_edge_rows.is_sorted() {
            exact_edge_rows.sort_unstable();
        }
        Ok(Self {
            row_ids,
            row_points,
            row_block,
            edge_target,
            block_rows,
            edge_target_rows,
            exact_edge_rows,
            cleanup_rows,
            kept: Vec::new(),
        })
    }

    pub(super) fn push_block_entry(&mut self, block: BlockId, row_id: KnowledgeId) {
        let row_idx = u32::try_from(self.row_ids.len()).unwrap_or(u32::MAX);
        self.row_ids.push(row_id);
        self.row_points.push(ProgramPoint::BlockEntry(block));
        self.row_block.push(Some((block, 0)));
        self.edge_target.push(None);
        let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
        let rows = &mut self.block_rows[slot];
        let insert_at = rows.partition_point(|&(pos, _)| pos == 0);
        rows.insert(insert_at, (0, row_idx));
    }

    pub(super) fn dominating_rows(
        &mut self,
        graph: &Graph,
        at_edge: ProgramPoint,
        entry: ProgramPoint,
        out: &mut Vec<(KnowledgeId, bool)>,
    ) -> Checked<()> {
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(at_edge)?;
        self.kept.clear();
        let mut cur = Some(used_block);
        while let Some(block) = cur {
            let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
            let rows = &self.block_rows[slot];
            let limit = if block == used_block {
                rows.partition_point(|&(pos, _)| pos <= used_pos)
            } else {
                rows.len()
            };
            for &(_, row_idx) in &rows[..limit] {
                self.kept.push(row_idx);
            }
            self.kept.extend_from_slice(&self.edge_target_rows[slot]);
            cur = graph.immediate_dominator(block)?;
        }
        if let ProgramPoint::Edge(used_edge) = at_edge {
            let start = self
                .exact_edge_rows
                .partition_point(|&(edge, _)| edge < used_edge);
            for &(edge, row_idx) in &self.exact_edge_rows[start..] {
                if edge != used_edge {
                    break;
                }
                let already_counted = self.edge_target[row_idx as usize].is_some_and(|target| {
                    graph
                        .dominance_of(target)
                        .is_ok_and(|dom| dom.dominates(used_dom))
                });
                if !already_counted {
                    self.kept.push(row_idx);
                }
            }
        }
        for &row_idx in &self.cleanup_rows {
            if graph.dominates(self.row_points[row_idx as usize], at_edge)? {
                self.kept.push(row_idx);
            }
        }
        if self.kept.len() > 1 && !self.kept.is_sorted() {
            self.kept.sort_unstable();
        }
        let (entry_block, entry_pos, entry_dom) = graph.locate_with_dominance_info(entry)?;
        out.clear();
        out.reserve(self.kept.len());
        for &row_idx in &self.kept {
            let idx = row_idx as usize;
            let dominates_entry = match self.row_block[idx] {
                Some((block, pos)) => {
                    if block == entry_block {
                        pos <= entry_pos
                    } else {
                        graph.dominance_of(block)?.dominates(entry_dom)
                    }
                }
                None => graph.dominates(self.row_points[idx], entry)?,
            };
            out.push((self.row_ids[idx], !dominates_entry));
        }
        Ok(())
    }
}

/// What one arrival knows that the join does not, in the join's scope.
#[allow(clippy::too_many_arguments)]
pub(super) fn describe(
    lowered: &TerminalMachine,
    id: MachineId,
    tables: &MachineTables,
    graph: &Graph,
    dom_index: &mut DominanceRowIndex,
    dominating_rows: &mut Vec<(KnowledgeId, bool)>,
    context: &PropositionContext,
    join: &terminal_psi::Block,
    at_edge: ProgramPoint,
    dominating_bindings: Option<&Graph>,
    binding_scope: Option<&Graph>,
    arguments: &[ValueId],
    snapshot_bindings: Vec<Proposition>,
    entry_reads: &[ValueId],
    bounds: Vec<Proposition>,
) -> Checked<Proposition> {
    let entry = ProgramPoint::BlockEntry(join.id);
    let in_binding_scope = |proposition: &Proposition| {
        in_scope(
            lowered,
            tables,
            binding_scope,
            join.id,
            entry_reads,
            proposition,
        )
    };
    let in_scope = |proposition: &Proposition| {
        in_scope(
            lowered,
            tables,
            dominating_bindings,
            join.id,
            entry_reads,
            proposition,
        )
    };
    dom_index.dominating_rows(graph, at_edge, entry, dominating_rows)?;
    let mut available = Vec::with_capacity(dominating_rows.len());
    for &(row_id, path) in dominating_rows.iter() {
        let Some(row) = tables.knowledge.get(row_id) else {
            continue;
        };
        let proposition = tables.propositions.get(row.proposition).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Block(join.id),
                "a knowledge row has no proposition",
            )
        })?;
        available.push((row.justification, proposition, path));
    }
    // Operation equations name immutable scalar results, including computed
    // integers. Storage-read equations come from the write log, so expanding
    // one preserves its exact reaching version. The final scope projection
    // still rejects branch-local values that cannot be restated at this join.
    // Other carriers retain only what a formal's storage held at entry.
    let entry_content = |term: &ScalarTerm| {
        matches!(term, ScalarTerm::Value { id, .. }
        if matches!(
            tables.values.get(*id).map(|row| row.origin),
            Some(ValueOrigin::StorageContent { after: None, .. })
                if available_value(lowered, tables, dominating_bindings, join.id, *id)
        ))
    };
    // Keep an in-scope read under its own name when expanding its definition
    // would name an out-of-scope value or reread storage at the arrival.
    // A saved scalar remains valid even if the borrowed input can change.
    let visible_as_itself = |subject: &ScalarTerm, proposition: &Proposition| {
        matches!(subject, ScalarTerm::Value { id, .. }
            if available_value(lowered, tables, dominating_bindings, join.id, *id))
            && (!in_scope(proposition)
                || matches!(
                    proposition,
                    Proposition::Equal(_, ScalarTerm::StructuralRead { .. })
                ))
    };
    // A callee's guarantee `result == expression` defines the call's result
    // just as an operation's equation defines its own. `a >= 0 && a < 200`
    // over a domain's comparison machines lowers to calls in different
    // blocks, and the join can only restate their results through these
    // equations. A result the join can still name stays under its own name,
    // so later proofs keep citing the facts already stated about it. Every
    // arrival still proves the predicate built from them.
    let call_result_equation = |justification: &Justification, proposition: &Proposition| {
        matches!(justification, Justification::CalleeGuarantee { .. })
            && matches!(proposition, Proposition::Equal(ScalarTerm::Value { id, .. }, _)
                if matches!(
                    tables.values.get(*id).map(|row| row.origin),
                    Some(ValueOrigin::Operation(_))
                ) && !available_value(lowered, tables, dominating_bindings, join.id, *id))
    };
    let mut equations: Vec<&Proposition> = available
        .iter()
        .filter(|(justification, proposition, _)| {
            (matches!(justification, Justification::OperationSemantics(_))
                || call_result_equation(justification, proposition))
                && matches!(
                    proposition,
                    Proposition::Equal(subject @ ScalarTerm::Value { .. }, definition)
                        if (matches!(subject.scalar_type(), ScalarType::Boolean | ScalarType::Integer(_))
                            || matches!(definition, ScalarTerm::IeeeFloatLiteral(_))
                            // A float read back from storage is the stored
                            // value's exact bits, so it may take that name.
                            || matches!(
                                (subject.scalar_type(), definition),
                                (ScalarType::IeeeFloat(_), ScalarTerm::Value { .. })
                            )
                            || entry_content(definition))
                            && !visible_as_itself(subject, proposition)
                )
        })
        .map(|(_, proposition, _)| proposition)
        .collect();
    let mut defined_values: Vec<ValueId> = equations
        .iter()
        .filter_map(|equation| match equation {
            Proposition::Equal(ScalarTerm::Value { id, .. }, _) => Some(*id),
            _ => None,
        })
        .collect();
    if defined_values.len() > 1 {
        if !defined_values.is_sorted() {
            defined_values.sort_unstable();
        }
        defined_values.dedup();
    }
    // What this edge fixes: a value it knows equal to a literal and that no
    // operation defines, which is a preceding join's result under the guard
    // that chose this edge. A fact that names such a value says more here
    // than it does at the join, where the value is free again.
    let fixed: Vec<&Proposition> = available
        .iter()
        .filter(|(justification, proposition, path)| {
            *path
                && !matches!(justification, Justification::OperationSemantics(_))
                && matches!(
                    proposition,
                    Proposition::Equal(
                        ScalarTerm::Value { id, .. },
                        ScalarTerm::Integer { .. } | ScalarTerm::Boolean(_)
                    ) if defined_values.binary_search(id).is_err()
                )
        })
        .map(|(_, proposition, _)| proposition)
        .collect();
    let operation_equations = equations.len();
    // A checked block predicate can also relate an earlier parameter to its
    // argument. These conjuncts extend transport after the operation roster
    // above has identified true definitions: an edge fixing a join result to
    // a literal must remain a path selection, not become its definition.
    // Operation equations keep priority, and alternatives are never flattened.
    // Keep an already visible value as itself. The guard and the next call
    // use the current head parameter, even when an earlier arrival proved
    // an equality between that parameter and an incoming expression.
    let mut pending: Vec<&Proposition> = available
        .iter()
        .filter(|(justification, _, _)| {
            matches!(justification, Justification::BlockInvariant { .. })
        })
        .map(|(_, proposition, _)| proposition)
        .collect();
    while let Some(proposition) = pending.pop() {
        match proposition {
            Proposition::Conjunction(parts) => pending.extend(parts.iter().rev()),
            Proposition::Equal(subject @ ScalarTerm::Value { id: value, .. }, definition)
                if (dominating_bindings.is_none()
                    || !available_value(lowered, tables, dominating_bindings, join.id, *value))
                    && (matches!(
                        subject.scalar_type(),
                        ScalarType::Boolean | ScalarType::Integer(_)
                    ) || entry_content(definition)) =>
            {
                equations.push(proposition)
            }
            _ => {}
        }
    }
    // Every candidate on this arrival sees the same ordered definitions. A
    // path fixing a preceding result has its own roster and its own scope.
    let definitions =
        LazyCell::new(|| CheckedValueEquations::check(context, equations.iter().copied()).ok());
    let fixed_definitions = LazyCell::new(|| {
        CheckedValueEquations::check(
            context,
            equations[..operation_equations]
                .iter()
                .chain(&fixed)
                .chain(&equations[operation_equations..])
                .copied(),
        )
        .ok()
    });
    let names_fixed = |proposition: &Proposition| {
        !fixed.is_empty()
            && proposition.any_value_id(|value| {
                fixed.iter().any(|equation| {
                    matches!(equation, Proposition::Equal(ScalarTerm::Value { id, .. }, _) if *id == value)
                })
            })
    };
    let mut parts = bounds;
    parts.retain(|part| *part != Proposition::Falsehood && in_scope(part));
    let mut renaming: Vec<_> = arguments
        .iter()
        .copied()
        .zip(join.parameters.iter().map(|parameter| parameter.id))
        .collect();
    for binding in &snapshot_bindings {
        if let Proposition::Equal(
            ScalarTerm::Value { id: snapshot, .. },
            ScalarTerm::Value { id: actual, .. },
        ) = binding
            && !renaming.iter().any(|(from, _)| *from == *actual)
        {
            renaming.push((*actual, *snapshot));
        }
    }
    let scalar_bindings = join
        .parameters
        .iter()
        .zip(arguments)
        .filter(|(parameter, _)| !matches!(parameter.scalar_type, ScalarType::Callable(_)))
        .map(|(parameter, argument)| {
            Proposition::Equal(
                ScalarTerm::value(parameter.id, parameter.scalar_type),
                ScalarTerm::value(*argument, parameter.scalar_type),
            )
        });
    let acyclic = !graph.in_cycle(join.id)?;
    for binding in scalar_bindings.chain(snapshot_bindings) {
        // A dominating argument keeps its exact identity even if substituting
        // definitions would expand the arithmetic. Later proofs can cite its
        // operation equation. An out-of-scope identity is filtered below.
        if let Some(definitions) = definitions.as_ref()
            && let Ok(defined) = definitions.substitute(&binding)
            && defined != binding
        {
            if in_binding_scope(&defined) {
                parts.push(defined);
            }
            // A cyclic parameter is rebound. Its expanded arrival describes
            // that iteration; the incoming identity must not shadow it when
            // checking arithmetic on the next visit to a ranked head.
            if !acyclic {
                continue;
            }
        }
        if in_binding_scope(&binding) {
            parts.push(binding);
        }
    }
    for (justification, proposition, path) in &available {
        // A dominating fact about an argument is not yet a fact about the
        // destination's fresh parameter. Carry its exact renaming even when
        // the original fact dominates this join (including read premises
        // supplied by operation semantics). Every arrival still proves the
        // inferred predicate; no storage observation is re-read here.
        let mut renamed_pushed = false;
        let mut renamed_out_of_scope = false;
        if let Some(stated) = rename_if_changed(proposition, &renaming) {
            if in_scope(&stated) {
                parts.push(stated);
                renamed_pushed = true;
            } else {
                renamed_out_of_scope = true;
            }
        }
        if matches!(justification, Justification::OperationSemantics(_)) {
            continue;
        }
        if !path {
            // Known at the join too, so it is restated only for what this
            // edge adds to it: a preceding join's predicate, read with that
            // join's result fixed, is the one alternative that produced it.
            if matches!(justification, Justification::BlockInvariant { .. })
                && names_fixed(proposition)
                && let Some(definitions) = fixed_definitions.as_ref()
                && let Ok(mut denotation) = definitions.denotation(proposition)
            {
                rename_in_place(&mut denotation, &renaming);
                parts.push(project(&denotation, &mut |atom| {
                    in_scope(atom).then(|| atom.clone())
                }));
            }
            continue;
        }
        // Keep a predicate that already crosses under the exact argument
        // substitution. Expanding its Boolean equalities into cases would
        // discard the reusable form the preceding join established.
        if renamed_pushed {
            continue;
        }
        if !renamed_out_of_scope && in_scope(proposition) {
            parts.push(proposition.clone());
            continue;
        }
        let mut denotation = definitions
            .as_ref()
            .and_then(|definitions| definitions.denotation(proposition).ok())
            .unwrap_or_else(|| (*proposition).clone());
        // A preceding join's result becomes this join's formal on this
        // exact edge. Its predicate follows that identity too, rather than
        // being discarded for naming the preceding result.
        rename_in_place(&mut denotation, &renaming);
        parts.push(project(&denotation, &mut |atom| {
            in_scope(atom).then(|| atom.clone())
        }));
    }
    // A branch this edge follows decides a Boolean that a callee returned.
    // The callee's guarantee states what that result implies, so the edge
    // also knows the conclusion. The result itself may not cross the join,
    // but the conclusion can once its operands are restated in scope.
    for (justification, proposition, path) in &available {
        if !*path {
            continue;
        }
        let conclusion = match proposition {
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                if in_scope(proposition)
                    || !available
                        .iter()
                        .any(|(_, known, _)| known == premise.as_ref())
                {
                    continue;
                }
                (**conclusion).clone()
            }
            // A guarantee may instead equate the result with a comparison.
            // The decided literal then states that comparison's outcome.
            Proposition::Equal(result @ ScalarTerm::Value { .. }, meaning)
                if matches!(justification, Justification::CalleeGuarantee { .. })
                    && result.scalar_type() == ScalarType::Boolean =>
            {
                if in_scope(proposition) {
                    continue;
                }
                let decided = available.iter().find_map(|(_, known, _)| match known {
                    Proposition::Equal(subject, literal @ ScalarTerm::Boolean(_))
                        if subject == result =>
                    {
                        Some(literal)
                    }
                    _ => None,
                });
                let Some(decided) = decided else {
                    continue;
                };
                Proposition::Equal(meaning.clone(), decided.clone())
            }
            _ => continue,
        };
        let mut denotation = definitions
            .as_ref()
            .and_then(|definitions| definitions.denotation(&conclusion).ok())
            .unwrap_or(conclusion);
        rename_in_place(&mut denotation, &renaming);
        parts.push(project(&denotation, &mut |atom| {
            in_scope(atom).then(|| atom.clone())
        }));
    }
    // A part outside the scope is left out: that weakens the disjunct, never
    // strengthens it. A fact of this edge that denotes `Falsehood` says the
    // arrival is impossible (state_contracts.md, "Unreachable branches"), so
    // the join describes the other arrivals alone: after
    // `false && bump(@mutable counter)` it is the arrival that skipped `bump`.
    // This edge's own arrival obligation must then prove that description
    // from the same contradiction, or the whole predicate is discarded.
    if parts.contains(&Proposition::Falsehood) {
        return Ok(Proposition::Falsehood);
    }
    Ok(super::inference::fit_inferred_predicate(
        None,
        connective(parts, true),
    ))
}
